module

public import Erdos509Proof.ColEllipse

@[expose] public section


/-! Positivity of the ellipse kernel on the physical region, and
differentiation of the source mixture on a whole open neighbourhood. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

def slope (a t : ℝ) := 4*a*q t/(1+q t)

lemma kern_affine (a : ℝ) (z : Point) :
    kernel a z = 1+a^2*q z.2 - slope a z.2 * z.1 := by
  unfold kernel slope
  rw [div_mul_eq_mul_div]

lemma q_square (t : ℝ) : q t = Real.exp (-t)^2 := by
  rw [sq, ← Real.exp_add, q]
  congr 1
  ring

lemma q_strict (t : ℝ) : 0 < q t := Real.exp_pos _

lemma slope_bound (a : ℝ) {z : Point} (hz : physical z) :
    |slope a z.2 * z.1| ≤ 2 * |a| * Real.exp (-z.2) := by
  have hp := q_strict z.2
  rw [abs_mul, slope, abs_div, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by linarith : 0 < 1+q z.2)]
  refine (mul_le_mul_of_nonneg_left hz.2 (by positivity)).trans ?_
  rw [q_square, Real.cosh_eq, Real.exp_neg]
  have ht := Real.exp_pos z.2
  exact le_of_eq (by field_simp; ring)

lemma kern_positive {a : ℝ} (ha : |a| ≤ 1) {z : Point} (hz : physical z) :
    0 < kernel a z := by
  have hu : Real.exp (-z.2) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz.1)
  have hh := (mul_le_mul_of_nonneg_right ha (Real.exp_pos (-z.2)).le).trans_lt
    ((one_mul _).le.trans_lt hu)
  have hp := sq_pos_of_pos (sub_pos.mpr hh)
  rw [kern_affine, q_square]
  have ha2 : a^2 = |a|^2 := (sq_abs _).symm
  rw [ha2]
  linarith only [hp,le_trans (le_abs_self _) (slope_bound a hz)]

abbrev segment := Icc (-1:ℝ) 1

def zone : Set Point := { z | ∀ a ∈ segment, 0 < kernel a z }

lemma mem_zone {z : Point} (hz : physical z) : z ∈ zone :=
  fun _ ha => kern_positive (abs_le.mpr ha) hz

lemma kernel_joint :
    ContDiff ℝ ∞ (fun p : Point × ℝ => kernel p.2 p.1) := by
  unfold kernel q
  fun_prop (disch := intros; positivity)

private lemma open_positive (f : Point × ℝ → ℝ) (hf : Continuous f) :
    IsOpen {z : Point | ∀ a ∈ segment, 0 < f (z,a)} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hopen : IsOpen {p : Point × ℝ | (0:ℝ) < f p} :=
    isOpen_lt continuous_const hf
  have hsub : {z} ×ˢ segment ⊆ {p : Point × ℝ | (0:ℝ) < f p} := by
    rintro ⟨w,a⟩ ⟨hw,ha⟩
    change w = z at hw
    subst w
    exact hz a ha
  obtain ⟨U,V,hu,_,hzu,hv,h⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc hopen hsub
  exact ⟨U,fun w hw a ha => h (show (w,a) ∈ U ×ˢ V from ⟨hw,hv ha⟩),hu,hzu rfl⟩

lemma open_zone : IsOpen zone :=
  open_positive _ kernel_joint.continuous

def neglog (a : ℝ) : Scalar := fun z => - Real.log (kernel a z)

lemma family_neglog : Family zone segment neglog := by
  exact (kernel_joint.contDiffOn.log (fun p hp => (hp.1 p.2 hp.2).ne')).neg

lemma supported {σ : Measure ℝ} (hs : ∀ᵐ a ∂σ, |a| ≤ 1) :
    ∀ᵐ a ∂σ, id a ∈ segment := hs.mono (fun _ ha => abs_le.mp ha)

def lin (m : ℝ) : Scalar := fun z => m * (z.2 - Real.log 2)

lemma lin_smooth (m : ℝ) : ContDiff ℝ ∞ (lin m) := by unfold lin; fun_prop

lemma as_mix (m : ℝ) (σ : Measure ℝ) :
    level m σ = fun z => lin m z + ∫ a, neglog a z ∂σ := by
  funext z
  simp only [level, lin, neglog, integral_neg, sub_eq_add_neg]

variable {m : ℝ} (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : ∀ᵐ a ∂σ, |a| ≤ 1)
    {z : Point}

include hs in
theorem level_smooth (hz : physical z) : ContDiffAt ℝ ∞ (level m σ) z := by
  rw [as_mix]
  exact (lin_smooth m).contDiffAt.add (family_neglog.smooth open_zone isCompact_Icc
    measurable_id (supported hs) (mem_zone hz))

include hs in
lemma level_x (hz : z ∈ zone) :
    Dx (level m σ) z = ∫ a, Dx (neglog a) z ∂σ := by
  rw [as_mix]
  refine (Dx_add ((lin_smooth m).differentiable (by simp) z)
      ((family_neglog.smooth open_zone isCompact_Icc measurable_id
        (supported hs) hz).differentiableAt (by simp))).trans ?_
  rw [family_neglog.Dx_mix open_zone isCompact_Icc measurable_id (supported hs) hz]
  simp [Dx, lin]

include hs in
lemma level_xx (hz : z ∈ zone) :
    Dx (Dx (level m σ)) z = ∫ a, Dx (Dx (neglog a)) z ∂σ :=
  have e : Dx (level m σ) =ᶠ[𝓝 z] (fun w => ∫ a, Dx (neglog a) w ∂σ) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => level_x σ hs hw)
  (Dx_congr e).trans ((family_neglog.partial_x open_zone).Dx_mix open_zone
    isCompact_Icc measurable_id (supported hs) hz)

lemma kern_x (a : ℝ) (z : Point) :
    HasDerivAt (fun x => kernel a (x,z.2)) (-slope a z.2) z.1 := by
  simp_rw [kern_affine]
  simpa using (((hasDerivAt_id' z.1).const_mul (slope a z.2)).const_sub
    (1 + a^2*q z.2))

lemma neglog_x {a : ℝ} (ha : a ∈ segment) (hz : z ∈ zone) :
    Dx (neglog a) z = slope a z.2 / kernel a z := by
  have h := (((kern_x a z).log (hz a ha).ne').neg).deriv
  simp only [neg_div, neg_neg] at h
  exact h

lemma neglog_xx {a : ℝ} (ha : a ∈ segment) (hz : z ∈ zone) :
    Dx (Dx (neglog a)) z = (slope a z.2 / kernel a z)^2 := by
  have e : Dx (neglog a) =ᶠ[𝓝 z] (fun w => slope a w.2 / kernel a w) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => neglog_x ha hw)
  refine (Dx_congr e).trans ?_
  have h := ((hasDerivAt_const z.1 (slope a z.2)).div (kern_x a z) (hz a ha).ne').deriv
  refine h.trans ?_
  simp only [Prod.mk.eta, zero_mul, mul_neg, sub_neg_eq_add, zero_add, div_pow, ← sq]

include hs in
theorem level_convex (hz : physical z) : 0 ≤ Dx (Dx (level m σ)) z := by
  rw [level_xx σ hs (mem_zone hz)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [supported hs] with a ha
  change a ∈ segment at ha
  rw [neglog_xx ha (mem_zone hz)]
  exact sq_nonneg _

#print axioms level_smooth
#print axioms level_convex
end LocalComparison.Smooth.Ellipse
end
