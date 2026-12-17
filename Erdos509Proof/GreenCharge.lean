module

public import Erdos509Proof.RadialTails

@[expose] public section


/-!
Reciprocity for compactly supported charge distributions and the energy
comparison against an arbitrary trial. All potentials here are C² on the plane.
-/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

structure Charge (G : Scalar) : Prop where
  smooth : ContDiff ℝ 2 G
  value : TailValue G 0
  grad : TailGradient G
  sign : ∀ z, 0 ≤ lap G z
  off : ∃ A : ℝ, ∀ z, A ≤ rad z → lap G z = 0

def pairing (F H : Scalar) := ∫ z, F z * lap H z ∂plane

lemma outside_box {R : ℝ} {z : Point} (hz : z ∉ box R) : R < rad z := by
  by_contra! hn
  exact hz ⟨abs_le.mp ((rad_fst z).trans hn), abs_le.mp ((rad_snd z).trans hn)⟩

variable {F H G : Scalar} {r : ℝ}

lemma softLog_charge (hr : 0 < r) (p : Point) : Charge (softLog r p) := by
  refine ⟨softLog_smooth hr p, softLog_tailValue hr p, softLog_tailGradient hr p,
    softLog_lap_nonneg hr p, r + rad p, fun z hz => (softLog_outside hr p z ?_).2.2⟩
  exact (le_sub_iff_add_le.mpr hz).trans (rad_sub_lower ..)

lemma Charge.off_box (h : Charge G) :
    ∀ᶠ R in atTop, ∀ z ∉ box R, lap G z = 0 := by
  obtain ⟨A,hA⟩ := h.off
  filter_upwards [eventually_ge_atTop A] with R hR z hz
  exact hA z (hR.trans (outside_box hz).le)

lemma Charge.int (h : Charge G) : Integrable (lap G) plane := by
  obtain ⟨R,hR⟩ := h.off_box.exists
  exact (on_box (lap_continuous h.smooth) R).integrable_of_forall_notMem_eq_zero hR

lemma Charge.int_mul (h : Charge G) (hf : Continuous F) :
    Integrable (fun z => F z * lap G z) plane := by
  obtain ⟨R,hR⟩ := h.off_box.exists
  exact (on_box (hf.mul (lap_continuous h.smooth)) R).integrable_of_forall_notMem_eq_zero
    (fun z hz => mul_eq_zero_of_right _ (hR z hz))

lemma Charge.box_pair (h : Charge H) (F : Scalar) :
    ∀ᶠ R in atTop, (∫ z in box R, F z * lap H z ∂plane) = pairing F H := by
  filter_upwards [h.off_box] with R hR
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => mul_eq_zero_of_right _ (hR z hz))

theorem Charge.mass (h : Charge H) : (∫ z, lap H z ∂plane) = 2 * Real.pi := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (massFlux_limit (diff_two_one h.smooth) h.grad) ?_
  filter_upwards [h.off_box, eventually_ge_atTop 0] with R hR hp
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hR).symm.trans (green_mass h.smooth hp)

lemma pair_flux {R : ℝ} (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (hr : 0 ≤ R) :
    flux F H R - flux H F R =
      (∫ z in box R, F z * lap H z ∂plane) - ∫ z in box R, H z * lap F z ∂plane := by
  have hi : Continuous (gradPair F H) :=
    ((diff_two_x hF).continuous.mul (diff_two_x hH).continuous).add
      ((diff_two_y hF).continuous.mul (diff_two_y hH).continuous)
  have hs : gradPair H F = gradPair F H := by
    funext z
    unfold gradPair
    ring
  rw [← green_pair (diff_two_one hF) hH hr, ← green_pair (diff_two_one hH) hF hr]
  unfold bulk
  rw [hs, integral_add (g := fun z => F z * lap H z) (on_box hi R)
    (on_box (hF.continuous.mul (lap_continuous hH)) R),
    integral_add (g := fun z => H z * lap F z) (on_box hi R)
      (on_box (hH.continuous.mul (lap_continuous hF)) R), add_sub_add_left_eq_sub]

theorem Charge.reciprocal (hf : Charge F) (hh : Charge H) : pairing F H = pairing H F := by
  have ht := flux_difference hf.smooth.continuous (diff_two_one hh.smooth)
    hh.smooth.continuous (diff_two_one hf.smooth) hf.value hh.grad hh.value hf.grad
  rw [sub_zero, mul_zero] at ht
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_
  filter_upwards [hh.box_pair F, hf.box_pair H, eventually_ge_atTop 0] with R ha hb hr
  exact (congrArg₂ (· - ·) ha hb).symm.trans (pair_flux hf.smooth hh.smooth hr).symm

variable {S : Set Point} {c : ℝ}

theorem Trial.energy_upper (T : Trial S c) (h : Charge G)
    (hz : ∀ z, T.f z * lap G z = 0) : pairing G G ≤ -(2 * Real.pi * c) := by
  have hf : ContDiff ℝ 1 T.f := T.f_smooth.of_le (by simp)
  have hg : ContDiff ℝ 2 T.g := T.g_smooth.of_le (by simp)
  have hG := diff_two_one h.smooth
  have h1 := flux_difference hf.continuous hG hG.continuous hG T.f_value h.grad h.value h.grad
  have h2 := flux_difference hf.continuous hG hg.continuous (diff_two_one hg)
    T.f_value h.grad T.g_value T.g_grad
  obtain ⟨L,hL,hE⟩ := T.energy
  have hle : 2 * Real.pi * (c-0) + 2 * Real.pi * (c-c) + pairing G G ≤ L := by
    apply le_of_tendsto_of_tendsto ((h1.add h2).add_const _) hE
    filter_upwards [h.box_pair G, eventually_ge_atTop 0] with R hR h0
    have he := green_bound hf hg h.smooth h0 T.sign hz
    rw [hR] at he
    linarith only [he]
  linarith only [hL, hle]

#print axioms Charge.mass
#print axioms Charge.reciprocal
#print axioms Trial.energy_upper
end
end LocalComparison.Smooth
