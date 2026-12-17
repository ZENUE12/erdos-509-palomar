module

public import Erdos509Proof.ColCut
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff Classical
noncomputable section

namespace LocalComparison.Smooth

/-- A smooth convex approximation of the positive part, obtained by integrating
a monotone smooth transition on the prescribed interval. -/
theorem cut_exists {η : ℝ} (hη : 0 < η) : Nonempty (Cut η) :=
  let r := η/8
  let R := η/4
  have hr : 0 < r := div_pos hη (by norm_num)
  have hrR : r < R := show η/8 < η/4 from by linarith only [hη]
  let u := fun t : ℝ => (t-r)/(R-r)
  let v := fun t : ℝ => Real.smoothTransition (u t)
  let ψ := fun t : ℝ => ∫ x in r..t, v x
  have hv : ContDiff ℝ ∞ v :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hv0 : ∀ t, t ≤ r → v t = 0 :=
    fun _ ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hrR.le))
  have hv1 : ∀ t, R ≤ t → v t = 1 :=
    fun _ ht => Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hrR)).mpr (sub_le_sub ht le_rfl))
  have hvp : ∀ t, 0 ≤ v t := fun _ => Real.smoothTransition.nonneg _
  have hvb : ∀ t, v t ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hvm : Monotone v := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl)
      (sub_nonneg.mpr hrR.le))
  have hd : ∀ t, HasDerivAt ψ (v t) t :=
    fun t => intervalIntegral.integral_hasDerivAt_right
      (hv.continuous.intervalIntegrable r t) hv.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hv.continuous.continuousAt
  have he : deriv ψ = v := funext (fun t => (hd t).deriv)
  have hs : ContDiff ℝ ∞ ψ :=
    have hs' : ContDiff ℝ (∞+1) ψ :=
      contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
        fun h => False.elim (by simp at h), he.symm ▸ hv⟩
    hs'.of_le (by simp)
  have hlo : ∀ t, t ≤ r → ψ t = 0 :=
    fun t ht =>
      have h : EqOn v (fun _ => 0) (uIcc r t) := fun _ hu =>
        hv0 _ (hu.2.trans (max_le le_rfl ht))
      (intervalIntegral.integral_congr h).trans
        (by simp only [intervalIntegral.integral_const, smul_zero])
  have hp : ∀ t, 0 ≤ ψ t :=
    fun t => (le_total t r).elim (fun ht => (hlo t ht).ge)
      (fun ht => intervalIntegral.integral_nonneg ht (fun s _ => hvp s))
  have hm : ψ R ≤ R :=
    (intervalIntegral.integral_mono_on hrR.le (hv.continuous.intervalIntegrable r R)
      (continuous_const.intervalIntegrable r R) (fun t _ => hvb t)).trans
        ((intervalIntegral.integral_const (1 : ℝ)).le.trans
          ((mul_one _).le.trans (sub_le_self _ hr.le)))
  let d := R - ψ R
  have hhi : ∀ t, R ≤ t → ψ t = t-d :=
    fun t ht =>
      have h : EqOn v (fun _ => 1) (uIcc R t) :=
        fun _ hu => hv1 _ ((le_min le_rfl ht).trans hu.1)
      have hI : (∫ x in R..t, v x) = t-R :=
        (intervalIntegral.integral_congr h).trans
          ((intervalIntegral.integral_const (1:ℝ)).trans (mul_one _))
      (intervalIntegral.integral_add_adjacent_intervals
        (hv.continuous.intervalIntegrable r R) (hv.continuous.intervalIntegrable R t)).symm.trans
          ((congrArg (ψ R + ·) hI).trans (show ψ R + (t-R) = t-(R-ψ R) from by ring))
  ⟨⟨ψ,d,sub_nonneg.mpr hm,sub_le_self _ (hp R),hs,hlo,hhi,hp,
    fun t => ⟨(hvp t).trans_eq (congrFun he.symm t), (congrFun he t).trans_le (hvb t)⟩,
    fun t => hvm.deriv_nonneg.trans_eq (congrArg (fun g => deriv g t) he.symm)⟩⟩


/-- A cutoff that equals one on a neighborhood of a given closed set
and vanishes locally outside a specified open neighborhood. -/
private lemma collar {E U : Set Point} (he : IsClosed E) (hu : IsOpen U) (h : E ⊆ U) :
    ∃ φ : Scalar, ContDiff ℝ ∞ φ ∧
      (∀ z ∈ E, φ =ᶠ[𝓝 z] (fun _ => 1)) ∧
      (∀ z ∉ U, φ =ᶠ[𝓝 z] (fun _ => 0)) :=
  (normal_exists_closure_subset he hu h).elim (fun V ⟨hv,hev,hvu⟩ =>
    (normal_exists_closure_subset he hv hev).elim (fun W ⟨hw,hew,hwv⟩ =>
      have hd : Disjoint Vᶜ (closure W) :=
        disjoint_left.mpr (fun _ hx hy => hx (hwv hy))
      (exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
        hv.isClosed_compl isClosed_closure hd).elim (fun φ ⟨hφ,_,h0,h1⟩ =>
          ⟨φ,hφ,
            fun _ hz => (hw.eventually_mem (hew hz)).mono
              (fun _ hy => (h1 _).mp (subset_closure hy)),
            fun z hz =>
              have hn : z ∈ (closure V)ᶜ := fun ha => hz (hvu ha)
              (isClosed_closure.isOpen_compl.eventually_mem hn).mono
                (fun _ hy => (h0 _).mp (fun ha => hy (subset_closure ha)))⟩)))


/-- Preserve the prescribed local smooth germ on E while gluing to the
background beyond the enlarged horizontal or vertical threshold. -/
theorem smooth_glue {E : Set Point} {F B : Scalar} {H : ℝ}
    (hE : IsClosed E) (hB : ContDiff ℝ ∞ B)
    (hloc : ∀ z ∈ E, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w)
    (ha : ∀ z ∈ E, H ≤ |z.1| ∨ H ≤ z.2 → F =ᶠ[𝓝 z] B) :
    HasGluing E F B H :=
  let A := interior {z : Point | ContDiffAt ℝ ∞ F z}
  let D := {z : Point | |z.1| < H} ∩ {z : Point | z.2 < H}
  let T := interior {z : Point | F z = B z}
  let U := A ∩ (D ∪ T)
  have hd : IsOpen D :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  have hu : IsOpen U := isOpen_interior.inter (hd.union isOpen_interior)
  have he : E ⊆ U :=
    fun z hz =>
      have hin : z ∈ A := mem_interior_iff_mem_nhds.mpr (hloc z hz)
      ⟨hin,if h : H ≤ |z.1| ∨ H ≤ z.2 then
        .inr (mem_interior_iff_mem_nhds.mpr (ha z hz h))
        else .inl ⟨lt_of_not_ge (fun h' => h (.inl h')),lt_of_not_ge (fun h' => h (.inr h'))⟩⟩
  (collar hE hu he).elim (fun φ ⟨hφ,h1,h0⟩ =>
    let G := fun z => B z + φ z * (F z - B z)
    have hb : ∀ z ∉ U, G =ᶠ[𝓝 z] B :=
      fun z hz => (h0 z hz).mono (fun w hw =>
        show B w + φ w * (F w - B w) = B w from by simp only [hw, zero_mul, add_zero])
    have hg : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr (fun z =>
      if hz : z ∈ U then
        have hf : ContDiffAt ℝ ∞ F z := interior_subset hz.1
        hB.contDiffAt.add (hφ.contDiffAt.mul (hf.sub hB.contDiffAt))
      else hB.contDiffAt.congr_of_eventuallyEq (hb z hz))
    have heq : ∀ z ∈ E, G =ᶠ[𝓝 z] F :=
      fun z hz => (h1 z hz).mono (fun w hw =>
        show B w + φ w * (F w - B w) = F w from
          by simp only [hw,one_mul,add_sub_cancel])
    ⟨G,hg,heq,fun z hz =>
      if hu' : z ∈ U then
        have hn : z ∉ D := fun h => hz.elim
          (fun hx => ((lt_add_one H).trans_le hx).not_ge h.1.le)
          (fun hs => ((lt_add_one H).trans_le hs).not_ge h.2.le)
        have hfb : F z = B z := interior_subset (hu'.2.resolve_left hn)
        show B z + φ z * (F z-B z) = B z from by simp only [hfb, sub_self, mul_zero, add_zero]
      else (hb z hu').eq_of_nhds⟩)

#print axioms cut_exists
#print axioms smooth_glue

end LocalComparison.Smooth
end
