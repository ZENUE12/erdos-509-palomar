module

public import Erdos509Proof.ColChart
public import Erdos509Proof.ColMixed

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

/-- Primitive with a fixed vertical lower limit, allowing reversed intervals. -/
def prim (L : ℝ) (f : Scalar) : Scalar :=
  fun z => ∫ u in L..z.2, f (z.1,u)

variable {f : Scalar} {L : ℝ} {z : Point}

lemma prim_eq (L : ℝ) (f : Scalar) (z : Point) :
    prim L f z = (z.2-L) * ∫ t in Icc (0:ℝ) 1, f (z.1,(z.2-L)*t+L) :=
  have hi := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun s => f (z.1,s)) (z.2-L) L
  by simpa only [prim, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, mul_zero, zero_add, mul_one, sub_add_cancel] using hi.symm

lemma smooth_prim (L : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (prim L f) :=
  have hj : Family univ (Icc (0:ℝ) 1)
      (fun t z => f (z.1,(z.2-L)*t+L)) :=
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add
        contDiff_const))).contDiffOn
  have hi : ContDiff ℝ ∞ (fun z : Point => ∫ t in Icc (0:ℝ) 1, f (z.1,(z.2-L)*t+L)) :=
    contDiff_iff_contDiffAt.mpr (fun z => hj.smooth_setIntegral isOpen_univ
      isCompact_Icc isCompact_Icc.measure_ne_top (mem_univ z))
  (funext (prim_eq L f)).symm ▸ ((contDiff_snd.sub contDiff_const).mul hi)

lemma Dy_prim (L : ℝ) (hf : Continuous f) (z : Point) : Dy (prim L f) z = f z :=
  have hc : Continuous (fun s => f (z.1,s)) := hf.comp (continuous_const.prodMk continuous_id)
  (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable L z.2) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt).deriv


lemma prim_zero {x s a : ℝ} (hL : L ≤ a) (hs : s ≤ a)
    (hz : ∀ u ≤ a, f =ᶠ[𝓝 (x,u)] (fun _ => 0)) :
    prim L f =ᶠ[𝓝 (x,s)] (fun _ => 0) :=
  let path : Point × ℝ → Point := fun w => (w.1.1,(w.1.2-L)*w.2+L)
  have hc : Continuous path := continuous_fst.fst.prodMk
    (((continuous_fst.snd.sub continuous_const).mul continuous_snd).add continuous_const)
  let S := path ⁻¹' interior {q : Point | f q = 0}
  have hS : IsOpen S := isOpen_interior.preimage hc
  have ht : ({(x,s)} : Set Point) ×ˢ Icc (0:ℝ) 1 ⊆ S :=
    fun ⟨w,t⟩ hw =>
      have heq : w = (x,s) := hw.1
      have h : (s-L)*t+L ≤ a := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hw.2.2), mul_nonneg (sub_nonneg.mpr hs) hw.2.1]
      show (w,t) ∈ S from heq.symm ▸ mem_interior_iff_mem_nhds.mpr
        (hz ((s-L)*t+L) h)
  (generalized_tube_lemma isCompact_singleton isCompact_Icc hS ht).elim
    (fun _ he => he.elim (fun _ ⟨hu,_,hsu,htv,hin⟩ =>
      (hu.eventually_mem (hsu (mem_singleton _))).mono (fun w hw =>
        have hw0 : ∀ t ∈ Icc (0:ℝ) 1, f (w.1,(w.2-L)*t+L) = 0 :=
          fun t ht => interior_subset (hin (a := (w,t)) ⟨hw,htv ht⟩)
        have hw1 := setIntegral_congr_fun measurableSet_Icc hw0
        (prim_eq L f w).trans ((congrArg ((w.2-L) * ·)
          (hw1.trans (integral_zero _ _))).trans (mul_zero _)))))

lemma Dx_zero (h : f =ᶠ[𝓝 z] fun _ => 0) : Dx f z = 0 :=
  (Dx_congr h).trans (deriv_const _ _)

lemma Dy_zero (h : f =ᶠ[𝓝 z] fun _ => 0) : Dy f z = 0 :=
  (Dy_congr h).trans (deriv_const _ _)

lemma Dx_zero_locally (h : f =ᶠ[𝓝 z] fun _ => 0) : Dx f =ᶠ[𝓝 z] fun _ => 0 :=
  h.eventuallyEq_nhds.mono (fun _ hk => Dx_zero hk)

lemma Dy_zero_locally (h : f =ᶠ[𝓝 z] fun _ => 0) : Dy f =ᶠ[𝓝 z] fun _ => 0 :=
  h.eventuallyEq_nhds.mono (fun _ hk => Dy_zero hk)


lemma sub_eq_Dy {H A x s t : ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ y, H ≤ y → Dy f (x,y) = A) (hs : H ≤ s) (ht : H ≤ t) :
    f (x,s) - f (x,t) = (s-t)*A :=
  have hder : ∀ y ∈ uIcc t s, HasDerivAt (fun v => f (x,v)) A y :=
    fun y hy => (hd y ((le_min ht hs).trans hy.1)) ▸
      hasDy (hf.differentiable (by simp) (x,y))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => A)
    hder (continuous_const.intervalIntegrable t s)
  hi.symm.trans (intervalIntegral.integral_const A)

lemma sub_eq_of_Dy_Dy {H x s t : ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ y, H ≤ y → Dy (Dy f) (x,y) = 0) (hs : H ≤ s) (ht : H ≤ t) :
    f (x,s) - f (x,t) = (s-t)*Dy f (x,H) :=
  sub_eq_Dy hf (fun _ hy => sub_eq_zero.mp
    ((sub_eq_Dy (smooth_Dy hf) hd hy le_rfl).trans (mul_zero _))) hs ht

lemma bound_horizontal {g : ℝ → ℝ} {H A : ℝ} (hH : 0 < H)
    (hg : Continuous g) (ha : ∀ x, H < |x| → g x = A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |g x| ≤ C :=
  have hn : (Icc (-H) H).Nonempty := ⟨0, neg_nonpos.mpr hH.le, hH.le⟩
  (isCompact_Icc.exists_isMaxOn hn hg.abs.continuousOn).elim (fun t ⟨_,ht⟩ =>
    ⟨max 1 (max |A| |g t|), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x =>
      (le_max_right _ _).trans' ((le_or_gt |x| H).elim
        (fun hx => (ht (abs_le.mp hx)).trans (le_max_right _ _))
        (fun hx => (congrArg abs (ha x hx)).le.trans (le_max_left _ _)))⟩)

#print axioms prim_zero
#print axioms smooth_prim
#print axioms Dy_prim
#print axioms sub_eq_of_Dy_Dy
end LocalComparison.Smooth
end
