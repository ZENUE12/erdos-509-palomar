module

public import Erdos509Proof.MatchInverse
public import Erdos509Proof.ColFocus

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] (p : Sources μ ν)

/-- A nonnegative solution at every clamped level, including on the axis. -/
lemma height_exists (model : p.Model) (hm : 0 < μ.real univ) (z : Point) :
    ∃ y : ℝ, 0 ≤ y ∧ p.v z.1 y = max z.2 (p.v z.1 0) :=
  let a := max z.2 (p.v z.1 0)
  (FarField.potential_large p.mt measurable_const p.t_bound (hm.trans_eq p.mass) a).elim
    (fun L hL =>
      let R := Real.sqrt (max 0 L)
      have hr : 0 ≤ R := Real.sqrt_nonneg _
      have hR : L ≤ z.1^2 + R^2 := ((le_max_right 0 L).trans_eq (Real.sq_sqrt (le_max_left 0 L)).symm).trans
        (le_add_of_nonneg_left (sq_nonneg _))
      have ha : a ∈ Icc (p.v z.1 0) (p.v z.1 R) := ⟨le_max_right _ _,hL z.1 R hR⟩
      (intermediate_value_Icc hr (p.v_column_continuous model z.1).continuousOn ha).elim
        (fun y ⟨hy,he⟩ => ⟨y,hy.1,he⟩))

private lemma continuous_height_of_monotone {v : ℝ → ℝ → ℝ} {Y : Scalar}
    (hc : ∀ r : ℝ, Continuous (fun z : Point => v z.1 r))
    (hm : ∀ x, StrictMonoOn (v x) (Ici 0))
    (hy : ∀ z : Point, 0 ≤ Y z ∧ v z.1 (Y z) = max z.2 (v z.1 0)) :
    Continuous Y :=
  let a := fun z : Point => max z.2 (v z.1 0)
  have ha : Continuous a := continuous_snd.max (hc 0)
  continuous_iff_continuousAt.mpr (fun z => tendsto_order.mpr
    ⟨fun r hr =>
      if h : 0 ≤ r then
        have hs : v z.1 r < a z :=
          (hm z.1 h (hy z).1 hr).trans_eq (hy z).2
        ((hc r).continuousAt.eventually_lt ha.continuousAt hs).mono
          (fun w hw => ((hm w.1).lt_iff_lt h (hy w).1).mp
            (hw.trans_eq (hy w).2.symm))
      else Eventually.of_forall (fun w => (lt_of_not_ge h).trans_le (hy w).1),
    fun r hr =>
      have hr0 := (hy z).1.trans hr.le
      have hs : a z < v z.1 r :=
        (hy z).2.symm.trans_lt (hm z.1 (hy z).1 hr0 hr)
      (ha.continuousAt.eventually_lt (hc r).continuousAt hs).mono
        (fun w hw => ((hm w.1).lt_iff_lt (hy w).1 hr0).mp
          ((hy w).2.trans_lt hw))⟩)


private lemma continuous_green_of_monotone {v : ℝ → ℝ → ℝ} {Y : Scalar}
    (hc : ∀ r : ℝ, Continuous (fun z : Point => v z.1 r))
    (hm : ∀ x, StrictMonoOn (v x) (Ici 0))
    (hmin : ∀ x y, v x 0 ≤ v x y)
    (heven : ∀ x y, v x |y| = v x y)
    (hy : ∀ z : Point, 0 ≤ Y z ∧ v z.1 (Y z) = max z.2 (v z.1 0)) :
    ∃ R : Scalar, Continuous R ∧
      (∀ z : Point, R (z.1,v z.1 z.2) = green z) ∧
      (∀ x s : ℝ, |x| ≤ 1 → s ≤ v x 0 → R (x,s) = 0) :=
    have hY : Continuous Y := continuous_height_of_monotone hc hm hy
    let R : Scalar := fun z => green (z.1,Y z)
    have hr : Continuous R := green_continuous.comp (continuous_fst.prodMk hY)
    have he : ∀ z : Point, Y (z.1,v z.1 z.2) = |z.2| :=
      fun z =>
        have h := hy (z.1,v z.1 z.2)
        have hv : v z.1 (Y (z.1,v z.1 z.2)) = v z.1 |z.2| :=
          h.2.trans ((max_eq_left (hmin z.1 z.2)).trans (heven z.1 z.2).symm)
        (hm z.1).injOn h.1 (mem_Ici.mpr (abs_nonneg z.2)) hv
    have hz : ∀ x s : ℝ, s ≤ v x 0 → Y (x,s) = 0 :=
      fun x s hs =>
        have h := hy (x,s)
        have hv : v x (Y (x,s)) = v x 0 := h.2.trans (max_eq_right hs)
        (hm x).injOn h.1 (mem_Ici.mpr le_rfl) hv
    ⟨R,hr,fun z => (congrArg (fun y => green (z.1,y)) (he z)).trans (green_abs z.1 z.2),
      fun x s hx hs => green_slit (slit_iff.mpr ⟨hx,hz x s hs⟩)⟩

theorem green_selector (model : p.Model) (hm : 0 < μ.real univ) :
    ∃ R : Scalar, Continuous R ∧
      (∀ z : Point, R (z.1,p.vPt z) = green z) ∧
      (∀ x s : ℝ, |x| ≤ 1 → s ≤ p.v x 0 → R (x,s) = 0) :=
  (Classical.axiomOfChoice (p.height_exists model hm)).elim (fun Y hy =>
    have hc : ∀ r : ℝ, Continuous (fun z : Point => p.v z.1 r) :=
      fun r => (p.v_continuous model hm).comp (f := fun z : Point => (z.1,r))
        (continuous_fst.prodMk continuous_const)
    continuous_green_of_monotone (v := p.v) (Y := Y) hc (p.v_strict model hm)
      (p.v_min model) p.v_abs hy)

#print axioms green_selector
end LocalComparison.Sources
end
