module

public import Erdos509Proof.MatchPrimitiveTail

@[expose] public section


/-!
Vertical hinge transfer for a smooth convex function on a ray.

The auxiliary Column here is a representation of the one-dimensional action
alone. Its fields, chosen to realize an arbitrary smooth nonnegative curvature,
are not asserted to arise from the geometric chart. Only the transfer lemma is
used from this representation. The genuine chart derivatives and primitives are
used for the curvature identity and the subsequent plane and flux calculations.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Action

open CoveringAction

private def convexColumn {lo : ℝ} {g d κ : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (d t) t) (hd : ∀ t, HasDerivAt d (κ t) t)
    (hk : Differentiable ℝ κ) (hc : ∀ t, lo ≤ t → 0 ≤ κ t) : Column lo :=
  let X : ℝ → ℝ := fun t => -κ t / 2
  let T := deriv X
  have hX : ∀ t, HasDerivAt X (T t) t :=
    fun t => ((hk t).neg.div_const 2).hasDerivAt
  have he : ∀ t, X t = -κ t / 2 := fun _ => rfl
  { A := fun _ => 0
    H := id
    X := X
    K := fun _ => 0
    Y := fun _ => 1
    T := T
    q := fun t => d t + 2 * X t * t
    b := fun t => -g t
    dx := fun _ => 0
    dy := fun t => Real.sqrt (κ t / 2)
    dA := fun t _ => hasDerivAt_const t 0
    dH := fun t _ => hasDerivAt_id t
    dX := fun t _ => hX t
    dq := fun t _ => ((hd t).add (((hX t).const_mul 2).mul (hasDerivAt_id' t))).congr_deriv
      (show κ t + (2 * T t * t + 2 * X t * 1) = 2 * 0 ^ 2 + 2 * t * T t from
        by linear_combination 2 * he t)
    db := fun t _ => (hg t).neg.congr_deriv
      (show -d t = 2 * X t * t + 2 * 0 * 0 - (d t + 2 * X t * t) from by ring)
    trace := fun t ht =>
      have hs := Real.sq_sqrt (div_nonneg (hc t ht) zero_le_two)
      show X t + 2 * 0 * 0 + 1 * (0 ^ 2 + Real.sqrt (κ t / 2) ^ 2) = 0 from
        by linear_combination he t + hs }


lemma smooth_transfer {lo : ℝ} {g d κ : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (d t) t) (hd : ∀ t, HasDerivAt d (κ t) t)
    (hk : Differentiable ℝ κ) (hc : ∀ t, lo ≤ t → 0 ≤ κ t)
    (ht : ∃ H, ∀ t, H ≤ t → d t = d H)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun y => u y - v y))
    (lu : ∀ y, lo ≤ u y) (lv : ∀ y, lo ≤ v y)
    (hcmp : ∀ a : ℝ, (∫ y, max (u y) a - max (v y) a) ≤ 0)
    (ha : d lo * (∫ y, u y - v y) ≤ 0) :
    (∫ y, g (u y) - g (v y)) ≤ 0 :=
  let b := convexColumn hg hd hk hc
  have hval : b.action = g :=
    funext (fun t => show (0:ℝ) * 0 - -g t = g t from by ring)
  have hs : b.slope = d :=
    funext (fun t => show -2 * ((-κ t / 2) * t) + (d t + 2 * (-κ t / 2) * t) = d t
      from by ring)
  have hb : BddAbove (b.slope '' Ici lo) :=
    ht.elim (fun H hh =>
      have hdc : Continuous d := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
      have hsub : b.slope '' Ici lo ⊆ d '' Icc lo (max lo H) :=
        fun _ ⟨t,hlo,hb⟩ =>
          have he : d t = b.slope t := congrFun hs.symm t
          have hle : lo ≤ t := hlo
          (le_or_gt t (max lo H)).elim
            (fun hm => ⟨t,⟨hle,hm⟩,he.trans hb⟩)
            (fun hm => ⟨max lo H,⟨le_max_left _ _,le_rfl⟩,
              (hh _ (le_max_right _ _)).trans ((hh t
                ((le_max_right _ _).trans hm.le)).symm.trans (he.trans hb))⟩)
      (isCompact_Icc.image hdc).bddAbove.mono hsub)
  have haf : b.slope lo * (∫ y, u y - v y) ≤ 0 := hs.symm ▸ ha
  hval ▸ (b.transfer hb hu hv hi lu lv hcmp haf).2


lemma smooth_clamp {lo : ℝ} {g d κ : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (d t) t) (hd : ∀ t, HasDerivAt d (κ t) t)
    (hk : Differentiable ℝ κ) (hc : ∀ t, lo ≤ t → 0 ≤ κ t)
    (ht : ∃ H, ∀ t, H ≤ t → d t = d H)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun y => u y - v y))
    (hcmp : ∀ a : ℝ, (∫ y, max (u y) a - max (v y) a) ≤ 0)
    (hz : ∀ t, t ≤ lo → g t = 0) (ha : d lo = 0) :
    (∫ y, g (u y) - g (v y)) ≤ 0 :=
  let U := fun y => max (u y) lo
  let V := fun y => max (v y) lo
  have hU : Measurable U := hu.max measurable_const
  have hV : Measurable V := hv.max measurable_const
  have hI : Integrable (fun y => U y - V y) :=
    hi.mono (hU.sub hV).aestronglyMeasurable
      (Eventually.of_forall (fun y => abs_max_sub_max_le_abs (u y) (v y) lo))
  have hC : ∀ a : ℝ, (∫ y, max (U y) a - max (V y) a) ≤ 0 :=
    fun a => (integral_congr_ae (Eventually.of_forall (fun y =>
      congrArg₂ (· - ·) (max_assoc (u y) lo a) (max_assoc (v y) lo a)))).trans_le
        (hcmp (max lo a))
  have hA : d lo * (∫ y, U y - V y) ≤ 0 :=
    (congrArg (· * _) ha).le.trans (zero_mul _).le
  have he : ∀ t, g t = g (max t lo) :=
    fun t => (le_total lo t).elim
      (fun h => congrArg g (max_eq_left h).symm)
      (fun h => (hz t h).trans ((hz lo le_rfl).symm.trans (congrArg g (max_eq_right h).symm)))
  (integral_congr_ae (Eventually.of_forall (fun y => congrArg₂ (· - ·)
    (he (u y)) (he (v y))))).trans_le (smooth_transfer hg hd hk hc ht hU hV hI
      (fun y => le_max_right _ _) (fun y => le_max_right _ _) hC hA)

#print axioms smooth_transfer
#print axioms smooth_clamp
end LocalComparison.Smooth.Action
end
