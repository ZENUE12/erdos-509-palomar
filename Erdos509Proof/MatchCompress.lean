module

public import Erdos509Proof.MatchComponents
public import Erdos509Proof.MatchArcFubini

@[expose] public section


namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Closing all gaps by a contraction

The coordinate of x is the total length in P to its left. On any nonempty
compact P this contracts distances and maps P itself onto its full length
interval. No order on a finite family of input intervals is needed.
-/

def closeGaps (P : Set ℝ) (x : ℝ) : ℝ := volume.real (Iic x ∩ P)

variable {P : Set ℝ} {x y : ℝ}

lemma closeGaps_mem (hc : IsCompact P) (x : ℝ) :
    closeGaps P x ∈ Icc 0 (volume.real P) :=
  ⟨measureReal_nonneg, measureReal_mono inter_subset_right hc.measure_lt_top.ne⟩

lemma closeGaps_nonexpanding_aux (hc : IsCompact P) (hxy : x ≤ y) :
    |closeGaps P y - closeGaps P x| ≤ |y-x| :=
  let S := Iic x ∩ P
  let T := Iic y ∩ P
  let hs : S ⊆ T := fun _ h => ⟨h.1.trans hxy,h.2⟩
  let ht : volume T ≠ ⊤ := (hc.inter_left isClosed_Iic).measure_lt_top.ne
  let hm : closeGaps P x ≤ closeGaps P y := measureReal_mono hs ht
  let hu : T \ S ⊆ Ioc x y :=
    fun _ h => ⟨lt_of_not_ge fun h' => h.2 ⟨h',h.1.2⟩,h.1.1⟩
  let hz : volume.real (Ioc x y) = |y-x| :=
    Real.volume_real_Ioc.trans ((max_eq_left (sub_nonneg.mpr hxy)).trans
      (abs_of_nonneg (sub_nonneg.mpr hxy)).symm)
  (abs_of_nonneg (sub_nonneg.mpr hm)).trans_le <|
    (measureReal_sdiff hs (measurableSet_Iic.inter hc.measurableSet) ht).symm.trans_le <|
      (measureReal_mono hu (Real.volume_Ioc.trans_ne ENNReal.ofReal_ne_top)).trans_eq hz

lemma closeGaps_nonexpanding (hc : IsCompact P) (x y : ℝ) :
    |closeGaps P x - closeGaps P y| ≤ |x-y| :=
  (le_total y x).elim (closeGaps_nonexpanding_aux hc) fun h =>
    (abs_sub_comm _ _).trans_le ((closeGaps_nonexpanding_aux hc h).trans_eq (abs_sub_comm _ _))

lemma closeGaps_lipschitz (hc : IsCompact P) : LipschitzWith 1 (closeGaps P) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    (Real.dist_eq _ _).trans_le <| (closeGaps_nonexpanding hc x y).trans_eq <|
      (Real.dist_eq _ _).symm.trans (one_mul _).symm

theorem closeGaps_onto (hc : IsCompact P) (hne : P.Nonempty) (hy : y ∈ Icc 0 (volume.real P)) :
    ∃ x ∈ P, closeGaps P x = y :=
  let ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne continuous_id'.continuousOn
  let ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hne continuous_id'.continuousOn
  let hI : Iic a ∩ P ⊆ Icc a a := fun _ h => ⟨hmin h.2,h.1⟩
  let ha' : closeGaps P a ≤ 0 :=
    (measureReal_mono hI isCompact_Icc.measure_lt_top.ne).trans_eq
      (Real.volume_real_Icc.trans ((congrArg (fun t : ℝ => max t 0) (sub_self a)).trans (max_self _)))
  let hb' : closeGaps P b = volume.real P :=
    congrArg volume.real (inter_eq_right.mpr (fun _ ht => hmax ht : P ⊆ Iic b))
  let hxy : y ∈ Icc (closeGaps P a) (closeGaps P b) :=
    ⟨ha'.trans hy.1,hy.2.trans_eq hb'.symm⟩
  let ⟨x,hx,hxy'⟩ := intermediate_value_Icc (show a ≤ b from hmin hb)
    (closeGaps_lipschitz hc).continuous.continuousOn hxy
  let ⟨z,hz,hzmax⟩ := (hc.inter_left (isClosed_Iic (a := x))).exists_isMaxOn
    ⟨a,hx.1,ha⟩ continuous_id'.continuousOn
  let he : Iic z ∩ P = Iic x ∩ P := Subset.antisymm
    (fun t h => ⟨(show t ≤ z from h.1).trans hz.1,h.2⟩) (fun _ h => ⟨hzmax h,h.2⟩)
  ⟨z,hz.2,(congrArg volume.real he).trans hxy'⟩

lemma volume_finite_intervals {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hn : ∀ i, a i < b i) (hd : Pairwise (Disjoint on fun i => Icc (a i) (b i))) :
    volume.real (⋃ i, Icc (a i) (b i)) = ∑ i, (b i - a i) :=
  (measureReal_iUnion_fintype hd (fun _ => measurableSet_Icc)
    (fun _ => isCompact_Icc.measure_lt_top.ne)).trans <|
      Finset.sum_congr rfl (fun i _ => Real.volume_real_Icc.trans
        (max_eq_left (sub_nonneg.mpr (hn i).le)))

#print axioms closeGaps_onto

end
end CoveringObstacle.Exact
