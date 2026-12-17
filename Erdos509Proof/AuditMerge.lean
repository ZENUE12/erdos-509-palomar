module

public import Erdos509Proof.AuditDisk

@[expose] public section


/-! Simplification of finite covers by merging intersecting closed disks.
Reflection of a common point in the midpoint of the centers suffices. -/
namespace Erdos509
open Metric Set
open scoped Classical

theorem merge_disks {a b z : ℂ} {r s : ℝ} (hz : z ∈ closedBall a r ∩ closedBall b s) :
    closedBall a r ∪ closedBall b s ⊆ closedBall (a + b - z) (r + s) :=
  let h₁ : dist a (a + b - z) ≤ s :=
    (congrArg (fun x => dist x (a + b - z)) (add_sub_cancel_right a b).symm).trans_le <|
      (dist_sub_left _ _ _).trans_le ((dist_comm _ _).trans_le (mem_closedBall.mp hz.2))
  let h₂ : dist b (a + b - z) ≤ r :=
    (congrArg (fun x => dist x (a + b - z)) (add_sub_cancel_left a b).symm).trans_le <|
      (dist_sub_left _ _ _).trans_le ((dist_comm _ _).trans_le (mem_closedBall.mp hz.1))
  union_subset (closedBall_subset_closedBall' (add_le_add_right h₁ r))
    (closedBall_subset_closedBall' ((add_le_add_right h₂ s).trans_eq (add_comm _ _)))

variable {k : ℕ} {K : Set ℂ} {b : ℝ}

private theorem merge_sum (r : Fin k → ℝ) (i j : Fin k) (hij : i ≠ j) :
    (∑ l ∈ Finset.univ.erase j, (r l + if l = i then r j else 0)) = ∑ l, r l :=
  let hmem := Finset.mem_erase_of_ne_of_mem hij (Finset.mem_univ i)
  let hs := (Finset.sum_ite_eq' (Finset.univ.erase j) i (fun _ => r j)).trans
    (ite_eq_left hmem)
  Finset.sum_add_distrib.trans <| (congrArg (∑ l ∈ Finset.univ.erase j, r l + ·) hs).trans
    (Finset.sum_erase_add _ r (Finset.mem_univ j))

#print axioms merge_disks

private theorem fewer_of_overlap {c : Fin k → ℂ} {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) (hs : (∑ i, r i) < b)
    (hc : ∀ z ∈ K, ∃ i, z ∈ closedBall (c i) (r i))
    {i j : Fin k} (hij : i ≠ j) (z : ℂ)
    (hz : z ∈ closedBall (c i) (r i) ∩ closedBall (c j) (r j)) :
    ∃ m < k, HasDiskCover K m b :=
  let s := Finset.univ.erase j
  let ci := c i + c j - z
  let c' (l : Fin k) := if l = i then ci else c l
  let r' (l : Fin k) := r l + if l = i then r j else 0
  let hi : i ∈ s := Finset.mem_erase_of_ne_of_mem hij (Finset.mem_univ i)
  let hb (l : Fin k) : 0 < r' l :=
    lt_add_of_lt_of_nonneg (hr l) (ite_nonneg (hr j).le le_rfl)
  let hnew : closedBall (c i) (r i) ∪ closedBall (c j) (r j) ⊆ closedBall (c' i) (r' i) :=
    (merge_disks hz).trans ((congrArg₂ closedBall (show c' i = ci from ite_eq_left rfl)
      (show r' i = r i + r j from congrArg (r i + ·) (ite_eq_left rfl))).symm.subset)
  let hold (l : Fin k) (hl : l ≠ i) : closedBall (c l) (r l) ⊆ closedBall (c' l) (r' l) :=
    (congrArg₂ closedBall (show c' l = c l from ite_eq_right hl)
      (show r' l = r l from (congrArg (r l + ·) (ite_eq_right hl)).trans (add_zero _))).symm.subset
  let hcov (w : ℂ) (hw : w ∈ K) : ∃ l ∈ s, w ∈ closedBall (c' l) (r' l) :=
    let ⟨l, hl⟩ := hc w hw
    if hli : l = i then ⟨i, hi, hnew (.inl (hli ▸ hl))⟩
    else if hlj : l = j then ⟨i, hi, hnew (.inr (hlj ▸ hl))⟩
    else ⟨l, Finset.mem_erase_of_ne_of_mem hlj (Finset.mem_univ l), hold l hli hl⟩
  let hlt : s.card < k := (Finset.card_erase_lt_of_mem (Finset.mem_univ j)).trans_eq
    (Fintype.card_fin _)
  ⟨s.card, hlt, HasDiskCover.of_finset s c' r' le_rfl (fun l _ => hb l)
    ((merge_sum r i j hij).trans_lt hs) hcov⟩

/-- A least-cardinality cover under the same strict budget has disjoint disks. -/
theorem HasDiskCover.disjoint (h : HasDiskCover K k b) :
    ∃ m ≤ k, ∃ (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < b ∧ (∀ z ∈ K, ∃ i, z ∈ closedBall (c i) (r i)) ∧
      Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :=
  let avail : ∃ n, HasDiskCover K n b := ⟨k, h⟩
  let ⟨m, hm, c, r, hr, hs, hc⟩ := Nat.find_spec avail
  ⟨m, hm.trans (Nat.find_min' avail h), c, r, hr, hs, hc,
    fun _ _ hij => Set.disjoint_iff.mpr <| fun z hz =>
      let ⟨_, hlt, hcover⟩ := fewer_of_overlap hr hs hc hij z hz
      (hlt.not_ge (hm.trans (Nat.find_min' avail hcover))).elim⟩

#print axioms HasDiskCover.disjoint

/-- Each connected set in a finite disjoint closed cover lies in one member. -/
theorem connected_in_one {ι : Type*} [Finite ι] {S : Set ℂ} (D : ι → Set ℂ)
    (hd : ∀ i, IsClosed (D i)) (hp : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : IsConnected S) (h : ∀ z ∈ S, ∃ i, z ∈ D i) :
    ∃ i, S ⊆ D i :=
  let ⟨z, hz⟩ := hs.nonempty
  let ⟨i, hi⟩ := h z hz
  let J := {j : ι // i ≠ j}
  let E := ⋃ j : J, D j.val
  let he : IsClosed E := isClosed_iUnion_of_finite (fun j : J => hd j.val)
  let hcov : S ⊆ D i ∪ E :=
    fun w hw =>
      let ⟨j, hj⟩ := h w hw
      if h' : i = j then .inl (h'.symm ▸ hj)
      else .inr (mem_iUnion.mpr ⟨⟨j, h'⟩, hj⟩)
  let hdis : Disjoint (D i) E :=
    Set.disjoint_iff.mpr <| fun _ hx =>
      let ⟨j, hj⟩ := Set.mem_iUnion.mp hx.2
      Set.disjoint_iff.mp (hp j.property) ⟨hx.1, hj⟩
  let hh := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    _ _ (hd i) he hcov (eq_empty_of_subset_empty (inter_subset_right.trans (Set.disjoint_iff.mp hdis)))
  ⟨i, hh.resolve_right (fun hE => Set.disjoint_left.mp hdis hi (hE hz))⟩

#print axioms connected_in_one

/-- Replace each group by another one with the same enclosing constraints.
Only selected disks count, so their number cannot exceed the number of groups. -/
theorem HasDiskCover.transfer {ι : Type*} [Fintype ι] {S T : ι → Set ℂ}
    (h : HasDiskCover K k b) (hs : ∀ i, IsConnected (S i)) (hsub : ∀ i, S i ⊆ K)
    (he : ∀ I : Set ι, ∀ c : ℂ, ∀ r : ℝ, (∀ i ∈ I, S i ⊆ closedBall c r) →
      ∃ d : ℂ, ∀ i ∈ I, T i ⊆ closedBall d r) :
    HasDiskCover (⋃ i, T i) (Fintype.card ι) b :=
  let ⟨m, _, c, r, hr, hsumb, hc, hd⟩ := h.disjoint
  let D (j : Fin m) := closedBall (c j) (r j)
  let h₁ (i : ι) := connected_in_one D (fun _ => isClosed_closedBall) hd (hs i)
    (fun z hz => hc z (hsub i hz))
  let f (i : ι) := (h₁ i).choose
  let I (j : Fin m) := {i | f i = j}
  let h₂ (j : Fin m) := he (I j) (c j) (r j)
    (fun i hi => (h₁ i).choose_spec.trans ((congrArg D (show f i = j from hi)).subset))
  let d (j : Fin m) := (h₂ j).choose
  let s := Finset.univ.image f
  let hcost : (∑ j ∈ s, r j) < b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => (hr j).le)).trans_lt hsumb
  of_finset s d r (Finset.card_image_le.trans_eq Finset.card_univ)
    (fun j _ => hr j) hcost <|
    fun _ hz =>
      let ⟨i, hi⟩ := mem_iUnion.mp hz
      ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (h₂ (f i)).choose_spec i rfl hi⟩

theorem HasDiskCover.compress {ι : Type*} [Fintype ι] {S : ι → Set ℂ}
    (h : HasDiskCover K k b) (hs : ∀ i, IsConnected (S i)) (hsub : ∀ i, S i ⊆ K) :
    HasDiskCover (⋃ i, S i) (Fintype.card ι) b :=
  h.transfer hs hsub (fun _ c _ hc => ⟨c, hc⟩)

#print axioms HasDiskCover.transfer
#print axioms HasDiskCover.compress
end Erdos509
