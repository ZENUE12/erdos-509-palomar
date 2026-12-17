module

public import Erdos509Proof.AuditAssembly
public import Erdos509Proof.AuditProduct

@[expose] public section


/-! Strict budgets can be assigned to every child of a genuine split.
Strong induction then gives a finite family of actual disks. -/
namespace Erdos509
open Set Polynomial
open scoped Classical

theorem allocate_budget {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} {b : ℝ} (h : (∑ i, a i) < b) :
    ∃ d : ι → ℝ, (∀ i, a i < d i) ∧ (∑ i, d i) = b :=
  let t := b - ∑ i, a i
  let n := (Finset.univ : Finset ι).card
  let hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr Finset.univ_nonempty)
  let he : (∑ _ : ι, t / (n : ℝ)) = t :=
    (Finset.sum_const _).trans <| (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ hn.ne')
  ⟨fun i => a i + t / (n : ℝ), fun _ => lt_add_of_pos_right _ (div_pos (sub_pos.mpr h) hn),
    Finset.sum_add_distrib.trans <| (congrArg ((∑ i, a i) + ·) he).trans (add_sub_cancel _ _)⟩

theorem smaller_fiber {k n : ℕ} {p : Fin k → Fin n} (hn : 1 < n)
    (hp : Function.Surjective p) (j : Fin n) :
    0 < Fintype.card {i // p i = j} ∧ Fintype.card {i // p i = j} < k :=
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (hn.trans_eq (Fintype.card_fin _).symm)
  let ⟨x, hx⟩ := hp j
  let ⟨l, hl⟩ := exists_ne j
  let ⟨y, hy⟩ := hp l
  ⟨Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩,
    (Fintype.card_subtype_lt (p := fun i => p i = j) (x := y)
      (hy.trans_ne hl)).trans_eq (Fintype.card_fin _)⟩

theorem cover_from_fibers {k n : ℕ} {K : Fin k → Set ℂ} (p : Fin k → Fin n)
    [Nonempty (Fin n)] {d : Fin n → ℝ}
    (h : ∀ j, HasDiskCover (⋃ i : {i // p i = j}, K i.val)
      (Fintype.card {i // p i = j}) (d j)) :
    HasDiskCover (⋃ i, K i) k (∑ j, d j) :=
  let hs : (⋃ i, K i) ⊆ ⋃ j, ⋃ i : {i // p i = j}, K i.val :=
    fun _ hz =>
      let ⟨i, hi⟩ := mem_iUnion.mp hz
      mem_iUnion.mpr ⟨p i, mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩⟩
  let he : (∑ j, Fintype.card {i // p i = j}) = k :=
    Fintype.card_sigma.symm.trans ((Fintype.card_congr (Equiv.sigmaFiberEquiv p)).trans
      (Fintype.card_fin _))
  (HasDiskCover.iUnion h).mono hs he.le le_rfl

#print axioms allocate_budget
#print axioms smaller_fiber
#print axioms cover_from_fibers

private theorem cover_reindex {ι : Type*} [Fintype ι] {K : ι → Set ℂ}
    (hk : 0 < Fintype.card ι) (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, IsConnected (K i))
    {l b : ℝ} (hprod : ProductBound (⋃ i, K i) l) (hb : 2 * Real.exp l < b)
    (h : ∀ T : Fin (Fintype.card ι) → Set ℂ, 0 < Fintype.card ι →
      (∀ i, IsCompact (T i)) → (∀ i, IsConnected (T i)) →
      ∀ d c : ℝ, ProductBound (⋃ i, T i) d → 2 * Real.exp d < c →
        HasDiskCover (⋃ i, T i) (Fintype.card ι) c) :
    HasDiskCover (⋃ i, K i) (Fintype.card ι) b :=
  let e := (Fintype.equivFin ι).symm
  let he := e.surjective.iUnion_comp K
  let hp := (congrArg (fun S => ProductBound S l) he).mpr hprod
  (h (K ∘ e) hk (fun i => hc (e i)) (fun i => hn (e i)) _ _ hp hb).mono
    he.symm.subset le_rfl le_rfl

theorem cover_of_productSplit_fin (h : ProductSplit) (k : ℕ) :
    ∀ K : Fin k → Set ℂ, 0 < k → (∀ i, IsCompact (K i)) →
      (∀ i, IsConnected (K i)) → ∀ l b : ℝ, ProductBound (⋃ i, K i) l →
      2 * Real.exp l < b → HasDiskCover (⋃ i, K i) k b :=
  Nat.strongRecOn k (motive := fun m =>
    ∀ K : Fin m → Set ℂ, 0 < m → (∀ i, IsCompact (K i)) →
      (∀ i, IsConnected (K i)) → ∀ l b : ℝ, ProductBound (⋃ i, K i) l →
      2 * Real.exp l < b → HasDiskCover (⋃ i, K i) m b) <|
    fun m ih K hm hc hn l b hprod hb =>
      (h m K hm hc hn l b hprod hb).elim
        (fun hone =>
          let ⟨_, _, hr, ht, hd⟩ := hone
          HasDiskCover.single hm hr ht (fun _ hz => hd _ hz))
        (fun hsplit =>
          let ⟨n, hn', p, _, hp, hs, hj⟩ := hsplit
          letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.zero_lt_of_lt hn')
          let ⟨a, ha, he⟩ := allocate_budget hs
          let child (j : Fin n) : HasDiskCover (⋃ i : {i // p i = j}, K i.val)
              (Fintype.card {i // p i = j}) (a j) :=
            let hh := smaller_fiber hn' hp j
            cover_reindex (K := fun i : {i // p i = j} => K i.val) hh.1
              (fun i => hc i.val) (fun i => hn i.val) (hj j) (ha j) (ih _ hh.2)
          (cover_from_fibers p child).mono Subset.rfl le_rfl he.le)

theorem cover_of_productSplit (h : ProductSplit) {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : ι → Set ℂ} (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, IsConnected (K i))
    {l b : ℝ} (hprod : ProductBound (⋃ i, K i) l) (hb : 2 * Real.exp l < b) :
    HasDiskCover (⋃ i, K i) (Fintype.card ι) b :=
  cover_reindex Fintype.card_pos hc hn hprod hb (cover_of_productSplit_fin h _)

#print axioms cover_of_productSplit_fin
#print axioms cover_of_productSplit

/-- Weak unit-scale bound, including singular levels. -/
theorem weak_cover_of_productSplit (h : ProductSplit) {p : ℂ[X]}
    (hm : p.Monic) (hp : 1 ≤ p.natDegree) {b : ℝ} (hb : 2 < b) :
    HasDiskCover (closedSublevel p 1) p.natDegree b :=
  letI := nonempty_rootIndex hp
  let he := closedSublevel_eq_rootPieces hp
  let hp' := (congrArg (fun S => ProductBound S 0) he).mp (productBound_unit hm hp)
  let hb' : 2 * Real.exp 0 < b :=
    ((congrArg ((2 : ℝ) * ·) Real.exp_zero).trans (mul_one _)).trans_lt hb
  let hc := cover_of_productSplit h (compact_rootPiece hp) (connected_rootPiece p) hp' hb'
  hc.mono he.subset (card_rootIndex p) le_rfl

/-- The entire frozen polynomial theorem follows from the proposed product splitting step. -/
theorem polynomialCovering_of_productSplit (h : ProductSplit) : PolynomialCovering :=
  polynomialCovering_of_regular (fun _ hm hp _ _ hb =>
    ⟨_, weak_cover_of_productSplit h hm hp hb⟩)

#print axioms weak_cover_of_productSplit
#check @polynomialCovering_of_productSplit
#print axioms polynomialCovering_of_productSplit
end Erdos509
