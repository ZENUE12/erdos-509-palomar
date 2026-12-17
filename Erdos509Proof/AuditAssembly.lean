module

public import Erdos509Proof.AuditRegular
public import Erdos509Proof.AuditHelly

@[expose] public section


/-! Reduction of strict covers with the degree count to a weak regular-level estimate.
The auxiliary polynomial can have arbitrarily high degree. -/
namespace Erdos509
open Set Polynomial

/-- Every critical value, root multiplicity and scale is allowed in the conclusion. -/
theorem polynomialCovering_of_regular
    (h : ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree →
      (∀ z : ℂ, ‖p.eval z‖ = 1 → p.derivative.eval z ≠ 0) →
      ∀ b : ℝ, 2 < b → ∃ n : ℕ, HasDiskCover (closedSublevel p 1) n b) :
    PolynomialCovering :=
  polynomialCovering_iff_unit.mpr <| fun p hm hp =>
    let hK := closedSublevel_eq_rootPieces hp
    let ⟨_, hW, hw, htest⟩ := simultaneous_witnesses (compact_rootPiece hp)
    let ⟨_, hθ, _, ht, ht', S, hs⟩ := preserve_witnesses hp hW (hw.trans hK.symm.subset)
    let ⟨_, hc⟩ := cover_closedLens_preimage h hm hp hθ ht ht'
    let hcov := hc.transfer (S := S) (T := rootPiece p) (fun i => (hs i).1)
      (fun i => (hs i).2.2)
      (fun I c r hI => htest I c r (fun i hi => (hs i).2.1.trans (hI i hi)))
    hcov.mono hK.subset (card_rootIndex p) le_rfl

#print axioms polynomialCovering_of_regular
end Erdos509
