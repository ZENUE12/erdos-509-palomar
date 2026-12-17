module

public import Erdos509Proof.AuditProduct
public import Erdos509Proof.AuditStatement

@[expose] public section


/-! The identical covering statement phrased directly for a list of roots.
The two directions account for multiplicities and do not separate coincident
centers. This is an auxiliary statement check, independent of the analysis. -/
namespace Erdos509
open Polynomial

def RootCovering : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → ℂ) (ε : ℝ), 0 < ε →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, (∏ i, ‖z-a i‖) ≤ ε^n → ∃ i, ‖z - c i‖ ≤ r i

theorem polynomialCovering_root_iff : PolynomialCovering ↔ RootCovering := by
  rw [polynomialCovering_explicit_iff]
  constructor
  · intro h n hn a ε hε
    let p : ℂ[X] := ∏ i, (X - C (a i))
    have hm : p.Monic := monic_prod_X_sub_C a _
    have hd : p.natDegree = n := by
      unfold p
      rw [natDegree_prod_of_monic Finset.univ _ (fun _ _ => monic_X_sub_C _)]
      simp
    obtain ⟨k,hk,hk',c,r,hr,hs,ht⟩ := h p hm (hn.trans_eq hd.symm) ε hε
    refine ⟨k,hk,hk'.trans_eq hd,c,r,hr,hs,fun w hw => ht w ?_⟩
    rw [hd]
    simpa only [p,eval_prod,eval_sub,eval_X,eval_C,norm_prod] using hw
  · intro h p hm hn ε hε
    have hd := p.roots.length_toList.trans IsAlgClosed.card_roots_eq_natDegree
    obtain ⟨k,hk,hk',c,r,hr,hs,ht⟩ := h _ ((show 0 < p.natDegree from hn).trans_eq hd.symm)
      p.roots.toList.get ε hε
    refine ⟨k,hk,hk'.trans_eq hd,c,r,hr,hs,fun w hw => ht w ?_⟩
    rw [product_root_list hm, hd]
    exact hw

#print axioms polynomialCovering_root_iff
end Erdos509
