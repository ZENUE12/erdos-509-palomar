module

public import Erdos509Proof.AuditStatement

@[expose] public section


/-! A separate transcription of the R1 polynomial claim in coordinates.
The degree is the degree in WithBot ℕ. All disk parameters are real. -/
namespace Erdos509
open Polynomial

def LiteralCovering : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : Polynomial ℂ,
    p.leadingCoeff = 1 → p.degree = (n : WithBot ℕ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ a b r : Fin k → ℝ,
        (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
        ∀ z : ℂ,
          Real.sqrt ((p.eval z).re ^ 2 + (p.eval z).im ^ 2) ≤ ε ^ n →
          ∃ i : Fin k, (z.re - a i)^2 + (z.im - b i)^2 ≤ r i ^ 2

private theorem literal_modulus (z : ℂ) :
    Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ :=
  by rw [Complex.norm_def, Complex.normSq_apply, sq, sq]

private theorem literal_disk (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    (z.re - w.re)^2 + (z.im - w.im)^2 ≤ r^2 ↔ ‖z-w‖ ≤ r :=
  let he : (z.re - w.re)^2 + (z.im - w.im)^2 = ‖z-w‖^2 :=
    by rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]
  (iff_of_eq (congrArg (· ≤ r^2) he)).trans (sq_le_sq₀ (norm_nonneg _) hr.le)

theorem polynomialCovering_literal_iff : PolynomialCovering ↔ LiteralCovering :=
  polynomialCovering_explicit_iff.trans <|
  ⟨fun h n hn p hl hd ε hε =>
    let he : p.natDegree = n := natDegree_eq_of_degree_eq_some hd
    let ⟨k, hk, hkn, c, r, hr, hs, hc⟩ := h p hl (hn.trans_eq he.symm) ε hε
    ⟨k, hk, hkn.trans_eq he, fun i => (c i).re, fun i => (c i).im, r, hr, hs,
      fun z hz =>
        let hv := (literal_modulus (p.eval z)).symm.trans_le
          (hz.trans_eq (congrArg (ε ^ ·) he.symm))
        let ⟨i, hi⟩ := hc z hv
        ⟨i, (literal_disk z (c i) (hr i)).mpr hi⟩⟩,
   fun h p hm hn ε hε =>
    let ⟨k, hk, hkn, a, b, r, hr, hs, hc⟩ :=
      h p.natDegree hn p hm.leadingCoeff (degree_eq_natDegree hm.ne_zero) ε hε
    ⟨k, hk, hkn, fun i => (⟨a i, b i⟩ : ℂ), r, hr, hs, fun z hz =>
      let ⟨i, hi⟩ := hc z ((literal_modulus (p.eval z)).trans_le hz)
      ⟨i, (literal_disk z (⟨a i,b i⟩ : ℂ) (hr i)).mp hi⟩⟩⟩

#print LiteralCovering
#check polynomialCovering_literal_iff
#print axioms polynomialCovering_literal_iff
end Erdos509
