# Theorem statement — Erdős Problem #509 (polynomial form)

## Informal statement

**Theorem.** Let p ∈ ℂ[z] be monic of degree n ≥ 1 and let ε > 0. The closed sublevel set

  K(p, ε) = { z ∈ ℂ : |p(z)| ≤ εⁿ }

is covered by at most n closed Euclidean disks, each of strictly positive radius, whose radii have sum **strictly less than 2ε**.

**Sharpness.** For every C < 2 there is a monic polynomial p of positive degree such that every finite family of closed disks of positive radii covering K(p, 1) has total radius greater than C. (No bound on the number of disks is assumed here.)

At ε = 1 this answers the question of Erdős (references as given in docs/TECHNICAL_NOTE.tex; the original sources are listed at erdosproblems.com/509), listed as Erdős Problem #509: the set {|p(z)| ≤ 1} can be covered by closed disks with sum of radii ≤ 2 (in fact < 2, with at most deg p disks), and the constant 2 cannot be lowered uniformly.

## What is *not* claimed

* The compact-set inequality H(K) ≤ 2·cap(K) for arbitrary compact K ⊂ ℂ (Theorem 1, first clause, of an earlier informal manuscript) is **not** formally verified and is **not** part of this release's claim.
* The degree-dependent bound 2^{1−1/n} is not addressed.
* No claim of priority or novelty is made. No earlier complete answer was located in a literature search, but that search was incomplete.

## Palomar Challenge statement (`Challenge.lean`)

```lean
theorem ErdosProblem509.erdos_509 (f : ℂ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
        {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i)
```

This uses Mathlib definitions only. `Solution.lean` proves it from `Erdos509.polynomial_covering` below: `0 < n` and `1 ≤ n` coincide on ℕ, and membership in the finite union is the existence of an index. `lake comparator` checks the correspondence. See `STATEMENT_FIDELITY_REPORT.md`.

## Original formal statement (`Erdos509Proof/Target.lean`; lines 73–86 of the original standalone `Erdos509.lean`)

```lean
namespace Erdos509
open Polynomial

def closedSublevel (p : Polynomial ℂ) (ε : ℝ) : Set ℂ :=
  {z | ‖p.eval z‖ ≤ ε ^ p.natDegree}

def HasDiskCover (K : Set ℂ) (n : ℕ) (budget : ℝ) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
    (∀ i, 0 < r i) ∧ (∑ i, r i) < budget ∧
      ∀ z ∈ K, ∃ i : Fin k, z ∈ Metric.closedBall (c i) (r i)

def PolynomialCovering : Prop :=
  ∀ p : Polynomial ℂ, p.Monic → 1 ≤ p.natDegree →
    ∀ ε : ℝ, 0 < ε → HasDiskCover (closedSublevel p ε) p.natDegree (2 * ε)

theorem erdos_509 : PolynomialCovering
```

`Metric.closedBall c r` in ℂ is the closed Euclidean disk {z : ‖z − c‖ ≤ r}; ‖·‖ on ℂ is the complex modulus.

Expanded form (`Erdos509.polynomial_covering`, `Erdos509Proof/Closed509.lean`):

```lean
theorem polynomial_covering (p : Polynomial ℂ) (hm : p.Monic) (hn : 1 ≤ p.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, k ≤ p.natDegree ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ ε ^ p.natDegree → ∃ i : Fin k, z ∈ Metric.closedBall (c i) (r i)
```

Sharpness (`Erdos509.unit_scale_sharp`, `Erdos509Proof/Sharp.lean`):

```lean
theorem unit_scale_sharp (C : ℝ) (hc : C < 2) :
    ∃ p : ℂ[X], p.Monic ∧ 1 ≤ p.natDegree ∧
      ∀ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ), (∀ i, 0 < r i) →
        (∀ z ∈ closedSublevel p 1, ∃ i, z ∈ Metric.closedBall (c i) (r i)) →
          C < ∑ i, r i
```

Further equivalent readings, proved in `Erdos509Proof/Scope509.lean`: `polynomial_covering_literal` (real coordinates, explicit degree and leading coefficient, squared distances), `root_covering` (quantifying over arbitrary root lists with multiplicity), `polynomial_covering_norm` (nonempty family, explicit `‖z − c i‖ ≤ r i`).

## Formal Conjectures statement (`Erdos509Proof/FormalConjecturesBridge.lean`)

The Formal Conjectures repository (google-deepmind/formal-conjectures, revision `77fb06af3eb469516ed713f80bc559ffa86dbd49`, file `FormalConjectures/ErdosProblems/509.lean`, SHA-256 `acb8ffc8abd19fd68919e4905c04dfcce293c1ddd551db5932770de37ca4836e`) states

```lean
theorem erdos_509 : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)
```

`Erdos509Proof/FormalConjecturesBridge.lean` transcribes `BoundedDiscCover` and this statement. The Lean code of the structure and of the statements is identical to upstream up to the renamings below; the docstrings are paraphrased, and upstream's auxiliary API lemmas are omitted. The differences are: the repository attributes are removed, the namespace is `Erdos509.Official`, the three variants are named `erdos_509_Cartan_bound`, `erdos_509_Pommerenke_bound` and `erdos_509_Pommerenke_connected` (upstream: `erdos_509.variants.…`), and upstream's `rexp 1` is written `Real.exp 1`. In the original `Official509.lean` the module-system keywords were also removed; this snapshot restores them. The file proves the statement from `Erdos509.polynomial_covering` at ε = 1, together with the three upstream variants (`Cartan_bound`, `Pommerenke_bound`, `Pommerenke_connected`). Upstream is pinned to Lean v4.33.1, while this proof uses v4.37.0-rc1. The bridge is therefore a faithful transcription, **not** a build inside the upstream repository. The latest upstream revision touching the file, `2f040ce97763173acd1c9057de4584b724545bb9` (2026-12-13), adds only a `formal_proof` link to the Cartan variant. The mathematical content is unchanged.

## Axioms

Every proved theorem above depends only on `propext`, `Classical.choice`, `Quot.sound` (Lean's standard axioms). The only `sorry` is the statement placeholder in `Challenge.lean`; there are no custom axioms.
