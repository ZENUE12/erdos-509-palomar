# Statement fidelity report

This report compares five statements: the authentic Erdős Problem 509, the Formal Conjectures statement, the original verified theorem, the Palomar Challenge and the Solution.

## 1. The statements compared

**Erdős Problem 509** ([erdosproblems.com/509](https://www.erdosproblems.com/509)). Let f(z) ∈ ℂ[z] be a monic non-constant polynomial. Can the set {z ∈ ℂ : |f(z)| ≤ 1} be covered by a set of closed discs the sum of whose radii is ≤ 2?

erdosproblems.com refused automated fetching (HTTP 403) during preparation. The wording above is the docstring of the Formal Conjectures file, which cites that page. Before submitting, check it against the site in a browser.

**Formal Conjectures** (`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/509.lean`; revision `77fb06af…`, unchanged in mathematical content at `2f040ce9…`):

```lean
theorem erdos_509 : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)
```

`BoundedDiscCover S r ι` consists of centres `C : ι → M` and radii `R : ι → ℝ`, with:
- `S ⊆ ⋃ i, closedBall (C i) (R i)`;
- `Summable R`;
- `∑' i, R i ≤ r`;
- `∀ i, 0 < R i`.

**Original verified theorem** (`Erdos509.polynomial_covering`, in `Erdos509Proof/Closed509.lean`, unchanged from the release candidate):

```lean
theorem polynomial_covering (p : Polynomial ℂ) (hm : p.Monic) (hn : 1 ≤ p.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, k ≤ p.natDegree ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ ε ^ p.natDegree → ∃ i : Fin k, z ∈ Metric.closedBall (c i) (r i)
```

**Palomar Challenge** (`ErdosProblem509.erdos_509`, in `Challenge.lean`; restated verbatim in `Solution.lean`):

```lean
theorem erdos_509 (f : ℂ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
        {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i)
```

## 2. Item-by-item comparison

| Feature | Erdős 509 | Formal Conjectures | Challenge | Verdict |
|---|---|---|---|---|
| Quantifiers | every monic non-constant f | `∀ f` | `∀ f`, and additionally `∀ ε > 0` | Challenge ⊇ problem: ε = 1 is a special case |
| Monic | yes | `f.Monic` | `f.Monic` | identical |
| Degree | non-constant | `natDegree ≠ 0` | `0 < natDegree` | equivalent on ℕ |
| ε | (ε = 1) | — | `0 < ε`, level `ε ^ natDegree` | scale-free; at ε = 1 the level is `1 ^ n = 1` |
| Sublevel set | closed, `|f(z)| ≤ 1` | `‖f.eval z‖ ≤ 1` | `‖f.eval z‖ ≤ ε ^ n`, the **entire** set (`⊆`) | identical at ε = 1; `‖·‖` on ℂ is the modulus |
| Disks | closed discs | `Metric.closedBall` | `Metric.closedBall` in ℂ (Euclidean) | identical |
| Number of disks | unrestricted | any type `ι` | `k ≤ deg f` | Challenge stronger |
| Radii | (positive) | `0 < R i` | `0 < r i` | identical |
| Total radius | `≤ 2` | `Summable`, `∑' ≤ 2` | finite sum `< 2ε` | Challenge stronger: strict and finite |
| Hidden hypotheses | — | — | none | — |

**Not vacuous.**
- The hypotheses can be satisfied, for example by `f = X` and `ε = 1`.
- The sublevel set always contains a root of f (fundamental theorem of algebra), so it is nonempty. Hence k ≥ 1 in every witness, and the cover is not empty.

Reviewer 1 proved this nonemptiness in Lean while reviewing development commit `4994350`, together with the equivalence with `PolynomialCovering` and the implication to Formal Conjectures (section 3, rows 1 and 3). The same probe is rerun mechanically by `scripts/statement-equivalence.sh`.

## 3. Logical relationships proved in Lean

| Relationship | Where | Status |
|---|---|---|
| The Challenge statement is equivalent to `Erdos509.PolynomialCovering` (original) | Reviewer 1's probe (section 5 of `INDEPENDENT_REVIEW_REPORT.md`) | proved, standard axioms |
| `Solution.erdos_509` is the Challenge statement | `lake comparator` (identical types) | checked |
| Challenge at ε = 1 implies the Formal Conjectures `erdos_509` (transcribed) | `Erdos509.Official.erdos_509` in `Erdos509Proof/FormalConjecturesBridge.lean`, and directly in Reviewer 1's probe | proved |
| Formal Conjectures variants: Cartan 2e, Pommerenke 2.59, Pommerenke connected | same bridge file | proved (transcribed statements) |
| ε-form equivalent to the ε = 1 form | `Erdos509.polynomialCovering_iff_unit` (`Erdos509Proof/AuditScale.lean`) | proved |
| Equivalent real-coordinate and root-list formulations | `Erdos509Proof/Scope509.lean` | proved |
| Sharpness: no C < 2 works for finite covers | `Erdos509.unit_scale_sharp` (`Erdos509Proof/Sharp.lean`) | proved; not compared by Comparator |

So the Challenge has **the same mathematical strength** as the original verified theorem: it is logically equivalent to it. It is **at least as strong** as the authentic problem and as the Formal Conjectures statement.

## 4. Elaboration of the Challenge

- It imports only `Mathlib.Analysis.Complex.Polynomial.Basic` and `Mathlib.Topology.MetricSpace.Basic`.
- It defines nothing of its own. Comparator's `definition_names` is empty.
- It is 57 lines long, so it qualifies for inline display.
- `∑ i, r i < 2 * ε` parses as `(∑ i, r i) < 2 * ε`, as confirmed by `#check`.

## 5. Bridge to Formal Conjectures

- The bridge transcribes the upstream structure and the four statements. The code of `BoundedDiscCover` and `erdos_509` is identical to upstream. The three variants are renamed (`erdos_509_Cartan_bound`, `erdos_509_Pommerenke_bound`, `erdos_509_Pommerenke_connected`; upstream `erdos_509.variants.…`), and upstream's `rexp 1` is written `Real.exp 1`. Reviewer 1 diffed the bridge against upstream with `gh api` while reviewing development commit `4994350`. Since then only the bridge's leading comment has changed.
- Differences: the namespace is `Erdos509.Official`, the `@[category]`/`@[AMS]` attributes are removed, the docstrings are paraphrased, and upstream's API lemmas are omitted.
- Formal Conjectures pins a different Lean and Mathlib, so the bridge has **not** been built inside the upstream repository. It is a proof of a transcription, and Comparator does not check it.

## 6. Claims not made

- The general inequality H(K) ≤ 2·cap(K) for compact K.
- The degree-dependent bound 2^(1−1/n).
- Novelty or priority. The literature search was not exhaustive.
- Human peer review.
- Palomar acceptance, which has not occurred.
- Integration into the upstream Formal Conjectures repository.

## 7. Residual risks

- The site's own wording of Problem 509 was not fetched; see section 1.
- The bibliographic details of the historical sources come from the technical note and were not re-verified against the originals during this preparation.
- Every statement audit so far has been done by AI systems. A human check of the 57-line `Challenge.lean` is recommended.
