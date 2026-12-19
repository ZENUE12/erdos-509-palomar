# Polynomial reduction and finite assembly

> **Historical references.** Links in this document to `BASELINE.md`, `audit/…`, `verify/…` and commands using `./run.py` refer to the internal workspace of the original formalisation campaign, which is not part of this repository. The census is at `verification/codex_campaign_20261216/census.tsv`; the reduction is `docs/REDUCTION.md`.

> **File layout in this snapshot.** Module `work/X.lean` of the original campaign is `Erdos509Proof/X.lean` here (Lean module `Erdos509Proof.X`). The bodies are unchanged apart from the documented items in `provenance/`.


> **Status.** The conditional endpoints below are historical stages. All their premises are discharged in `Erdos509Proof/Closed509.lean` (`trialConstruction`, `fiberSplit`), so `Erdos509.erdos_509 : PolynomialCovering` is unconditional; see `docs/ASSUMPTIONS.md`.

The statement `Erdos509.polynomialCovering_of_productSplit : ProductSplit → PolynomialCovering` was checked in `AuditInduction.lean`. This is a conditional result. The argument replaces the compact-set approximation, attainment and arc-deletion steps of R1 Section 7 for the polynomial target. No claim of priority or independent human verification is made.

## Obtaining weak unit-scale covers

Take the unit sublevel of a monic polynomial of positive degree n. List its n roots with multiplicity. For each w the product of their distances to w equals the norm of p(w), so it is at most one on that sublevel. Every root is in it. This proves `ProductBound` there at level zero. The list in `AuditProduct` comes from the complete root multiset.

By `Polynomial.isOpenQuotientMap_eval` and `Polynomial.isClosedMap_eval`, the image under p of a connected component of the preimage of a connected open domain D is both open and relatively closed in D. Indeed a point of D in the closure of that image lifts into the closure of the component, where intersection with the preimage of D returns the component. Thus every such component surjects onto D. Applied to the open unit disk, each component contains a root. Take its closure for each **distinct** root. Openness gives that these closures cover the entire closed sublevel, including critical levels. This is a family of at most n compact connected sets, allowing repeated pieces and overlap. See `AuditPoly`.

Given `ProductSplit`, `AuditInduction` inducts on a nonzero number of finite compact connected pieces. A one-disk conclusion is immediate. A genuine surjection onto two or more groups gives nonempty fibers of smaller cardinality. Divide the positive difference between b and the sum of the child budgets equally among the children. Use induction with the enlarged child budgets, then combine all families by sigma indexing. The count adds to at most the original number of pieces and the sum of radii stays strictly below b. In particular the polynomial case works for every budget b > 2.

## Strictness using a cut in the value disk

The next argument uses only weak estimates for **regular** unit sublevels of arbitrary monic polynomials with positive degree, at every budget b > 2, with any finite number of disks.

1. For a nonempty compact set K, planar Helly applied to the family of closed radius-r disks centered at points of K says failure of an enclosing disk of radius r is witnessed by a triple, allowing repetitions. The sets of triples in K³ that have distance at least r from every proposed center in at least one coordinate are closed and nested. Compactness yields one triple satisfying that condition at every infeasible radius. If that triple lies in a disk of radius r then every larger radius is feasible for K. Compactness of the candidate centers gives feasibility at r itself. Take the union of these witnesses over all subfamilies of the root pieces, using no witnesses for the empty set. See `AuditHelly`.
2. Choose a point θ of the unit circle outside the image of the finite witness set. In the open sublevel, join every pair of roots in a common component by compact paths. For t in (0,1) sufficiently close to 1, the open half-plane ⟨θ,w⟩ < t contains all path images and witness images. Intersect the open unit disk with this half-plane. The intersection is convex and contains zero. By the component-surjectivity argument, each component of its preimage still contains a root. The retained paths imply that any retained interior point in an old root component belongs to the new component of that root. As the half-plane is open, taking closures retains every witness in each root piece to which it belonged. The resulting connected pieces lie over the closed cut disk D. See `AuditCut`.
3. For t < ρ < 1 put A = tθ and B = ρθ. Then |w−B| > |w−A| throughout D by squared-distance expansion. This gap has a positive minimum. Set
   ```
   q_N(w) = w^N + (B−A) ∑_{0 ≤ i < N} w^i B^(N−1−i).
   (w−B)q_N(w) = w^N(w−A) − (B−A) B^N.
   ```
   For sufficiently large N ≥ 1 the second term in the last expression has norm below the gap minimum. Since |w| ≤ 1 on D this gives |q_N(w)| < 1 there. This yields an explicit monic polynomial of degree N, and the composite with p is monic of degree Nn. See `AuditPower`.
4. On the compact preimage of D, the composite of degree m has norm uniformly below one. Choose ε in (0,1) such that ε^m exceeds the maximum and avoids the norms of all critical values. The normalized composite at this scale is monic, of the same degree and has regular unit level. Use its weak estimate with b = 2/ε. Dilation gives a strict budget 2 on the retained pieces. See `AuditRegular`.
5. Among finite covers under this budget take one of least cardinality. If disks at a,b share z, the disk centered at a+b−z of radius equal to the sum of their radii covers both. Thus the minimal family is disjoint. Each retained connected piece lies in one of its disks. Discard unused disks. For each used disk the retained witnesses of the assigned subfamily certify the existence of a disk of the **same radius** covering all corresponding original pieces. There are at most as many used disks as root pieces. This step removes the degree of the auxiliary polynomial from the count. See `AuditDisk`, `AuditMerge` and `AuditAssembly`.
6. For any positive ε replace p(z) by ε^(−n)p(εz), apply the unit result and multiply centers and radii by ε. `AuditScale` verifies the degree, monicity, sublevel relation and strict cost explicitly. `AuditStatement` proves the frozen target equivalent to its version with positive disk count and explicit complex norm inequalities.

## Build and verification

With Target and Certificate already compiled, run from the campaign root

```sh
./run.py audit/AuditStatement.lean audit/AuditScale.lean audit/AuditPoly.lean \
  audit/AuditCut.lean audit/AuditPower.lean audit/AuditRegular.lean \
  audit/AuditDisk.lean audit/AuditMerge.lean audit/AuditHelly.lean \
  audit/AuditAssembly.lean audit/AuditProduct.lean audit/AuditInduction.lean audit/AuditProbe.lean
```

The successful log `20261216T174236.325464Z.AuditInduction.log` checks the final conditional statement and its three standard transitive axioms. The successful probe `20261216T174315.823220Z.AuditProbe.log` also displays the relevant interfaces. The only mathematical hypothesis in this particular implication is ProductSplit, which is a separate theorem obligation. Neither of the original manuscript's conditional endpoints is an input to this reduction.

## Normalized split

The stronger chain `Erdos509.polynomialCovering_of_normalizedSplit` in `AuditOrient.lean` also compiles. Its input is exactly `Erdos509.NormalizedSplit`, the proposed centered analytic step. Given a budget b > 2 exp(l), choose l < s < t < log(b/2) and the finite product list at level s. The product inequality is then strict at level t. Apply the compact tube lemma to the continuous function on ℝ × K given by the product of the n distances each increased by 2r. This gives one common r > 0 keeping the inequality strict. If every point is within radius 2 exp(t) of the mean of the list, that closed disk already suffices. Otherwise translate the mean to zero and multiply by a complex unit taking any outside point onto the positive real axis. The sum of real parts of all centers becomes zero, distances are unchanged and a point projects past 2 exp(t). The normalized split then gives the desired partition. Pull back the certificates by the isometry and spend the original budget slack.

`ProductBound.of_image_similarity` in `AuditSimilarity.lean` more generally transports a certificate at level d on the image by a positive similarity of scale s back to level d − log(s). This is a finite product identity including repeated or coincident points, with no logarithms of distances. The relevant build order after Certificate and Normalized is `AuditSimilarity`, `AuditMargin`, `AuditOrient` together with the preceding polynomial modules. See `20261216T174722.876884Z.AuditOrient.log` for the successful conditional endpoint and axiom tests.

## Assigning the swept intervals

`AuditFiber.lean` compiles `Erdos509.polynomialCovering_of_fiberSplit : FiberSplit → PolynomialCovering`. This adds another checked step, from the supplied normalized interval conclusion. The open mathematical obligation becomes FiberSplit. It is stated in the lead's `work/Fiber.lean`.

The sweep is the continuous image of a piece times the closed horizontal interval [−r,r]. Each swept connected piece lies in just one of the supplied pairwise-disjoint closed slabs. Indeed, the slabs are a finite closed covering, so any intersection with two would disconnect the piece. Every slab meets the full sweep. Thus the assigned labels of swept pieces exhaust the whole interval index set. Since r > 0, each original piece lies in its own sweep. Consequently, in each slab the union of assigned **original** pieces is exactly the intersection with the original union. This last equality ensures the pulled-back product centers belong to the right set.

Inverse normalization has positive scaling factor 2/(b−a) in the forward map. The normalized certificate level −log 2 therefore pulls back to level −log 2 − log(2/(b−a)). Twice the exponential of this level is (b−a)/2. The sum of these costs is at most 2 exp(l) by the given length bound.

After the earlier modules and the lead's Fiber module are compiled, run `./run.py audit/AuditFiberBasics.lean audit/AuditAssign.lean audit/AuditSweep.lean audit/AuditFiber.lean`. The successful log `20261216T175120.204127Z.AuditFiber.log` includes the conditional endpoint and the three standard axioms.

## The planar source under a positive product margin

The theorem `Erdos509.paperSource_of_margin : MarginSource` is unconditional, and matches the lead's exact `work/PaperSource.lean`. This supplies all the analytic *input* fields. The implication from such a source to the interval and child-certificate conclusions still needs the remaining work.

For each of the n (possibly repeated) centers choose the probability law uniform along its horizontal segment of half-length r/2. Take their arithmetic mean. This law has support in the horizontal sweep of half-length r and projects to a diffuse probability measure on ℝ. Its projected mean is exactly the mean of the centers' real coordinates, hence zero.

For a point w of the sweep choose x in the original set with ‖w−x‖ ≤ r. Fix a center z and take any segment point v. Then ‖w−v‖+r/2 ≤ ‖x−z‖+2r = D. This gives two upper bounds after excluding the null set on which the real coordinates coincide. First, the planar integrand at w is bounded by log D. Second, at any height between zero and δ = r/2, the vertical logarithmic integrand for the real projection at Re w is bounded by log D as well. Its integral is thus at most δ log D. These estimates are integrated on individual segments and then averaged. The logarithm of the strictly bounded product supplies the strict inequalities for both the planar and projected potentials. No sign assumption on the level or on a logarithm was used.

The log integrability assertion holds for every complex evaluation point, including endpoints of segments. For the continuity assertion, cutting a single segment by the closed strip produces an interval, empty in the reversed case. Cutting off single endpoints does not affect a diffuse law. The integral over a nonempty oriented interval is a difference of height primitives. The closed expression is jointly continuous off the horizontal axis. The bound on its difference from the horizontal value is π times the absolute height divided by two, independently of its horizontal argument. This gives joint continuity at the axis too, including the origin, using continuity of the real function s log s. Finite mixtures preserve continuity.

Given the compiled PaperSource and AuditFiberBasics modules, the source proof can be checked with `./run.py audit/AuditMixture.lean audit/AuditHeight.lean audit/AuditSegmentBasics.lean audit/AuditSegment.lean audit/AuditSegmentBounds.lean audit/AuditSource.lean`. The combined verification in `audit/AuditLookup.lean` additionally imports AuditFiber. The log `20261216T180109.599997Z.AuditLookup.log` lists only propext, Classical.choice and Quot.sound at both endpoints.
