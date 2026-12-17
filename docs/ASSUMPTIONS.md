# Remaining-assumption ledger

> **Historical references.** Links in this document to `BASELINE.md`, `audit/…`, `verify/…` and commands using `./run.py` refer to the internal workspace of the original formalisation campaign, which is not part of this repository. The census is at `verification/codex_campaign_20261216/census.tsv`; the reduction is `docs/REDUCTION.md`.

> **File layout in this snapshot.** Module `work/X.lean` of the original campaign is `Erdos509Proof/X.lean` here (Lean module `Erdos509Proof.X`). The bodies are unchanged apart from the documented items in `provenance/`.


**There are no unproved mathematical premises of the polynomial covering theorem in the rebuilt proof.** The exact endpoint is `Erdos509.erdos_509 : Erdos509.PolynomialCovering`. The four premises on p and ε in its expansion are the ordinary variables and restrictions from the question. They involve only monicity, positive degree and a positive real scale. The endpoint makes no claim about arbitrary compact-set capacity.

Use the baseline declaration extracts (`BASELINE.md`, historical) for the exact original binders and the independent initial ledger (`audit/LEDGER.md`, historical) for every hypothesis and field, including implicit variables, signs, null sets and measurability. Those documents describe the starting point. The dispositions below apply to the final proof. All module names refer to the byte-matching sources under `verify/final/src/`.

## Positive scale and the limit

| Original input to `CoveringObstacle.Exact.exists_regularized` | Final disposition |
|---|---|
| Type of law, `μ`, probability instance, `M`, `hm` | The horizontal projection of a probability carried by the compact sweep. `AuditSource.paperSource_of_margin` constructs the law from a nonempty list using uniform horizontal segments. `Alignment` supplies bounded support. In the general theorem `exists_real_obstacle` only bounded support of an input probability is required. |
| `δ : ℝ≥0`, `hd` | `RealObstacle.exists_obstacle_of_upper` uses positive `stepSize` tending to zero. The supersolution works at every positive scale. The positive height used to ensure strict contact on the projection is separately supplied by the horizontal-segment margin. |
| Level `b` | The real logarithmic level of the finite product certificate with strict slack. There is no sign restriction on it. |
| `Φ`, `hc`, `hk`, `hp`, `ho` | For an initial support bound M take R = max(12M, exp(b+2)). Use the excess of the hinge potential of the uniform probability of half-length R centered at the mean over the original hinge potential. `FlatBarrier`, `ExistReal.flat_order` and equality of the exterior affine tails give continuity, compact support, nonnegativity and zero outside the enlarged bound M+R. |
| `hu` at every x | `ExistReal.flat_upper` uses `recovered_potential` and the uniform height lower bound of the flat law. It proves the global supersolution inequality. |

`Kernel.intLog_error`, `HeightAverage.intHeight_error` and `MixedAverage.averaged_error` give the two-sided integrated error between zero and πδ/2 on any ordered interval, uniformly in the probability with bounded support. The error is zero on a collapsed interval. `MatchWeak.compact_weak_hinge` gives a common subsequence for weak convergence, convergence of every continuous test on the common compact support and uniform convergence of hinges on the entire real line. `MixedAverage.averaged_interval_tendsto` and `ObstacleLimit.obstacle_of_convergence` pass the contact condition.

`MeanLog`, `RecoverLog` and `TruePotential` recover the genuine logarithmic potential. The diagonal right average is log h − 1 and tends to minus infinity. The limiting measure is proved atomless before using the pointwise integral. `Real.log 0` contributes no false finite value to the energy. `ExistReal.exists_real_obstacle` supplies the resulting law. `MatchComponents`, `MatchIntervals`, `MatchConvex`, `MatchLength` and `MatchPotential` give a single finite partition and one law for all the simultaneous mass, first moment, convex order, continuity and length assertions.

## Local comparison

The earlier theorem `LocalComparison.bound` remains a conditional theorem in the preserved input file. The proof applies the earlier hinge and column transfer theorems directly, then proves a smooth local comparison on expanding squares. The new endpoint avoids the particular singular Green energy limits on disks in the old `BoundaryData`. None of those limits is a hypothesis of the final theorem. The distinction is visible in the elaborated dependency list (`verify/final/census.tsv`, historical). In particular `LocalComparison.Sources.bound` is a coordinate bound field, distinct from `LocalComparison.bound`.

| Earlier binder or field group | Final disposition |
|---|---|
| `α`, `β`, measurable spaces, `μ`, `ν`, finite measure instances | Use the complex and real Borel domains. Restrict to the matched slab and interval. The original source and the real obstacle probability give finite restrictions. Their common mass is positive. |
| `p : Sources μ ν`, including `X W T`, measurability, `bound nonneg bx bw bt ax at' mass order` | `LocalPair` constructs the affine coordinates of the two restrictions using the common horizontal interval and a centering translation in the vertical variable. Diffuse projections give the null sets. The common interval comparisons give the mass and integral order for every real convex function. |
| `hr : p.Regular` with `us vs diff sub` | `ColRegular` proves strip integrability for both laws, vertical difference integrability and bounded vertical sublevels. `PlanarModel` supplies zero vertical moment and positive mass. The checked proof uses `Sources.regular`, `Sources.hinges` and `Sources.exterior_integral`. |
| `Φ`, `hi` | For the genuine chart F form Q, B and J using vertical primitives. The function Φ is J evaluated at the planar potential minus J evaluated at the real potential. `MatchPlane` and `MatchPrimitives` prove full plane integrability and a nonpositive integral. |
| `hc`, the `HasColumn`, `Column`, `Graph` and slope requirements | `MatchPrimitiveEq` proves the second vertical derivative of the genuine J is twice the negative Hessian determinant of F. `MatchChart` proves the integral inequality on **every** column, using flatness at and below the slit graph for absolute x at most one, and both lower bounds outside. `MatchVertical` realizes a smooth convex scalar profile by an auxiliary `Column` for `CoveringAction.Column.transfer`. Its auxiliary fields are used only in that representation. The actual Hessian, derivatives, primitives and flux come from F. The old singular `HasColumn` and graph jet realization is unused. |
| `C`, `hC`, `f g G` and `BoundaryData.fInt GInt mixInt` | The new comparison chooses smooth trial functions f and g with logarithmic constant c arbitrarily close to log 2 from below, and a twice continuously differentiable competitor from finite smoothed logarithms. Continuous derivatives give integrability on compact boxes. It needs no input capacity C or pre-existing equilibrium Green function. |
| `BoundaryData.flux` | `AuditComposite` through `AuditTrial` prove the divergence identity, boundary decay, and convergence of the box energy difference to the integral of Φ. |
| `BoundaryData.interval planar cross` | `GreenPair`, `BoundaryFlux`, `FluxLimit`, `GreenCharge` and `ChargeMean` prove the required mass, reciprocal pairing and comparison limits for these specific competitors. The signed term uses g Δg ≥ 0, and f vanishes near the competitor charge. The original three separate singular limits are neither invoked nor claimed here. |

The new chart hypotheses are discharged by `Alignment.model`, `Alignment.planar`, the disk representation, the uncut inverse, the two smooth cutoffs and their sign estimates. See `ColTrial.chart_exists` and `ColTrial.hasTrials`, whose actual namespace is `LocalComparison.Sources`. In `Closed509`, `trialConstruction` and `paperSource_of_margin` close both inputs of `split_from_sources`. The subsequent induction has no open case.

## Verification scope

The local census starts at `Erdos509.erdos_509` and follows every referenced type and proof term through project modules, stopping at library declarations. It visits 1,538 local theorem declarations and 479 other local declarations in 142 modules. External first references are counted separately. The four export replays cover transitive dependencies beyond that boundary. Normal Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. These are the only axioms of the assembled theorem. No use is made of compiler trust for a proof step.

The material still outside this verification is the general capacity inequality on all compact sets, a line-by-line authentication of the entire manuscript, the stronger degree-dependent conjecture and historical priority. None is an input to the polynomial proof.
