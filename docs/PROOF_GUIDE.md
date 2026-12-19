# A guide to the Lean proof of the polynomial assertion

> **Historical references.** Links in this document to `BASELINE.md`, `audit/…`, `verify/…` and commands using `./run.py` refer to the internal workspace of the original formalisation campaign, which is not part of this repository. The census is at `verification/codex_campaign_20261216/census.tsv`; the reduction is `docs/REDUCTION.md`.

> **File layout in this snapshot.** Module `work/X.lean` of the original campaign is `Erdos509Proof/X.lean` here (Lean module `Erdos509Proof.X`). The bodies are unchanged apart from the documented items in `provenance/`.


The checked proof starts with `work/Target.lean` and ends with `work/Closed509.lean`. This guide explains how the actual arguments fit together. All local hypotheses in the route below are proved within the import closure of `Scope509`. The full proofs are the Lean terms.

For every monic complex polynomial \(p\) of degree \(n\ge1\), and every real \(\varepsilon>0\), there is one family of at most \(n\) closed Euclidean disks of positive radii covering
\[
\{z\in\mathbb C: |p(z)|\le\varepsilon^n\}
\]
with total radius strictly less than \(2\varepsilon\). The constant is best possible uniformly over degrees, for finite covers.

## 1. A quantity that survives splitting

For a compact set \(K\), `ProductBound K l` means that for each \(\delta>0\) some positive integer \(m\) and list \(z_1,\ldots,z_m\in K\) satisfy
\[
\prod_{i=1}^m|w-z_i|\le e^{m(l+\delta)}\qquad(w\in K).
\]
There is no distinctness condition. At unit scale the full list of polynomial roots, with multiplicity, gives this bound at \(l=0\). For counting connected pieces use distinct roots instead. Each component over a connected open disk maps onto that disk by openness and closedness of the polynomial map. The closures of the pieces containing the roots cover even the critical boundary points. There are at most \(n\) such pieces, allowing overlaps.

The finite induction uses any budget \(b>2e^l\). Insert two strict levels between \(l\) and \(\log(b/2)\). Compactness gives a single \(r>0\) for which increasing every distance in a product certificate by \(2r\) preserves the strict inequality at the higher level, say \(L\). A disk about the mean either suffices, or after translation and rotation the mean is zero and some real projection reaches at least \(2e^L\). This is the case requiring a genuine split. See `Certificate`, `AuditMargin` and `AuditOrient`.

## 2. Projected source and true logarithmic contact

Sweep the pieces horizontally by \([-r,r]\). Replace each center by the uniform probability on its horizontal segment of half-length \(r/2\), taking the average of these laws. The planar logarithmic potential is strictly below \(L\) on the sweep. The same strict bound holds for the projected logarithmic potential averaged in height up to \(r/2\). Both follow from the same product margin. The projection is diffuse, its first moment is zero, and the planar potential of each restriction to a closed vertical strip is continuous. `AuditSource` proves all these fields, including degenerate strips.

Let \(\mu\) be the projected probability. Its hinge function at \(x\) is the integral of \((t-x)_+\). If \(|t|\le M\) almost everywhere, a uniform probability centered at its mean with half-length
\(R=\max(12M,e^{L+2})\) gives an upper barrier. Take the uniform law's hinge function minus that of \(\mu\). Its exterior affine tails cancel. `FlatBarrier` and `ExistReal` establish the global inequality for all positive scales. This supplies `exists_regularized` without assuming an upper barrier in the final theorem.

For \(a\le b\) write \(I_y(t)=\int_a^b\frac12\log((x-t)^2+y^2)\,dx\). The key estimates in `Kernel`, `HeightAverage` and `MixedAverage` are
\[
0\le I_y(t)-I_0(t)\le\pi y,\qquad
0\le\frac{1}{\delta}\int_0^\delta I_y(t)\,dy-I_0(t)\le\frac{\pi\delta}{2}.
\]
The second inequality is for \(\delta>0\). The bounds are uniform in \(t\), so averaging against a probability preserves them. The horizontal logarithmic singularity is Lebesgue-null, and joint integrability is proved before exchanging the integrations. The function \(I_0\) is continuous.

`MatchWeak` extracts a single subsequence on a common compact support. Every continuous test converges, and the hinge functions converge uniformly on the whole line by bounded slopes on the interior and the first-moment identities on the tails. On a closed interval of strict limiting excess, the regularized excesses are eventually positive throughout. This permits passage of the averaged contact equality. Elsewhere the lower bound passes.

The right averages at an atom would give a diagonal term \(\log h-1\) as \(h\downarrow0\). `RecoverLog` uses Fatou's lemma and an integrated norm bound to exclude any atom. Dominated convergence then gives the true logarithmic potential at every point. The resulting probability \(\sigma\) has the same mean as \(\mu\), larger hinges, potential at least \(L\) everywhere and potential exactly \(L\) wherever the hinge excess is positive. The height margin forces strict excess on the entire swept projection.

## 3. One family of matched intervals

The open positivity components meet the compact projection and admit a finite selection covering it. Merge touching closures. Subtracting the affine hinge data across gaps gives equal mass and first moment and the hinge order on each restricted interval. `MatchConvex` upgrades this to full convex order. Each matched mass is positive. One-sided averages and reflection supply the endpoint potential equalities. Gap contraction and the arcsine averages prove
\[
\sum_j (b_j-a_j)\le 4e^L .
\]
With one interval, equality holds and its midpoint is the mean. Its strict interior could not contain the given far projection. This proves that at least two groups occur. The relevant modules are `MatchComponents`, `MatchLength`, `MatchPotential` and `Alignment`.

For a point in group \(i\), the logarithm on any other interval is concave as a function of its source coordinate. The convex order there bounds that interval's real contribution above by the corresponding planar one. Subtract these terms from the strict whole-source comparison. After normalizing the selected interval to \([-1,1]\) and centering the vertical first moment, the actual planar and real potentials \(u,v\) satisfy \(u(x,y)<v(x,0)\) on the normalized swept compact set \(S\). Their horizontal masses and moments agree. This is `ProjectionGap` through `PlanarModel`.

## 4. A smooth comparison giving arbitrarily small loss

For each positive loss construct a smooth chart \(F(x,s)\). It vanishes near the lower slit graph and equals \(s/m+c\) at large coordinates, where \(m>0\) is the common group mass and \(c\) is at least \(\log 2\) minus the loss. For \(f=F(x,u)\), \(g=F(x,v)\), the proof supplies smoothness everywhere, \(f=0\) near \(S\), \(g\Delta g\ge0\), the tails needed at infinity and the limit
\[
\lim_{R\to\infty}\int_{[-R,R]^2} (|\nabla f|^2-|\nabla g|^2)\le0.
\]

The uncut chart uses the Green height \(t=\operatorname{arcosh}((|z-1|+|z+1|)/2)\). `EGreen` proves harmonicity away from the slit. Inversion in squared vertical height handles the exterior real axis. The representation of the real-source potential on confocal ellipses is
\[
s(x,t)=m(t-\log2)-\int \log k\,d\gamma(a),\qquad
k=1+a^2q-\beta x,\quad q=e^{-2t},\quad\beta=\frac{4aq}{1+q}.
\]
Here \(\gamma\) is a finite positive law on \([-1,1]\). The proof obtains this representation from the exterior measure and harmonic uniqueness. The kernel is positive for \(t>0,\ |x|\le\cosh t\). The derivatives of the mixture are justified on open neighborhoods.

A lower convex cutoff removes the slit singularity. An upper transition makes the chart exactly affine at infinity. The lower curvature correction uses \(s_{xx}\ge0\). For the upper one set \(X=s_x,\ D=s_t-\rho m,\ h=2/(1+q)\). The required sign is that of
\[
s_{xx}D^2-2s_{xt}XD+s_{tt}X^2 .
\]
Differentiating gives \(\beta'=-h\beta\) and \(k_{tt}+2h k_t=4(1-h)a^2q+2h\beta x\). Completing a square in the integrand bounds the expression below by
\[
2h\big((1-\rho)m-4 e^{-t}\gamma(\mathbb R)\big)X^2
\]
when \(e^{-t}\le1/4\). This argument covers \(X=0\) and zero exterior mass. For \(0<\eta\le1\) take \(1-\rho=\eta/(8(T+1))\). Since \((T+1)e^{-T}\to0\), choose \(T>2\) so the lower bound is nonnegative for every \(t\ge T\). The same decay controls the logarithmic error and the two ends of the transition. See `EHighBase` through `EHigh`. The inverse Hessian identities, local splice, sign calculation and global smooth extension are proved in the Col, Match, Audit and ESign modules leading to `ColTrial`.

For the genuine chart, integrate \(Q_s=F_s^2\) and \(B_s=2F_x F_s-Q_x\) from a common lower level. Then \(J=F_x^2-B_x\) has \(J_{ss}=2(F_{xs}^2-F_{xx}F_{ss})\). This is nonnegative on the required levels. The original convex transfer theorem, applied to this scalar action, gives a nonpositive integral of \(J(x,u)-J(x,v)\) on every vertical line. Actual plane integrability is proved. In the energy identity the remaining terms form a divergence. The boundary integral of the difference tends to zero on squares by the matched moments and the exact affine tail. See `MatchPrimitives` and `AuditTrial`.

## 5. Transfer back to finite products

Fix one smoothing radius \(d>0\) whose neighborhoods of all points in \(S\) lie in the zero region of \(f\). At a pole \(w\) use the twice continuously differentiable logarithm
\[
P_w(z)=\tfrac12\log\left(s+\frac{((d^2-s)_+)^3}{3d^4}\right),
\qquad s=|z-w|^2.
\]
It agrees with the logarithm outside radius \(d\), has nonnegative Laplacian with total mass \(2\pi\), and satisfies \(|z-w|\le e^{P_w(z)}\) even at coincidence. For \(G\) the average of any positive number \(N\) of such poles in \(S\), Green's identity, the trial inequality and \(f\Delta G=0\) give \(\int G\Delta G\le-2\pi c\). Reciprocal pairing and comparison with smaller smoothing radii give a lower bound by the sampled values. Consequently
\[
\sum_{i,j=1}^N P_{w_j}(w_i)\le -cN^2.
\]
If every list of centers in the original normalized group failed the product certificate at level \(b>-c\), greedily adjoining one witness at a time would give a lower bound \(bN(N-1)+\tfrac N2\log(d^2/3)\). This contradicts the last display for large \(N\). The smoothing radius is fixed before \(N\). The centers stay in the original group. Letting the allowed trial loss be half the product tolerance gives `ProductBound` at level \(-\log2\).

Reversing the normalization gives child budgets \((b_j-a_j)/2\). The common length bound pays for their sum. Each connected swept piece belongs to exactly one matched interval, and all groups are used. Thus every child has fewer pieces than the parent. Divide the positive budget slack among children and apply strong induction. At unit scale this first yields costs below every \(b>2\).

## 6. Strictness, disk count and scale

For each subfamily of root pieces, compactness and planar Helly give at most three witnesses determining the least enclosing radius. Cut a small cap off the polynomial **value** disk, retaining all witnesses and compact paths connecting roots in the same component. On the retained closed lens the proof constructs an auxiliary monic polynomial mapping the whole lens strictly inside the unit disk. Composition and a level avoiding finitely many critical values turn the weak estimate into a strict cost below 2 for the retained pieces.

One can merge two meeting disks into a disk with the sum of their radii. Hence a least-cardinality family at the strict budget is disjoint. Each retained connected piece lies in a single disk. The retained witnesses for every assigned subfamily restore the corresponding original pieces without any increase of that radius. After unused disks are discarded there are at most \(n\) disks. Rescaling by \(\varepsilon\) preserves positivity, the inclusive boundary and strict cost. Details and the explicit lens polynomial appear in [the polynomial reduction](REDUCTION.md).

## 7. Independent sharpness proof

For \(C<2\) choose \(0<a<1\) with \(C<2a\). Starting at \(P_0=X\), iterate \(P_{j+1}=P_j^2-2a^{j+2}\). All are monic of positive degree. On the real interval \([-2a,2a]\) the values are real and \(|P_j|\le2a^{j+1}\) by induction. For sufficiently large \(j\) the entire interval belongs to the unit sublevel. Projecting any finite closed-disk cover to the real axis gives total radius at least \(2a>C\). This is `Sharp`, independent of the trial construction.
