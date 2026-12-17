module

public import Erdos509Proof.AuditComposite

@[expose] public section


/-! The exact local energy identity and smooth fluxes across the zero portions. -/
namespace LocalComparison.Sources
open Set Filter MeasureTheory Smooth
open scoped Topology ContDiff
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {c : ℝ} {a : p.Chart c} {w : Scalar} {z : Point}

namespace Primitives

def flowX (b : Primitives a) (w : Scalar) : Scalar :=
  fun z => composed b.Q w z * Dx w z + composed b.B w z

def flowY (b : Primitives a) (w : Scalar) : Scalar :=
  fun z => composed b.Q w z * Dy w z

private theorem density_identity (A H x y q qx bx xx yy : ℝ) (hl : xx + yy = 0) :
    (A+H*x)^2 + (H*y)^2 =
      (A^2-bx) + (((qx+H^2*x)*x + q*xx) + (bx+(2*A*H-qx)*x) + (H^2*y*y+q*yy)) :=
  by linear_combination -q * hl

variable (b : Primitives a)

theorem smoothAt_flowX (hw : ContDiffAt ℝ ∞ w z) : ContDiffAt ℝ ∞ (b.flowX w) z :=
  ((smoothAt_composed b.sQ.contDiffAt hw).mul (smoothAt_Dx hw)).add
    (smoothAt_composed b.sB.contDiffAt hw)

theorem smoothAt_flowY (hw : ContDiffAt ℝ ∞ w z) : ContDiffAt ℝ ∞ (b.flowY w) z :=
  (smoothAt_composed b.sQ.contDiffAt hw).mul (smoothAt_Dy hw)

theorem density_at_harmonic (hw : ContDiffAt ℝ ∞ w z) (hl : lap w z = 0) :
    density (composed a.F w) z =
      composed b.J w z + (Dx (b.flowX w) z + Dy (b.flowY w) z) :=
  let h := diff_of_smooth hw
  let hF := diff_of_smooth (a.smooth.contDiffAt (x := (z.1,w z)))
  let hQ := diff_of_smooth (b.sQ.contDiffAt (x := (z.1,w z)))
  let hB := diff_of_smooth (b.sB.contDiffAt (x := (z.1,w z)))
  let hq := diff_of_smooth (smoothAt_composed b.sQ.contDiffAt hw)
  let hb := diff_of_smooth (smoothAt_composed b.sB.contDiffAt hw)
  let hx := diff_of_smooth (smoothAt_Dx hw)
  let hy := diff_of_smooth (smoothAt_Dy hw)
  let he : Dx (b.flowX w) z =
      (Dx b.Q (z.1,w z) + Dy a.F (z.1,w z)^2 * Dx w z) * Dx w z +
        composed b.Q w z * Dx (Dx w) z +
        (Dx b.B (z.1,w z) + (2*Dx a.F (z.1,w z)*Dy a.F (z.1,w z) -
          Dx b.Q (z.1,w z)) * Dx w z) :=
    (Dx_add (hq.mul hx) hb).trans <| by rw [Pi.mul_def, Dx_mul hq hx, Dx_composed hQ h, Dx_composed hB h,
      b.dQ, b.dB]
  let hf : Dy (b.flowY w) z =
      Dy a.F (z.1,w z)^2 * Dy w z * Dy w z + composed b.Q w z * Dy (Dy w) z :=
    (Dy_mul hq hy).trans <| by rw [Dy_composed hQ h, b.dQ]
  let hd := density_identity (Dx a.F (z.1,w z)) (Dy a.F (z.1,w z))
    (Dx w z) (Dy w z) (composed b.Q w z) (Dx b.Q (z.1,w z)) (Dx b.B (z.1,w z))
    (Dx (Dx w) z) (Dy (Dy w) z) hl
  by simpa only [density, Dx_composed hF h, Dy_composed hF h, he, hf, composed, J] using hd

theorem flow_zero (hw : ContinuousAt w z)
    (hx : |z.1| ≤ 1) (hs : w z ≤ p.v z.1 0) :
    (b.flowX w =ᶠ[𝓝 z] (fun _ => 0)) ∧ (b.flowY w =ᶠ[𝓝 z] (fun _ => 0)) :=
  let h := b.zero _ _ hx hs
  let hq := zero_composed hw h.1
  let hb := zero_composed hw h.2
  ⟨(hq.and hb).mono (fun t ht =>
    show composed b.Q w t * Dx w t + composed b.B w t = 0 from
      by rw [ht.1, ht.2, zero_mul, zero_add]),
   hq.mono (fun t ht =>
    show composed b.Q w t * Dy w t = 0 from by rw [ht, zero_mul])⟩

private theorem dx_zero (z : Point) : Dx (fun _ => 0) z = 0 :=
  (hasDerivAt_const z.1 (0:ℝ)).deriv

private theorem dy_zero (z : Point) : Dy (fun _ => 0) z = 0 :=
  (hasDerivAt_const z.2 (0:ℝ)).deriv

theorem density_at_zero (hw : ContinuousAt w z)
    (hx : |z.1| ≤ 1) (hs : w z ≤ p.v z.1 0) :
    density (composed a.F w) z =
      composed b.J w z + (Dx (b.flowX w) z + Dy (b.flowY w) z) :=
  let h := a.zero _ _ hx hs
  let hf := zero_composed hw h
  let he := b.flow_zero hw hx hs
  let hj : composed b.J w z = 0 :=
    show Dx a.F (z.1,w z)^2 - Dx b.B (z.1,w z) = 0 from
      by simp only [Dx_congr h, Dx_congr (b.zero _ _ hx hs).2, dx_zero, zero_pow
        (by decide : 2 ≠ 0), sub_zero]
  by simp only [density, Dx_congr hf, Dy_congr hf, hj, Dx_congr he.1, Dy_congr he.2,
    dx_zero, dy_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

structure FlowData (b : Primitives a) (w : Scalar) : Prop where
  chart : ContDiff ℝ ∞ (composed a.F w)
  x : ContDiff ℝ ∞ (b.flowX w)
  y : ContDiff ℝ ∞ (b.flowY w)
  energy : ∀ z, density (composed a.F w) z =
    composed b.J w z + (Dx (b.flowX w) z + Dy (b.flowY w) z)

theorem flowData {K : Set Point} (hw : Continuous w)
    (hs : ∀ z ∈ K, |z.1| ≤ 1 ∧ w z ≤ p.v z.1 0)
    (hsm : ∀ z ∉ K, ContDiffAt ℝ ∞ w z) (hl : ∀ z ∉ K, lap w z = 0) :
    b.FlowData w :=
  ⟨contDiff_iff_contDiffAt.mpr (fun z => (em (z ∈ K)).elim
    (fun hz => contDiffAt_const.congr_of_eventuallyEq <|
      zero_composed hw.continuousAt (a.zero _ _ (hs z hz).1 (hs z hz).2))
    (fun hz => smoothAt_composed a.smooth.contDiffAt (hsm z hz))),
   contDiff_iff_contDiffAt.mpr (fun z => (em (z ∈ K)).elim
    (fun hz => contDiffAt_const.congr_of_eventuallyEq <|
      (b.flow_zero hw.continuousAt (hs z hz).1 (hs z hz).2).1)
    (fun hz => b.smoothAt_flowX (hsm z hz))),
   contDiff_iff_contDiffAt.mpr (fun z => (em (z ∈ K)).elim
    (fun hz => contDiffAt_const.congr_of_eventuallyEq <|
      (b.flow_zero hw.continuousAt (hs z hz).1 (hs z hz).2).2)
    (fun hz => b.smoothAt_flowY (hsm z hz))),
   fun z => (em (z ∈ K)).elim
    (fun hz => b.density_at_zero hw.continuousAt (hs z hz).1 (hs z hz).2)
    (fun hz => b.density_at_harmonic (hsm z hz) (hl z hz))⟩

theorem flow_u [IsFiniteMeasure μ] {S : Set Point} (hp : p.Planar S) : b.FlowData p.uPt :=
  b.flowData (K := S) hp.cont (fun z hz => ⟨(hp.inside z hz).le, (hp.gap z hz).le⟩)
    (fun _ hz => p.u_smooth hp hz) (fun _ hz => p.u_harmonic hp hz)

theorem flow_v [IsFiniteMeasure ν] (model : p.Model) (hm : 0 < μ.real univ) : b.FlowData p.vPt :=
  b.flowData (K := slit) (p.v_continuous model hm)
    (fun z hz => ⟨(slit_iff.mp hz).1,
      (p.vPt_eq z).le.trans_eq (congrArg (p.v z.1) (slit_iff.mp hz).2)⟩)
    (fun _ hz => p.v_smooth hz) (fun _ hz => p.v_harmonic hz)

def deltaX (b : Primitives a) : Scalar := fun z => b.flowX p.uPt z - b.flowX p.vPt z
def deltaY (b : Primitives a) : Scalar := fun z => b.flowY p.uPt z - b.flowY p.vPt z

theorem deltaX_smooth (hu : b.FlowData p.uPt) (hv : b.FlowData p.vPt) :
    ContDiff ℝ ∞ b.deltaX := hu.x.sub hv.x

theorem deltaY_smooth (hu : b.FlowData p.uPt) (hv : b.FlowData p.vPt) :
    ContDiff ℝ ∞ b.deltaY := hu.y.sub hv.y

theorem density_delta (hu : b.FlowData p.uPt) (hv : b.FlowData p.vPt) (z : Point) :
    density (composed a.F p.uPt) z - density (composed a.F p.vPt) z =
      b.Φ z + (Dx b.deltaX z + Dy b.deltaY z) :=
  let hx : Dx b.deltaX z = Dx (b.flowX p.uPt) z - Dx (b.flowX p.vPt) z :=
    Dx_sub (diff_of_smooth hu.x.contDiffAt) (diff_of_smooth hv.x.contDiffAt)
  let hy : Dy b.deltaY z = Dy (b.flowY p.uPt) z - Dy (b.flowY p.vPt) z :=
    Dy_sub (diff_of_smooth hu.y.contDiffAt) (diff_of_smooth hv.y.contDiffAt)
  let ha (A B C D E F : ℝ) : A+(B+C) - (D+(E+F)) = A-D+(B-E+(C-F)) := by ring
  by rw [hu.energy, hv.energy, hx, hy, Φ, ha]

#print axioms density_delta
#print axioms flow_u
#print axioms flow_v
#print axioms density_at_zero
#print axioms density_at_harmonic
end Primitives
end
end LocalComparison.Sources
