module

public import Erdos509Proof.Comparison

@[expose] public section


/-!
Interfaces for the local smooth trial and its comparison with an independent
smooth competitor. The model and planar assumptions concern only the source
pair. The trial is a conclusion of the column argument and places no
restriction on the choice of a competitor inside its zero region.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison

namespace Sources

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

/-- Real-source data. The exterior measure is compactly supported at a
positive distance from the normalized interval. -/
structure Model : Prop where
  hT : ∀ x : ℝ, Integrable (fun t => Real.log (x - p.T t)) ν
  cont : Continuous (fun x => p.v x 0)
  exterior : ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ ∃ ε B c : ℝ, 0 < ε ∧
    (∀ᵐ r ∂γ, 1 + ε ≤ |r| ∧ |r| ≤ B) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, p.v x 0 = c - ∫ r, Real.log (x-r) ∂γ

/-- Planar-source data, including the strict potential gap on the compact. -/
structure Planar (S : Set (ℝ × ℝ)) : Prop where
  hm : 0 < μ.real univ
  hw : (∫ t, p.W t ∂μ) = 0
  compact : IsCompact S
  inside : ∀ z ∈ S, |z.1| < 1
  supp : ∀ᵐ t ∂μ, (p.X t, p.W t) ∈ S
  cont : Continuous (fun z : ℝ × ℝ => p.u z.1 z.2)
  gap : ∀ z ∈ S, p.u z.1 z.2 < p.v z.1 0

end Sources

namespace Smooth

abbrev Point := ℝ × ℝ
abbrev Scalar := Point → ℝ

def Dx (F : Scalar) (z : Point) := deriv (fun t => F (t, z.2)) z.1
def Dy (F : Scalar) (z : Point) := deriv (fun t => F (z.1, t)) z.2
def lap (F : Scalar) (z : Point) := Dx (Dx F) z + Dy (Dy F) z
def density (F : Scalar) (z : Point) := Dx F z ^ 2 + Dy F z ^ 2
def box (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
def rad (z : Point) := Real.sqrt (z.1^2 + z.2^2)

def TailValue (F : Scalar) (c : ℝ) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : Point, R ≤ rad z →
    |F z - Real.log (rad z) - c| ≤ C / rad z

def TailGradient (F : Scalar) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : Point, R ≤ rad z →
    |Dx F z - z.1 / rad z ^ 2| ≤ C / rad z ^ 2 ∧
    |Dy F z - z.2 / rad z ^ 2| ≤ C / rad z ^ 2

open Sources

structure Trial (S : Set Point) (c : ℝ) where
  f : Scalar
  g : Scalar
  f_smooth : ContDiff ℝ ∞ f
  g_smooth : ContDiff ℝ ∞ g
  flat : ∃ U : Set Point, IsOpen U ∧ S ⊆ U ∧ ∀ z ∈ U, f z = 0
  sign : ∀ z : Point, 0 ≤ g z * lap g z
  f_value : TailValue f c
  g_value : TailValue g c
  g_grad : TailGradient g
  energy : ∃ L : ℝ, L ≤ 0 ∧ Tendsto
    (fun R : ℝ => ∫ z in box R, density f z - density g z ∂plane) atTop (𝓝 L)

def HasTrials (S : Set Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, Real.log 2 - ε ≤ c ∧ Nonempty (Trial S c)

end Smooth
end LocalComparison

end

