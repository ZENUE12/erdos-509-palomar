module

public import Erdos509Proof.ColChain
public import Erdos509Proof.ColCut
public import Erdos509Proof.ColUncut

@[expose] public section


/-!
Two convex scalar cutoffs for the Green chart. At upper levels the chart
becomes exactly affine in the source potential. These are formulas on
the chart plane, before composition with either physical potential.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

namespace Cut

variable {η : ℝ} (k : Cut η)

def lowMap (ρ : ℝ) (F : Scalar) : Scalar := fun z => ρ * k.ψ (F z)
def ramp (ρ : ℝ) (F : Scalar) : Scalar := fun z => ρ * (F z - k.d)
def affine (m c : ℝ) : Scalar := fun z => z.2 / m + c
def gap (m ρ : ℝ) (F : Scalar) : Scalar :=
  fun z => affine m (Real.log 2 - η) z - k.ramp ρ F z
def highMap (m ρ : ℝ) (F : Scalar) : Scalar :=
  fun z => k.ramp ρ F z + k.ψ (k.gap m ρ F z)

def splice (m ρ T : ℝ) (F R : Scalar) : Scalar :=
  fun z => if R z < η/16 then 0
    else if R z < T + 1/2 then k.lowMap ρ F z else k.highMap m ρ F z

end Cut
end LocalComparison.Smooth

end

