module

public import Erdos509Proof.ColCharge

@[expose] public section


/-!
The real-model exterior potential and its lifted profile on the closed unit disk.
-/

open Set Filter MeasureTheory CenteredExclusion
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Joukowsky

variable {γ : Measure ℝ} {ε B : ℝ} {w : Point}

def exterior (γ : Measure ℝ) (ε B : ℝ) : Prop :=
  0 < ε ∧ (∀ᵐ r ∂γ, 1+ε ≤ |r| ∧ |r| ≤ B)

def profile (γ : Measure ℝ) : Scalar :=
  fun z => 2 * sourcePotential γ polePt z

namespace exterior

variable (h : exterior γ ε B)

include h

lemma separated_ae : ∀ᵐ r ∂γ, 1 < |r| :=
  h.2.mono (fun _ hr => (lt_add_of_pos_right _ h.1).trans_le hr.1)

lemma supported : ∀ᵐ r ∂γ, polePt r ∈ outer ε B :=
  h.2.mono (fun _ hr => pole_mem hr)

variable [IsFiniteMeasure γ]

theorem smooth (hw : w ∈ closedUnit) : ContDiffAt ℝ ∞ (profile γ) w :=
  contDiffAt_const.mul (source_smooth (outer_compact ε B) polePt_meas
    h.supported (unit_outside h.1 hw))

theorem harmonic (hw : w ∈ closedUnit) : lap (profile γ) w = 0 :=
  have hs := source_smooth (outer_compact ε B) polePt_meas h.supported (unit_outside h.1 hw)
  have hh := source_harmonic (outer_compact ε B) polePt_meas h.supported (unit_outside h.1 hw)
  (lap_const_mul 2 hs).trans ((congrArg (2 * ·) hh).trans (mul_zero _))

lemma source_int (hw : w ∈ closedUnit) :
    Integrable (fun r => source (polePt r) w) γ :=
  (family_source (disjoint_compl_left (a := outer ε B))).integrable
    (outer_compact ε B) polePt_meas h.supported (unit_outside h.1 hw)

lemma log_pole_int : Integrable (fun r => Real.log (pole r)) γ :=
  (h.source_int (open_closed_unit origin_in_openUnit)).congr
    (Eventually.of_forall pole_zero)


lemma boundary_int {x : ℝ} (hx : |x| ≤ 1) :
    Integrable (fun r => Real.log (x-r)) γ :=
  Kernel.integrable_log (A := 1+B) h.1 (measurable_const.sub measurable_id)
    (h.2.mono (fun r hr =>
      have h1 := Exterior.offset_bound r hx
      have h2 : ε ≤ |r| - 1 := le_sub_iff_add_le'.mpr hr.1
      ⟨(h2.trans h1).trans_eq (abs_sub_comm _ _),
       (abs_sub x r).trans (add_le_add hx hr.2)⟩))

lemma boundary (hw : w ∈ circle) :
    profile γ w = (∫ r, Real.log 2 + Real.log (pole r) ∂γ) +
      ∫ r, Real.log (w.1-r) ∂γ :=
  have hw' : w ∈ closedUnit := (show sqrad w = 1 from hw).le
  have he := integral_congr_ae (h.separated_ae.mono (fun _ hr => pole_log hr hw))
  (integral_const_mul 2 (fun r => source (polePt r) w) (μ := γ)).symm.trans
    (he.trans (integral_add ((integrable_const _).add h.log_pole_int)
      (h.boundary_int (closedUnit_bounds hw').1)))

lemma profile_diff (hw : w ∈ closedUnit) :
    (∫ r, Real.log (factor (reciprocal r) w) ∂γ) = profile γ w - profile γ 0 :=
  have he := integral_congr_ae (h.separated_ae.mono (fun _ hr => factor_log hr hw))
  have h₀ := h.source_int (open_closed_unit origin_in_openUnit)
  he.trans ((integral_sub ((h.source_int hw).const_mul 2) (h₀.const_mul 2)).trans
    (congrArg₂ (· - ·) (integral_const_mul 2 _) (integral_const_mul 2 _)))

#print axioms boundary
#print axioms profile_diff

end exterior
end LocalComparison.Smooth.Joukowsky

end

