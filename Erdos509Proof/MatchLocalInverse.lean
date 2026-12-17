module

public import Erdos509Proof.ColInverse
public import Erdos509Proof.ColLap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

/-- The Jacobian of the map that replaces only the second coordinate is
invertible as soon as its vertical derivative is positive. -/
lemma vertical_derivative_equiv {V : Scalar} {z : Point}
    (hs : ContDiffAt ℝ ∞ V z) (hd : 0 < Dy V z) :
    ∃ A : Point ≃L[ℝ] Point, HasFDerivAt (fun w => (w.1,V w)) (A : Point →L[ℝ] Point) z :=
  let D := fderiv ℝ V z
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hV := diff_of_smooth hs
  have hp : 0 < D (0,1) := hd.trans_eq (Dy_eq hV)
  have hi : L.toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot'.mpr (fun u hu =>
      have hx : u.1 = 0 := congrArg Prod.fst hu
      have hy : D u = 0 := congrArg Prod.snd hu
      have he : u.2 • ((0,1) : Point) = u :=
        Prod.ext (show u.2 * 0 = u.1 from (mul_zero _).trans hx.symm)
          (show u.2 * 1 = u.2 from mul_one _)
      have hm : u.2 * D (0,1) = 0 :=
        (map_smul D u.2 ((0,1) : Point)).symm.trans ((congrArg D he).trans hy)
      Prod.ext hx ((mul_eq_zero.mp hm).resolve_right hp.ne'))
  have ho : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hi))
  ⟨ContinuousLinearEquiv.ofBijective L hi ho, hasFDerivAt_fst.prodMk hV.hasFDerivAt⟩


lemma inverse_vertical_derivative {V τ : Scalar} {z : Point}
    (hs : ContDiffAt ℝ ∞ V z) (hd : 0 < Dy V z)
    (ht : ContDiffAt ℝ ∞ τ (z.1,V z))
    (hi : ∀ᶠ w in 𝓝 z, τ (w.1,V w) = w.2) :
    0 < Dy τ (z.1,V z) :=
  have hl : Continuous (fun t : ℝ => (z.1,t)) := continuous_const.prodMk continuous_id
  have he : (fun t : ℝ => τ (z.1,V (z.1,t))) =ᶠ[𝓝 z.2] id :=
    (hl.tendsto z.2).eventually hi
  have hy : HasDerivAt (fun t : ℝ => τ (z.1,V (z.1,t))) (Dy τ (z.1,V z) * Dy V z) z.2 :=
    HasDerivAt.comp (h := fun t => V (z.1,t)) (h₂ := fun t => τ (z.1,t)) z.2
      (hasDy (diff_of_smooth ht)) (hasDy (diff_of_smooth hs))
  have hprod : Dy τ (z.1,V z) * Dy V z = 1 :=
    hy.unique ((hasDerivAt_id z.2).congr_of_eventuallyEq he)
  pos_of_mul_pos_left (zero_lt_one.trans_eq hprod.symm) hd.le

/-- Global inverse of a vertical change of variables on an open set. The
first coordinate is fixed. The second component of the inverse has positive
vertical derivative, including at points where the old height equals zero. -/
theorem vertical_inverse {V : Scalar} {D : Set Point} (ho : IsOpen D)
    (hs : ∀ z ∈ D, ContDiffAt ℝ ∞ V z)
    (hd : ∀ z ∈ D, 0 < Dy V z)
    (hi : InjOn (fun z => (z.1,V z)) D) :
    ∃ (U : Set Point) (τ : Scalar), IsOpen U ∧
      (∀ z ∈ D, (z.1,V z) ∈ U) ∧ (∀ z ∈ D, τ (z.1,V z) = z.2) ∧
      (∀ w ∈ U, ContDiffAt ℝ ∞ τ w ∧ 0 < Dy τ w) :=
  let F := fun z : Point => (z.1,V z)
  let U := F '' D
  let R := Function.invFunOn F D
  let τ : Scalar := fun w => (R w).2
  have he : ∀ z ∈ D, R (F z) = z := fun _ hz => hi.leftInvOn_invFunOn hz
  have hF : ∀ z ∈ D, ContDiffAt ℝ ∞ F z :=
    fun z hz => contDiffAt_fst.prodMk (hs z hz)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hu : IsOpen U :=
    isOpen_iff_mem_nhds.mpr (fun _ ⟨z,hz,h⟩ =>
      (vertical_derivative_equiv (hs z hz) (hd z hz)).elim (fun _ hA =>
        have hdF := (hF z hz).hasStrictFDerivAt hA hn
        have hm : U ∈ map F (𝓝 z) := image_mem_map (ho.mem_nhds hz)
        h ▸ hdF.map_nhds_eq_of_equiv ▸ hm))
  have hτ : ∀ z ∈ D, τ (F z) = z.2 := fun z hz => congrArg Prod.snd (he z hz)
  ⟨U,τ,hu,fun z hz => ⟨z,hz,rfl⟩,hτ,fun _ ⟨z,hz,h⟩ =>
    (vertical_derivative_equiv (hs z hz) (hd z hz)).elim (fun _ hA =>
      have hdF := (hF z hz).hasStrictFDerivAt hA hn
      have hr : ∀ᶠ w in 𝓝 z, R (F w) = w := (ho.eventually_mem hz).mono he
      have hR : ContDiffAt ℝ ∞ R (F z) :=
        ((hF z hz).to_localInverse hA hn).congr_of_eventuallyEq (hdF.localInverse_unique hr)
      have ht : ContDiffAt ℝ ∞ τ (F z) := hR.snd
      have hp := inverse_vertical_derivative (hs z hz) (hd z hz) ht
        ((ho.eventually_mem hz).mono hτ)
      h ▸ (show ContDiffAt ℝ ∞ τ (F z) ∧ 0 < Dy τ (F z) from ⟨ht,hp⟩))⟩

#print axioms vertical_inverse
end LocalComparison.Smooth
end
