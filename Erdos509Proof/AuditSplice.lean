module

public import Erdos509Proof.ColProfiles

@[expose] public section


/-! The splice agrees locally with the correct branch, even when its selector is
exactly at a jump of the defining case distinction. -/
namespace LocalComparison.Smooth.Cut
open Set Filter
open scoped Topology
noncomputable section
variable {η m T ρ : ℝ} (k : Cut η) {F R : Scalar} {z : Point}

theorem splice_zero (hη : 0 < η) (hR : ContinuousAt R z) (hz : R z = 0) :
    k.splice m ρ T F R =ᶠ[𝓝 z] (fun _ => 0) :=
  (hR.tendsto.eventually_lt_const (hz.trans_lt (show (0:ℝ) < η/16 from by positivity))).mono
    (fun _ h => ite_eq_left h)

theorem splice_low (hη : 0 < η) (_hη1 : η ≤ 1) (_hT : 2 < T)
    (hF : ContinuousAt F z) (hR : ContinuousAt R z) (hz : R z = F z) (hl : F z < T+1/2) :
    k.splice m ρ T F R =ᶠ[𝓝 z] k.lowMap ρ F :=
  let h₁ := hR.tendsto.eventually_lt_const (hz.trans_lt hl)
  let h₂ : ∀ᶠ w in 𝓝 z, F w - R w < η/16 :=
    (hF.sub hR).tendsto.eventually_lt_const
      (show F z - R z < η/16 from by linarith only [hη, hz])
  (h₁.and h₂).mono <| fun w hw =>
    (lt_or_ge (R w) (η/16)).elim
      (fun h =>
        let hf : F w ≤ η/8 := by linarith only [hw.2,h]
        by rw [splice, ite_eq_left h, lowMap, k.low _ hf, mul_zero])
      (fun h => by rw [splice, ite_eq_right (not_lt.mpr h), ite_eq_left hw.1])

theorem continuousAt_gap (hF : ContinuousAt F z) : ContinuousAt (k.gap m ρ F) z :=
  ((continuousAt_snd.div_const m).add continuousAt_const).sub
    (continuousAt_const.mul (hF.sub continuousAt_const))

theorem high_affine (hη : 0 < η) (hp : 0 < ρ) (hF : ContinuousAt F z)
    (hg : η ≤ z.2/m + Real.log 2 - η - ρ*F z) :
    k.highMap m ρ F =ᶠ[𝓝 z] affine m (Real.log 2 - η - k.d) :=
  let h₁ : η/4 < k.gap m ρ F z :=
    show η/4 < z.2/m + (Real.log 2-η) - ρ*(F z-k.d) from
      by linarith only [hη, hg, mul_nonneg hp.le k.d_nonneg]
  ((k.continuousAt_gap hF).tendsto.eventually_const_lt h₁).mono <| fun w hw =>
    let he (s t d e : ℝ) : s + ((t + e - s) - d) = t + (e - d) := by ring
    by rw [highMap, k.high _ hw.le, gap, affine, affine, he]

theorem splice_high (hη : 0 < η) (hη1 : η ≤ 1) (hT : 2 < T)
    (_hp : 0 < ρ) (hr : ρ < 1) (hF : ContinuousAt F z) (hR : ContinuousAt R z)
    (hz : R z = F z) (hl : T+1/2 ≤ F z)
    (hg : F z ≤ T+1 → z.2/m + Real.log 2 - η - ρ*F z ≤ -η/2) :
    k.splice m ρ T F R =ᶠ[𝓝 z] k.highMap m ρ F :=
  let h₁ : ∀ᶠ w in 𝓝 z, η/16 < R w :=
    hR.tendsto.eventually_const_lt (by linarith only [hη1,hT,hz,hl])
  let h₂ : ∀ᶠ w in 𝓝 z, η/4 < F w :=
    hF.tendsto.eventually_const_lt (by linarith only [hη1,hT,hl])
  let h₃ : ∀ᶠ w in 𝓝 z, R w < T+1/2 → k.gap m ρ F w ≤ η/8 :=
    (le_or_gt (F z) (T+1)).elim
      (fun h =>
        let h₄ : ρ * k.d ≤ η/4 :=
          (mul_le_of_le_one_left k.d_nonneg hr.le).trans k.d_le
        let h₅ : k.gap m ρ F z < η/8 :=
          show z.2/m + (Real.log 2-η) - ρ*(F z-k.d) < η/8 from
            by linarith only [hη,hg h,h₄]
        ((k.continuousAt_gap hF).tendsto.eventually_lt_const h₅).mono
          (fun _ hw _ => hw.le))
      (fun h => (hR.tendsto.eventually_const_lt
          (show T+1/2 < R z from by linarith only [hz,h])).mono
        (fun _ hw h' => False.elim (not_lt.mpr hw.le h')))
  (h₁.and (h₂.and h₃)).mono <| fun w hw =>
    (lt_or_ge (R w) (T+1/2)).elim
      (fun h => by rw [splice, ite_eq_right (not_lt.mpr hw.1.le), ite_eq_left h,
        lowMap, k.high _ hw.2.1.le, highMap, k.low _ (hw.2.2 h), add_zero, ramp])
      (fun h => by rw [splice, ite_eq_right (not_lt.mpr hw.1.le),
        ite_eq_right (not_lt.mpr h)])

#print axioms splice_high
#print axioms splice_zero
#print axioms splice_low
#print axioms high_affine
end
end LocalComparison.Smooth.Cut
