module

public import Erdos509Proof.ColFocus

@[expose] public section


/-! The bounded-height portion of the physical chart has bounded
horizontal and potential coordinates. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace LocalComparison.Sources
open Smooth Ellipse

private lemma green_box {z : Point} {M : ℝ} (hz : green z ≤ M) :
    z ∈ box (Real.cosh M) := by
  have ha : major z ≤ Real.cosh M := by
    rw [← cosh_green, Real.cosh_le_cosh, abs_of_nonneg (green_nonneg z)]
    exact hz.trans (le_abs_self _)
  have hy (a : ℝ) : |z.2| ≤ focal a z := by
    have h : |z.2-0| ≤ focal a z := abs_y_le_rad (z-(a,0))
    rwa [sub_zero] at h
  have hb : |z.2| ≤ major z := by
    linarith only [hy 1, hy (-1), focal_sum z]
  exact ⟨abs_le.mp ((major_ge_abs z).trans ha),abs_le.mp (hb.trans ha)⟩

theorem green_tail {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] (p : Sources μ ν) (h : p.Model)
    (hm : 0 < μ.real univ) (M : ℝ) :
    ∃ H : ℝ, 1 < H ∧ ∀ x s : ℝ, (|x| ≤ 1 ∨ p.v x 0 ≤ s) → (H ≤ |x| ∨ H ≤ s) →
      ∃ z : Point, z ∉ slit ∧ (x,s) = (z.1,p.vPt z) ∧ M ≤ green z := by
  let N := max M 1
  have hc : IsCompact (box (Real.cosh N)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.bddAbove_image (p.v_continuous h hm).continuousOn
  obtain ⟨H,hH⟩ := exists_gt (max 1 (max B (Real.cosh N)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hH
  obtain ⟨hb,hc'⟩ := max_lt_iff.mp h2
  have he (z : Point) (hz : green z ≤ N) : |z.1| < H ∧ p.vPt z < H :=
    ⟨lt_of_le_of_lt (abs_le.mpr (green_box hz).1) hc',
      lt_of_le_of_lt (hB (mem_image_of_mem _ (green_box hz))) hb⟩
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  have hi (z : Point) (hz : z ∈ slit) := he z ((green_slit hz).trans_le hN.le)
  refine ⟨H,h1,?_⟩
  intro x s hx ht
  have hs : p.v x 0 ≤ s := by
    rcases hx with hx | hx
    · have h0 := hi (x,0) (slit_iff.mpr ⟨hx,rfl⟩)
      exact h0.2.le.trans (ht.resolve_left h0.1.not_ge)
    · exact hx
  obtain ⟨y,⟨_,hy⟩,_⟩ := p.v_level h hm hs
  have ho : N < green (x,y) := by
    by_contra! h'
    have hb' := he (x,y) h'
    exact hb'.2.not_ge ((ht.resolve_left hb'.1.not_ge).trans_eq hy.symm)
  refine ⟨(x,y),?_,Prod.ext rfl hy.symm,(le_max_left _ _).trans ho.le⟩
  exact fun hz => (hN.trans ho).ne' (green_slit hz)

#print axioms green_tail
end LocalComparison.Sources
end
