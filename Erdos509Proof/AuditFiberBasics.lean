module

public import Erdos509Proof.Fiber

@[expose] public section


/-! Compactness and continuity for the horizontal thickenings and normalized groups. -/
namespace Erdos509
open Set

theorem sweep_eq_image (K : Set ℂ) (r : ℝ) :
    sweep K r = (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) '' (K ×ˢ Icc (-r) r) :=
  Set.ext (fun _ =>
    ⟨fun h =>
      let ⟨w, hw, t, ht, he⟩ := h
      ⟨(w,t), ⟨hw, ht⟩, he.symm⟩,
     fun h =>
      let ⟨p, hp, he⟩ := h
      ⟨p.1, hp.1, p.2, hp.2, he.symm⟩⟩)

theorem isCompact_sweep {K : Set ℂ} (h : IsCompact K) (r : ℝ) : IsCompact (sweep K r) :=
  (sweep_eq_image K r).symm ▸
    (h.prod isCompact_Icc).image (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))

theorem subset_sweep (K : Set ℂ) {r : ℝ} (hr : 0 < r) : K ⊆ sweep K r :=
  fun z hz => ⟨z, hz, 0, ⟨neg_nonpos.mpr hr.le, hr.le⟩,
    ((congrArg (z + ·) Complex.ofReal_zero).trans (add_zero z)).symm⟩

theorem isConnected_sweep {K : Set ℂ} (h : IsConnected K) {r : ℝ} (hr : 0 < r) :
    IsConnected (sweep K r) :=
  (sweep_eq_image K r).symm ▸
    (h.prod (isConnected_Icc ((neg_nonpos.mpr hr.le).trans hr.le))).image _
      (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd)).continuousOn

theorem isCompact_slab {K : Set ℂ} (h : IsCompact K) (a b : ℝ) : IsCompact (slab K a b) :=
  h.inter_right (isClosed_Icc.preimage Complex.continuous_re)

theorem normZ_eq_div (a b v : ℝ) (z : ℂ) :
    normZ a b v z = (z - (⟨(a+b)/2, v⟩ : ℂ)) / (((b-a)/2 : ℝ) : ℂ) :=
  let x : ℂ := z - (⟨(a+b)/2, v⟩ : ℂ)
  Complex.ext (Complex.div_ofReal_re x ((b-a)/2)).symm (Complex.div_ofReal_im x ((b-a)/2)).symm

theorem continuous_normX (a b : ℝ) : Continuous (normX a b) :=
  (continuous_id.sub continuous_const).div_const _

theorem continuous_normZ (a b v : ℝ) : Continuous (normZ a b v) :=
  let h : Continuous (fun z : ℂ => (z - (⟨(a+b)/2, v⟩ : ℂ)) / (((b-a)/2 : ℝ) : ℂ)) :=
    (continuous_id.sub continuous_const).div_const _
  h.congr (fun z => (normZ_eq_div a b v z).symm)

#print axioms isCompact_sweep
#print axioms subset_sweep
#print axioms isConnected_sweep
#print axioms isCompact_slab
#print axioms continuous_normZ
end Erdos509
