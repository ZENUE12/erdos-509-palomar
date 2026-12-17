module

public import Erdos509Proof.MatchLocalInverse

@[expose] public section


/-!
Squared-height coordinates for actual logarithmic sources. The open domain
extends across t = 0 on the exterior real axis. This avoids dividing by
the original vertical coordinate at its zero.
-/

open MeasureTheory Set Filter CenteredExclusion
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Squared

def segment := Icc (-1:ℝ) 1

def domain := {z : Point | ∀ r ∈ segment, 0 < (z.1-r)^2 + z.2}

def kernel (r : ℝ) : Scalar := fun z => Real.log ((z.1-r)^2 + z.2) / 2

lemma domain_open : IsOpen domain :=
  let W := {w : Point × ℝ | 0 < (w.1.1 - w.2)^2 + w.1.2}
  have hw : IsOpen W := isOpen_lt continuous_const
    (((continuous_fst.fst.sub continuous_snd).pow 2).add continuous_fst.snd)
  isOpen_iff_mem_nhds.mpr (fun z hz =>
    have hs : ({z} : Set Point) ×ˢ segment ⊆ W :=
      fun ⟨w,t⟩ h =>
        have he : w = z := h.1
        show (w,t) ∈ W from he.symm ▸ hz t h.2
    (generalized_tube_lemma isCompact_singleton isCompact_Icc hw hs).elim
      (fun _ he => he.elim (fun _ ⟨hu,_,hz',hv,hk⟩ =>
        mem_of_superset (hu.mem_nhds (hz' (mem_singleton z)))
          (fun w ha t ht => hk (a := (w,t)) ⟨ha,hv ht⟩))))

lemma kernel_family : Family domain segment kernel :=
  fun q h =>
    have hp : 0 < (q.1.1-q.2)^2 + q.1.2 := h.1 q.2 h.2
    (show ContDiffAt ℝ ∞ (fun w : Point × ℝ => kernel w.2 w.1) q from
      (((((contDiffAt_fst.fst.sub contDiffAt_snd).pow 2).add contDiffAt_fst.snd).log
        hp.ne').div_const _)).contDiffWithinAt

lemma domain_mem {z : Point} (hz : z ∉ slit) : (z.1,z.2^2) ∈ domain :=
  fun r hr =>
    have hn : z ≠ (r,0) := fun h => hz (h.symm ▸ (show (r,(0:ℝ)) ∈ slit from ⟨hr,rfl⟩))
    have hp : 0 < (z.1-r)^2 + (z.2-0)^2 := sqrad_pos (sub_ne_zero.mpr hn)
    by simpa only [sub_zero] using hp

lemma kernel_Dy {z : Point} (hz : z ∈ domain) {r : ℝ} (hr : r ∈ segment) :
    0 < Dy (kernel r) z :=
  have hp : 0 < (z.1-r)^2+z.2 := hz r hr
  (div_pos (div_pos zero_lt_one hp) zero_lt_two).trans_eq
    (((((hasDerivAt_id' z.2).const_add ((z.1-r)^2)).log hp.ne').div_const 2).deriv).symm

end LocalComparison.Smooth.Squared


namespace LocalComparison.Sources
open Smooth Smooth.Squared

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] (p : Sources μ ν)

def vSquare : Scalar := fun z => ∫ t, Squared.kernel (p.T t) z ∂ν

omit [IsFiniteMeasure ν] in
lemma vSquare_eq (z : Point) : p.vSquare (z.1,z.2^2) = p.vPt z :=
  integral_congr_ae (Eventually.of_forall (fun t =>
    show Real.log ((z.1-p.T t)^2 + z.2^2) / 2 =
      Real.log ((z.1-p.T t)^2 + (z.2-0)^2) / 2 from by rw [sub_zero]))

omit [IsFiniteMeasure ν] in
lemma square_T : ∀ᵐ t ∂ν, p.T t ∈ Squared.segment :=
  p.bt.mono (fun _ ht => abs_le.mp ht)

lemma vSquare_smooth (z : Point) (hz : z ∈ domain) : ContDiffAt ℝ ∞ p.vSquare z :=
  kernel_family.smooth domain_open isCompact_Icc p.mt p.square_T hz

lemma vSquare_Dy (hm : 0 < ν.real univ) (z : Point) (hz : z ∈ domain) :
    0 < Dy p.vSquare z :=
  have hi := (kernel_family.partial_y domain_open).integrable
    isCompact_Icc p.mt p.square_T hz
  have hp := Kernel.strict_integral hm (integrable_const 0) hi
    (p.square_T.mono (fun _ ht => kernel_Dy hz ht))
  ((integral_zero _ _).symm.trans_lt hp).trans_eq
    (kernel_family.Dy_mix domain_open isCompact_Icc p.mt p.square_T hz).symm

lemma vSquare_mono (hm : 0 < ν.real univ) (x : ℝ) :
    StrictMonoOn (fun t => p.vSquare (x,t)) {t | (x,t) ∈ domain} :=
  fun s hs t ht hst =>
    have h₁ : (x,s) ∈ domain := hs
    have h₂ : (x,t) ∈ domain := ht
    Kernel.strict_integral hm
      (kernel_family.integrable isCompact_Icc p.mt p.square_T h₁)
      (kernel_family.integrable isCompact_Icc p.mt p.square_T h₂)
      (p.square_T.mono (fun b hb =>
        div_lt_div_of_pos_right (Real.log_lt_log (h₁ (p.T b) hb)
          (add_lt_add_right hst _)) zero_lt_two))

lemma vSquare_inj (hm : 0 < ν.real univ) :
    InjOn (fun z => (z.1,p.vSquare z)) domain :=
  fun z hz w hw h =>
    have hfst := congrArg Prod.fst h
    have hx : z.1 = w.1 := hfst
    have he : p.vSquare z = p.vSquare w := congrArg Prod.snd h
    have hw' : (z.1,w.2) ∈ domain := hx.symm ▸ hw
    have he' : p.vSquare (z.1,z.2) = p.vSquare (z.1,w.2) :=
      he.trans (congrArg (fun x => p.vSquare (x,w.2)) hx.symm)
    Prod.ext hx ((p.vSquare_mono hm z.1).injOn (x₁ := z.2) (x₂ := w.2) hz hw' he')


theorem squared_inverse_of_mass (hm : 0 < ν.real univ) : Nonempty p.SquaredInverse :=
  (vertical_inverse domain_open p.vSquare_smooth (p.vSquare_Dy hm)
    (p.vSquare_inj hm)).elim (fun U h =>
    h.elim (fun τ ⟨ho,hu,hi,hs⟩ =>
      have he : ∀ z : Point, (z.1,p.vSquare (z.1,z.2^2)) = (z.1,p.vPt z) :=
        fun z => congrArg (fun u => (z.1,u)) (p.vSquare_eq z)
      ⟨⟨τ,U,ho,
        fun z hz => (he z) ▸ hu _ (domain_mem hz),
        fun z hz => (congrArg τ (he z).symm).trans (hi _ (domain_mem hz)),
        fun z hz => (hs z hz).1, fun z hz => (hs z hz).2⟩⟩))

/-- Chart interface. Only the positive mass and source support are needed
to invert the squared-height coordinate. -/
theorem squared_inverse (_model : p.Model) (hm : 0 < μ.real univ) :
    Nonempty p.SquaredInverse :=
  p.squared_inverse_of_mass (hm.trans_eq p.mass)

#print axioms squared_inverse_of_mass
#print axioms squared_inverse
end LocalComparison.Sources
end
