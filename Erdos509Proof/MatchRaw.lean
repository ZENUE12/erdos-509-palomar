module

public import Erdos509Proof.MatchHeight
public import Erdos509Proof.ColUncut

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.UncutMap

def argument (τ : Scalar) (a : ℝ) : Scalar := fun z => (z.1-a)^2 + τ z
def focus (τ : Scalar) (a : ℝ) : Scalar := fun z => Real.sqrt (argument τ a z)
def axis (τ : Scalar) : Scalar := fun z => (focus τ 1 z + focus τ (-1) z)/2
def raw (τ : Scalar) : Scalar := fun z => Real.arcosh (axis τ z)

variable {τ : Scalar} {a : ℝ} {z : Point}

lemma argument_smooth (a : ℝ) (hs : ContDiffAt ℝ ∞ τ z) :
    ContDiffAt ℝ ∞ (argument τ a) z :=
  ((contDiffAt_fst.sub contDiffAt_const).pow 2).add hs

lemma focus_smooth (hs : ContDiffAt ℝ ∞ τ z) (ha : 0 < argument τ a z) :
    ContDiffAt ℝ ∞ (focus τ a) z :=
  (argument_smooth _ hs).sqrt ha.ne'

lemma axis_smooth (hs : ContDiffAt ℝ ∞ τ z)
    (hp : 0 < argument τ 1 z) (hm : 0 < argument τ (-1) z) :
    ContDiffAt ℝ ∞ (axis τ) z :=
  ((focus_smooth hs hp).add (focus_smooth hs hm)).div_const _

lemma raw_smooth_near (hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ τ w)
    (hp : 0 < argument τ 1 z) (hm : 0 < argument τ (-1) z) (h : 1 < axis τ z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (raw τ) w :=
  have ht := hs.self_of_nhds
  have h₁ := (argument_smooth 1 ht).continuousAt.tendsto.eventually_const_lt hp
  have h₂ := (argument_smooth (-1) ht).continuousAt.tendsto.eventually_const_lt hm
  have h₃ := (axis_smooth ht hp hm).continuousAt.tendsto.eventually_const_lt h
  (((hs.and h₁).and h₂).and h₃).mono (fun w hw =>
    (Real.contDiffAt_arcosh hw.2).comp w (axis_smooth hw.1.1.1 hw.1.1.2 hw.1.2))

lemma focus_Dy (hs : ContDiffAt ℝ ∞ τ z) (ha : 0 < argument τ a z)
    (ht : 0 < Dy τ z) : 0 < Dy (focus τ a) z :=
  have hd : HasDerivAt (fun y => argument τ a (z.1,y)) (Dy τ z) z.2 :=
    (hasDy (diff_of_smooth hs)).const_add ((z.1-a)^2)
  (div_pos ht (mul_pos zero_lt_two (Real.sqrt_pos_of_pos ha))).trans_eq
    (hd.sqrt ha.ne').deriv.symm

lemma axis_Dy (hs : ContDiffAt ℝ ∞ τ z)
    (hp : 0 < argument τ 1 z) (hm : 0 < argument τ (-1) z)
    (ht : 0 < Dy τ z) : 0 < Dy (axis τ) z :=
  have h₁ := hasDy (diff_of_smooth (focus_smooth hs hp))
  have h₂ := hasDy (diff_of_smooth (focus_smooth hs hm))
  (div_pos (add_pos (focus_Dy hs hp ht) (focus_Dy hs hm ht)) zero_lt_two).trans_eq
    ((h₁.add h₂).div_const 2).deriv.symm

lemma raw_Dy (hs : ContDiffAt ℝ ∞ τ z)
    (hp : 0 < argument τ 1 z) (hm : 0 < argument τ (-1) z)
    (ht : 0 < Dy τ z) (h : 1 < axis τ z) : 0 < Dy (raw τ) z :=
  have hsq : 0 < axis τ z ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ h (by decide))
  have hd := (Real.hasDerivAt_arcosh h).comp z.2 (hasDy (diff_of_smooth (axis_smooth hs hp hm)))
  (mul_pos (inv_pos.mpr (Real.sqrt_pos_of_pos hsq)) (axis_Dy hs hp hm ht)).trans_eq hd.deriv.symm


open Ellipse

lemma argument_positive {s : ℝ} (ht : τ (z.1,s) = z.2^2) (ha : z ≠ (a,0)) :
    0 < argument τ a (z.1,s) :=
  (sq_pos_of_ne_zero (focal_pos ha).ne').trans_eq ((focal_sq a z).trans
    (congrArg ((z.1-a)^2 + ·) ht.symm))

lemma axis_eval {s : ℝ} (ht : τ (z.1,s) = z.2^2) : axis τ (z.1,s) = major z :=
  have he : ∀ a : ℝ, focus τ a (z.1,s) = focal a z :=
    fun a => (congrArg Real.sqrt ((congrArg ((z.1-a)^2 + ·) ht).trans
      (focal_sq a z).symm)).trans (Real.sqrt_sq (focal_nonneg a z))
  congrArg (· / 2) (congrArg₂ (· + ·) (he 1) (he (-1)))

theorem physical_raw {s : ℝ} (hz : z ∉ slit) (ht : τ (z.1,s) = z.2^2)
    (hs : ∀ᶠ w in 𝓝 (z.1,s), ContDiffAt ℝ ∞ τ w)
    (hd : 0 < Dy τ (z.1,s)) :
    raw τ (z.1,s) = green z ∧
      (∀ᶠ w in 𝓝 (z.1,s), ContDiffAt ℝ ∞ (raw τ) w) ∧
      0 < Dy (raw τ) (z.1,s) :=
  have hp := argument_positive (a := 1) ht (fun h => hz (h.symm ▸ slit_pos_one))
  have hm := argument_positive (a := -1) ht (fun h => hz (h.symm ▸ slit_neg_one))
  have ha := axis_eval ht
  have h := (major_strict hz).trans_eq ha.symm
  ⟨congrArg Real.arcosh ha, raw_smooth_near hs hp hm h,
    raw_Dy hs.self_of_nhds hp hm hd h⟩

#print axioms physical_raw
end LocalComparison.Smooth.UncutMap
end
