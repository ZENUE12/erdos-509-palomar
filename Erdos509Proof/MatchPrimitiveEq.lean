module

public import Erdos509Proof.MatchPrimitiveBase
public import Erdos509Proof.ColLap

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Action

variable {f : Scalar} {L : ℝ}

def Q (L : ℝ) (f : Scalar) : Scalar := prim L (fun z => Dy f z ^ 2)
def B (L : ℝ) (f : Scalar) : Scalar := prim L (fun z => 2 * Dx f z * Dy f z - Dx (Q L f) z)
def J (L : ℝ) (f : Scalar) : Scalar := fun z => Dx f z ^ 2 - Dx (B L f) z

lemma sQ (L : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Q L f) :=
  smooth_prim L ((smooth_Dy hf).pow 2)

lemma sB (L : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (B L f) :=
  smooth_prim L (((contDiff_const.mul (smooth_Dx hf)).mul (smooth_Dy hf)).sub
    (smooth_Dx (sQ L hf)))

lemma sJ (L : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (J L f) :=
  ((smooth_Dx hf).pow 2).sub (smooth_Dx (sB L hf))

lemma dQ (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (Q L f) z = Dy f z ^ 2 :=
  Dy_prim L ((smooth_Dy hf).continuous.pow 2) z

lemma dB (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (B L f) z = 2 * Dx f z * Dy f z - Dx (Q L f) z :=
  Dy_prim L (((continuous_const.mul (smooth_Dx hf).continuous).mul
    (smooth_Dy hf).continuous).sub (smooth_Dx (sQ L hf)).continuous) z

lemma zero {x s a : ℝ} (hL : L ≤ a) (hs : s ≤ a)
    (hz : ∀ u ≤ a, f =ᶠ[𝓝 (x,u)] (fun _ => 0)) :
    Q L f =ᶠ[𝓝 (x,s)] (fun _ => 0) ∧ B L f =ᶠ[𝓝 (x,s)] (fun _ => 0) ∧
      J L f =ᶠ[𝓝 (x,s)] (fun _ => 0) :=
  have hq : ∀ u ≤ a, Q L f =ᶠ[𝓝 (x,u)] (fun _ => 0) :=
    fun _ hu => prim_zero hL hu (fun _ ht =>
      (Dy_zero_locally (hz _ ht)).mono (fun _ hw => by simp only [hw, sq, mul_zero]))
  have hb : B L f =ᶠ[𝓝 (x,s)] (fun _ => 0) :=
    prim_zero hL hs (fun _ ht => ((Dx_zero_locally (hz _ ht)).and
      (Dx_zero_locally (hq _ ht))).mono (fun _ hw => by simp only [hw.1, hw.2, mul_zero, zero_mul, sub_self]))
  ⟨hq _ hs, hb, ((Dx_zero_locally (hz _ hs)).and
    (Dx_zero_locally hb)).mono (fun w hw =>
      show Dx f w ^ 2 - Dx (B L f) w = 0 from by simp only [hw.1, hw.2, sq, mul_zero, sub_self])⟩


lemma dy_dx_B (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (Dx (B L f)) z =
      (2 * Dx (Dx f) z * Dy f z + 2 * Dx f z * Dy (Dx f) z) - Dx (Dx (Q L f)) z :=
  have h1 := hasDx (diff_of_smooth (smooth_Dx hf).contDiffAt (z := z))
  have h2 := hasDx (diff_of_smooth (smooth_Dy hf).contDiffAt (z := z))
  have h3 := hasDx (diff_of_smooth (smooth_Dx (sQ L hf)).contDiffAt (z := z))
  have h4 := (((h1.const_mul 2).mul h2).sub h3).deriv
  have eq0 : Dy (Dx (B L f)) z = Dx (fun w =>
      2 * Dx f w * Dy f w - Dx (Q L f) w) z :=
    (mixed_comm (sB L hf).contDiffAt).symm.trans (congrArg (fun g => Dx g z)
      (funext (dB L hf)))
  eq0.trans (h4.trans (by rw [mixed_comm hf.contDiffAt]))

lemma dy_J (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (J L f) z = Dx (Dx (Q L f)) z - 2 * Dx (Dx f) z * Dy f z :=
  have h1 := hasDy (diff_of_smooth (smooth_Dx hf).contDiffAt (z := z))
  have h2 := hasDy (diff_of_smooth (smooth_Dx (sB L hf)).contDiffAt (z := z))
  have h3 : Dy (J L f) z =
      2 * Dx f z * Dy (Dx f) z - Dy (Dx (B L f)) z :=
    ((h1.pow 2).sub h2).deriv.trans (by norm_num)
  h3.trans (by linear_combination -(dy_dx_B L hf z))


lemma dy_dx_Q (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (Dx (Q L f)) z = 2 * Dy f z * Dy (Dx f) z :=
  have h1 := hasDx (diff_of_smooth (smooth_Dy hf).contDiffAt (z := z))
  have eq0 : Dy (Dx (Q L f)) z = Dx (fun w => Dy f w ^ 2) z :=
    (mixed_comm (sQ L hf).contDiffAt).symm.trans (congrArg (fun g => Dx g z)
      (funext (dQ L hf)))
  eq0.trans ((h1.pow 2).deriv.trans (by norm_num [mixed_comm_global hf]))

lemma dy_dx_dx_Q (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (Dx (Dx (Q L f))) z = 2 * Dy (Dx f) z ^ 2 + 2 * Dy f z * Dy (Dx (Dx f)) z :=
  have h1 := hasDx (diff_of_smooth (smooth_Dy hf).contDiffAt (z := z))
  have h2 := hasDx (diff_of_smooth (smooth_Dy (smooth_Dx hf)).contDiffAt (z := z))
  have eq0 : Dy (Dx (Dx (Q L f))) z = Dx (fun w => 2 * Dy f w * Dy (Dx f) w) z :=
    (mixed_comm (smooth_Dx (sQ L hf)).contDiffAt).symm.trans (congrArg (fun g => Dx g z)
      (funext (dy_dx_Q L hf)))
  eq0.trans (((h1.const_mul 2).mul h2).deriv.trans
    (by rw [mixed_comm_global hf, mixed_comm_global (smooth_Dx hf), sq, mul_assoc]))

/-- Curvature identity for the true primitives derived from the chart. -/
theorem dy_dy_J (L : ℝ) (hf : ContDiff ℝ ∞ f) (z : Point) :
    Dy (Dy (J L f)) z = 2 * negDet f z :=
  have h1 := hasDy (diff_of_smooth (smooth_Dx (smooth_Dx (sQ L hf))).contDiffAt (z := z))
  have h2 := hasDy (diff_of_smooth (smooth_Dx (smooth_Dx hf)).contDiffAt (z := z))
  have h3 := hasDy (diff_of_smooth (smooth_Dy hf).contDiffAt (z := z))
  have eq0 : Dy (Dy (J L f)) z = Dy (fun w =>
      Dx (Dx (Q L f)) w - 2 * Dx (Dx f) w * Dy f w) z :=
    congrArg (fun g => Dy g z) (funext (dy_J L hf))
  eq0.trans ((h1.sub ((h2.const_mul 2).mul h3)).deriv.trans
    (show _ = 2 * (Dy (Dx f) z ^ 2 - Dx (Dx f) z * Dy (Dy f) z) from
      by linear_combination dy_dx_dx_Q L hf z))

#print axioms zero
#print axioms dy_dy_J
end LocalComparison.Smooth.Action
end
