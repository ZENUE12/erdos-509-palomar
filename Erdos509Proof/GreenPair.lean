module

public import Erdos509Proof.GreenBox
public import Erdos509Proof.ColDeriv

@[expose] public section


/-! Green pairing for C² competitors and the trial, on a fixed box. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

def gradPair (F H : Scalar) (z : Point) := Dx F z * Dx H z + Dy F z * Dy H z
def bulk (F H : Scalar) (z : Point) := gradPair F H z + F z * lap H z
def flux (F H : Scalar) (R : ℝ) :=
  edges (fun z => F z * Dx H z) (fun z => F z * Dy H z) R
def massFlux (H : Scalar) (R : ℝ) := edges (Dx H) (Dy H) R

lemma diff_two_one {F : Scalar} (h : ContDiff ℝ 2 F) : ContDiff ℝ 1 F :=
  h.of_le (by exact one_le_two)

lemma diff_two_x {F : Scalar} (h : ContDiff ℝ 2 F) : ContDiff ℝ 1 (Dx F) :=
  contDiff_Dx h (one_add_one_eq_two (R := ℕ∞ω)).le

lemma diff_two_y {F : Scalar} (h : ContDiff ℝ 2 F) : ContDiff ℝ 1 (Dy F) :=
  contDiff_Dy h (one_add_one_eq_two (R := ℕ∞ω)).le

variable {F H G f g : Scalar} {R : ℝ}

lemma bulk_cont (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 2 H) :
    Continuous (bulk F H) :=
  (((continuous_Dx hF).mul (diff_two_x hH).continuous).add
    ((continuous_Dy hF).mul (diff_two_y hH).continuous)).add
      (hF.continuous.mul (lap_continuous hH))

theorem green_pair (hF : ContDiff ℝ 1 F) (hH : ContDiff ℝ 2 H) (hR : 0 ≤ R) :
    (∫ z in box R, bulk F H z ∂plane) = flux F H R := by
  have hx := diff_two_x hH
  have hy := diff_two_y hH
  refine Eq.trans (integral_congr_ae ?_) (box_divergence (hF.mul hx) (hF.mul hy) hR)
  apply Eventually.of_forall
  intro z
  have hd := hF.differentiable one_ne_zero z
  dsimp only
  rw [Dx_mul hd (hx.differentiable one_ne_zero z), Dy_mul hd (hy.differentiable one_ne_zero z)]
  unfold bulk gradPair lap
  ring

theorem green_mass (hH : ContDiff ℝ 2 H) (hR : 0 ≤ R) :
    (∫ z in box R, lap H z ∂plane) = massFlux H R :=
  box_divergence (diff_two_x hH) (diff_two_y hH) hR

theorem green_swap (hF : ContDiff ℝ 2 F) (hH : ContDiff ℝ 2 H) (hR : 0 ≤ R)
    (he : flux F H R = flux H F R) :
    (∫ z in box R, F z * lap H z ∂plane) = ∫ z in box R, H z * lap F z ∂plane := by
  rw [← green_pair (diff_two_one hF) hH hR, ← green_pair (diff_two_one hH) hF hR] at he
  have hi : Continuous (gradPair F H) :=
    ((diff_two_x hF).continuous.mul (diff_two_x hH).continuous).add
      ((diff_two_y hF).continuous.mul (diff_two_y hH).continuous)
  have hs : gradPair H F = gradPair F H := by
    ext z
    unfold gradPair
    ring
  unfold bulk at he
  rw [hs, integral_add (g := fun z => F z * lap H z) (on_box hi R) (on_box (hF.continuous.mul (lap_continuous hH)) R),
    integral_add (g := fun z => H z * lap F z) (on_box hi R) (on_box (hH.continuous.mul (lap_continuous hF)) R)] at he
  exact add_left_cancel he

lemma bulk_quadratic (f g G : Scalar) (z : Point)
    (hg : 0 ≤ g z * lap g z) (hf : f z * lap G z = 0) :
    2 * bulk f G z - bulk G G z - bulk g g z + G z * lap G z ≤ density f z - density g z := by
  unfold bulk gradPair density
  linarith only [sq_nonneg (Dx f z - Dx G z), sq_nonneg (Dy f z - Dy G z), hg, hf]

theorem green_bound (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) (hG : ContDiff ℝ 2 G)
    (hR : 0 ≤ R) (hs : ∀ z, 0 ≤ g z * lap g z) (hz : ∀ z, f z * lap G z = 0) :
    2 * flux f G R - flux G G R - flux g g R +
      (∫ z in box R, G z * lap G z ∂plane) ≤
        ∫ z in box R, density f z - density g z ∂plane := by
  have h1 := on_box (bulk_cont hf hG) R
  have h2 := on_box (bulk_cont (diff_two_one hG) hG) R
  have h3 := on_box (bulk_cont (diff_two_one hg) hg) R
  have h12 : IntegrableOn (fun z => 2 * bulk f G z - bulk G G z) (box R) plane :=
    (h1.const_mul 2).sub h2
  have h123 : IntegrableOn (fun z => 2 * bulk f G z - bulk G G z - bulk g g z) (box R) plane :=
    h12.sub h3
  have h4 : IntegrableOn (fun z => G z * lap G z) (box R) plane := on_box (hG.continuous.mul (lap_continuous hG)) R
  have h5 := on_box ((density_continuous hf).sub (density_continuous (diff_two_one hg))) R
  rw [← green_pair hf hG hR, ← green_pair (diff_two_one hG) hG hR,
    ← green_pair (diff_two_one hg) hg hR, ← integral_const_mul,
    ← integral_sub (h1.const_mul 2) h2, ← integral_sub h12 h3,
    ← integral_add h123 h4]
  exact integral_mono ((((h1.const_mul 2).sub h2).sub h3).add h4) h5
    (fun z => bulk_quadratic f g G z (hs z) (hz z))

#print axioms green_swap
#print axioms green_bound
end
end LocalComparison.Smooth
