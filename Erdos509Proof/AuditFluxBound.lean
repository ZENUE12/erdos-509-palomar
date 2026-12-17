module

public import Erdos509Proof.AuditEnergy
public import Erdos509Proof.AuditAffine

@[expose] public section


/-! Paired fluxes. The mass and the horizontal and vertical moments agree.
Thus the B terms are of order r⁻², including the vertical sides. -/
namespace LocalComparison
open Set Filter MeasureTheory Smooth
open scoped Topology ContDiff
noncomputable section

private theorem product_delta {x y u v t P Q A D S L : ℝ}
    (hx : |x| ≤ P*L) (hu : |u-v| ≤ A/S) (hxy : |x-y| ≤ Q/S)
    (hv : |v| ≤ D) (ht : |t| ≤ Q/S) (hl : 1 ≤ L) :
    |x*u - y*v + t| ≤ (P*A + Q*D + Q)*L/S :=
  let e : x*u - y*v + t = x*(u-v) + ((x-y)*v + t) := by ring
  let h₁ : |x*(u-v)| ≤ P*L * (A/S) :=
    (abs_mul ..).trans_le (mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx))
  let h₂ : |(x-y)*v| ≤ (Q/S) * D :=
    (abs_mul ..).trans_le (mul_le_mul hxy hv (abs_nonneg _) ((abs_nonneg _).trans hxy))
  let h₃ : |(x-y)*v+t| ≤ (Q/S) * D + Q/S :=
    (abs_add_le _ _).trans (add_le_add h₂ ht)
  let h₄ := h₃.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h₃) hl)
  (congrArg abs e).trans_le <| (abs_add_le _ _).trans <|
    (add_le_add h₁ h₄).trans_eq (by ring)

private theorem derivative_delta {A m r t x y : ℝ}
    (hm : 0 < m) (hr : 1 ≤ r) (ha : 4*A ≤ r) (ht : |t| ≤ r)
    (hx : |x-m*(t/r^2)| ≤ m*(4*A/r^2))
    (hy : |y-m*(t/r^2)| ≤ m*(4*A/r^2)) :
    |x-y| ≤ 8*m*A/r^2 ∧ |y| ≤ 2*m :=
  let hs := sq_pos_of_pos (zero_lt_one.trans_le hr)
  let h₁ : |x-y| ≤ 8*m*A/r^2 :=
    (abs_sub_le x (m*(t/r^2)) y).trans <|
      (add_le_add hx ((abs_sub_comm _ _).le.trans hy)).trans_eq (by ring)
  let h₂ : |m*(t/r^2)| ≤ m :=
    let hb := (div_le_one hs).mpr (ht.trans (le_self_pow₀ hr (by decide : 2 ≠ 0)))
    let he := mul_le_mul_of_nonneg_left hb hm.le
    by simpa only [abs_mul, abs_div, abs_of_pos hm, abs_of_pos hs, mul_one] using he
  let h₃ : |y-m*(t/r^2)| ≤ m :=
    hy.trans ((mul_le_mul_of_nonneg_left ((div_le_one hs).mpr <|
      ha.trans (le_self_pow₀ hr (by decide : 2 ≠ 0))) hm.le).trans_eq (mul_one _))
  let h₄ := (abs_add_le (y-m*(t/r^2)) (m*(t/r^2))).trans (add_le_add h₃ h₂)
  ⟨h₁, by simpa only [sub_add_cancel, two_mul] using h₄⟩

namespace Smooth

def VanishingFlux (P Q : Scalar) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z, R ≤ rad z →
    |P z| ≤ C*(1 + Real.log (rad z))/rad z^2 ∧
    |Q z| ≤ C*(1 + Real.log (rad z))/rad z^2

end Smooth

namespace Sources.Primitives
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : Sources μ ν} {c : ℝ} {a : p.Chart c} (b : Primitives a)

theorem vanishingFlux {S : Set Point} (hp : p.Planar S) :
    VanishingFlux b.deltaX b.deltaY :=
  let ⟨H, C, _, hc, ht⟩ := b.tail
  let m := μ.real univ
  let A := p.radius
  let hm : 0 < m := hp.hm
  let ha : 0 < A := p.radius_pos
  let R := largeRadius m A H
  let P := C*(1+m)
  let Q := C*(8*A^2*m)
  let D := P*(8*m*A) + Q*(2*m) + Q
  let hd : 0 < D := by positivity
  ⟨R, D, largeRadius_pos _ _ _, hd, fun z hz =>
    let h₁ : 4*A ≤ rad z := (le_max_left _ _).trans hz
    let h₂ : 1 ≤ rad z :=
      (show 1 ≤ 4*p.radius from by linarith only [p.nonneg,
        show p.radius = 1 + p.bound from rfl]).trans h₁
    let hL : 1 ≤ 1 + Real.log (rad z) := le_add_of_nonneg_right (Real.log_nonneg h₂)
    let hu := p.radial_u h₁
    let hv := p.radial_v h₁
    let eu := hu.bounds hm hz
    let ev := hv.bounds hm hz
    let hq := ht z.1 (p.uPt z) (p.vPt z) eu.1.le ev.1.le
    let hD : |p.uPt z - p.vPt z| ≤ 8*A^2*m / rad z^2 :=
      by simpa only [rad_sq] using! p.potential_diff_bound hp.hw (far_bound ha h₁)
    let hQ : C * |p.uPt z - p.vPt z| ≤ Q / rad z^2 :=
      (mul_le_mul_of_nonneg_left hD hc.le).trans_eq (mul_div_assoc ..).symm
    let hP : |composed b.Q p.uPt z| ≤ P * (1 + Real.log (rad z)) :=
      let hle : 1 + p.uPt z ≤ (1+m)*(1 + Real.log (rad z)) :=
        by linarith only [eu.2, hL]
      hq.1.trans ((mul_le_mul_of_nonneg_left hle hc.le).trans_eq (mul_assoc ..).symm)
    let hdx := derivative_delta (x := Dx p.uPt z) (y := Dx p.vPt z) hm h₂ h₁
      (abs_x_le_rad z) (by simpa only [rad_sq] using hu.dx) (by simpa only [rad_sq] using hv.dx)
    let hdy := derivative_delta (x := Dy p.uPt z) (y := Dy p.vPt z) hm h₂ h₁
      (abs_y_le_rad z) (by simpa only [rad_sq] using hu.dy) (by simpa only [rad_sq] using hv.dy)
    let hxy : |composed b.Q p.uPt z - composed b.Q p.vPt z| ≤ Q / rad z^2 :=
      hq.2.1.trans hQ
    let hb : |composed b.B p.uPt z - composed b.B p.vPt z| ≤ Q / rad z^2 :=
      hq.2.2.trans hQ
    let hy0 : |(0:ℝ)| ≤ Q / rad z^2 :=
      abs_zero.le.trans ((abs_nonneg _).trans hb)
    let heq : b.deltaX z =
        composed b.Q p.uPt z * Dx p.uPt z - composed b.Q p.vPt z * Dx p.vPt z +
        (composed b.B p.uPt z - composed b.B p.vPt z) :=
      add_sub_add_comm _ _ _ _
    ⟨(congrArg abs heq).trans_le (product_delta hP hdx.1 hxy hdx.2 hb hL),
      (congrArg abs (add_zero (b.deltaY z)).symm).trans_le
        (product_delta hP hdy.1 hxy hdy.2 hy0 hL)⟩⟩

#print axioms vanishingFlux
end Sources.Primitives
end
end LocalComparison
