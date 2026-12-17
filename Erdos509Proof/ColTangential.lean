module

public import Erdos509Proof.ColProfiles

@[expose] public section


/-!
Rank-one corrections to the signed Hessian determinant. The sign is
computed from the graph of the inverse levels, using ordinary
differentiation of the inverse identity.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

/-- Minus the Hessian quadratic form on the direction (q,−p). -/
def tangentForm (F : Scalar) (z : Point) (p q : ℝ) :=
  2 * Dy (Dx F) z * p * q - Dx (Dx F) z * q^2 - Dy (Dy F) z * p^2

lemma Dx_snd : Dx Prod.snd = fun _ => 0 :=
  funext (fun z => deriv_const z.1 z.2)

lemma Dy_snd : Dy Prod.snd = fun _ => 1 :=
  funext (fun z => (hasDerivAt_id' z.2).deriv)

structure InverseAt (F G : Scalar) (z : Point) : Prop where
  smooth : ContDiffAt ℝ ∞ F z
  inverse : ContDiffAt ℝ ∞ G (chartPt F z)
  identity : composed G F =ᶠ[𝓝 z] Prod.snd
  pos : 0 < Dy F z

namespace InverseAt

variable {F G : Scalar} {z : Point} (h : InverseAt F G z)

include h

lemma horizontal : Dx G (chartPt F z) + Dy G (chartPt F z) * Dx F z = 0 :=
  (Dx_composed (diff_of_smooth h.inverse) (diff_of_smooth h.smooth)).symm.trans
    ((Dx_congr h.identity).trans (congrFun Dx_snd z))

lemma vertical : Dy G (chartPt F z) * Dy F z = 1 :=
  (Dy_composed (diff_of_smooth h.inverse) (diff_of_smooth h.smooth)).symm.trans
    ((Dy_congr h.identity).trans (congrFun Dy_snd z))

lemma pos_inverse : 0 < Dy G (chartPt F z) :=
  pos_of_mul_pos_left (h.vertical.symm ▸ zero_lt_one) h.pos.le

lemma hxx :
    Dx (Dx G) (chartPt F z) + 2 * Dy (Dx G) (chartPt F z) * Dx F z +
      Dy (Dy G) (chartPt F z) * Dx F z ^ 2 + Dy G (chartPt F z) * Dx (Dx F) z = 0 :=
  have he := h.identity.eventuallyEq_nhds.mono (fun _ ha => Dx_congr ha)
  (Dxx_composed h.inverse h.smooth).symm.trans
    ((Dx_congr he).trans (by rw [Dx_snd, Dx, deriv_const]))


lemma hxy :
    Dy (Dx G) (chartPt F z) * Dy F z +
      Dy (Dy G) (chartPt F z) * Dy F z * Dx F z + Dy G (chartPt F z) * Dy (Dx F) z = 0 :=
  have he := h.identity.eventuallyEq_nhds.mono (fun _ ha => Dx_congr ha)
  (Dxy_composed h.inverse h.smooth).symm.trans
    ((Dy_congr he).trans (by rw [Dx_snd, Dy, deriv_const]))

lemma hyy :
    Dy (Dy G) (chartPt F z) * Dy F z ^ 2 + Dy G (chartPt F z) * Dy (Dy F) z = 0 :=
  have he := h.identity.eventuallyEq_nhds.mono (fun _ ha => Dy_congr ha)
  (Dyy_composed h.inverse h.smooth).symm.trans
    ((Dy_congr he).trans (by rw [Dy_snd, Dy, deriv_const]))

omit h in
private lemma inverse_quad {X K Y A H s t v d : ℝ}
    (h₁ : s + 2*t*A + v*A^2 + d*X = 0)
    (h₂ : t*H + v*H*A + d*K = 0)
    (h₃ : v*H^2 + d*Y = 0) (p q : ℝ) :
    d * (2*K*p*q-X*q^2-Y*p^2) = s*q^2 + 2*t*q*(A*q-H*p) + v*(A*q-H*p)^2 :=
  by linear_combination -q^2*h₁ + 2*p*q*h₂ - p^2*h₃

lemma quad (p q : ℝ) :
    Dy G (chartPt F z) * tangentForm F z p q =
      Dx (Dx G) (chartPt F z) * q ^ 2 +
      2 * Dy (Dx G) (chartPt F z) * q * (Dx F z*q - Dy F z*p) +
      Dy (Dy G) (chartPt F z) * (Dx F z*q - Dy F z*p)^2 :=
  inverse_quad h.hxx h.hxy h.hyy p q


theorem low_tangent (hxx : 0 ≤ Dx (Dx G) (chartPt F z)) :
    0 ≤ tangentForm F z (Dx F z) (Dy F z) :=
  have he : Dy G (chartPt F z) * tangentForm F z (Dx F z) (Dy F z) =
      Dx (Dx G) (chartPt F z) * Dy F z ^ 2 :=
    (h.quad _ _).trans (by rw [mul_comm (Dy F z) (Dx F z), sub_self, mul_zero, zero_pow
      (by decide : 2 ≠ 0), mul_zero, add_zero, add_zero])
  nonneg_of_mul_nonneg_right ((mul_nonneg hxx (sq_nonneg _)).trans_eq he.symm) h.pos_inverse

omit h in
private lemma scaled_quad {m H p q u s t v A L : ℝ}
    (hv : m*q = H*L) (hd : m*(A*q-H*p) = -H*u) :
    m^2 * (s*q^2 + 2*t*q*(A*q-H*p) + v*(A*q-H*p)^2) =
      H^2 * (s*L^2 - 2*t*u*L + v*u^2) :=
  have he : m^2 * (s*q^2 + 2*t*q*(A*q-H*p) + v*(A*q-H*p)^2) =
      s*(m*q)^2 + 2*t*(m*q)*(m*(A*q-H*p)) + v*(m*(A*q-H*p))^2 := by ring
  he.trans (by rw [hv, hd]
               ring)


omit h in
private lemma scaled_components {u d H A m : ℝ} (hu : u+d*A = 0)
    (hd : d*H = 1) (hm : m ≠ 0) (ρ : ℝ) :
    m * (1/m-ρ*H) = H*(d-ρ*m) ∧
      m * (A * (1/m-ρ*H) - H*(-(ρ*A))) = -H*u :=
  have he := mul_div_cancel₀ (1:ℝ) hm
  ⟨by linear_combination he - hd,
    by linear_combination A * he + H * hu - A * hd⟩

theorem high_tangent {m ρ : ℝ} (hm : 0 < m)
    (ht : 0 ≤ Ellipse.tangential G (ρ*m) (chartPt F z)) :
    0 ≤ tangentForm F z (-(ρ*Dx F z)) (1/m-ρ*Dy F z) :=
  have hq := scaled_components h.horizontal h.vertical hm.ne' ρ
  have he : m^2 * (Dy G (chartPt F z) *
      tangentForm F z (-(ρ*Dx F z)) (1/m-ρ*Dy F z)) =
      Dy F z ^ 2 * Ellipse.tangential G (ρ*m) (chartPt F z) :=
    (congrArg (m^2 * ·) (h.quad _ _)).trans (scaled_quad hq.1 hq.2)
  have hp := (mul_nonneg (sq_nonneg _) ht).trans_eq he.symm
  nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero hm.ne')) h.pos_inverse

#print axioms low_tangent
#print axioms high_tangent

end InverseAt
end LocalComparison.Smooth

end

