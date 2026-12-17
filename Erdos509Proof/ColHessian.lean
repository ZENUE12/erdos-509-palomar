module

public import Erdos509Proof.ColTangential

@[expose] public section


/-!
A short interface for the three entries of the Hessian in the cutoff
calculation. Every entry is a genuine coordinate second derivative.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

structure Second (F : Scalar) (z : Point) (X K Y : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ F z
  xx : Dx (Dx F) z = X
  xy : Dy (Dx F) z = K
  yy : Dy (Dy F) z = Y

namespace Second

variable {F G : Scalar} {z : Point} {X K Y P Q R : ℝ}

lemma self (hF : ContDiffAt ℝ ∞ F z) :
    Second F z (Dx (Dx F) z) (Dy (Dx F) z) (Dy (Dy F) z) :=
  ⟨hF,rfl,rfl,rfl⟩

lemma constant (c : ℝ) (z : Point) : Second (fun _ => c) z 0 0 0 :=
  ⟨contDiffAt_const, by simp [Dx], by simp [Dx, Dy], by simp [Dy]⟩

lemma det (h : Second F z X K Y) : negDet F z = K^2 - X*Y :=
  congrArg₂ (· - ·) (congrArg (· ^ 2) h.xy) (congrArg₂ (· * ·) h.xx h.yy)

lemma tangent (h : Second F z X K Y) (p q : ℝ) :
    tangentForm F z p q = 2*K*p*q-X*q^2-Y*p^2 :=
  by rw [tangentForm, h.xx, h.xy, h.yy]

lemma mul (h : Second F z X K Y) (a : ℝ) :
    Second (fun w => a*F w) z (a*X) (a*K) (a*Y) :=
  have hn := diff_near h.smooth
  have hx : Dx (fun w => a*F w) =ᶠ[𝓝 z] (fun w => a*Dx F w) :=
    hn.mono (fun _ hw => Dx_const_mul a hw)
  have hy : Dy (fun w => a*F w) =ᶠ[𝓝 z] (fun w => a*Dy F w) :=
    hn.mono (fun _ hw => Dy_const_mul a hw)
  have hd := diff_of_smooth (smoothAt_Dx h.smooth)
  have he := diff_of_smooth (smoothAt_Dy h.smooth)
  ⟨contDiffAt_const.mul h.smooth,
    (Dx_congr hx).trans ((Dx_const_mul a hd).trans (congrArg (a * ·) h.xx)),
    (Dy_congr hx).trans ((Dy_const_mul a hd).trans (congrArg (a * ·) h.xy)),
    (Dy_congr hy).trans ((Dy_const_mul a he).trans (congrArg (a * ·) h.yy))⟩


lemma add (h : Second F z X K Y) (g : Second G z P Q R) :
    Second (fun w => F w + G w) z (X+P) (K+Q) (Y+R) :=
  have hn := (diff_near h.smooth).and (diff_near g.smooth)
  have hx : Dx (fun w => F w + G w) =ᶠ[𝓝 z] (fun w => Dx F w + Dx G w) :=
    hn.mono (fun _ hw => Dx_add hw.1 hw.2)
  have hy : Dy (fun w => F w + G w) =ᶠ[𝓝 z] (fun w => Dy F w + Dy G w) :=
    hn.mono (fun _ hw => Dy_add hw.1 hw.2)
  have h₁ := diff_of_smooth (smoothAt_Dx h.smooth)
  have h₂ := diff_of_smooth (smoothAt_Dy h.smooth)
  have g₁ := diff_of_smooth (smoothAt_Dx g.smooth)
  have g₂ := diff_of_smooth (smoothAt_Dy g.smooth)
  ⟨h.smooth.add g.smooth,
    (Dx_congr hx).trans ((Dx_add h₁ g₁).trans (congrArg₂ (· + ·) h.xx g.xx)),
    (Dy_congr hx).trans ((Dy_add h₁ g₁).trans (congrArg₂ (· + ·) h.xy g.xy)),
    (Dy_congr hy).trans ((Dy_add h₂ g₂).trans (congrArg₂ (· + ·) h.yy g.yy))⟩

lemma sub (h : Second F z X K Y) (g : Second G z P Q R) :
    Second (fun w => F w - G w) z (X-P) (K-Q) (Y-R) :=
  have hn := (diff_near h.smooth).and (diff_near g.smooth)
  have hx : Dx (fun w => F w - G w) =ᶠ[𝓝 z] (fun w => Dx F w - Dx G w) :=
    hn.mono (fun _ hw => Dx_sub hw.1 hw.2)
  have hy : Dy (fun w => F w - G w) =ᶠ[𝓝 z] (fun w => Dy F w - Dy G w) :=
    hn.mono (fun _ hw => Dy_sub hw.1 hw.2)
  have h₁ := diff_of_smooth (smoothAt_Dx h.smooth)
  have h₂ := diff_of_smooth (smoothAt_Dy h.smooth)
  have g₁ := diff_of_smooth (smoothAt_Dx g.smooth)
  have g₂ := diff_of_smooth (smoothAt_Dy g.smooth)
  ⟨h.smooth.sub g.smooth,
    (Dx_congr hx).trans ((Dx_sub h₁ g₁).trans (congrArg₂ (· - ·) h.xx g.xx)),
    (Dy_congr hx).trans ((Dy_sub h₁ g₁).trans (congrArg₂ (· - ·) h.xy g.xy)),
    (Dy_congr hy).trans ((Dy_sub h₂ g₂).trans (congrArg₂ (· - ·) h.yy g.yy))⟩


lemma scalar {φ : ℝ → ℝ} (h : Second F z X K Y) (hφ : ContDiff ℝ ∞ φ) :
    Second (fun w => φ (F w)) z
      (deriv (deriv φ) (F z) * Dx F z * Dx F z + deriv φ (F z) * X)
      (deriv (deriv φ) (F z) * Dy F z * Dx F z + deriv φ (F z) * K)
      (deriv (deriv φ) (F z) * Dy F z * Dy F z + deriv φ (F z) * Y) :=
  ⟨hφ.contDiffAt.comp z h.smooth,
    by rw [Dxx_scalar hφ h.smooth, h.xx],
    by rw [Dxy_scalar hφ h.smooth, h.xy],
    by rw [Dyy_scalar hφ h.smooth, h.yy]⟩

lemma Dx_affine (m c : ℝ) : Dx (Cut.affine m c) = fun _ => 0 :=
  funext (fun z => deriv_const z.1 (z.2/m+c))

lemma Dy_affine (m c : ℝ) : Dy (Cut.affine m c) = fun _ => 1/m :=
  funext (fun z => (((hasDerivAt_id' z.2).div_const m).add_const c).deriv)

lemma affine (m c : ℝ) (z : Point) : Second (Cut.affine m c) z 0 0 0 :=
  ⟨((contDiff_snd.div_const m).add contDiff_const).contDiffAt,
    by rw [Dx_affine, Dx, deriv_const],
    by rw [Dx_affine, Dy, deriv_const],
    by rw [Dy_affine, Dy, deriv_const]⟩

theorem low_rank_one {a b p q ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ K^2 - X*Y) (ht : 0 ≤ 2*K*p*q-X*q^2-Y*p^2) :
    0 ≤ (ρ*(b*q*p+a*K))^2 - (ρ*(b*p*p+a*X))*(ρ*(b*q*q+a*Y)) :=
  have h := mul_nonneg (sq_nonneg ρ)
    (add_nonneg (mul_nonneg (sq_nonneg a) hd) (mul_nonneg (mul_nonneg ha hb) ht))
  h.trans_eq (by ring)

theorem high_rank_one {a b p q ρ : ℝ} (hr : 0 ≤ ρ) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hd : 0 ≤ K^2 - X*Y) (ht : 0 ≤ 2*K*p*q-X*q^2-Y*p^2) :
    0 ≤ (ρ*K+(b*q*p+a*(-(ρ*K))))^2 -
      (ρ*X+(b*p*p+a*(-(ρ*X))))*(ρ*Y+(b*q*q+a*(-(ρ*Y)))) :=
  have hc := mul_nonneg hr (sub_nonneg.mpr ha)
  have h := add_nonneg (mul_nonneg (sq_nonneg (ρ*(1-a))) hd)
    (mul_nonneg (mul_nonneg hc hb) ht)
  h.trans_eq (by ring)

#print axioms scalar
#print axioms affine
#print axioms low_rank_one
#print axioms high_rank_one

end Second
end LocalComparison.Smooth
end
