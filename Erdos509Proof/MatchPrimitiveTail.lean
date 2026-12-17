module

public import Erdos509Proof.MatchPrimitiveEq

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Action

variable {f : Scalar} {H m c : ℝ} {z : Point}

def Exterior (f : Scalar) (H m c : ℝ) : Prop :=
  ∀ x s : ℝ, H ≤ |x| ∨ H ≤ s → f (x,s) = s/m+c

namespace Exterior
variable (e : Exterior f H m c)

lemma near (e : Exterior f H m c) (h : H < |z.1| ∨ H < z.2) :
    f =ᶠ[𝓝 z] (fun w => w.2/m+c) :=
  h.elim
    (fun hx => (continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun w hw => e w.1 w.2 (.inl (le_of_lt hw))))
    (fun hs => (continuous_snd.continuousAt.eventually (lt_mem_nhds hs)).mono
      (fun w hw => e w.1 w.2 (.inr (le_of_lt hw))))

lemma derivs (e : Exterior f H m c) (h : H < |z.1| ∨ H < z.2) :
    Dx f =ᶠ[𝓝 z] (fun _ => 0) ∧ Dy f =ᶠ[𝓝 z] (fun _ => 1/m) :=
  let hn := (e.near h).eventuallyEq_nhds
  ⟨hn.mono (fun w hw => (Dx_congr hw).trans (deriv_const w.1 (w.2 / m + c))),
   hn.mono (fun w hw => (Dy_congr hw).trans
     ((((hasDerivAt_id' w.2).div_const m).add_const c).deriv))⟩

lemma Q_horizontal (e : Exterior f H m c) (L : ℝ) {x : ℝ} (hx : H < |x|) (s : ℝ) :
    Q L f (x,s) = (s-L) * (1/m)^2 :=
  have hd : (fun u => Dy f (x,u)^2) = (fun _ => (1/m)^2) :=
    funext (fun u => congrArg (· ^ 2) (e.derivs (z := (x,u)) (.inl hx)).2.eq_of_nhds)
  (congrArg (fun g : ℝ → ℝ => ∫ u in L..s, g u) hd).trans
    (intervalIntegral.integral_const _)

lemma dx_Q_horizontal (e : Exterior f H m c) (L : ℝ) {x : ℝ} (hx : H < |x|) (s : ℝ) :
    Dx (Q L f) (x,s) = 0 :=
  have hn : Q L f =ᶠ[𝓝 (x,s)] (fun w => (w.2-L) * (1/m)^2) :=
    (continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun w hw => e.Q_horizontal L hw w.2)
  (Dx_congr hn).trans (deriv_const x ((s - L) * (1 / m) ^ 2))


lemma B_horizontal (e : Exterior f H m c) (L : ℝ) {x : ℝ} (hx : H < |x|) (s : ℝ) :
    B L f (x,s) = 0 :=
  have hd : (fun u => 2 * Dx f (x,u) * Dy f (x,u) - Dx (Q L f) (x,u)) =
      (fun _ => (0 : ℝ)) :=
    funext (fun u => by simp only [(e.derivs (z := (x,u)) (.inl hx)).1.eq_of_nhds,
      e.dx_Q_horizontal L hx, mul_zero, zero_mul, sub_self])
  (congrArg (fun g : ℝ → ℝ => ∫ u in L..s, g u) hd).trans
    (by simp only [intervalIntegral.integral_const, smul_zero])

lemma horizontal (e : Exterior f H m c) (L : ℝ) (hx : H < |z.1|) :
    B L f =ᶠ[𝓝 z] (fun _ => 0) ∧ J L f =ᶠ[𝓝 z] (fun _ => 0) :=
  have hb : B L f =ᶠ[𝓝 z] (fun _ => 0) :=
    (continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun w hw => e.B_horizontal L hw w.2)
  ⟨hb, ((e.derivs (.inl hx)).1.and (Dx_zero_locally hb)).mono (fun w hw =>
    show Dx f w ^ 2 - Dx (B L f) w = 0 from by simp only [hw.1, hw.2, sq, mul_zero, sub_self])⟩

lemma vertical (e : Exterior f H m c) (L : ℝ) (hf : ContDiff ℝ ∞ f) (hs : H < z.2) :
    Dy (Q L f) z = (1/m)^2 ∧ Dy (Dy (B L f)) z = 0 ∧ Dy (Dy (J L f)) z = 0 :=
  have hd := e.derivs (z := z) (.inr hs)
  have hb : Dy (B L f) =ᶠ[𝓝 z] (fun w => -Dx (Q L f) w) :=
    hd.1.mono (fun w hw => (dB L hf w).trans (by simp only [hw, mul_zero, zero_mul, zero_sub]))
  have hdq : Dy (Dx (Q L f)) z = 0 :=
    (dy_dx_Q L hf z).trans (by rw [Dy_zero hd.1, mul_zero])
  have hdb : Dy (Dy (B L f)) z = 0 :=
    (Dy_congr hb).trans (((hasDy (diff_of_smooth (smooth_Dx (sQ L hf)).contDiffAt
      (z := z))).neg.deriv).trans ((congrArg Neg.neg hdq).trans neg_zero))
  have hdj : Dy (Dy (J L f)) z = 0 :=
    (dy_dy_J L hf z).trans
      (by simp only [negDet, Dy_zero hd.1, Dx_zero hd.1, sq, zero_mul, sub_self, mul_zero])
  ⟨(dQ L hf z).trans (congrArg (· ^ 2) hd.2.eq_of_nhds), hdb, hdj⟩


end Exterior

def SlopeBound (H C : ℝ) (f : Scalar) : Prop :=
  ∀ x s t : ℝ, H ≤ s → H ≤ t → |f (x,s) - f (x,t)| ≤ C * |s-t|

lemma SlopeBound.mono {C D : ℝ} (h : SlopeBound H C f) (hle : C ≤ D) :
    SlopeBound H D f :=
  fun x s t hs ht => (h x s t hs ht).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

lemma slope_bound {g : Scalar} (hH : 0 < H) (hg : ContDiff ℝ ∞ g)
    (hh : ∀ x : ℝ, H < |x| → Dy g (x,H+1) = 0)
    (hv : ∀ x s : ℝ, H < s → Dy (Dy g) (x,s) = 0) :
    ∃ C : ℝ, 0 < C ∧ SlopeBound (H+1) C g :=
  have hc : Continuous (fun x : ℝ => Dy g (x,H+1)) :=
    (smooth_Dy hg).continuous.comp (continuous_id.prodMk continuous_const)
  (bound_horizontal hH hc hh).elim (fun C ⟨hp, hb⟩ =>
    ⟨C, hp, fun x _ _ hs ht =>
      have h := sub_eq_of_Dy_Dy hg (x := x)
        (fun y hy => hv x y (lt_of_lt_of_le (lt_add_one H) hy)) hs ht
      (congrArg abs h).le.trans ((abs_mul _ _).le.trans ((mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))))⟩)

namespace Exterior

lemma Q_slope (e : Exterior f H m c) (L : ℝ) (hf : ContDiff ℝ ∞ f) :
    SlopeBound (H+1) |(1/m)^2| (Q L f) :=
  fun x _ _ hs ht =>
    have h := sub_eq_Dy (sQ L hf) (x := x)
      (fun y hy => (e.vertical L hf (z := (x,y)) (lt_of_lt_of_le (lt_add_one H) hy)).1) hs ht
    ((congrArg abs h).trans ((abs_mul _ _).trans (mul_comm _ _))).le

lemma B_slope (e : Exterior f H m c) (L : ℝ) (hf : ContDiff ℝ ∞ f) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ SlopeBound (H+1) C (B L f) :=
  slope_bound hH (sB L hf)
    (fun x hx => Dy_zero (e.horizontal L (z := (x,H+1)) hx).1)
    (fun x s hs => (e.vertical L hf (z := (x,s)) hs).2.1)

lemma J_slope (e : Exterior f H m c) (L : ℝ) (hf : ContDiff ℝ ∞ f) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ SlopeBound (H+1) C (J L f) :=
  slope_bound hH (sJ L hf)
    (fun x hx => Dy_zero (e.horizontal L (z := (x,H+1)) hx).2)
    (fun x s hs => (e.vertical L hf (z := (x,s)) hs).2.2)


lemma tail (e : Exterior f H m c) (L : ℝ) (hf : ContDiff ℝ ∞ f) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x s t : ℝ, H+1 ≤ s → H+1 ≤ t →
      |Q L f (x,s)| ≤ C * (1+s) ∧
      |Q L f (x,s) - Q L f (x,t)| ≤ C * |s-t| ∧
      |B L f (x,s) - B L f (x,t)| ≤ C * |s-t| :=
  have hc : Continuous (fun x : ℝ => Q L f (x,H+1)) :=
    (sQ L hf).continuous.comp (continuous_id.prodMk continuous_const)
  (bound_horizontal hH hc (fun x hx => e.Q_horizontal L hx (H+1))).elim (fun D ⟨hd,hb⟩ =>
    (e.B_slope L hf hH).elim (fun E ⟨_,he⟩ =>
      let C := max (max D E) |(1/m)^2|
      have hdc : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hec : E ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have hpc := hd.trans_le hdc
      have hq : SlopeBound (H+1) C (Q L f) := (e.Q_slope L hf).mono (le_max_right _ _)
      ⟨C,hpc,fun x s t hs ht =>
        have h₀ := (hH.trans (lt_add_one H)).le
        have h₁ : |s-(H+1)| ≤ s :=
          (abs_of_nonneg (sub_nonneg.mpr hs)).le.trans (sub_le_self _ h₀)
        have h₂ : |Q L f (x,s)| - |Q L f (x,H+1)| ≤ C * s :=
          (abs_sub_abs_le_abs_sub _ _).trans ((hq x s (H+1) hs le_rfl).trans
            (mul_le_mul_of_nonneg_left h₁ hpc.le))
        ⟨by linarith only [h₂, (hb x).trans hdc], hq x s t hs ht, (he.mono hec) x s t hs ht⟩⟩))

#print axioms tail
#print axioms horizontal
#print axioms J_slope
end Exterior
end LocalComparison.Smooth.Action
end
