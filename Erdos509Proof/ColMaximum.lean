module

public import Erdos509Proof.ColLap
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section


/-!
A maximum principle in the scalar coordinates of ColData. An elementary
second-derivative argument avoids any distributional hypotheses.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

lemma second_nonpos {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt f a) (h : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 :=
  le_of_not_gt (fun hp =>
    have hl : ∀ᶠ b in 𝓝 a, f a ≤ f b :=
      isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
    have hg : ∀ᶠ b in 𝓝 a, f b ≤ f a := h
    have he : f =ᶠ[𝓝 a] (fun _ => f a) := (hg.and hl).mono (fun _ hb => le_antisymm hb.1 hb.2)
    have hz : deriv (deriv (fun _ : ℝ => f a)) a = 0 := by simp
    hp.ne' (he.deriv.deriv_eq.trans hz))

lemma lap_nonpos_at_max {F : Scalar} {z : Point}
    (hc : ContinuousAt F z) (hm : IsLocalMax F z) : lap F z ≤ 0 :=
  have hx : ContinuousAt (fun x => (x,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have hy : ContinuousAt (fun y => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have h : ∀ᶠ w in 𝓝 z, F w ≤ F z := hm
  have h1 : IsLocalMax (fun x => F (x,z.2)) z.1 := hx.tendsto.eventually h
  have h2 : IsLocalMax (fun y => F (z.1,y)) z.2 := hy.tendsto.eventually h
  add_nonpos (second_nonpos (hc.comp (f := fun x => (x,z.2)) hx) h1)
    (second_nonpos (hc.comp (f := fun y => (z.1,y)) hy) h2)


def closedUnit : Set Point := {z | sqrad z ≤ 1}
def openUnit : Set Point := {z | sqrad z < 1}
def circle : Set Point := {z | sqrad z = 1}

lemma closedUnit_closed : IsClosed closedUnit :=
  isClosed_le smooth_sqrad.continuous continuous_const

lemma closedUnit_bounds {z : Point} (h : z ∈ closedUnit) :
    |z.1| ≤ 1 ∧ |z.2| ≤ 1 :=
  ⟨(sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_right (sq_nonneg z.2)).trans h),
    (sq_le_one_iff_abs_le_one _).mp ((le_add_of_nonneg_left (sq_nonneg z.1)).trans h)⟩

lemma closedUnit_compact : IsCompact closedUnit :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closedUnit_closed
    (fun _ h => ⟨abs_le.mp (closedUnit_bounds h).1, abs_le.mp (closedUnit_bounds h).2⟩)

lemma openUnit_open : IsOpen openUnit :=
  isOpen_lt smooth_sqrad.continuous continuous_const

lemma open_closed_unit : openUnit ⊆ closedUnit :=
  fun z h => (show sqrad z < 1 from h).le

lemma closedUnit_mem {z : Point} (hz : z ∈ openUnit) : closedUnit ∈ 𝓝 z :=
  mem_of_superset (openUnit_open.mem_nhds hz) open_closed_unit

lemma origin_in_openUnit : (0 : Point) ∈ openUnit :=
  by simp [openUnit, sqrad]

lemma circle_compact : IsCompact circle :=
  closedUnit_compact.of_isClosed_subset
    (isClosed_eq smooth_sqrad.continuous continuous_const) (fun _ h => le_of_eq h)


variable {F : Scalar} {c : ℝ}

lemma strict_maximum (hc : ContinuousOn F closedUnit)
    (hΔ : ∀ z ∈ openUnit, 0 < lap F z) (hb : ∀ z ∈ circle, F z ≤ c) :
    ∀ z ∈ closedUnit, F z ≤ c :=
  (closedUnit_compact.exists_isMaxOn ⟨0, open_closed_unit origin_in_openUnit⟩ hc).elim
    (fun w hw =>
      have hw1 : sqrad w ≤ 1 := hw.1
      have hw2 : w ∈ circle := hw1.eq_or_lt.resolve_right (fun hw' =>
        have hn := closedUnit_mem hw'
        (not_le_of_gt (hΔ w hw')) (lap_nonpos_at_max (hc.continuousAt hn)
          (hw.2.isLocalMax hn)))
      fun _ hz => (hw.2 hz).trans (hb w hw2))


theorem subharmonic_maximum (hc : ContinuousOn F closedUnit)
    (hs : ∀ z ∈ openUnit, ContDiffAt ℝ ∞ F z)
    (hΔ : ∀ z ∈ openUnit, 0 ≤ lap F z) (hb : ∀ z ∈ circle, F z ≤ c) :
    ∀ z ∈ closedUnit, F z ≤ c :=
  fun z hz => le_of_not_gt (fun hf =>
    let d := (F z - c) / 2
    let G : Scalar := fun w => F w + d * sqrad w
    have hd : 0 < d := half_pos (sub_pos.mpr hf)
    have hg : ContinuousOn G closedUnit :=
      hc.add (continuousOn_const.mul smooth_sqrad.continuous.continuousOn)
    have hgΔ : ∀ w ∈ openUnit, 0 < lap G w :=
      fun w hw =>
        have he : lap G w = lap F w + d * 4 :=
          (lap_add (hs w hw) (contDiffAt_const.mul smooth_sqrad.contDiffAt)).trans
            (congrArg (fun r => lap F w + r)
              ((lap_const_mul d smooth_sqrad.contDiffAt).trans
                (congrArg (d * ·) (lap_sqrad w))))
        (add_pos_of_nonneg_of_pos (hΔ w hw) (mul_pos hd zero_lt_four)).trans_eq he.symm
    have hgb : ∀ w ∈ circle, G w ≤ c+d :=
      fun w hw => add_le_add (hb w hw) ((congrArg (d * ·) (show sqrad w = 1 from hw)).trans
        (mul_one d)).le
    have hbound := (le_add_of_nonneg_right (mul_nonneg hd.le (sqrad_nonneg z))).trans
      (strict_maximum hg hgΔ hgb z hz)
    have hlarge : c + (F z - c)/2 < F z := by linarith only [hf]
    (not_le_of_gt hlarge) hbound)

theorem harmonic_unique (hc : ContinuousOn F closedUnit)
    (hs : ∀ z ∈ openUnit, ContDiffAt ℝ ∞ F z)
    (hΔ : ∀ z ∈ openUnit, lap F z = 0) (hb : ∀ z ∈ circle, F z = c) :
    ∀ z ∈ closedUnit, F z = c :=
  have h₁ := subharmonic_maximum hc hs (fun z hz => (hΔ z hz).ge)
    (fun z hz => (hb z hz).le)
  have h₂ : ∀ z ∈ closedUnit, (-1 : ℝ)*F z ≤ (-1)*c :=
    subharmonic_maximum (continuousOn_const.mul hc)
      (fun z hz => contDiffAt_const.mul (hs z hz))
      (fun z hz => ((lap_const_mul (-1) (hs z hz)).trans
        ((congrArg ((-1 : ℝ) * ·) (hΔ z hz)).trans (mul_zero _))).ge)
      (fun z hz => (congrArg ((-1 : ℝ) * ·) (hb z hz)).le)
  fun z hz => le_antisymm (h₁ z hz) (by simpa only [neg_one_mul, neg_le_neg_iff] using h₂ z hz)

#print axioms harmonic_unique

end LocalComparison.Smooth

end

