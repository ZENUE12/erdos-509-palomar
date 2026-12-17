module

public import Erdos509Proof.Obstacle

@[expose] public section


/-!
# Convex order from hinge tests

A spline is built by appending at each knot a hinge with nonnegative coefficient.
Each new coefficient is the difference between adjacent secant slopes. A direct
recursion produces a uniform approximation on the closed interval, including its
endpoints, without differentiating the convex function.
-/

namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped Classical
noncomputable section

inductive HingeSpline : (ℝ → ℝ) → Prop
  | line (v m r : ℝ) : HingeSpline (fun t => v + m * (t - r))
  | extend {f : ℝ → ℝ} (hf : HingeSpline f) (r m : ℝ) (hm : 0 ≤ m) :
      HingeSpline (fun t => f t + m * hinge (t - r))

namespace HingeSpline

variable {a b c r s ε : ℝ} {f g : ℝ → ℝ}

lemma continuous (h : HingeSpline f) : Continuous f :=
  HingeSpline.rec (motive := fun g _ => Continuous g)
    (fun _ _ _ => continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const)))
    (fun _ _ _ _ ih => ih.add
      (continuous_const.mul (hinge_continuous.comp (continuous_id.sub continuous_const)))) h

private def sec (g : ℝ → ℝ) (s t : ℝ) := (g t - g s) / (t - s)

private lemma on_segment {x : ℝ} (hr : r < s) (hx : x ∈ Icc r s)
    (hl : |g r - g x| ≤ ε) (hu : |g s - g x| ≤ ε) :
    |g s + sec g r s * (x - s) - g x| ≤ ε :=
  let m := sec g r s
  let F := fun y => g s + m * (y - s) - g x
  let h₁ : F r = g r - g x :=
    let h : m * (r - s) = -(g s - g r) :=
      (congrArg (m * ·) (neg_sub s r).symm).trans
        ((mul_neg _ _).trans (congrArg Neg.neg (div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne'))))
    congrArg (· - g x) ((congrArg (g s + ·) h).trans (sub_sub_cancel _ _))
  let h₂ : F s = g s - g x :=
    congrArg (· - g x) ((congrArg (g s + ·)
      ((congrArg (m * ·) (sub_self s)).trans (mul_zero _))).trans (add_zero _))
  let ha : -ε ≤ F r ∧ F r ≤ ε := h₁.symm ▸ abs_le.mp hl
  let hb : -ε ≤ F s ∧ F s ≤ ε := h₂.symm ▸ abs_le.mp hu
  show |F x| ≤ ε from
    if hm : 0 ≤ m then
      let hf : Monotone F := fun _ _ h => sub_le_sub_right
        (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h s) hm) (g s)) (g x)
      abs_le.mpr ⟨ha.1.trans (hf hx.1), (hf hx.2).trans hb.2⟩
    else
      let hf : Antitone F := fun _ _ h => sub_le_sub_right
        (add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right h s)
          (le_of_not_ge hm)) (g s)) (g x)
      abs_le.mpr ⟨hb.1.trans (hf hx.2), (hf hx.1).trans ha.2⟩

private def ApproxTail (g : ℝ → ℝ) (a s ε : ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (r : ℝ), HingeSpline f ∧ r ∈ Ico a s ∧
    (∀ x, s ≤ x → f x = g s + sec g r s * (x - s)) ∧
    ∀ x ∈ Icc a s, |f x - g x| ≤ ε

private lemma segment_bound {δ : ℝ}
    (hu : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, dist y z < δ → dist (g y) (g z) < ε)
    (ha : a ≤ r) (hb : s ≤ b) (hr : r < s) (hd : s-r < δ)
    (x : ℝ) (hx : x ∈ Icc r s) : |g s + sec g r s * (x - s) - g x| ≤ ε :=
  let h₁ : dist r x < δ :=
    (dist_comm _ _).trans_lt ((Real.dist_eq _ _).trans_lt
      ((abs_of_nonneg (sub_nonneg.mpr hx.1)).trans_lt ((sub_le_sub_right hx.2 _).trans_lt hd)))
  let h₂ : dist s x < δ :=
    (Real.dist_eq _ _).trans_lt ((abs_of_nonneg (sub_nonneg.mpr hx.2)).trans_lt
      ((sub_le_sub_left hx.1 _).trans_lt hd))
  let hmem : x ∈ Icc a b := ⟨ha.trans hx.1, hx.2.trans hb⟩
  on_segment hr hx
    ((Real.dist_eq _ _).symm.trans_le (hu r ⟨ha, hr.le.trans hb⟩ x hmem h₁).le)
    ((Real.dist_eq _ _).symm.trans_le (hu s ⟨ha.trans hr.le, hb⟩ x hmem h₂).le)

private lemma append_tail {y : ℝ} (hac : a < y) (hy : y < c) (hb : c ≤ b)
    (hg : ConvexOn ℝ (Icc a b) g) (ht : ApproxTail g a y ε)
    (he : ∀ x ∈ Icc y c, |g c + sec g y c * (x - c) - g x| ≤ ε) :
    ApproxTail g a c ε :=
  let ⟨f,r,hf,hr,hfr,hfε⟩ := ht
  let m := sec g y c - sec g r y
  let hp : 0 ≤ m := sub_nonneg.mpr (hg.slope_mono_adjacent
    ⟨hr.1, (hr.2.trans hy).le.trans hb⟩ ⟨(hac.trans hy).le,hb⟩ hr.2 hy)
  let F := fun t => f t + m * hinge (t-y)
  let hleft (x : ℝ) (hx : x ≤ y) : F x = f x :=
    let hz : hinge (x-y) = 0 := max_eq_right (sub_nonpos.mpr hx)
    (congrArg (f x + ·) ((congrArg (m * ·) hz).trans (mul_zero _))).trans (add_zero _)
  let hright (x : ℝ) (hx : y ≤ x) : F x = g c + sec g y c * (x-c) :=
    let hz : hinge (x-y) = x-y := max_eq_left (sub_nonneg.mpr hx)
    let hm : sec g y c * (c-y) = g c - g y := div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')
    (congrArg₂ (· + ·) (hfr x hx) (congrArg (m * ·) hz)).trans
      (show g y + sec g r y * (x-y) + (sec g y c - sec g r y) * (x-y) =
          g c + sec g y c * (x-c) from by linear_combination hm)
  ⟨F, y, hf.extend y m hp, ⟨hac.le,hy⟩, fun x hx => hright x (hy.le.trans hx),
    fun x hx => (le_total x y).elim
      (fun h => (congrArg (fun t => |t - g x|) (hleft x h)).trans_le (hfε x ⟨hx.1,h⟩))
      (fun h => (congrArg (fun t => |t - g x|) (hright x h)).trans_le (he x ⟨h,hx.2⟩))⟩

/-- Uniform approximation of a continuous convex function by affine functions
with finitely many added nonnegative hinges. -/
theorem approximate (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hg : ConvexOn ℝ (Icc a b) g) (hε : 0 < ε) :
    ∃ f, HingeSpline f ∧ ∀ x ∈ Icc a b, |f x - g x| ≤ ε :=
  let ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  let d := δ / 2
  let hd : 0 < d := half_pos hδ
  let hs : d < δ := half_lt_self hδ
  let P := fun n : ℕ => ∀ c, a < c → c ≤ b → c-a ≤ (n:ℝ)*d → ApproxTail g a c ε
  let h₀ : P 0 := fun _ hac _ h =>
    let he : ((0:ℕ):ℝ)*d = 0 := (congrArg (· * d) Nat.cast_zero).trans (zero_mul d)
    False.elim ((sub_pos.mpr hac).not_ge (h.trans_eq he))
  let hsucc (n : ℕ) (ih : P n) : P (n+1) := fun c hac hb h =>
    if he : c-a ≤ d then
      ⟨_, a, line (g c) (sec g a c) c, ⟨le_rfl, hac⟩, fun _ _ => rfl,
        segment_bound hu le_rfl hb hac (he.trans_lt hs)⟩
    else
      let hy : a < c-d := lt_sub_comm.mp (lt_of_not_ge he)
      let hyc : c-d < c := sub_lt_self _ hd
      let hlen : c-d-a ≤ (n:ℝ)*d :=
        let hstep : ((n+1:ℕ):ℝ)*d = (n:ℝ)*d + d :=
          (congrArg (· * d) (Nat.cast_succ n)).trans
            ((add_mul (n:ℝ) 1 d).trans (congrArg ((n:ℝ)*d + ·) (one_mul d)))
        (sub_right_comm c d a).trans_le (sub_le_iff_le_add.mpr (h.trans_eq hstep))
      append_tail hy hyc hb hg (ih _ hy (hyc.le.trans hb) hlen)
        (segment_bound hu hy.le hb hyc ((sub_sub_cancel c d).trans_lt hs))
  let ⟨n, hn⟩ := exists_nat_gt ((b-a) / d)
  let ⟨f,_,hf,_,_,h⟩ := Nat.rec (motive := P) h₀ hsucc n b hab le_rfl
    ((div_lt_iff₀ hd).mp hn).le
  ⟨f,hf,h⟩

variable {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]

private lemma line_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (v m r : ℝ) :
    (∫ t in Icc a b, v + m * (t-r) ∂μ) =
      μ.real (Icc a b) * v + m * ((∫ t in Icc a b, t ∂μ) - μ.real (Icc a b) * r) :=
  let hi : Integrable (fun t : ℝ => t) (μ.restrict (Icc a b)) :=
    continuous_id'.continuousOn.integrableOn_Icc
  let hj := hi.sub (integrable_const r)
  (integral_add (integrable_const v) (hj.const_mul m)).trans
    (congrArg₂ (· + ·) (setIntegral_const v)
      ((integral_const_mul _ _).trans
        (congrArg (m * ·) ((integral_sub hi (integrable_const r)).trans
          (congrArg ((∫ t in Icc a b, t ∂μ) - ·) (setIntegral_const r))))))

private lemma extend_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : HingeSpline f)
    (m r : ℝ) :
    (∫ t in Icc a b, f t + m * hinge (t-r) ∂μ) =
      (∫ t in Icc a b, f t ∂μ) + m * mix (μ.restrict (Icc a b)) hinge r :=
  let hi : Integrable (fun t => hinge (t-r)) (μ.restrict (Icc a b)) :=
    (hinge_continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_Icc
  (integral_add hf.continuous.continuousOn.integrableOn_Icc.integrable (hi.const_mul m)).trans
    (congrArg ((∫ t in Icc a b, f t ∂μ) + ·) (integral_const_mul _ _))

theorem integral_le (hf : HingeSpline f) (hm : ν (Icc a b) = σ (Icc a b))
    (he : (∫ t in Icc a b, t ∂ν) = ∫ t in Icc a b, t ∂σ)
    (hh : ∀ x, mix (ν.restrict (Icc a b)) hinge x ≤ mix (σ.restrict (Icc a b)) hinge x) :
    (∫ t in Icc a b, f t ∂ν) ≤ ∫ t in Icc a b, f t ∂σ :=
  let hm' : ν.real (Icc a b) = σ.real (Icc a b) := congrArg ENNReal.toReal hm
  HingeSpline.rec (motive := fun g _ =>
    (∫ t in Icc a b, g t ∂ν) ≤ ∫ t in Icc a b, g t ∂σ)
    (fun v m r =>
      (line_integral ν v m r).trans_le <|
        (congrArg₂ (fun h z => h * v + m * (z - h * r)) hm' he).trans
          (line_integral σ v m r).symm |>.le)
    (fun hf' r m hm ih => (extend_integral ν hf' m r).trans_le
      ((add_le_add ih (mul_le_mul_of_nonneg_left (hh r) hm)).trans_eq
        (extend_integral σ hf' m r).symm)) hf

end HingeSpline

/-- Hinge domination suffices for all continuous convex tests on the actual
closed interval. No conditions on the tests outside that interval are required. -/
theorem convex_of_hinge {a b : ℝ} {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hab : a < b) (hm : ν (Icc a b) = σ (Icc a b))
    (he : (∫ t in Icc a b, t ∂ν) = ∫ t in Icc a b, t ∂σ)
    (hh : ∀ x, mix (ν.restrict (Icc a b)) hinge x ≤ mix (σ.restrict (Icc a b)) hinge x)
    (g : ℝ → ℝ) (hc : ContinuousOn g (Icc a b)) (hg : ConvexOn ℝ (Icc a b) g) :
    (∫ t in Icc a b, g t ∂ν) ≤ ∫ t in Icc a b, g t ∂σ :=
  let C := ν.real (Icc a b) + σ.real (Icc a b)
  let err (δ : ℝ) (hδ : 0 < δ) :
      (∫ t in Icc a b, g t ∂ν) - (∫ t in Icc a b, g t ∂σ) ≤ δ * C :=
    let ⟨f,hf,h⟩ := HingeSpline.approximate hab hc hg hδ
    let est (μ : Measure ℝ) [IsFiniteMeasure μ] :
        |(∫ t in Icc a b, f t ∂μ) - (∫ t in Icc a b, g t ∂μ)| ≤ δ * μ.real (Icc a b) :=
      let hi := integral_sub
        (hf.continuous.continuousOn.integrableOn_Icc (μ := μ) (a := a) (b := b)).integrable
        hc.integrableOn_Icc.integrable
      (congrArg abs hi.symm).trans_le ((Real.norm_eq_abs _).symm.trans_le
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (Icc a b))
          (fun t ht => (Real.norm_eq_abs _).trans_le (h t ht))))
    show _ ≤ δ * (ν.real (Icc a b) + σ.real (Icc a b)) from by
      linarith only [(abs_le.mp (est ν)).1, (abs_le.mp (est σ)).2, hf.integral_le hm he hh]
  let ht : Tendsto (fun δ => δ * C) (𝓝[>] (0:ℝ)) (𝓝 (0 * C)) :=
    (continuous_id'.mul continuous_const).continuousWithinAt
  sub_nonpos.mp ((ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin err)).trans_eq
    (zero_mul C))

#print axioms HingeSpline.approximate
#print axioms convex_of_hinge

end
end CoveringObstacle.Exact
