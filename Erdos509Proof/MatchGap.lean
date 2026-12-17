module

public import Erdos509Proof.MatchConvex
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


namespace CoveringObstacle.Exact
open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Information recovered from coincidence in the gaps

We use local tent tests instead of differentiating measures, followed by
two evaluations in each open gap to identify both coefficients of the affine
tail. These arguments allow atoms at the endpoints of the closed intervals.
-/

variable {P : Set ℝ} {M l r a b c x y : ℝ}
variable {μ ν σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

theorem supported_of_gap_coincidence (hc : IsClosed P) (hv : ∀ᵐ t ∂ν, t ∈ P)
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (he : ∀ x ∉ P, mix ν hinge x = mix σ hinge x) : ∀ᵐ t ∂σ, t ∈ P :=
  let hs : ∀ᵐ t ∂σ, t ∈ σ.support := Measure.support_mem_ae
  hs.mono fun x hx => by_contra fun hn =>
    let ⟨d,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.isOpen_compl.mem_nhds hn)
    let hp : x+d ∉ P :=
      hb (Metric.mem_closedBall.mpr ((Real.dist_eq _ _).trans_le
        ((congrArg abs (add_sub_cancel_left x d)).trans (abs_of_pos hd)).le))
    let hm : x-d ∉ P :=
      hb (Metric.mem_closedBall.mpr ((Real.dist_eq _ _).trans_le
        ((congrArg abs (sub_sub_cancel_left x d)).trans ((abs_neg _).trans (abs_of_pos hd))).le))
    let hz : mix ν (tent d) x = 0 :=
      let ha : (fun t => tent d (t-x)) =ᵐ[ν] (fun _ => (0:ℝ)) :=
        hv.mono fun t ht =>
          let hdist : d < |t-x| := lt_of_not_ge fun h =>
            hb (Metric.mem_closedBall.mpr ((Real.dist_eq _ _).trans_le h)) ht
          max_eq_right (sub_nonpos.mpr ((abs_of_pos hd).trans_le hdist.le))
      (integral_congr_ae ha).trans (integral_zero _ _)
    let hi : mix σ (tent d) x = 0 :=
      let hsnd : second d (mix ν hinge) x = second d (mix σ hinge) x :=
        congrArg₂ (· - ·) (congrArg₂ (· + ·) (he _ hp) (he _ hm))
          (congrArg (2 * ·) (he x hn))
      (congrFun (mix_hinge_tent hsM d).symm x).trans
        (hsnd.symm.trans ((congrFun (mix_hinge_tent hnM d) x).trans hz))
    let heq := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
      (mix_int hsM (tent_continuous d) x)).mp hi
    let hu : σ (Metric.ball x d) = 0 :=
      measure_mono_null (fun t ht =>
        let hdist := (Real.dist_eq t x).symm.trans_lt (Metric.mem_ball.mp ht)
        let hp' : 0 < tent d (t-x) :=
          lt_of_lt_of_le (sub_pos.mpr (hdist.trans_eq (abs_of_pos hd).symm)) (le_max_left _ _)
        hp'.ne') (ae_iff.mp heq)
    ((Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hd)).ne' hu

lemma mix_restrict_above {S : Set ℝ} (hm : boundedSupport μ M)
    (hmS : MeasurableSet S) (h : ∀ t ∈ S, x ≤ t) :
    mix (μ.restrict S) hinge x = (∫ t in S, t ∂μ) - μ.real S * x :=
  let hi := (bounded_integral hm continuous_id').integrableOn (s := S)
  (setIntegral_congr_fun hmS (fun t ht =>
    show hinge (t-x) = t-x from max_eq_left (sub_nonneg.mpr (h t ht)))).trans <|
      (integral_sub hi.integrable (integrable_const x)).trans
        (congrArg ((∫ t in S, t ∂μ) - ·) (setIntegral_const x))

omit [IsFiniteMeasure μ] in
lemma mix_restrict_below {S : Set ℝ} (μ : Measure ℝ) (hmS : MeasurableSet S)
    (h : ∀ t ∈ S, t ≤ x) : mix (μ.restrict S) hinge x = 0 :=
  (setIntegral_congr_fun hmS (fun t ht =>
    show hinge (t-x) = (0:ℝ) from max_eq_right (sub_nonpos.mpr (h t ht)))).trans
      (integral_zero _ _)

/-- If the source has no mass in an open interval, its hinge transform
is affine on the corresponding closed interval. -/
lemma hinge_on_gap (hm : boundedSupport μ M) (hs : ∀ᵐ t ∂μ, t ≤ a ∨ b ≤ t)
    (hx : x ∈ Icc a b) :
    mix μ hinge x = (∫ t in Ici b, t ∂μ) - μ.real (Ici b) * x :=
  let hz : ∀ᵐ t ∂μ, t ∉ Ici b → hinge (t-x) = 0 :=
    hs.mono (fun _ ht h =>
      max_eq_right (sub_nonpos.mpr ((ht.resolve_right h).trans hx.1)))
  (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm.trans
    (mix_restrict_above hm measurableSet_Ici (fun _ ht => hx.2.trans ht))

private lemma affine_coefficients {m n p q : ℝ} (hxy : x < y)
    (hx : m - p*x = n - q*x) (hy : m - p*y = n - q*y) : p = q ∧ m = n :=
  let h : p * (y-x) = q * (y-x) := by linear_combination hx - hy
  let he := mul_right_cancel₀ (sub_ne_zero.mpr hxy.ne') h
  ⟨he, sub_left_inj.mp (hx.trans (congrArg (fun t => n - t*x) he.symm))⟩

theorem tail_match (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hv : ∀ᵐ t ∂ν, t ≤ a ∨ b ≤ t) (hs : ∀ᵐ t ∂σ, t ≤ a ∨ b ≤ t)
    (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b)
    (he : mix ν hinge x = mix σ hinge x) (he' : mix ν hinge y = mix σ hinge y) :
    ν.real (Ici b) = σ.real (Ici b) ∧
      (∫ t in Ici b, t ∂ν) = ∫ t in Ici b, t ∂σ :=
  let h {z : ℝ} (hz : z ∈ Icc a b) (e : mix ν hinge z = mix σ hinge z) :=
    (hinge_on_gap hnM hv hz).symm.trans (e.trans (hinge_on_gap hsM hs hz))
  affine_coefficients hxy (h ⟨hx, hxy.le.trans hy⟩ he) (h ⟨hx.trans hxy.le, hy⟩ he')

omit [IsFiniteMeasure μ] in
private lemma tail_ae (hab : a ≤ b) (hbr : b < r) (hm : ∀ᵐ t ∂μ, t ≤ b ∨ r ≤ t) :
    Ici a =ᵐ[μ] (Icc a b ∪ Ici r) :=
  hm.mono fun t ht => show (a ≤ t ↔ (a ≤ t ∧ t ≤ b) ∨ r ≤ t) from
    ⟨fun ha => ht.imp_left (fun h => ⟨ha,h⟩),
      fun h => h.elim (fun h => h.1) (fun h => (hab.trans hbr.le).trans h)⟩

private lemma disjoint_right (a : ℝ) (hbr : b < r) : Disjoint (Icc a b) (Ici r) :=
  disjoint_left.mpr (fun _ ht hu => hbr.not_ge (hu.trans ht.2))

private lemma tail_mass (hab : a ≤ b) (hbr : b < r) (hm : ∀ᵐ t ∂μ, t ≤ b ∨ r ≤ t) :
    μ.real (Ici a) = μ.real (Icc a b) + μ.real (Ici r) :=
  (measureReal_congr (tail_ae hab hbr hm)).trans
    (measureReal_union (disjoint_right a hbr) measurableSet_Ici)

omit [IsFiniteMeasure μ] in
private lemma tail_integral {f : ℝ → ℝ} (hab : a ≤ b) (hbr : b < r)
    (hm : ∀ᵐ t ∂μ, t ≤ b ∨ r ≤ t) (hf : Integrable f μ) :
    (∫ t in Ici a, f t ∂μ) =
      (∫ t in Icc a b, f t ∂μ) + ∫ t in Ici r, f t ∂μ :=
  (setIntegral_congr_set (tail_ae hab hbr hm)).trans
    (setIntegral_union (disjoint_right a hbr) measurableSet_Ici hf.integrableOn hf.integrableOn)

private lemma tail_hinge (hbr : b < r) (hm : ∀ᵐ t ∂μ, t ≤ b ∨ r ≤ t)
    (hM : boundedSupport μ M) (hx : x ∈ Icc a b) :
    mix μ hinge x = mix (μ.restrict (Icc a b)) hinge x +
      ((∫ t in Ici r, t ∂μ) - μ.real (Ici r) * x) :=
  let hz (t : ℝ) (ht : t ∉ Ici a) : hinge (t-x) = 0 :=
    max_eq_right (sub_nonpos.mpr ((le_of_not_ge ht).trans hx.1))
  (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans <|
    (tail_integral (hx.1.trans hx.2) hbr hm (mix_int hM hinge_continuous x)).trans <|
      congrArg (mix (μ.restrict (Icc a b)) hinge x + ·)
        (mix_restrict_above hM measurableSet_Ici (fun _ ht => (hx.2.trans hbr.le).trans ht))

/-- Data obtained without any assumption about strict positivity. -/
structure IntervalMatch (ν σ : Measure ℝ) (a b : ℝ) : Prop where
  mass : ν (Icc a b) = σ (Icc a b)
  moment : (∫ t in Icc a b, t ∂ν) = ∫ t in Icc a b, t ∂σ
  hinges : ∀ x, mix (ν.restrict (Icc a b)) hinge x ≤ mix (σ.restrict (Icc a b)) hinge x
  convex : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) → ConvexOn ℝ (Icc a b) g →
    (∫ t in Icc a b, g t ∂ν) ≤ ∫ t in Icc a b, g t ∂σ

/-- A pair of open gaps next to a closed interval. Each contains a marked
outer point and excludes the endpoint of the interval itself. -/
def IntervalGaps (P : Set ℝ) (a b : ℝ) : Prop :=
  (∃ l, l < a ∧ Ico l a ⊆ Pᶜ) ∧ (∃ r, b < r ∧ Ioc b r ⊆ Pᶜ)

private lemma cancel_tails {u v w z p q : ℝ} (h : u = v) (h' : w = z)
    (hp : u = p + w) (hq : v = q + z) : p = q :=
  add_right_cancel (hp.symm.trans
    (h.trans (hq.trans (congrArg (q + ·) h'.symm))))

private lemma finish_interval (hab : a < b)
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hm : ν.real (Icc a b) = σ.real (Icc a b))
    (he : (∫ t in Icc a b, t ∂ν) = ∫ t in Icc a b, t ∂σ)
    (hh : ∀ x ∈ Icc a b, mix (ν.restrict (Icc a b)) hinge x ≤
       mix (σ.restrict (Icc a b)) hinge x) : IntervalMatch ν σ a b :=
  let hm' := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν (Icc a b))
    (measure_ne_top σ (Icc a b))).mp hm
  let h (x : ℝ) :
      mix (ν.restrict (Icc a b)) hinge x ≤ mix (σ.restrict (Icc a b)) hinge x :=
    if ha : x < a then
      let h' (t : ℝ) (ht : t ∈ Icc a b) : x ≤ t := ha.le.trans ht.1
      ((mix_restrict_above hnM measurableSet_Icc h').trans
        ((congrArg₂ (fun w p => w - p*x) he hm).trans
          (mix_restrict_above hsM measurableSet_Icc h').symm)).le
    else if hb : b < x then
      let h' (t : ℝ) (ht : t ∈ Icc a b) : t ≤ x := ht.2.trans hb.le
      ((mix_restrict_below ν measurableSet_Icc h').trans
        (mix_restrict_below σ measurableSet_Icc h').symm).le
    else hh x ⟨le_of_not_gt ha, le_of_not_gt hb⟩
  ⟨hm', he, h, convex_of_hinge hab hm' he h⟩

theorem match_from_gaps (hab : a < b) (gap : IntervalGaps P a b)
    (hv : ∀ᵐ t ∂ν, t ∈ P) (hs : ∀ᵐ t ∂σ, t ∈ P)
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hle : ∀ x, mix ν hinge x ≤ mix σ hinge x)
    (he : ∀ x ∉ P, mix ν hinge x = mix σ hinge x) :
    IntervalMatch ν σ a b ∧ ∀ x ∈ Icc a b,
      mix (σ.restrict (Icc a b)) hinge x - mix (ν.restrict (Icc a b)) hinge x =
        mix σ hinge x - mix ν hinge x :=
  let ⟨⟨l,hl,hgl⟩,⟨r,hr,hgr⟩⟩ := gap
  let ⟨u,hlu,hua⟩ := exists_between hl
  let ⟨v,hbv,hvr⟩ := exists_between hr
  let splitL (t : ℝ) (ht : t ∈ P) : t ≤ l ∨ a ≤ t :=
    or_iff_not_imp_left.mpr fun hn =>
      le_of_not_gt fun h => hgl ⟨(lt_of_not_ge hn).le,h⟩ ht
  let splitR (t : ℝ) (ht : t ∈ P) : t ≤ b ∨ r ≤ t :=
    or_iff_not_imp_left.mpr fun hn =>
      le_of_not_gt fun h => hgr ⟨lt_of_not_ge hn,h.le⟩ ht
  let hL := tail_match hnM hsM (hv.mono splitL) (hs.mono splitL) le_rfl hlu hua.le
    (he l (hgl ⟨le_rfl,hl⟩)) (he u (hgl ⟨hlu.le,hua⟩))
  let hR := tail_match hnM hsM (hv.mono splitR) (hs.mono splitR) hbv.le hvr le_rfl
    (he v (hgr ⟨hbv,hvr.le⟩)) (he r (hgr ⟨hr,le_rfl⟩))
  let hm := cancel_tails hL.1 hR.1 (tail_mass hab.le hr (hv.mono splitR))
    (tail_mass hab.le hr (hs.mono splitR))
  let hmo := cancel_tails hL.2 hR.2
    (tail_integral hab.le hr (hv.mono splitR) (bounded_integral hnM continuous_id'))
    (tail_integral hab.le hr (hs.mono splitR) (bounded_integral hsM continuous_id'))
  let hd (x : ℝ) (hx : x ∈ Icc a b) :
      mix (σ.restrict (Icc a b)) hinge x - mix (ν.restrict (Icc a b)) hinge x =
        mix σ hinge x - mix ν hinge x :=
    let hv' := (tail_hinge hr (hv.mono splitR) hnM hx).trans
      (congrArg (mix (ν.restrict (Icc a b)) hinge x + ·)
        (congrArg₂ (fun w p => w - p*x) hR.2 hR.1))
    ((congrArg₂ (· - ·) (tail_hinge hr (hs.mono splitR) hsM hx) hv').trans
      (add_sub_add_right_eq_sub _ _ _)).symm
  ⟨finish_interval hab hnM hsM hm hmo
    (fun x hx => sub_nonneg.mp ((sub_nonneg.mpr (hle x)).trans_eq (hd x hx).symm)),hd⟩

#print axioms supported_of_gap_coincidence
#print axioms match_from_gaps

end
end CoveringObstacle.Exact
