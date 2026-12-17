module

public import Erdos509Proof.ColMix
public import Erdos509Proof.ColExterior

@[expose] public section


/-!
The actual logarithmic kernels and their mixed potentials are smooth and
harmonic away from their compact source sets. The smooth cutoff trial
will only differentiate such potentials on these open complements.
-/

open Filter Set MeasureTheory CenteredExclusion
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

def sqrad (z : Point) := z.1^2 + z.2^2

def source (a : Point) : Scalar := fun z => logKernel (z.1-a.1) a.2 z.2

lemma sqrad_nonneg (z : Point) : 0 ≤ sqrad z := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sqrad_pos {z : Point} (hz : z ≠ 0) : 0 < sqrad z :=
  if hx : z.1 = 0 then
    have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  else add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

lemma rad_sq (z : Point) : rad z ^ 2 = sqrad z :=
  Real.sq_sqrt (sqrad_nonneg _)

lemma rad_pos {z : Point} (hz : z ≠ 0) : 0 < rad z :=
  Real.sqrt_pos_of_pos (sqrad_pos hz)

lemma abs_x_le_rad (z : Point) : |z.1| ≤ rad z :=
  (sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg z.2)).trans_eq
    (rad_sq z).symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

lemma abs_y_le_rad (z : Point) : |z.2| ≤ rad z :=
  (sq_le_sq.mp ((le_add_of_nonneg_left (sq_nonneg z.1)).trans_eq
    (rad_sq z).symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

namespace KernelLine

variable {a t C : ℝ}

lemma denom (a t C : ℝ) :
    HasDerivAt (fun x => (x-a)^2 + C) (2*(t-a)) t :=
  ((((hasDerivAt_id' t).sub_const a).pow 2).add_const C).congr_deriv (by simp)

lemma first (h : 0 < (t-a)^2+C) :
    HasDerivAt (fun x => Real.log ((x-a)^2+C)/2) ((t-a)/((t-a)^2+C)) t :=
  (((denom a t C).log h.ne').div_const 2).congr_deriv (by ring)


lemma second (h : 0 < (t-a)^2+C) :
    HasDerivAt (fun x => (x-a)/((x-a)^2+C))
      ((C-(t-a)^2)/((t-a)^2+C)^2) t :=
  (((hasDerivAt_id' t).sub_const a).div (denom a t C) h.ne').congr_deriv (by ring)

end KernelLine

variable {a z : Point}

lemma Dx_source (h : z ≠ a) : Dx (source a) z = (z.1-a.1)/sqrad (z-a) :=
  (KernelLine.first (a := a.1) (t := z.1) (C := (z.2-a.2)^2)
    (sqrad_pos (sub_ne_zero.mpr h))).deriv

lemma Dy_source (h : z ≠ a) : Dy (source a) z = (z.2-a.2)/sqrad (z-a) :=
  have hp : 0 < (z.2-a.2)^2+(z.1-a.1)^2 :=
    (sqrad_pos (sub_ne_zero.mpr h)).trans_eq (add_comm _ _)
  have he : (fun y => source a (z.1,y)) = fun y => Real.log ((y-a.2)^2+(z.1-a.1)^2)/2 :=
    funext (fun _ => congrArg (fun t => Real.log t / 2) (add_comm _ _))
  (congrArg (fun F => deriv F z.2) he).trans
    ((KernelLine.first hp).deriv.trans (congrArg (fun t => (z.2-a.2)/t) (add_comm _ _)))

lemma Dxx_source (h : z ≠ a) :
    Dx (Dx (source a)) z = ((z.2-a.2)^2-(z.1-a.1)^2) / sqrad (z-a)^2 :=
  have he : Dx (source a) =ᶠ[𝓝 z] (fun w => (w.1-a.1)/sqrad (w-a)) :=
    (eventually_ne_nhds h).mono (fun _ h' => Dx_source h')
  (Dx_congr he).trans (KernelLine.second (a := a.1) (t := z.1) (C := (z.2-a.2)^2)
    (sqrad_pos (sub_ne_zero.mpr h))).deriv


lemma Dyy_source (h : z ≠ a) :
    Dy (Dy (source a)) z = ((z.1-a.1)^2-(z.2-a.2)^2) / sqrad (z-a)^2 :=
  have hp : 0 < (z.2-a.2)^2+(z.1-a.1)^2 :=
    (sqrad_pos (sub_ne_zero.mpr h)).trans_eq (add_comm _ _)
  have he : Dy (source a) =ᶠ[𝓝 z] (fun w => (w.2-a.2)/((w.2-a.2)^2+(w.1-a.1)^2)) :=
    (eventually_ne_nhds h).mono (fun w h' =>
      (Dy_source h').trans (congrArg (fun t => (w.2-a.2)/t) (add_comm _ _)))
  (Dy_congr he).trans ((KernelLine.second hp).deriv.trans
    (congrArg (fun t => ((z.1-a.1)^2-(z.2-a.2)^2)/t^2) (add_comm _ _)))

theorem lap_source (h : z ≠ a) : lap (source a) z = 0 :=
  (congrArg₂ (· + ·) (Dxx_source h) (Dyy_source h)).trans (by ring)

lemma family_source {U K : Set Point} (h : Disjoint U K) :
    Family U K source :=
  fun z hz =>
    have hn : z.1 ≠ z.2 := fun he => Set.disjoint_left.mp h hz.1 (he.symm ▸ hz.2)
    have hp : 0 < (z.1.1-z.2.1)^2 + (z.1.2-z.2.2)^2 := sqrad_pos (sub_ne_zero.mpr hn)
    (((((contDiffAt_fst.fst.sub contDiffAt_snd.fst).pow 2).add
      ((contDiffAt_fst.snd.sub contDiffAt_snd.snd).pow 2)).log hp.ne').div_const
        2).contDiffWithinAt

#print axioms lap_source
#print axioms family_source

end LocalComparison.Smooth

end

