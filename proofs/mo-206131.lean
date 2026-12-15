import OMAStatements.S_mo_206131
import Mathlib

/-!
# Both local Günther comparisons fail in dimension four

MathOverflow 206131 and Kloeckner–Kuperberg, Conjecture 9.1 and its integrated consequence.
The candle is the cube of sinh(c(t-r))/c. At length six each comparison functional
decreases as c increases from one. In particular the integral comparison alone fails.

This local research file extends the example in open-math-agents PR 260839.
The coordinate geometry block is attributed separately below.
SPDX-License-Identifier: Apache-2.0
-/

open OMA.S_mo_206131

namespace Gunther

/-! ## The scalar model -/

/-- The normal Jacobi determinant for three identical radial equations. -/
noncomputable def model (c r t : ℝ) : ℝ := (Real.sinh (c * (t - r)) / c) ^ 3

/-- The differential expression applied to a single hyperbolic sine at length six. -/
noncomputable def diffMode (a : ℝ) : ℝ :=
  (a ^ 2 + 9) * Real.sinh (a * 6) - 6 * a * Real.cosh (a * 6)

/-- The integrated expression for the same mode at length six. -/
noncomputable def intMode (a : ℝ) : ℝ := diffMode a / a ^ 2 - 48 / a

/-- Linear combination from the hyperbolic triple-angle identity. -/
noncomputable def scaled (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  (f (3 * c) - 3 * f c) / (4 * c ^ 3)

/-! ## The integrated functional -/

/-- Two successive primitives, each normalized to vanish at the origin. -/
noncomputable def firstPrim (c x : ℝ) : ℝ :=
  (Real.cosh (3 * c * x) - 9 * Real.cosh (c * x) + 8) / (12 * c ^ 4)

noncomputable def secondPrim (c x : ℝ) : ℝ :=
  (Real.sinh (3 * c * x) - 27 * Real.sinh (c * x) + 24 * c * x) / (36 * c ^ 5)

lemma firstPrim_deriv (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (firstPrim c) (model c 0 x) x := by
  have h₃ := ((hasDerivAt_id' x).const_mul (3 * c)).cosh
  have h₁ := ((hasDerivAt_id' x).const_mul c).cosh
  refine (((h₃.sub (h₁.const_mul 9)).add_const 8).div_const (12 * c ^ 4)).congr_deriv ?_
  unfold model
  rw [sub_zero, mul_assoc 3 c x, Real.sinh_three_mul]
  field_simp
  ring

lemma secondPrim_deriv (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (secondPrim c) (firstPrim c x) x := by
  have h₃ := ((hasDerivAt_id' x).const_mul (3 * c)).sinh
  have h₁ := ((hasDerivAt_id' x).const_mul c).sinh
  have h₂₄ := (hasDerivAt_id' x).const_mul (24 * c)
  refine (((h₃.sub (h₁.const_mul 27)).add h₂₄).div_const (36 * c ^ 5)).congr_deriv ?_
  unfold firstPrim
  field_simp
  ring

lemma firstPrim_integral (c : ℝ) (hc : c ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, model c 0 x) = firstPrim c b := by
  have hcon : Continuous (model c 0) := by unfold model; fun_prop
  have hz : firstPrim c 0 = 0 := by
    unfold firstPrim
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => firstPrim_deriv c hc x) (hcon.intervalIntegrable _ _), hz, sub_zero]

lemma secondPrim_integral (c : ℝ) (hc : c ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, firstPrim c x) = secondPrim c b := by
  have hcon : Continuous (firstPrim c) := by unfold firstPrim; fun_prop
  have hz : secondPrim c 0 = 0 := by simp [secondPrim]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => secondPrim_deriv c hc x) (hcon.intervalIntegrable _ _), hz, sub_zero]

lemma integral_model (c : ℝ) (hc : c ≠ 0) :
    integralExpression 3 (model c) 6 = scaled intMode c := by
  have reflectInt : ∀ t : ℝ, (∫ r in (0 : ℝ)..t, model c r t) = firstPrim c t := by
    intro t
    rw [← firstPrim_integral c hc t]
    simpa only [model, sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left (model c 0) (a := (0 : ℝ)) (b := t) t)
  unfold integralExpression
  simp only [reflectInt, firstPrim_integral c hc, secondPrim_integral c hc]
  push_cast
  unfold model firstPrim secondPrim scaled intMode diffMode
  rw [sub_zero, mul_assoc 3 c (6 : ℝ), Real.sinh_three_mul]
  field_simp
  ring

/-! ## The endpoint derivatives -/

/-- The two coefficients stay fixed when differentiating in an endpoint. -/
lemma deriv_scaled_mode (c u : ℝ) (f : ℝ → ℝ → ℝ) (d : ℝ → ℝ)
    (hf : ∀ a, HasDerivAt (fun x => f x a) (d a) u) :
    deriv (fun x => scaled (f x) c) u = scaled d c :=
  (((hf (3 * c)).fun_sub ((hf c).const_mul 3)).div_const (4 * c ^ 3)).deriv

/-- For a function of t − r the endpoint operator acts as (d/dt − 3)². -/
lemma differential_model (c : ℝ) (hc : c ≠ 0) :
    differentialExpression 3 (model c) 0 6 = scaled diffMode c := by
  have hm : model c = fun r t => scaled (fun a => Real.sinh (a * (t - r))) c := by
    funext r t
    simp only [model, scaled, mul_assoc, Real.sinh_three_mul]
    field_simp
    ring
  have ht (r : ℝ) : deriv (model c r) 6 =
      scaled (fun a => Real.cosh (a * (6 - r)) * a) c := by
    rw [hm]
    apply deriv_scaled_mode
    intro a
    simpa only [mul_one] using (((hasDerivAt_id' (6 : ℝ)).sub_const r).const_mul a).sinh
  have hr : deriv (fun r => model c r 6) 0 =
      scaled (fun a => Real.cosh (a * 6) * (-a)) c := by
    rw [hm]
    apply deriv_scaled_mode
    intro a
    simpa only [sub_zero, mul_neg, mul_one] using
      (((hasDerivAt_id' (0 : ℝ)).const_sub 6).const_mul a).sinh
  have hrt : deriv (fun r => deriv (model c r) 6) 0 =
      scaled (fun a => Real.sinh (a * 6) * (-a) * a) c := by
    simp only [ht]
    apply deriv_scaled_mode
    intro a
    simpa only [sub_zero, mul_neg, mul_one] using
      ((((hasDerivAt_id' (0 : ℝ)).const_sub 6).const_mul a).cosh.mul_const a)
  unfold differentialExpression
  rw [hrt, ht, hr, hm]
  simp only [scaled, diffMode, sub_zero]
  push_cast
  ring

/-! ## Variation of the curvature parameter -/

open Filter Topology

/-- Derivative of the differential expression on one sine mode. -/
noncomputable def diffRate (a : ℝ) : ℝ :=
  (6 * a ^ 2 + 48) * Real.cosh (a * 6) - 34 * a * Real.sinh (a * 6)

lemma diffMode_derivative (a : ℝ) : HasDerivAt diffMode (diffRate a) a := by
  have h := hasDerivAt_id' a
  have hu := h.mul_const 6
  have hd := ((((h.pow 2).add_const 9).mul hu.sinh).sub
    ((h.const_mul 6).mul hu.cosh))
  refine hd.congr_deriv ?_
  unfold diffRate
  norm_num
  ring

noncomputable def intRate (a : ℝ) : ℝ :=
  diffRate a / a ^ 2 - 2 * diffMode a / a ^ 3 + 48 / a ^ 2

lemma intMode_derivative (a : ℝ) (ha : a ≠ 0) :
    HasDerivAt intMode (intRate a) a := by
  have h := hasDerivAt_id' a
  have hd := ((diffMode_derivative a).div (h.pow 2) (pow_ne_zero 2 ha)).sub
    ((hasDerivAt_const a (48 : ℝ)).div h ha)
  refine hd.congr_deriv ?_
  unfold intRate
  norm_num
  field_simp
  ring

/-- Only the derivatives at frequencies one and three are needed. -/
lemma scaled_derivative {f : ℝ → ℝ} {d₁ d₃ : ℝ}
    (h₁ : HasDerivAt f d₁ 1) (h₃ : HasDerivAt f d₃ 3) :
    HasDerivAt (scaled f) (3 / 4 * (d₃ - d₁ - f 3 + 3 * f 1)) 1 := by
  have h := hasDerivAt_id' (1 : ℝ)
  have ha : HasDerivAt f d₃ (3 * (1 : ℝ)) := by simpa using h₃
  have hnum := (ha.comp (1 : ℝ) (h.const_mul 3)).sub (h₁.const_mul 3)
  have hden := (h.pow 3).const_mul 4
  refine (hnum.div hden (by norm_num)).congr_deriv ?_
  norm_num
  ring

theorem integral_variation :
    HasDerivAt (scaled intMode)
      (11 * Real.exp (-18) - 63 * Real.exp (-6) - 128) 1 := by
  refine (scaled_derivative (intMode_derivative 1 one_ne_zero)
    (intMode_derivative 3 (by norm_num))).congr_deriv ?_
  simp only [intMode, intRate, diffMode, diffRate, Real.sinh_eq, Real.cosh_eq,
    show (3 : ℝ) * 6 = 18 by norm_num, one_mul]
  ring

theorem differential_variation :
    HasDerivAt (scaled diffMode)
      (90 * Real.exp (-18) - 3 * Real.exp 6 - 51 * Real.exp (-6)) 1 := by
  refine (scaled_derivative (diffMode_derivative 1) (diffMode_derivative 3)).congr_deriv ?_
  simp only [diffMode, diffRate, Real.sinh_eq, Real.cosh_eq,
    show (3 : ℝ) * 6 = 18 by norm_num, one_mul]
  ring

lemma drop_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 1) (hn : d < 0) :
    ∀ᶠ c in 𝓝[>] (1 : ℝ), f c < f 1 := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [ht.eventually (gt_mem_nhds hn), self_mem_nhdsWithin] with c hs hc
  change 1 < c at hc
  change slope f 1 c < 0 at hs
  rw [slope_def_field] at hs
  apply sub_neg.mp
  simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hc)).mp hs

/-- One open right-hand interval works for both comparisons. -/
theorem simultaneous_drop :
    ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c ∧ scaled intMode c < scaled intMode 1 ∧
      scaled diffMode c < scaled diffMode 1 := by
  have h6 := Real.exp_pos (-6)
  have h18 : Real.exp (-18) < Real.exp (-6) := Real.exp_lt_exp.mpr (by norm_num)
  have hsmall : Real.exp (-6) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hratio : 13 * Real.exp (-6) < Real.exp 6 := by
    calc
      _ < Real.exp 12 * Real.exp (-6) :=
        mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp (show (12 : ℝ) ≠ 0 by norm_num)]) h6
      _ = _ := by rw [← Real.exp_add]; norm_num
  exact Eventually.and self_mem_nhdsWithin
    ((drop_right integral_variation (by linarith)).and
      (drop_right differential_variation (by linarith)))

/-! ## An analytic Fermi metric with the prescribed radial curvature -/

/- The following geometry from gE through candle_gJ is adapted from the
   contribution of @alinamuliak, open-math-agents PR 260839, Apache-2.0,
   commit 455ff6bd1120f6175a6979ccc75bc216cf8cd427.
   We place it in this namespace and use the parameter c symbolically.
   Only the radial curvature on the axis is required to be constant. -/

noncomputable def gE (c : ℝ) (x : Point 3) : ℝ :=
  Real.exp (c ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

noncomputable def gM (c : ℝ) : MetricField 3 :=
  fun x => gE c x • (1 : Matrix (Index 3) (Index 3) ℝ)

def yh (x : Point 3) (i : Index 3) : ℝ := if i = 0 then 0 else x i

def dl (a b : Index 3) : ℝ := if a = b then 1 else 0

def pj (m i : Index 3) : ℝ := if m = i ∧ i ≠ 0 then 1 else 0

noncomputable def pjL (i : Index 3) : Point 3 →L[ℝ] ℝ :=
  if i = 0 then 0 else ContinuousLinearMap.proj i

def ysq (x : Point 3) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

noncomputable def Rcf (c : ℝ) (x : Point 3) (l h i j : Index 3) : ℝ :=
  c ^ 2 * (dl l j * pj i h - dl j h * pj i l - dl l i * pj j h + dl i h * pj j l) +
  c ^ 4 * (dl l i * (yh x j * yh x h - dl j h * ysq x) - dl l j * (yh x i * yh x h - dl i h * ysq x)
    + yh x l * (dl j h * yh x i - dl i h * yh x j))

noncomputable def gU (c : ℝ) : Set (Point 3) := {x | gE c x < c ^ 2}

noncomputable def gJ (c : ℝ) : JacobiField 3 :=
  fun r t => (Real.sinh (c * (t - r)) / c) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma gE_pos (c : ℝ) (x : Point 3) : 0 < gE c x := Real.exp_pos _

lemma gE_hasFDerivAt (c : ℝ) (x : Point 3) :
    HasFDerivAt (gE c)
      ((gE c x * (c ^ 2)) • ((2 * x 1) • (ContinuousLinearMap.proj 1 : Point 3 →L[ℝ] ℝ)
        + (2 * x 2) • (ContinuousLinearMap.proj 2 : Point 3 →L[ℝ] ℝ)
        + (2 * x 3) • (ContinuousLinearMap.proj 3 : Point 3 →L[ℝ] ℝ))) x := by
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Index 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Index 3) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Index 3) x
  have := ((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).const_mul (c ^ 2)).exp
  unfold gE
  refine this.congr_fderiv ?_
  ext v
  simp
  ring

lemma cd_gE (c : ℝ) (x : Point 3) (m : Index 3) :
    coordinateDeriv m (gE c) x = 2 * c ^ 2 * yh x m * gE c x := by
  unfold coordinateDeriv
  rw [(gE_hasFDerivAt c x).fderiv]
  fin_cases m <;> simp [yh] <;> ring

lemma cd_gM (c : ℝ) (x : Point 3) (m i j : Index 3) :
    coordinateDeriv m (fun y => gM c y i j) x = dl i j * (2 * c ^ 2 * yh x m * gE c x) := by
  by_cases hij : i = j
  · subst hij
    have : (fun y => gM c y i i) = gE c := by
      funext y; simp [gM]
    rw [this, cd_gE]; simp [dl]
  · have : (fun y => gM c y i j) = fun _ => (0 : ℝ) := by
      funext y; simp [gM, hij]
    rw [this]; simp [dl, hij, coordinateDeriv]

lemma gM_inv (c : ℝ) (x : Point 3) :
    (gM c x)⁻¹ = (gE c x)⁻¹ • (1 : Matrix (Index 3) (Index 3) ℝ) := by
  apply Matrix.inv_eq_right_inv
  have := (gE_pos c x).ne'
  simp [gM, this]

lemma christoffel_gM (c : ℝ) (l i j : Index 3) :
    christoffel (gM c) l i j =
      fun x => c ^ 2 * (dl l j * yh x i + dl l i * yh x j - dl i j * yh x l) := by
  funext x
  have hE := (gE_pos c x).ne'
  unfold christoffel
  simp only [cd_gM, gM_inv]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, dl, yh, Matrix.one_apply] <;> field_simp

lemma pjL_single (m i : Index 3) : pjL i (Pi.single m (1 : ℝ)) = pj m i := by
  unfold pjL pj
  by_cases hi : i = 0
  · simp [hi]
  · by_cases hm : m = i
    · subst hm; simp [hi]
    · have hm' : i ≠ m := fun h => hm h.symm
      simp [hi, hm, hm']

lemma yh_hasFDerivAt (x : Point 3) (i : Index 3) :
    HasFDerivAt (fun y : Point 3 => yh y i) (pjL i) x := by
  unfold yh pjL
  by_cases hi : i = 0
  · simp [hi, hasFDerivAt_const]
  · simp only [hi, if_false]
    exact hasFDerivAt_apply i x

lemma cd_christoffel (c : ℝ) (x : Point 3) (m l i j : Index 3) :
    coordinateDeriv m (christoffel (gM c) l i j) x =
      c ^ 2 * (dl l j * pj m i + dl l i * pj m j - dl i j * pj m l) := by
  rw [christoffel_gM]
  unfold coordinateDeriv
  have H := ((((yh_hasFDerivAt x i).const_mul (dl l j)).add
    ((yh_hasFDerivAt x j).const_mul (dl l i))).sub
    ((yh_hasFDerivAt x l).const_mul (dl i j))).const_mul (c ^ 2)
  have H' : HasFDerivAt (fun y : Point 3 =>
      c ^ 2 * (dl l j * yh y i + dl l i * yh y j - dl i j * yh y l))
      (c ^ 2 • (dl l j • pjL i + dl l i • pjL j - dl i j • pjL l)) x := H
  rw [H'.fderiv]
  simp [pjL_single]

set_option maxHeartbeats 4000000 in
lemma curvature_gM (c : ℝ) (x : Point 3) (l h i j : Index 3) :
    curvature (gM c) l h i j x = Rcf c x l h i j := by
  unfold curvature
  rw [cd_christoffel, cd_christoffel]
  simp only [christoffel_gM]
  fin_cases l <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, dl, yh, pj, Rcf, ysq] <;> ring

lemma inner_gM (c : ℝ) (x a b : Point 3) :
    OMA.S_mo_206131.inner (gM c) x a b = gE c x * ∑ i, a i * b i := by
  unfold OMA.S_mo_206131.inner
  simp [gM, Matrix.one_apply, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4000000 in
lemma sec_poly (c : ℝ) (x u v : Point 3) :
    ∑ l, curvatureVector (gM c) x u v v l * u l =
      -(c ^ 2 * ((∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2))
      - c ^ 2 * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2)
      - c ^ 4 * ((u 0 * v 1 * x 2 - u 0 * v 2 * x 1 - u 1 * v 0 * x 2 + u 2 * v 0 * x 1) ^ 2
        + (u 0 * v 1 * x 3 - u 0 * v 3 * x 1 - u 1 * v 0 * x 3 + u 3 * v 0 * x 1) ^ 2
        + (u 0 * v 2 * x 3 - u 0 * v 3 * x 2 - u 2 * v 0 * x 3 + u 3 * v 0 * x 2) ^ 2
        + (u 1 * v 2 * x 3 - u 1 * v 3 * x 2 - u 2 * v 1 * x 3 + u 2 * v 3 * x 1
            + u 3 * v 1 * x 2 - u 3 * v 2 * x 1) ^ 2) := by
  simp only [curvatureVector, curvature_gM]
  simp [Fin.sum_univ_succ, dl, yh, pj, Rcf, ysq]
  ring

lemma cs_poly (u v : Point 3) :
    0 ≤ (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 := by
  have : (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 0 * v 3 - u 3 * v 0) ^ 2
      + (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [this]
  positivity

lemma sec_gM (c : ℝ) (x u v : Point 3) (hx : gE c x < c ^ 2) :
    OMA.S_mo_206131.inner (gM c) x (curvatureVector (gM c) x u v v) u ≤
      - (OMA.S_mo_206131.inner (gM c) x u u * OMA.S_mo_206131.inner (gM c) x v v
        - OMA.S_mo_206131.inner (gM c) x u v ^ 2) := by
  simp only [inner_gM]
  rw [sec_poly]
  have hE := gE_pos c x
  have hQ := cs_poly u v
  set Q := (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 with hQdef
  have h1 : 0 ≤ c ^ 2 * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2
      + (u 2 * v 3 - u 3 * v 2) ^ 2) := by positivity
  have h2 : 0 ≤ c ^ 4 * ((u 0 * v 1 * x 2 - u 0 * v 2 * x 1 - u 1 * v 0 * x 2 + u 2 * v 0 * x 1) ^ 2
        + (u 0 * v 1 * x 3 - u 0 * v 3 * x 1 - u 1 * v 0 * x 3 + u 3 * v 0 * x 1) ^ 2
        + (u 0 * v 2 * x 3 - u 0 * v 3 * x 2 - u 2 * v 0 * x 3 + u 3 * v 0 * x 2) ^ 2
        + (u 1 * v 2 * x 3 - u 1 * v 3 * x 2 - u 2 * v 1 * x 3 + u 2 * v 3 * x 1
            + u 3 * v 1 * x 2 - u 3 * v 2 * x 1) ^ 2) := by positivity
  have h3 : 0 ≤ gE c x * Q * (c ^ 2 - gE c x) :=
    mul_nonneg (mul_nonneg hE.le hQ) (by linarith)
  nlinarith [mul_nonneg hE.le h1, mul_nonneg hE.le h2]

lemma yh_axis (t : ℝ) (i : Index 3) : yh (axis (k := 3) t) i = 0 := by
  unfold yh axis
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

lemma gE_axis (c t : ℝ) : gE c (axis (k := 3) t) = 1 := by
  simp [gE, axis]

lemma gE_contDiff (c : ℝ) : ContDiff ℝ ⊤ (gE c) := by
  unfold gE
  fun_prop

lemma fermi_gM (c : ℝ) (hc : 1 < c) (I : Set ℝ) : FermiMetric (gM c) (gU c) I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt (gE_contDiff c).continuous continuous_const
  · intro i j
    apply ContDiff.contDiffOn
    have : (fun x => gM c x i j) = fun x => gE c x * (1 : Matrix (Index 3) (Index 3) ℝ) i j := by
      funext x; simp [gM]
    rw [this]
    exact (gE_contDiff c).mul contDiff_const
  · intro x _
    refine ⟨fun i j => ?_, fun u hu => ?_⟩
    · simp [gM, Matrix.one_apply, eq_comm]
    · rw [inner_gM]
      apply mul_pos (gE_pos c x)
      obtain ⟨i, hi0⟩ := Function.ne_iff.mp hu
      have hi : u i ≠ 0 := by simpa using hi0
      have h1 : 0 < u i * u i := mul_self_pos.mpr hi
      have h2 : u i * u i ≤ ∑ j, u j * u j :=
        Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j))
          (Finset.mem_univ i)
      linarith
  · intro t _
    refine ⟨?_, ?_, ?_⟩
    · show gE c (axis t) < c ^ 2
      rw [gE_axis]; nlinarith
    · simp [gM, gE_axis]
    · intro i j l
      rw [cd_gM, yh_axis]; ring
  · intro x hx u v
    exact sec_gM c x u v hx

lemma radial_gM (c t : ℝ) :
    radialCurvature (gM c) t = (-(c ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  unfold radialCurvature
  rw [curvature_gM]
  have hy : ysq (axis (k := 3) t) = 0 := by simp [ysq, axis]
  fin_cases i <;> fin_cases j <;> simp [Rcf, dl, pj, yh_axis, hy]

lemma hd_sinh (c r t A : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun u => Real.sinh (c * (u - r)) / c * A) (Real.cosh (c * (t - r)) * A) t := by
  have h := ((((hasDerivAt_id' t).sub_const r).const_mul c).sinh.div_const c).mul_const A
  refine h.congr_deriv ?_
  field_simp

lemma hd_cosh (c r t A : ℝ) :
    HasDerivAt (fun u => Real.cosh (c * (u - r)) * A) (c * Real.sinh (c * (t - r)) * A) t := by
  have h := ((((hasDerivAt_id' t).sub_const r).const_mul c).cosh).mul_const A
  refine h.congr_deriv ?_
  ring

lemma jac_gJ (c : ℝ) (hc : c ≠ 0) (I : Set ℝ) : IsNormalJacobi (gM c) I (gJ c) := by
  have hf : ∀ (r : ℝ) (i j : Fin 3), (fun u => gJ c r u i j) =
      fun u => Real.sinh (c * (u - r)) / c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro r i j; funext u; simp [gJ]
  refine ⟨fun i j => ?_, fun r _ => ⟨?_, fun i j => ?_, fun t _ i j => ?_⟩⟩
  · apply ContDiff.contDiffOn
    have : (fun p : ℝ × ℝ => gJ c p.1 p.2 i j) =
        fun p => Real.sinh (c * (p.2 - p.1)) / c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      funext p; simp [gJ]
    rw [this]
    fun_prop
  · simp [gJ]
  · rw [hf, (hd_sinh c r r _ hc).deriv]
    simp
  · have hd1 : (fun s => deriv (fun u => gJ c r u i j) s) =
        fun s => Real.cosh (c * (s - r)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      funext s; rw [hf]; exact (hd_sinh c r s _ hc).deriv
    rw [hd1, (hd_cosh c r t _).deriv, radial_gM]
    simp [gJ]
    field_simp
    ring

lemma candle_gJ (c : ℝ) :
    candle (gJ c) = fun r t => (Real.sinh (c * (t - r)) / c) ^ 3 := by
  funext r t
  simp [candle, gJ]

/-! ## The common witness and the disproof -/

open Filter Topology Set

/-- For all c sufficiently close to one from above, the fixed segment [0,6]
    violates both inequalities at once. The reference candle is kept fixed. -/
theorem strict_comparisons :
    ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c ∧
      integralExpression 3 (model c) 6 < integralExpression 3 (hyperbolic 3) 6 ∧
      differentialExpression 3 (model c) 0 6 <
        differentialExpression 3 (hyperbolic 3) 0 6 := by
  filter_upwards [simultaneous_drop] with c h
  have hc : c ≠ 0 := ne_of_gt (zero_lt_one.trans h.1)
  have ref : hyperbolic 3 = model 1 := by
    funext r t
    simp [hyperbolic, model]
  rw [ref, integral_model c hc, integral_model 1 one_ne_zero, differential_model c hc,
    differential_model 1 one_ne_zero]
  exact h

/-- A single analytic metric, one Jacobi field and one length for both strict reversals. -/
theorem simultaneous_counterexample :
    ∃ (U : Set (Point 3)) (g : MetricField 3) (J : JacobiField 3),
      FermiMetric g U (Ioo (-1) 7) ∧ IsNormalJacobi g (Ioo (-1) 7) J ∧
      (∀ r ∈ Icc (0 : ℝ) 6, ∀ t ∈ Icc (0 : ℝ) 6, r < t → candle J r t ≠ 0) ∧
      integralExpression 3 (candle J) 6 < integralExpression 3 (hyperbolic 3) 6 ∧
      differentialExpression 3 (candle J) 0 6 <
        differentialExpression 3 (hyperbolic 3) 0 6 := by
  obtain ⟨c, hc, hi, hd⟩ := strict_comparisons.exists
  have hpos : 0 < c := zero_lt_one.trans hc
  refine ⟨gU c, gM c, gJ c, fermi_gM c hc _, jac_gJ c hpos.ne' _, ?_, ?_⟩
  · intro r _ t _ hrt
    rw [candle_gJ]
    have hs := Real.sinh_pos_iff.mpr (mul_pos hpos (sub_pos.mpr hrt))
    exact pow_ne_zero 3 (div_pos hs hpos).ne'
  · rw [candle_gJ]
    exact ⟨hi, hd⟩

/-- The original integrated question alone has a negative answer in dimension four. -/
theorem integral_counterexample :
    ∃ (U : Set (Point 3)) (g : MetricField 3) (J : JacobiField 3),
      FermiMetric g U (Ioo (-1) 7) ∧ IsNormalJacobi g (Ioo (-1) 7) J ∧
      (∀ r ∈ Icc (0 : ℝ) 6, ∀ t ∈ Icc (0 : ℝ) 6, r < t → candle J r t ≠ 0) ∧
      integralExpression 3 (candle J) 6 < integralExpression 3 (hyperbolic 3) 6 := by
  obtain ⟨U, g, J, hg, hj, hn, hi, _⟩ := simultaneous_counterexample
  exact ⟨U, g, J, hg, hj, hn, hi⟩

end Gunther

/-- Contradict the first conjunct of the catalogue statement. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206131.main) := by
  intro h
  obtain ⟨U, g, J, hg, hj, hn, hi⟩ := Gunther.integral_counterexample
  exact (not_le.mpr hi)
    (h 3 (by norm_num) 6 (-1) 7 (by norm_num) (by norm_num) (by norm_num)
      U g J hg hj hn).1
