import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_five_bounds

/-!
Analytic bounds for the six-label window inequality (W₆) of doc-7jg Theorem 4
for every `κ ≥ 2/3` (the sharp endpoint threshold).

Everything is parameterized in the dimensionless variable `u = κ * (1 - cos θ)` and
`e = 1 / κ ∈ (0, 3/2]`, where the normalized curvature and third derivative of the
von Mises kernel become algebraic functions of `(u, e)` times `exp (-u)`.
-/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Separation
open Variation

/-! ### Dimensionless kernel derivatives and helpers -/

/-- Cubic Taylor lower bound for `exp x`, valid for every real `x`. -/
def poly3 (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6

/-- Normalized curvature `k''(θ) / (κ * exp κ)` as a function of `u = κ(1 - cos θ)` and `e = 1/κ`. -/
def curvHat (u e : ℝ) : ℝ := exp (-u) * (2 * u - 1 + e * u * (1 - u))

/-- Polynomial factor `(1 + 3 κ cos θ - κ² sin² θ) / κ` in the third derivative of the kernel. -/
def polyP (u e : ℝ) : ℝ := 3 - 2 * u + e * (1 - 3 * u + u ^ 2)

/-- Normalized third derivative `k'''(θ) / (κ^(3/2) * exp κ)` for `θ ∈ [0, π]`. -/
def thirdHat (u e : ℝ) : ℝ := √(u * (2 - e * u)) * exp (-u) * polyP u e

/-- Small-`σ` MVT cutoff in the `u`-variable. -/
def uA (e : ℝ) : ℝ := (1135 / 10000 : ℝ) / (1 + (38 / 100 : ℝ) * e)

/-- Critical-point lower bound in the `u`-variable for the interior Case B (`a < t₀`). -/
def uB (e : ℝ) : ℝ := (1215 / 10000 : ℝ) / (1 + e / 3)

private theorem poly3_le_exp (x : ℝ) : poly3 x ≤ exp x := exp_ge_poly3 x

private theorem poly3_anti_neg {x y : ℝ} (hxy : x ≤ y) : poly3 (-y) ≤ poly3 (-x) := by
  unfold poly3
  have h : (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6) - (1 + -y + (-y) ^ 2 / 2 + (-y) ^ 3 / 6) =
      (y - x) * (1 / 2 * (1 - (x + y) / 2) ^ 2 + 1 / 2 + (x - y) ^ 2 / 24) := by ring
  have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h2 : 0 ≤ 1 / 2 * (1 - (x + y) / 2) ^ 2 + 1 / 2 + (x - y) ^ 2 / 24 := by positivity
  linarith [mul_nonneg h1 h2]

private theorem polyP_eq_neg_form (u e : ℝ) :
    polyP u e = -((2 - e * u) * (u - 3 / 2) + e * (3 / 2 * u - 1)) := by
  unfold polyP; ring

private theorem polyP_nonpos_of_ge {u e : ℝ} (he : 0 ≤ e) (hu : 3 / 2 ≤ u) (heu : e * u ≤ 2) :
    polyP u e ≤ 0 := by
  rw [polyP_eq_neg_form]
  nlinarith

private theorem sqrt_mul_le_amgm {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x * y) ≤ (a * x + y / a) / 2 := by
  have h1 : 0 ≤ (a * x + y / a) / 2 := by positivity
  rw [← sqrt_sq h1]
  apply sqrt_le_sqrt
  have hsq : ((a * x + y / a) / 2) ^ 2 - x * y = ((a * x - y / a) / 2) ^ 2 := by
    field_simp [ha.ne']; ring
  nlinarith [sq_nonneg ((a * x - y / a) / 2)]

theorem curvHat_eq {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    curvature k θ = k * exp k * curvHat (k * (1 - cos θ)) (1 / k) := by
  have h0 : curvature k θ = k * (k * sin θ ^ 2 - cos θ) * exp (k * cos θ) := by
    unfold curvature; ring
  rw [h0]
  unfold curvHat
  have hne : k ≠ 0 := hk.ne'
  have h1 : k * sin θ ^ 2 - cos θ =
      2 * (k * (1 - cos θ)) - 1 + (1 / k) * (k * (1 - cos θ)) * (1 - k * (1 - cos θ)) := by
    rw [Real.sin_sq]; field_simp [hne]; ring
  have h2 : exp (k * cos θ) = exp k * exp (-(k * (1 - cos θ))) := by
    rw [← exp_add]; congr 1; ring
  rw [h1, h2]; ring

theorem curvD (k θ : ℝ) :
    HasDerivAt (curvature k)
      (k * sin θ * exp (k * cos θ) * (1 + 3 * k * cos θ - k ^ 2 * sin θ ^ 2)) θ := by
  have h1 : HasDerivAt (fun x => k * sin x ^ 2 - cos x)
      (2 * k * sin θ * cos θ + sin θ) θ := by
    have hs := ((hasDerivAt_sin θ).pow 2).const_mul k
    have hc := hasDerivAt_cos θ
    convert hs.fun_sub hc using 1; ring
  have h2 : HasDerivAt (fun x => exp (k * cos x))
      (-(k * sin θ) * exp (k * cos θ)) θ := by
    have hc := (hasDerivAt_cos θ).const_mul k
    convert hc.exp using 1; ring
  have h3 := (h1.fun_mul h2).const_mul k
  convert h3 using 1
  · ext x; unfold curvature; ring
  · ring

theorem thirdHat_eq {k θ : ℝ} (hk : 0 < k) (hθ : θ ∈ Icc 0 π) :
    k * sin θ * exp (k * cos θ) * (1 + 3 * k * cos θ - k ^ 2 * sin θ ^ 2) =
      k * √k * exp k * thirdHat (k * (1 - cos θ)) (1 / k) := by
  unfold thirdHat polyP
  have hne : k ≠ 0 := hk.ne'
  have hsin : 0 ≤ sin θ := sin_nonneg_of_mem_Icc hθ
  have hsq : √(k * (1 - cos θ) * (2 - 1 / k * (k * (1 - cos θ)))) = √k * sin θ := by
    have harg : k * (1 - cos θ) * (2 - 1 / k * (k * (1 - cos θ))) = (√k * sin θ) ^ 2 := by
      rw [mul_pow, sq_sqrt hk.le, Real.sin_sq]; field_simp [hne]; ring
    rw [harg, sqrt_sq (mul_nonneg (sqrt_nonneg k) hsin)]
  have hP : 1 + 3 * k * cos θ - k ^ 2 * sin θ ^ 2 =
      k * (3 - 2 * (k * (1 - cos θ)) +
        1 / k * (1 - 3 * (k * (1 - cos θ)) + (k * (1 - cos θ)) ^ 2)) := by
    rw [Real.sin_sq]; field_simp [hne]; ring
  have hexp : exp (k * cos θ) = exp k * exp (-(k * (1 - cos θ))) := by
    rw [← exp_add]; congr 1; ring
  have hsk : √k * √k = k := mul_self_sqrt hk.le
  rw [hsq, hP, hexp]
  calc
    k * sin θ * (exp k * exp (-(k * (1 - cos θ)))) *
        (k * (3 - 2 * (k * (1 - cos θ)) +
          1 / k * (1 - 3 * (k * (1 - cos θ)) + (k * (1 - cos θ)) ^ 2)))
        = k * (√k * √k) * sin θ * exp k * exp (-(k * (1 - cos θ))) *
            (3 - 2 * (k * (1 - cos θ)) +
              1 / k * (1 - 3 * (k * (1 - cos θ)) + (k * (1 - cos θ)) ^ 2)) := by rw [hsk]; ring
    _ = k * √k * exp k *
          (√k * sin θ * exp (-(k * (1 - cos θ))) *
            (3 - 2 * (k * (1 - cos θ)) +
              1 / k * (1 - 3 * (k * (1 - cos θ)) + (k * (1 - cos θ)) ^ 2))) := by ring

/-! ### Global curvature bound and small-`σ` MVT threshold -/

private theorem two_exp_neg_three_halves_lt : 2 * exp (-(3 / 2 : ℝ)) < 4463 / 10000 := by
  have h1 : (145498 / 100000 : ℝ) ≤ exp (3 / 8) := by
    have := exp_ge_poly5 (3 / 8 : ℝ)
    norm_num at this ⊢; linarith
  have h2 : (145498 / 100000 : ℝ) ^ 4 ≤ exp (3 / 2) := by
    have hexp : exp (3 / 2 : ℝ) = (exp (3 / 8 : ℝ)) ^ 4 := by
      rw [← exp_natCast_mul]; congr 1; norm_num
    rw [hexp]
    exact pow_le_pow_left₀ (by norm_num) h1 4
  have h3 : (4481 / 1000 : ℝ) < exp (3 / 2) := by norm_num at h2 ⊢; linarith
  have h4 : exp (-(3 / 2 : ℝ)) = (exp (3 / 2 : ℝ))⁻¹ := exp_neg _
  rw [h4]
  have hpos : 0 < exp (3 / 2 : ℝ) := exp_pos _
  rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
  linarith

theorem curvHat_le_M2 {u e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 3 / 2) (hu : 0 ≤ u) :
    curvHat u e ≤ 4463 / 10000 := by
  unfold curvHat
  have hexp_pos : 0 < exp (-u) := exp_pos _
  have h_le_2e : exp (-u) * (2 * u - 1 + e * u * (1 - u)) ≤ 2 * exp (-(3 / 2 : ℝ)) := by
    by_cases hu1 : 1 ≤ u
    · have hquad : 2 * u - 1 + e * u * (1 - u) ≤ 2 * u - 1 := by
        have : e * u * (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he0 hu) (by linarith)
        linarith
      have hexp : 2 * u - 1 ≤ 2 * exp (u - 3 / 2) := by
        linarith [add_one_le_exp (u - 3 / 2)]
      calc
        exp (-u) * (2 * u - 1 + e * u * (1 - u))
            ≤ exp (-u) * (2 * exp (u - 3 / 2)) :=
              mul_le_mul_of_nonneg_left (hquad.trans hexp) hexp_pos.le
        _ = 2 * (exp (-u) * exp (u - 3 / 2)) := by ring
        _ = 2 * exp (-(3 / 2 : ℝ)) := by rw [← exp_add]; congr 2; ring
    · have hu1' : u ≤ 1 := le_of_not_ge hu1
      have hquad : 2 * u - 1 + e * u * (1 - u) ≤ (4 / 9 : ℝ) * (1 + u + u ^ 2 / 2) := by
        have h1 : e * u * (1 - u) ≤ (3 / 2) * u * (1 - u) := by
          have : 0 ≤ u * (1 - u) := by nlinarith
          nlinarith
        nlinarith [sq_nonneg (31 * u - 55 / 2)]
      have hexp_u : 1 + u + u ^ 2 / 2 ≤ exp u := by
        have := exp_ge_poly3 u
        have : 0 ≤ u ^ 3 / 6 := by positivity
        linarith
      have h49 : (4 / 9 : ℝ) ≤ 2 * exp (-(3 / 2 : ℝ)) := by
        have hp : (472 / 1000 : ℝ) ≤ exp (-(3 / 4 : ℝ)) := by
          have := exp_ge_poly5 (-(3 / 4 : ℝ))
          norm_num at this ⊢; linarith
        have hp2 : (472 / 1000 : ℝ) ^ 2 ≤ exp (-(3 / 2 : ℝ)) := by
          have : exp (-(3 / 2 : ℝ)) = (exp (-(3 / 4 : ℝ))) ^ 2 := by
            rw [← exp_natCast_mul]; congr 1; norm_num
          rw [this]
          exact pow_le_pow_left₀ (by norm_num) hp 2
        norm_num at hp2 ⊢; linarith
      calc
        exp (-u) * (2 * u - 1 + e * u * (1 - u))
            ≤ exp (-u) * ((4 / 9 : ℝ) * exp u) :=
              mul_le_mul_of_nonneg_left (hquad.trans (by linarith)) hexp_pos.le
        _ = (4 / 9 : ℝ) * (exp (-u) * exp u) := by ring
        _ = 4 / 9 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ ≤ 2 * exp (-(3 / 2 : ℝ)) := h49
  exact h_le_2e.trans two_exp_neg_three_halves_lt.le

theorem sin_div_ge {s : ℝ} (hs : 0 < s) (hspi : s ≤ π / 3) :
    1 - (37 / 100 : ℝ) * (1 - cos s) ≤ sin s / s := by
  have hs_le : s ≤ 105 / 100 := by linarith [pi_lt_d2]
  have hsin := sin_ge_poly3 hs.le
  have hcos := cos_le_poly4 hs.le
  rw [le_div_iff₀ hs]
  have h1 : 1 - cos s ≥ s ^ 2 / 2 - s ^ 4 / 24 := by linarith
  have h2 : s ^ 4 ≤ (111 / 100 : ℝ) * s ^ 2 := by
    have : s ^ 2 ≤ 111 / 100 := by nlinarith
    have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg s]
  nlinarith

theorem uA_mvt_bound {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 3 / 2) :
    2 * (4463 / 10000 : ℝ) < (1 - (37 / 100 : ℝ) * e * uA e) * exp (-(uA e)) := by
  have hd : 0 < 1 + (38 / 100 : ℝ) * e := by linarith
  have h1 : 0 < 1 - (37 / 100 : ℝ) * e * uA e := by
    unfold uA; rw [sub_pos, mul_div_assoc', div_lt_one hd]; nlinarith
  have hpoly : 2 * (4463 / 10000 : ℝ) < (1 - (37 / 100 : ℝ) * e * uA e) * poly3 (-(uA e)) := by
    suffices h : 0 < (1 + (38 / 100 : ℝ) * e) ^ 4 * ((1 - 37 / 100 * e * uA e) * poly3 (-(uA e)) - 2 * (4463 / 10000)) by
      have hd4 : 0 < (1 + (38 / 100 : ℝ) * e) ^ 4 := pow_pos hd 4
      nlinarith
    have hrew : (1 + (38 / 100 : ℝ) * e) ^ 4 * ((1 - 37 / 100 * e * uA e) * poly3 (-(uA e)) - 2 * (4463 / 10000)) =
        ((1 + (38 / 100 : ℝ) * e) - (37 / 100) * e * (1135 / 10000)) *
          ((1 + (38 / 100) * e) ^ 3 - (1135 / 10000) * (1 + (38 / 100) * e) ^ 2 +
            (1135 / 10000) ^ 2 / 2 * (1 + (38 / 100) * e) - (1135 / 10000) ^ 3 / 6) -
        2 * (4463 / 10000) * (1 + (38 / 100) * e) ^ 4 := by
      unfold uA poly3; field_simp [hd.ne']; ring
    rw [hrew]
    let a := e - (0 : ℝ); let b := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (81 / 16 : ℝ) * (((1 + (38 / 100 : ℝ) * e) - (37 / 100) * e * (1135 / 10000)) * ((1 + (38 / 100) * e) ^ 3 - (1135 / 10000) * (1 + (38 / 100) * e) ^ 2 + (1135 / 10000) ^ 2 / 2 * (1 + (38 / 100) * e) - (1135 / 10000) ^ 3 / 6) - 2 * (4463 / 10000) * (1 + (38 / 100) * e) ^ 4) =
        (4676917 / 48000000000 : ℝ) * b ^ 4
        + (41231606398351 / 19200000000000000 : ℝ) * a * b ^ 3
        + (44094762875531 / 6400000000000000 : ℝ) * a ^ 2 * b ^ 2
        + (138058683092533 / 19200000000000000 : ℝ) * a ^ 3 * b
        + (38825634477091 / 19200000000000000 : ℝ) * a ^ 4 := by
      dsimp only [a, b]; ring
    have h_pos : 0 < (81 / 16 : ℝ) * (((1 + (38 / 100 : ℝ) * e) - (37 / 100) * e * (1135 / 10000)) * ((1 + (38 / 100) * e) ^ 3 - (1135 / 10000) * (1 + (38 / 100) * e) ^ 2 + (1135 / 10000) ^ 2 / 2 * (1 + (38 / 100) * e) - (1135 / 10000) ^ 3 / 6) - 2 * (4463 / 10000) * (1 + (38 / 100) * e) ^ 4) := by
      rw [h_id]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb_pos : 0 < b := by dsimp only [a, b] at ha0 ⊢; linarith
        positivity
      · positivity
    linarith
  exact hpoly.trans_le (mul_le_mul_of_nonneg_left (poly3_le_exp _) h1.le)

theorem uB_crit_bound {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 3 / 2) :
    (3 / 2 : ℝ) * (4463 / 10000 : ℝ) < -curvHat (uB e) e := by
  unfold curvHat
  have hd : 0 < 1 + e / 3 := by linarith
  have huB0 : 0 < uB e := by unfold uB; positivity
  have huB1 : uB e ≤ 1215 / 10000 := by
    unfold uB; rw [div_le_iff₀ hd]; nlinarith
  have hfpos : 0 < 1 - 2 * uB e - e * uB e * (1 - uB e) := by
    have h1 : e * uB e ≤ 3 / 2 * (1215 / 10000) := by nlinarith
    have h2 : e * uB e * (1 - uB e) ≤ e * uB e :=
      mul_le_of_le_one_right (mul_nonneg he0 huB0.le) (by linarith)
    linarith
  have hpoly : (3 / 2 : ℝ) * (4463 / 10000 : ℝ) <
      poly3 (-(uB e)) * (1 - 2 * uB e - e * uB e * (1 - uB e)) := by
    suffices h : 0 < (1 + e / 3) ^ 5 * (poly3 (-(uB e)) * (1 - 2 * uB e - e * uB e * (1 - uB e)) - 3 / 2 * (4463 / 10000)) by
      have hd5 : 0 < (1 + e / 3) ^ 5 := pow_pos hd 5
      nlinarith
    have hrew : (1 + e / 3) ^ 5 * (poly3 (-(uB e)) * (1 - 2 * uB e - e * uB e * (1 - uB e)) - 3 / 2 * (4463 / 10000)) =
        ((1 + e / 3) ^ 3 - (1215 / 10000) * (1 + e / 3) ^ 2 +
          (1215 / 10000) ^ 2 / 2 * (1 + e / 3) - (1215 / 10000) ^ 3 / 6) *
          ((1 + e / 3) ^ 2 - (2 + e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) -
        3 / 2 * (4463 / 10000) * (1 + e / 3) ^ 5 := by
      unfold uB poly3; field_simp [hd.ne']; ring
    rw [hrew]
    let a := e - (0 : ℝ); let b := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (243 / 32 : ℝ) * (((1 + e / 3) ^ 3 - (1215 / 10000) * (1 + e / 3) ^ 2 + (1215 / 10000) ^ 2 / 2 * (1 + e / 3) - (1215 / 10000) ^ 3 / 6) * ((1 + e / 3) ^ 2 - (2 + e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - 3 / 2 * (4463 / 10000) * (1 + e / 3) ^ 5) =
        (14971478467 / 16000000000000 : ℝ) * b ^ 5
        + (1736732255146557 / 128000000000000000 : ℝ) * a * b ^ 4
        + (1590407915707557 / 32000000000000000 : ℝ) * a ^ 2 * b ^ 3
        + (4571548785985671 / 64000000000000000 : ℝ) * a ^ 3 * b ^ 2
        + (1224989509339557 / 32000000000000000 : ℝ) * a ^ 4 * b
        + (365731700806557 / 128000000000000000 : ℝ) * a ^ 5 := by
      dsimp only [a, b]; ring
    have h_pos : 0 < (243 / 32 : ℝ) * (((1 + e / 3) ^ 3 - (1215 / 10000) * (1 + e / 3) ^ 2 + (1215 / 10000) ^ 2 / 2 * (1 + e / 3) - (1215 / 10000) ^ 3 / 6) * ((1 + e / 3) ^ 2 - (2 + e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - 3 / 2 * (4463 / 10000) * (1 + e / 3) ^ 5) := by
      rw [h_id]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb_pos : 0 < b := by dsimp only [a, b] at ha0 ⊢; linarith
        positivity
      · positivity
    linarith
  have hle := mul_le_mul_of_nonneg_right (poly3_le_exp (-(uB e))) hfpos.le
  linarith

theorem uA_lt_uB {e : ℝ} (he0 : 0 ≤ e) : uA e < uB e := by
  unfold uA uB
  have hdA : 0 < 1 + (38 / 100 : ℝ) * e := by linarith
  have hdB : 0 < 1 + e / 3 := by linarith
  rw [div_lt_div_iff₀ hdA hdB]; nlinarith

/-! ### Log-concavity of `thirdHat` and inflection reduction -/

private theorem secant' {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    ∃ ξ ∈ Ioo a b, f b - f a = d ξ * (b - a) := by
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ f (Ioo a b) := fun x hx =>
    (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope f hab hc hf
  rw [(hd ξ ⟨hξ.1.le, hξ.2.le⟩).deriv] at he
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

private theorem polyP_strictAnti {e : ℝ} (he : 0 ≤ e) {x y : ℝ}
    (hx : x < y) (hy : y ≤ 3 / 2) : polyP y e < polyP x e := by
  have hdiff : polyP x e - polyP y e = (y - x) * (2 + e * (3 - x - y)) := by unfold polyP; ring
  have h1 : 0 < y - x := sub_pos.mpr hx
  have h2 : 0 < 2 + e * (3 - x - y) := by nlinarith
  linarith [mul_pos h1 h2]

theorem curvHat_strictMono_le_u0 {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    let e := (1 - c ^ 2) / c
    let u₀ := c / (1 + c)
    ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ u₀ → curvHat x e < curvHat y e := by
  intro e u₀ x y hx hxy hy
  have hcpos : 0 < c := by linarith
  have hepos : 0 < e := by dsimp only [e]; exact div_pos (by nlinarith) hcpos
  have hu0_lt : u₀ < 3 / 2 := by
    dsimp only [u₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hPu0 : polyP u₀ e = (1 + c ^ 2) / c := by
    dsimp only [u₀, e, polyP]; field_simp [hcpos.ne', (by linarith : (1 : ℝ) + c ≠ 0)]; ring
  have hd : ∀ z ∈ Icc x y, HasDerivAt (fun w => curvHat w e) (exp (-z) * polyP z e) z := by
    intro z _
    have h1 : HasDerivAt (fun w => exp (-w)) (-exp (-z)) z := by
      have := (hasDerivAt_id' z).fun_neg.exp
      convert this using 1; ring
    have h2 : HasDerivAt (fun w => 2 * w - 1 + e * w * (1 - w))
        (2 + e - 2 * e * z) z := by
      have ha : HasDerivAt (fun w => 2 * w - 1) 2 z := by
        simpa using ((hasDerivAt_id' z).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hb : HasDerivAt (fun w => e * w * (1 - w)) (e * (1 - 2 * z)) z := by
        have := ((hasDerivAt_id' z).const_mul e).fun_mul
          ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z))
        convert this using 1; ring
      convert ha.fun_add hb using 1; ring
    convert h1.fun_mul h2 using 1
    · ext w; rfl
    · unfold polyP; ring
  obtain ⟨ξ, hξ, hsec⟩ := secant' hxy hd
  have hPξ : 0 < polyP ξ e := by
    have h1 : polyP u₀ e < polyP ξ e :=
      polyP_strictAnti hepos.le (lt_of_lt_of_le hξ.2 hy) hu0_lt.le
    have h2 : 0 < (1 + c ^ 2) / c := by positivity
    linarith
  have hprod : 0 < exp (-ξ) * polyP ξ e * (y - x) := by
    have : 0 < y - x := sub_pos.mpr hxy
    positivity
  linarith

private theorem logThirdDeriv_strictAnti {e : ℝ} (he : 0 < e) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy2 : e * y < 2)
    (hPx : 0 < polyP x e) (hPy : 0 < polyP y e) :
    1 / (2 * y) - e / (2 * (2 - e * y)) + (-2 - 3 * e + 2 * e * y) / polyP y e - 1 <
      1 / (2 * x) - e / (2 * (2 - e * x)) + (-2 - 3 * e + 2 * e * x) / polyP x e - 1 := by
  have hy : 0 < y := hx.trans hxy
  have h1 : 1 / (2 * y) < 1 / (2 * x) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : e / (2 * (2 - e * x)) < e / (2 * (2 - e * y)) := by
    have hdx : 0 < 2 * (2 - e * x) := by nlinarith
    have hdy : 0 < 2 * (2 - e * y) := by nlinarith
    rw [div_lt_div_iff₀ hdx hdy]
    have hdiff : e * (2 * (2 - e * x)) - e * (2 * (2 - e * y)) = 2 * e ^ 2 * (y - x) := by ring
    have hpos : 0 < 2 * e ^ 2 * (y - x) := by
      have : 0 < y - x := sub_pos.mpr hxy
      positivity
    linarith
  have h3 : (-2 - 3 * e + 2 * e * y) / polyP y e < (-2 - 3 * e + 2 * e * x) / polyP x e := by
    rw [div_lt_div_iff₀ hPy hPx]
    have hdiff : (-2 - 3 * e + 2 * e * x) * polyP y e - (-2 - 3 * e + 2 * e * y) * polyP x e =
        (y - x) * (2 * (e * (x + y) / 2 - 1 - 3 / 2 * e) ^ 2 +
          (2 - (e * (y - x)) ^ 2 / 2) + 5 / 2 * e ^ 2) := by
      unfold polyP; ring
    have heyx : 0 < e * (y - x) := mul_pos he (sub_pos.mpr hxy)
    have heyx2 : e * (y - x) < 2 := by nlinarith
    have hpos : 0 < 2 * (e * (x + y) / 2 - 1 - 3 / 2 * e) ^ 2 +
        (2 - (e * (y - x)) ^ 2 / 2) + 5 / 2 * e ^ 2 := by
      have hsq : (e * (y - x)) ^ 2 < 4 := by nlinarith
      linarith [sq_nonneg (e * (x + y) / 2 - 1 - 3 / 2 * e), sq_nonneg e]
    linarith [mul_pos (sub_pos.mpr hxy) hpos]
  linarith

private theorem hasDerivAt_logThird {e z : ℝ} (hz : 0 < z) (h2 : e * z < 2) (hP : 0 < polyP z e) :
    HasDerivAt (fun w => log (w * (2 - e * w)) / 2 + log (polyP w e) - w)
      (1 / (2 * z) - e / (2 * (2 - e * z)) + (-2 - 3 * e + 2 * e * z) / polyP z e - 1) z := by
  have h2pos : 0 < 2 - e * z := by linarith
  have hmul : HasDerivAt (fun w => w * (2 - e * w)) (2 - 2 * e * z) z := by
    have := (hasDerivAt_id' z).fun_mul
      ((hasDerivAt_const z (2 : ℝ)).fun_sub ((hasDerivAt_id' z).const_mul e))
    convert this using 1; ring
  have hlog1 : HasDerivAt (fun w => log (w * (2 - e * w)) / 2)
      ((2 - 2 * e * z) / (z * (2 - e * z)) / 2) z :=
    (hmul.log (mul_pos hz h2pos).ne').div_const 2
  have hPd : HasDerivAt (fun w => polyP w e) (-2 - 3 * e + 2 * e * z) z := by
    have hlin : HasDerivAt (fun w => 3 - 2 * w) (-2) z := by
      have := (hasDerivAt_const z (3 : ℝ)).fun_sub ((hasDerivAt_id' z).const_mul (2 : ℝ))
      convert this using 1; ring
    have hq : HasDerivAt (fun w => e * (1 - 3 * w + w ^ 2)) (e * (-3 + 2 * z)) z := by
      have ha : HasDerivAt (fun w => 1 - 3 * w + w ^ 2) (-3 + 2 * z) z := by
        have := ((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id' z).const_mul (3 : ℝ))).fun_add
          ((hasDerivAt_id' z).pow 2)
        convert this using 1; ring
      exact ha.const_mul e
    convert hlin.fun_add hq using 1
    · ext w; unfold polyP; ring
    · ring
  have hlog2 : HasDerivAt (fun w => log (polyP w e)) ((-2 - 3 * e + 2 * e * z) / polyP z e) z :=
    hPd.log hP.ne'
  have hsum := (hlog1.fun_add hlog2).fun_sub (hasDerivAt_id' z)
  have hder : (2 - 2 * e * z) / (z * (2 - e * z)) / 2 + (-2 - 3 * e + 2 * e * z) / polyP z e - 1 =
      1 / (2 * z) - e / (2 * (2 - e * z)) + (-2 - 3 * e + 2 * e * z) / polyP z e - 1 := by
    have hpart : (2 - 2 * e * z) / (z * (2 - e * z)) / 2 =
        1 / (2 * z) - e / (2 * (2 - e * z)) := by
      field_simp [hz.ne', h2pos.ne']; ring
    rw [hpart]
  rwa [hder] at hsum

private theorem exp_logThird {e z : ℝ} (hz : 0 < z) (h2 : e * z < 2) (hP : 0 < polyP z e) :
    exp (log (z * (2 - e * z)) / 2 + log (polyP z e) - z) = thirdHat z e := by
  unfold thirdHat
  have h2pos : 0 < 2 - e * z := by linarith
  have hprod : 0 < z * (2 - e * z) := mul_pos hz h2pos
  have hsq : exp (log (z * (2 - e * z)) / 2) = √(z * (2 - e * z)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hprod]; congr 1; ring
  rw [sub_eq_add_neg, exp_add, exp_add, hsq, exp_log hP]
  ring

theorem thirdHat_min_on_Icc {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    let e := (1 - c ^ 2) / c
    let u₀ := c / (1 + c)
    ∀ {u₁ u : ℝ}, 0 < u₁ → u₁ ≤ u → u ≤ u₀ →
      min (thirdHat u₁ e) (thirdHat u₀ e) ≤ thirdHat u e := by
  intro e u₀ u₁ u hu1 h1 h2
  rcases h1.eq_or_lt with rfl | h1lt
  · exact min_le_left _ _
  rcases h2.eq_or_lt with rfl | h2lt
  · exact min_le_right _ _
  have hcpos : 0 < c := by linarith
  have hepos : 0 < e := by dsimp only [e]; exact div_pos (by nlinarith) hcpos
  have hu0_lt : u₀ < 3 / 2 := by
    dsimp only [u₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have heu0 : e * u₀ = 1 - c := by
    dsimp only [e, u₀]; field_simp [hcpos.ne', (by linarith : (1 : ℝ) + c ≠ 0)]; ring
  have hPu0 : polyP u₀ e = (1 + c ^ 2) / c := by
    dsimp only [u₀, e, polyP]; field_simp [hcpos.ne', (by linarith : (1 : ℝ) + c ≠ 0)]; ring
  have hPpos : ∀ z ∈ Icc u₁ u₀, 0 < polyP z e := by
    intro z hz
    rcases hz.2.eq_or_lt with rfl | hlt
    · rw [hPu0]; positivity
    · have := polyP_strictAnti hepos.le hlt hu0_lt.le
      have : 0 < (1 + c ^ 2) / c := by positivity
      linarith
  have hez : ∀ z ∈ Icc u₁ u₀, e * z < 2 := by
    intro z hz
    have : e * z ≤ e * u₀ := mul_le_mul_of_nonneg_left hz.2 hepos.le
    linarith
  let f := fun w => log (w * (2 - e * w)) / 2 + log (polyP w e) - w
  let f' := fun w => 1 / (2 * w) - e / (2 * (2 - e * w)) + (-2 - 3 * e + 2 * e * w) / polyP w e - 1
  have hf_le : min (f u₁) (f u₀) ≤ f u := by
    by_contra hlt
    have hlt1 : f u < f u₁ := lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
    have hlt2 : f u < f u₀ := lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
    obtain ⟨ξ₁, hξ1, hs1⟩ := secant' h1lt (fun z hz =>
      hasDerivAt_logThird (hu1.trans_le hz.1) (hez z ⟨hz.1, hz.2.trans h2lt.le⟩)
        (hPpos z ⟨hz.1, hz.2.trans h2lt.le⟩))
    obtain ⟨ξ₂, hξ2, hs2⟩ := secant' h2lt (fun z hz =>
      hasDerivAt_logThird (hu1.trans (h1lt.trans_le hz.1)) (hez z ⟨h1lt.le.trans hz.1, hz.2⟩)
        (hPpos z ⟨h1lt.le.trans hz.1, hz.2⟩))
    have hf1_neg : f' ξ₁ < 0 := by dsimp only [f, f'] at hlt1 ⊢; nlinarith [sub_pos.mpr h1lt]
    have hf2_pos : 0 < f' ξ₂ := by dsimp only [f, f'] at hlt2 ⊢; nlinarith [sub_pos.mpr h2lt]
    have hanti := logThirdDeriv_strictAnti hepos (hu1.trans hξ1.1) (hξ1.2.trans hξ2.1)
      (hez ξ₂ ⟨(h1lt.trans hξ2.1).le, hξ2.2.le⟩)
      (hPpos ξ₁ ⟨hξ1.1.le, (hξ1.2.trans h2lt).le⟩)
      (hPpos ξ₂ ⟨(h1lt.trans hξ2.1).le, hξ2.2.le⟩)
    dsimp only [f'] at hf1_neg hf2_pos
    linarith
  have h_u1 : exp (f u₁) = thirdHat u₁ e :=
    exp_logThird hu1 (hez u₁ ⟨le_rfl, (h1lt.trans h2lt).le⟩) (hPpos u₁ ⟨le_rfl, (h1lt.trans h2lt).le⟩)
  have h_u0 : exp (f u₀) = thirdHat u₀ e :=
    exp_logThird (hu1.trans (h1lt.trans h2lt)) (hez u₀ ⟨(h1lt.trans h2lt).le, le_rfl⟩) (hPpos u₀ ⟨(h1lt.trans h2lt).le, le_rfl⟩)
  have h_u : exp (f u) = thirdHat u e :=
    exp_logThird (hu1.trans h1lt) (hez u ⟨h1lt.le, h2lt.le⟩) (hPpos u ⟨h1lt.le, h2lt.le⟩)
  rw [← h_u1, ← h_u0, ← h_u]
  rcases le_total (f u₁) (f u₀) with hle | hle
  · rw [min_eq_left (exp_le_exp.mpr hle)]
    exact exp_le_exp.mpr (by linarith [min_eq_left hle])
  · rw [min_eq_right (exp_le_exp.mpr hle)]
    exact exp_le_exp.mpr (by linarith [min_eq_right hle])

theorem thirdHat_le_at_inflection {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    let e := (1 - c ^ 2) / c
    let u₀ := c / (1 + c)
    ∀ {u : ℝ}, u₀ ≤ u → e * u ≤ 2 → thirdHat u e ≤ thirdHat u₀ e := by
  intro e u₀ u hu heu
  have hcpos : 0 < c := by linarith
  have hepos : 0 < e := by dsimp only [e]; exact div_pos (by nlinarith) hcpos
  have hu0pos : 0 < u₀ := by dsimp only [u₀]; positivity
  have hu0_lt : u₀ < 3 / 2 := by
    dsimp only [u₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have heu0 : e * u₀ = 1 - c := by
    dsimp only [e, u₀]; field_simp [hcpos.ne', (by linarith : (1 : ℝ) + c ≠ 0)]; ring
  have hPu0 : polyP u₀ e = (1 + c ^ 2) / c := by
    dsimp only [u₀, e, polyP]; field_simp [hcpos.ne', (by linarith : (1 : ℝ) + c ≠ 0)]; ring
  have hth0_pos : 0 ≤ thirdHat u₀ e := by
    unfold thirdHat
    have : 0 ≤ polyP u₀ e := by rw [hPu0]; positivity
    positivity
  rcases hu.eq_or_lt with rfl | hult
  · exact le_rfl
  by_cases hP : polyP u e ≤ 0
  · have : thirdHat u e ≤ 0 := by
      unfold thirdHat
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hP
    exact this.trans hth0_pos
  have hPpos_u : 0 < polyP u e := not_le.mp hP
  rcases heu.eq_or_lt with heu_eq | heu_lt
  · have : thirdHat u e = 0 := by
      unfold thirdHat; rw [heu_eq, sub_self, mul_zero, sqrt_zero, zero_mul, zero_mul]
    rw [this]; exact hth0_pos
  have hu_lt : u < 3 / 2 := by
    by_contra hge
    exact (polyP_nonpos_of_ge hepos.le (not_lt.mp hge) heu_lt.le).not_gt hPpos_u
  have hPpos : ∀ z ∈ Icc u₀ u, 0 < polyP z e := by
    intro z hz
    rcases hz.2.eq_or_lt with rfl | hlt
    · exact hPpos_u
    · linarith [polyP_strictAnti hepos.le hlt hu_lt.le]
  have hez : ∀ z ∈ Icc u₀ u, e * z < 2 := fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2 hepos.le) heu_lt
  let f := fun w => log (w * (2 - e * w)) / 2 + log (polyP w e) - w
  let f' := fun w => 1 / (2 * w) - e / (2 * (2 - e * w)) + (-2 - 3 * e + 2 * e * w) / polyP w e - 1
  obtain ⟨ξ, hξ, hsec⟩ := secant' hult (fun z hz =>
    hasDerivAt_logThird (hu0pos.trans_le hz.1) (hez z hz) (hPpos z hz))
  have hf'_u0 : f' u₀ = (c ^ 2 - 3) / (c ^ 2 + 1) := by
    dsimp only [f']
    rw [mul_assoc 2 e u₀, heu0, hPu0]
    have h1c : (0 : ℝ) < 1 + c := by linarith
    have h2c : (0 : ℝ) < 1 + c ^ 2 := by positivity
    have hnum : -2 - 3 * e + 2 * (1 - c) = (c ^ 2 - 3) / c := by
      dsimp only [e]; field_simp [hcpos.ne']; ring
    have hpart1 : 1 / (2 * u₀) - e / (2 * (2 - (1 - c))) - 1 = 0 := by
      have h2m : 2 - (1 - c) = 1 + c := by ring
      rw [h2m]
      dsimp only [u₀, e]; field_simp [hcpos.ne', h1c.ne']; ring
    have hpart2 : (-2 - 3 * e + 2 * (1 - c)) / ((1 + c ^ 2) / c) = (c ^ 2 - 3) / (c ^ 2 + 1) := by
      rw [hnum]; field_simp [hcpos.ne', h2c.ne']; ring
    linarith
  have hf'_u0_neg : f' u₀ < 0 := by
    rw [hf'_u0]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hanti := logThirdDeriv_strictAnti hepos hu0pos hξ.1 (hez ξ ⟨hξ.1.le, hξ.2.le⟩)
    (hPpos u₀ ⟨le_rfl, hult.le⟩) (hPpos ξ ⟨hξ.1.le, hξ.2.le⟩)
  have hfu_lt : f u < f u₀ := by
    dsimp only [f, f'] at hf'_u0_neg ⊢
    nlinarith [sub_pos.mpr hult]
  have h_u0 : exp (f u₀) = thirdHat u₀ e :=
    exp_logThird hu0pos (hez u₀ ⟨le_rfl, hult.le⟩) (hPpos u₀ ⟨le_rfl, hult.le⟩)
  have h_u : exp (f u) = thirdHat u e :=
    exp_logThird (hu0pos.trans hult) heu_lt hPpos_u
  rw [← h_u0, ← h_u]
  exact (exp_lt_exp.mpr hfu_lt).le

theorem thirdHat_at_inflection {c : ℝ} (hc0 : 0 < c) :
    thirdHat (c / (1 + c)) ((1 - c ^ 2) / c) = (1 + c ^ 2) / √c * exp (-(c / (1 + c))) := by
  unfold thirdHat polyP
  have h1c : (0 : ℝ) < 1 + c := by linarith
  have harg : c / (1 + c) * (2 - (1 - c ^ 2) / c * (c / (1 + c))) = c := by
    field_simp [hc0.ne', h1c.ne']; ring
  have hP : 3 - 2 * (c / (1 + c)) +
      (1 - c ^ 2) / c * (1 - 3 * (c / (1 + c)) + (c / (1 + c)) ^ 2) = (1 + c ^ 2) / c := by
    field_simp [hc0.ne', h1c.ne']; ring
  rw [harg, hP]
  have hsq : √c * ((1 + c ^ 2) / c) = (1 + c ^ 2) / √c := by
    have hsc : √c ≠ 0 := (sqrt_pos.mpr hc0).ne'
    calc
      √c * ((1 + c ^ 2) / c) = √c * ((1 + c ^ 2) / (√c * √c)) := by rw [mul_self_sqrt hc0.le]
      _ = (1 + c ^ 2) / √c := by field_simp [hsc]
  calc
    √c * exp (-(c / (1 + c))) * ((1 + c ^ 2) / c)
        = (√c * ((1 + c ^ 2) / c)) * exp (-(c / (1 + c))) := by ring
    _ = (1 + c ^ 2) / √c * exp (-(c / (1 + c))) := by rw [hsq]

/-! ### Endpoint bounds on `thirdHat` at `uA`, `uB`, and `u₀` -/

theorem thirdHat_uA_ge_R1 {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    (115 / 100 : ℝ) ≤ thirdHat (uA e) e := by
  unfold thirdHat
  have hd : 0 < 1 + (38 / 100 : ℝ) * e := by linarith
  have huA0 : 0 ≤ uA e := by unfold uA; positivity
  have huA1 : uA e ≤ 1135 / 10000 := by unfold uA; rw [div_le_iff₀ hd]; nlinarith
  have hsq_in : (4658 / 10000 : ℝ) ^ 2 ≤ uA e * (2 - e * uA e) := by
    suffices h : 0 ≤ (1 + (38 / 100 : ℝ) * e) ^ 2 * (uA e * (2 - e * uA e) - (4658 / 10000) ^ 2) by
      have hd2 : 0 < (1 + (38 / 100 : ℝ) * e) ^ 2 := pow_pos hd 2
      nlinarith
    have hrew : (1 + (38 / 100 : ℝ) * e) ^ 2 * (uA e * (2 - e * uA e) - (4658 / 10000) ^ 2) =
        (1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) -
        (4658 / 10000) ^ 2 * (1 + (38 / 100) * e) ^ 2 := by
      unfold uA; field_simp [hd.ne']
    rw [hrew]
    let a := e - (0 : ℝ); let b := (1 / 10 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (1 / 100 : ℝ) * ((1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) - (4658 / 10000) ^ 2 * (1 + (38 / 100) * e) ^ 2) =
        (250759 / 25000000 : ℝ) * b ^ 2
        + (272720059 / 25000000000 : ℝ) * a * b
        + (3532113749 / 6250000000000 : ℝ) * a ^ 2 := by
      dsimp only [a, b]; ring
    have h_nn : 0 ≤ (1 / 100 : ℝ) * ((1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) - (4658 / 10000) ^ 2 * (1 + (38 / 100) * e) ^ 2) := by rw [h_id]; positivity
    linarith
  have hsq : (4658 / 10000 : ℝ) ≤ √(uA e * (2 - e * uA e)) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 4658 / 10000)]
    exact sqrt_le_sqrt hsq_in
  have hexp : (8926 / 10000 : ℝ) ≤ exp (-(uA e)) := by
    have h1 : (8926 / 10000 : ℝ) ≤ poly3 (-(1135 / 10000 : ℝ)) := by unfold poly3; norm_num
    exact h1.trans ((poly3_anti_neg huA1).trans (poly3_le_exp _))
  have hP : (2773 / 1000 : ℝ) ≤ polyP (uA e) e := by
    unfold polyP; nlinarith [sq_nonneg (uA e)]
  have h12 : (4658 / 10000 : ℝ) * (8926 / 10000) ≤ √(uA e * (2 - e * uA e)) * exp (-(uA e)) :=
    mul_le_mul hsq hexp (by norm_num) (sqrt_nonneg _)
  have h123 : (4658 / 10000 : ℝ) * (8926 / 10000) * (2773 / 1000) ≤
      √(uA e * (2 - e * uA e)) * exp (-(uA e)) * polyP (uA e) e :=
    mul_le_mul h12 hP (by norm_num) (by positivity)
  linarith

private theorem uB_sqrt_lb {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 3 / 2) :
    (492 / 1000 + 60 / 1000 * e) / (1 + e / 3) ≤ √(uB e * (2 - e * uB e)) := by
  have hd : 0 < 1 + e / 3 := by linarith
  have hpos : 0 ≤ (492 / 1000 + 60 / 1000 * e) / (1 + e / 3) := by positivity
  rw [← sqrt_sq hpos]
  apply sqrt_le_sqrt
  suffices h : 0 ≤ (1 + e / 3) ^ 2 * (uB e * (2 - e * uB e) - ((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) ^ 2) by
    have hd2 : 0 < (1 + e / 3) ^ 2 := pow_pos hd 2
    nlinarith
  have hrew : (1 + e / 3) ^ 2 * (uB e * (2 - e * uB e) - ((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) ^ 2) =
      (1215 / 10000) * (2 * (1 + e / 3) - e * (1215 / 10000)) -
      (492 / 1000 + 60 / 1000 * e) ^ 2 := by
    unfold uB; field_simp [hd.ne']
  rw [hrew]
  let a := e - (0 : ℝ); let b := (3 / 2 : ℝ) - e
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (9 / 4 : ℝ) * ((1215 / 10000) * (2 * (1 + e / 3) - e * (1215 / 10000)) - (492 / 1000 + 60 / 1000 * e) ^ 2) =
      (117 / 125000 : ℝ) * b ^ 2
      + (101349 / 8000000 : ℝ) * a * b
      + (29061 / 8000000 : ℝ) * a ^ 2 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (9 / 4 : ℝ) * ((1215 / 10000) * (2 * (1 + e / 3) - e * (1215 / 10000)) - (492 / 1000 + 60 / 1000 * e) ^ 2) := by rw [h_id]; positivity
  linarith

theorem thirdHat_uB_ge_R1 {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10) :
    (1192 / 1000 : ℝ) ≤ thirdHat (uB e) e := by
  unfold thirdHat
  have hd : 0 < 1 + e / 3 := by linarith
  have huB1 : uB e ≤ 1215 / 10000 := by unfold uB; rw [div_le_iff₀ hd]; nlinarith
  have hsq := uB_sqrt_lb he0 (by linarith)
  have hexp : (8855 / 10000 : ℝ) ≤ exp (-(uB e)) := by
    have h1 : (8855 / 10000 : ℝ) ≤ poly3 (-(1215 / 10000 : ℝ)) := by unfold poly3; norm_num
    exact h1.trans ((poly3_anti_neg huB1).trans (poly3_le_exp _))
  have hP0 : 0 ≤ polyP (uB e) e := by unfold polyP; nlinarith [sq_nonneg (uB e)]
  have hprod : ((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8855 / 10000) * polyP (uB e) e ≤
      √(uB e * (2 - e * uB e)) * exp (-(uB e)) * polyP (uB e) e := by
    have h12 := mul_le_mul hsq hexp (by norm_num) (sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right h12 hP0
  suffices h : 0 ≤ (1 + e / 3) ^ 3 * (((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8855 / 10000) * polyP (uB e) e - 1192 / 1000) by
    have hd3 : 0 < (1 + e / 3) ^ 3 := pow_pos hd 3
    nlinarith
  have hrew : (1 + e / 3) ^ 3 * (((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8855 / 10000) * polyP (uB e) e - 1192 / 1000) =
      (492 / 1000 + 60 / 1000 * e) * (8855 / 10000) *
        ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) +
          e * (1215 / 10000) ^ 2) -
      (1192 / 1000) * (1 + e / 3) ^ 3 := by
    unfold uB polyP; field_simp [hd.ne']; ring
  rw [hrew]
  let a := e - (0 : ℝ); let b := (1 / 10 : ℝ) - e
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (1 / 10000 : ℝ) * ((492 / 1000 + 60 / 1000 * e) * (8855 / 10000) * ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - (1192 / 1000) * (1 + e / 3) ^ 3) =
      (4565581 / 500000000 : ℝ) * b ^ 4
      + (878132194817 / 20000000000000 : ℝ) * a * b ^ 3
      + (9378227847917 / 120000000000000 : ℝ) * a ^ 2 * b ^ 2
      + (1032067408493 / 16875000000000 : ℝ) * a ^ 3 * b
      + (19206384632417 / 1080000000000000 : ℝ) * a ^ 4 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (1 / 10000 : ℝ) * ((492 / 1000 + 60 / 1000 * e) * (8855 / 10000) * ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - (1192 / 1000) * (1 + e / 3) ^ 3) := by rw [h_id]; positivity
  linarith

theorem thirdHat_uA_ge_R2 {e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 2) :
    (111 / 100 : ℝ) ≤ thirdHat (uA e) e := by
  unfold thirdHat
  have hd : 0 < 1 + (38 / 100 : ℝ) * e := by linarith
  have huA1 : uA e ≤ 11 / 100 := by unfold uA; rw [div_le_iff₀ hd]; nlinarith
  have hsq : (476 / 1000 + 68 / 1000 * e) / (1 + (38 / 100 : ℝ) * e) ≤
      √(uA e * (2 - e * uA e)) := by
    have hpos : 0 ≤ (476 / 1000 + 68 / 1000 * e) / (1 + (38 / 100 : ℝ) * e) := by positivity
    rw [← sqrt_sq hpos]
    apply sqrt_le_sqrt
    suffices h : 0 ≤ (1 + (38 / 100 : ℝ) * e) ^ 2 * (uA e * (2 - e * uA e) - ((476 / 1000 + 68 / 1000 * e) / (1 + 38 / 100 * e)) ^ 2) by
      have hd2 : 0 < (1 + (38 / 100 : ℝ) * e) ^ 2 := pow_pos hd 2
      nlinarith
    have hrew : (1 + (38 / 100 : ℝ) * e) ^ 2 * (uA e * (2 - e * uA e) - ((476 / 1000 + 68 / 1000 * e) / (1 + 38 / 100 * e)) ^ 2) =
        (1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) -
        (476 / 1000 + 68 / 1000 * e) ^ 2 := by
      unfold uA; field_simp [hd.ne']
    rw [hrew]
    let a := e - (1 / 10 : ℝ); let b := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (49 / 25 : ℝ) * ((1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) - (476 / 1000 + 68 / 1000 * e) ^ 2) =
        (248387 / 200000000 : ℝ) * b ^ 2
        + (33219 / 2500000 : ℝ) * a * b
        + (23861 / 8000000 : ℝ) * a ^ 2 := by
      dsimp only [a, b]; ring
    have h_nn : 0 ≤ (49 / 25 : ℝ) * ((1135 / 10000) * (2 * (1 + (38 / 100) * e) - e * (1135 / 10000)) - (476 / 1000 + 68 / 1000 * e) ^ 2) := by rw [h_id]; positivity
    linarith
  have hexp : (8958 / 10000 : ℝ) ≤ exp (-(uA e)) := by
    have h1 : (8958 / 10000 : ℝ) ≤ poly3 (-(11 / 100 : ℝ)) := by unfold poly3; norm_num
    exact h1.trans ((poly3_anti_neg huA1).trans (poly3_le_exp _))
  have hP0 : 0 ≤ polyP (uA e) e := by unfold polyP; nlinarith [sq_nonneg (uA e)]
  have hprod : ((476 / 1000 + 68 / 1000 * e) / (1 + (38 / 100 : ℝ) * e)) * (8958 / 10000) * polyP (uA e) e ≤
      √(uA e * (2 - e * uA e)) * exp (-(uA e)) * polyP (uA e) e := by
    have h12 := mul_le_mul hsq hexp (by norm_num) (sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right h12 hP0
  suffices h : 0 ≤ (1 + (38 / 100 : ℝ) * e) ^ 3 * (((476 / 1000 + 68 / 1000 * e) / (1 + 38 / 100 * e)) * (8958 / 10000) * polyP (uA e) e - 111 / 100) by
    have hd3 : 0 < (1 + (38 / 100 : ℝ) * e) ^ 3 := pow_pos hd 3
    nlinarith
  have hrew : (1 + (38 / 100 : ℝ) * e) ^ 3 * (((476 / 1000 + 68 / 1000 * e) / (1 + 38 / 100 * e)) * (8958 / 10000) * polyP (uA e) e - 111 / 100) =
      (476 / 1000 + 68 / 1000 * e) * (8958 / 10000) *
        ((3 + e) * (1 + (38 / 100) * e) ^ 2 - (2 + 3 * e) * (1135 / 10000) * (1 + (38 / 100) * e) +
          e * (1135 / 10000) ^ 2) -
      (111 / 100) * (1 + (38 / 100) * e) ^ 3 := by
    unfold uA polyP; field_simp [hd.ne']; ring
  rw [hrew]
  let a := e - (1 / 10 : ℝ); let b := (3 / 2 : ℝ) - e
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (2401 / 625 : ℝ) * ((476 / 1000 + 68 / 1000 * e) * (8958 / 10000) * ((3 + e) * (1 + (38 / 100) * e) ^ 2 - (2 + 3 * e) * (1135 / 10000) * (1 + (38 / 100) * e) + e * (1135 / 10000) ^ 2) - (111 / 100) * (1 + (38 / 100) * e) ^ 3) =
      (43256232189717 / 500000000000000 : ℝ) * b ^ 4
      + (70748857700319 / 125000000000000 : ℝ) * a * b ^ 3
      + (376805832181761 / 250000000000000 : ℝ) * a ^ 2 * b ^ 2
      + (9259081765257 / 5000000000000 : ℝ) * a ^ 3 * b
      + (17157245727057 / 20000000000000 : ℝ) * a ^ 4 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (2401 / 625 : ℝ) * ((476 / 1000 + 68 / 1000 * e) * (8958 / 10000) * ((3 + e) * (1 + (38 / 100) * e) ^ 2 - (2 + 3 * e) * (1135 / 10000) * (1 + (38 / 100) * e) + e * (1135 / 10000) ^ 2) - (111 / 100) * (1 + (38 / 100) * e) ^ 3) := by rw [h_id]; positivity
  linarith

theorem thirdHat_uB_ge_R2 {e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 2) :
    (1135 / 1000 : ℝ) + (35 / 1000 : ℝ) * e ≤ thirdHat (uB e) e := by
  unfold thirdHat
  have hd : 0 < 1 + e / 3 := by linarith
  have huB1 : uB e ≤ 118 / 1000 := by unfold uB; rw [div_le_iff₀ hd]; nlinarith
  have hsq := uB_sqrt_lb (by linarith) he1
  have hexp : (8886 / 10000 : ℝ) ≤ exp (-(uB e)) := by
    have h1 : (8886 / 10000 : ℝ) ≤ poly3 (-(118 / 1000 : ℝ)) := by unfold poly3; norm_num
    exact h1.trans ((poly3_anti_neg huB1).trans (poly3_le_exp _))
  have hP0 : 0 ≤ polyP (uB e) e := by unfold polyP; nlinarith [sq_nonneg (uB e)]
  have hprod : ((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8886 / 10000) * polyP (uB e) e ≤
      √(uB e * (2 - e * uB e)) * exp (-(uB e)) * polyP (uB e) e := by
    have h12 := mul_le_mul hsq hexp (by norm_num) (sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right h12 hP0
  suffices h : 0 ≤ (1 + e / 3) ^ 3 * (((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8886 / 10000) * polyP (uB e) e - (1135 / 1000 + 35 / 1000 * e)) by
    have hd3 : 0 < (1 + e / 3) ^ 3 := pow_pos hd 3
    nlinarith
  have hrew : (1 + e / 3) ^ 3 * (((492 / 1000 + 60 / 1000 * e) / (1 + e / 3)) * (8886 / 10000) * polyP (uB e) e - (1135 / 1000 + 35 / 1000 * e)) =
      (492 / 1000 + 60 / 1000 * e) * (8886 / 10000) *
        ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) +
          e * (1215 / 10000) ^ 2) -
      (1135 / 1000 + 35 / 1000 * e) * (1 + e / 3) ^ 3 := by
    unfold uB polyP; field_simp [hd.ne']; ring
  rw [hrew]
  let a := e - (1 / 10 : ℝ); let b := (3 / 2 : ℝ) - e
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (2401 / 625 : ℝ) * ((492 / 1000 + 60 / 1000 * e) * (8886 / 10000) * ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - (1135 / 1000 + 35 / 1000 * e) * (1 + e / 3) ^ 3) =
      (24444191223529 / 300000000000000 : ℝ) * b ^ 4
      + (336294419564159 / 675000000000000 : ℝ) * a * b ^ 3
      + (62098170613031 / 50000000000000 : ℝ) * a ^ 2 * b ^ 2
      + (35868560403123 / 25000000000000 : ℝ) * a ^ 3 * b
      + (12545802158211 / 20000000000000 : ℝ) * a ^ 4 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (2401 / 625 : ℝ) * ((492 / 1000 + 60 / 1000 * e) * (8886 / 10000) * ((3 + e) * (1 + e / 3) ^ 2 - (2 + 3 * e) * (1215 / 10000) * (1 + e / 3) + e * (1215 / 10000) ^ 2) - (1135 / 1000 + 35 / 1000 * e) * (1 + e / 3) ^ 3) := by rw [h_id]; positivity
  linarith

theorem thirdHat_u0_ge_R1 {c : ℝ} (hc0 : 95 / 100 ≤ c) (hc1 : c ≤ 1) :
    (1192 / 1000 : ℝ) ≤ thirdHat (c / (1 + c)) ((1 - c ^ 2) / c) := by
  have hcpos : 0 < c := by linarith
  have h1c : (0 : ℝ) < 1 + c := by linarith
  rw [thirdHat_at_inflection hcpos]
  have hsq : √c ≤ (c + 1) / 2 := by
    have h1 := sqrt_mul_le_amgm (a := 1) (x := c) (y := 1) (by norm_num) hcpos.le (by norm_num)
    simpa using h1
  have hexp : poly3 (-(c / (1 + c))) ≤ exp (-(c / (1 + c))) := poly3_le_exp _
  have hscpos : 0 < √c := sqrt_pos.mpr hcpos
  have hrhs : (1 + c ^ 2) / √c * exp (-(c / (1 + c))) =
      (1 + c ^ 2) * exp (-(c / (1 + c))) / √c := by ring
  rw [hrhs, le_div_iff₀ hscpos]
  have h1 : (1192 / 1000 : ℝ) * √c ≤ (1192 / 1000) * ((c + 1) / 2) := by linarith
  have h2 : (1 + c ^ 2) * poly3 (-(c / (1 + c))) ≤ (1 + c ^ 2) * exp (-(c / (1 + c))) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  suffices h : 0 ≤ (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1192 / 1000) * (c + 1) / 2) by
    have h1c3 : 0 < (1 + c) ^ 3 := pow_pos h1c 3
    nlinarith
  have hrew : (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1192 / 1000) * (c + 1) / 2) =
      (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) -
      (1192 / 1000) * (c + 1) / 2 * (1 + c) ^ 3 := by
    unfold poly3; field_simp [h1c.ne']; ring
  rw [hrew]
  let a := c - (19 / 20 : ℝ); let b := (1 : ℝ) - c
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (1 / 3200000 : ℝ) * ((1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - (1192 / 1000) * (c + 1) / 2 * (1 + c) ^ 3) =
      (4538471 / 240000000 : ℝ) * b ^ 5
      + (945807 / 5000000 : ℝ) * a * b ^ 4
      + (1751623 / 3000000 : ℝ) * a ^ 2 * b ^ 3
      + (241967 / 300000 : ℝ) * a ^ 3 * b ^ 2
      + (1309 / 2500 : ℝ) * a ^ 4 * b
      + (49 / 375 : ℝ) * a ^ 5 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (1 / 3200000 : ℝ) * ((1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - (1192 / 1000) * (c + 1) / 2 * (1 + c) ^ 3) := by rw [h_id]; positivity
  linarith

theorem thirdHat_u0_le_R1 {c : ℝ} (hc0 : 95 / 100 ≤ c) (hc1 : c ≤ 1) :
    thirdHat (c / (1 + c)) ((1 - c ^ 2) / c) ≤ 1216 / 1000 := by
  have hcpos : 0 < c := by linarith
  have h1c : (0 : ℝ) < 1 + c := by linarith
  rw [thirdHat_at_inflection hcpos]
  have hsq : 1 - (52 / 100 : ℝ) * (1 - c) ≤ √c := by
    have hpos : 0 ≤ 1 - (52 / 100 : ℝ) * (1 - c) := by linarith
    rw [← sqrt_sq hpos]
    apply sqrt_le_sqrt
    nlinarith
  have hexp : poly3 (c / (1 + c)) ≤ exp (c / (1 + c)) := poly3_le_exp _
  have hscpos : 0 < √c := sqrt_pos.mpr hcpos
  have hexp_pos : 0 < exp (c / (1 + c)) := exp_pos _
  have hlhs : (1 + c ^ 2) / √c * exp (-(c / (1 + c))) =
      (1 + c ^ 2) / (√c * exp (c / (1 + c))) := by
    rw [exp_neg]; field_simp [hscpos.ne', hexp_pos.ne']
  rw [hlhs, div_le_iff₀ (mul_pos hscpos hexp_pos)]
  have h1 : (1 - (52 / 100 : ℝ) * (1 - c)) * poly3 (c / (1 + c)) ≤ √c * exp (c / (1 + c)) := by
    have hp : 0 ≤ poly3 (c / (1 + c)) := by unfold poly3; positivity
    exact mul_le_mul hsq hexp hp hscpos.le
  suffices h : 0 ≤ (1 + c) ^ 3 * ((1216 / 1000) * (1 - 52 / 100 * (1 - c)) * poly3 (c / (1 + c)) - (1 + c ^ 2)) by
    have h1c3 : 0 < (1 + c) ^ 3 := pow_pos h1c 3
    nlinarith
  have hrew : (1 + c) ^ 3 * ((1216 / 1000) * (1 - 52 / 100 * (1 - c)) * poly3 (c / (1 + c)) - (1 + c ^ 2)) =
      (1216 / 1000) * (1 - 52 / 100 * (1 - c)) *
        ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) -
      (1 + c ^ 2) * (1 + c) ^ 3 := by
    unfold poly3; field_simp [h1c.ne']
  rw [hrew]
  let a := c - (19 / 20 : ℝ); let b := (1 : ℝ) - c
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (1 / 3200000 : ℝ) * ((1216 / 1000) * (1 - 52 / 100 * (1 - c)) * ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) - (1 + c ^ 2) * (1 + c) ^ 3) =
      (990757267 / 6000000000 : ℝ) * b ^ 5
      + (43770937 / 62500000 : ℝ) * a * b ^ 4
      + (42096581 / 37500000 : ℝ) * a ^ 2 * b ^ 3
      + (191099 / 234375 : ℝ) * a ^ 3 * b ^ 2
      + (3729 / 15625 : ℝ) * a ^ 4 * b
      + (4 / 375 : ℝ) * a ^ 5 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (1 / 3200000 : ℝ) * ((1216 / 1000) * (1 - 52 / 100 * (1 - c)) * ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) - (1 + c ^ 2) * (1 + c) ^ 3) := by rw [h_id]; positivity
  linarith

theorem thirdHat_u0_ge_R2 {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    (1135 / 1000 : ℝ) + (35 / 1000 : ℝ) * ((1 - c ^ 2) / c) ≤
      thirdHat (c / (1 + c)) ((1 - c ^ 2) / c) := by
  have hcpos : 0 < c := by linarith
  have h1c : (0 : ℝ) < 1 + c := by linarith
  rw [thirdHat_at_inflection hcpos]
  have hexp : poly3 (-(c / (1 + c))) ≤ exp (-(c / (1 + c))) := poly3_le_exp _
  have hscpos : 0 < √c := sqrt_pos.mpr hcpos
  have htgt_pos : 0 ≤ (1135 / 1000 : ℝ) + (35 / 1000 : ℝ) * ((1 - c ^ 2) / c) := by
    have : 0 ≤ (1 - c ^ 2) / c := div_nonneg (by nlinarith) hcpos.le
    linarith
  have hrhs : (1 + c ^ 2) / √c * exp (-(c / (1 + c))) =
      (1 + c ^ 2) * exp (-(c / (1 + c))) / √c := by ring
  rw [hrhs, le_div_iff₀ hscpos]
  have h2 : (1 + c ^ 2) * poly3 (-(c / (1 + c))) ≤ (1 + c ^ 2) * exp (-(c / (1 + c))) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  by_cases hmid : c ≤ 3 / 4
  · have hsq : √c ≤ (c + 16 / 25) / (8 / 5) := by
      have h1 := sqrt_mul_le_amgm (a := 5 / 4) (x := c) (y := 1) (by norm_num) hcpos.le (by norm_num)
      rw [mul_one] at h1
      have h2' : (5 / 4 * c + 1 / (5 / 4)) / 2 = (c + 16 / 25) / (8 / 5) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsq htgt_pos
    suffices h : 0 ≤ c * (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1135 / 1000 + 35 / 1000 * ((1 - c ^ 2) / c)) * ((c + 16 / 25) / (8 / 5))) by
      have hpos : 0 < c * (1 + c) ^ 3 := mul_pos hcpos (pow_pos h1c 3)
      nlinarith
    have hrew : c * (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1135 / 1000 + 35 / 1000 * ((1 - c ^ 2) / c)) * ((c + 16 / 25) / (8 / 5))) =
        c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) -
        ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 16 / 25) / (8 / 5)) * (1 + c) ^ 3 := by
      unfold poly3; field_simp [hcpos.ne', h1c.ne']; ring
    rw [hrew]
    let a := c - (1 / 2 : ℝ); let b := (3 / 4 : ℝ) - c
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (1 / 4096 : ℝ) * (c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 16 / 25) / (8 / 5)) * (1 + c) ^ 3) =
        (5077 / 61440 : ℝ) * b ^ 6
        + (138467 / 307200 : ℝ) * a * b ^ 5
        + (6040139 / 6144000 : ℝ) * a ^ 2 * b ^ 4
        + (1131233 / 1024000 : ℝ) * a ^ 3 * b ^ 3
        + (5706041 / 8192000 : ℝ) * a ^ 4 * b ^ 2
        + (418277 / 1638400 : ℝ) * a ^ 5 * b
        + (1591679 / 32768000 : ℝ) * a ^ 6 := by
      dsimp only [a, b]; ring
    have h_nn : 0 ≤ (1 / 4096 : ℝ) * (c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 16 / 25) / (8 / 5)) * (1 + c) ^ 3) := by rw [h_id]; positivity
    linarith
  · have hmid' : 3 / 4 ≤ c := le_of_not_ge hmid
    have hsq : √c ≤ (c + 81 / 100) / (9 / 5) := by
      have h1 := sqrt_mul_le_amgm (a := 10 / 9) (x := c) (y := 1) (by norm_num) hcpos.le (by norm_num)
      rw [mul_one] at h1
      have h2' : (10 / 9 * c + 1 / (10 / 9)) / 2 = (c + 81 / 100) / (9 / 5) := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsq htgt_pos
    suffices h : 0 ≤ c * (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1135 / 1000 + 35 / 1000 * ((1 - c ^ 2) / c)) * ((c + 81 / 100) / (9 / 5))) by
      have hpos : 0 < c * (1 + c) ^ 3 := mul_pos hcpos (pow_pos h1c 3)
      nlinarith
    have hrew : c * (1 + c) ^ 3 * ((1 + c ^ 2) * poly3 (-(c / (1 + c))) - (1135 / 1000 + 35 / 1000 * ((1 - c ^ 2) / c)) * ((c + 81 / 100) / (9 / 5))) =
        c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) -
        ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 81 / 100) / (9 / 5)) * (1 + c) ^ 3 := by
      unfold poly3; field_simp [hcpos.ne', h1c.ne']; ring
    rw [hrew]
    let a := c - (3 / 4 : ℝ); let b := (1 : ℝ) - c
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have h_id : (1 / 4096 : ℝ) * (c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 81 / 100) / (9 / 5)) * (1 + c) ^ 3) =
        (178943 / 3072000 : ℝ) * b ^ 6
        + (17453057 / 36864000 : ℝ) * a * b ^ 5
        + (15701729 / 9216000 : ℝ) * a ^ 2 * b ^ 4
        + (7744249 / 2304000 : ℝ) * a ^ 3 * b ^ 3
        + (1079249 / 288000 : ℝ) * a ^ 4 * b ^ 2
        + (79591 / 36000 : ℝ) * a ^ 5 * b
        + (2413 / 4500 : ℝ) * a ^ 6 := by
      dsimp only [a, b]; ring
    have h_nn : 0 ≤ (1 / 4096 : ℝ) * (c * (1 + c ^ 2) * ((1 + c) ^ 3 - c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) - c ^ 3 / 6) - ((1135 / 1000) * c + (35 / 1000) * (1 - c ^ 2)) * ((c + 81 / 100) / (9 / 5)) * (1 + c) ^ 3) := by rw [h_id]; positivity
    linarith

theorem thirdHat_u0_le_R2 {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    thirdHat (c / (1 + c)) ((1 - c ^ 2) / c) ≤ 127 / 100 := by
  have hcpos : 0 < c := by linarith
  have h1c : (0 : ℝ) < 1 + c := by linarith
  rw [thirdHat_at_inflection hcpos]
  have hsq : (707 / 1000 : ℝ) + (586 / 1000 : ℝ) * (c - 1 / 2) ≤ √c := by
    have hpos : 0 ≤ (707 / 1000 : ℝ) + (586 / 1000 : ℝ) * (c - 1 / 2) := by linarith
    rw [← sqrt_sq hpos]
    apply sqrt_le_sqrt
    nlinarith
  have hexp : poly3 (c / (1 + c)) ≤ exp (c / (1 + c)) := poly3_le_exp _
  have hscpos : 0 < √c := sqrt_pos.mpr hcpos
  have hexp_pos : 0 < exp (c / (1 + c)) := exp_pos _
  have hlhs : (1 + c ^ 2) / √c * exp (-(c / (1 + c))) =
      (1 + c ^ 2) / (√c * exp (c / (1 + c))) := by
    rw [exp_neg]; field_simp [hscpos.ne', hexp_pos.ne']
  rw [hlhs, div_le_iff₀ (mul_pos hscpos hexp_pos)]
  have h1 : ((707 / 1000 : ℝ) + (586 / 1000 : ℝ) * (c - 1 / 2)) * poly3 (c / (1 + c)) ≤
      √c * exp (c / (1 + c)) := by
    have hp : 0 ≤ poly3 (c / (1 + c)) := by unfold poly3; positivity
    exact mul_le_mul hsq hexp hp hscpos.le
  suffices h : 0 ≤ (1 + c) ^ 3 * ((127 / 100) * (707 / 1000 + 586 / 1000 * (c - 1 / 2)) * poly3 (c / (1 + c)) - (1 + c ^ 2)) by
    have h1c3 : 0 < (1 + c) ^ 3 := pow_pos h1c 3
    nlinarith
  have hrew : (1 + c) ^ 3 * ((127 / 100) * (707 / 1000 + 586 / 1000 * (c - 1 / 2)) * poly3 (c / (1 + c)) - (1 + c ^ 2)) =
      (127 / 100) * (707 / 1000 + 586 / 1000 * (c - 1 / 2)) *
        ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) -
      (1 + c ^ 2) * (1 + c) ^ 3 := by
    unfold poly3; field_simp [h1c.ne']
  rw [hrew]
  let a := c - (1 / 2 : ℝ); let b := (1 : ℝ) - c
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have h_id : (1 / 32 : ℝ) * ((127 / 100) * (707 / 1000 + 586 / 1000 * (c - 1 / 2)) * ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) - (1 + c ^ 2) * (1 + c) ^ 3) =
      (21157 / 2400000 : ℝ) * b ^ 5
      + (84217 / 80000 : ℝ) * a * b ^ 4
      + (10697561 / 2400000 : ℝ) * a ^ 2 * b ^ 3
      + (4058633 / 600000 : ℝ) * a ^ 3 * b ^ 2
      + (820777 / 200000 : ℝ) * a ^ 4 * b
      + (433 / 600 : ℝ) * a ^ 5 := by
    dsimp only [a, b]; ring
  have h_nn : 0 ≤ (1 / 32 : ℝ) * ((127 / 100) * (707 / 1000 + 586 / 1000 * (c - 1 / 2)) * ((1 + c) ^ 3 + c * (1 + c) ^ 2 + c ^ 2 / 2 * (1 + c) + c ^ 3 / 6) - (1 + c ^ 2) * (1 + c) ^ 3) := by rw [h_id]; positivity
  linarith

/-! ### Global lower and upper bounds on `thirdHat` in Regimes 1 and 2 -/

private theorem exp_11_div_4_ge : (15642 / 1000 : ℝ) ≤ exp (11 / 4) := by
  have h1 : (70511 / 50000 : ℝ) ≤ exp (11 / 32) := by
    have := exp_ge_poly5 (11 / 32 : ℝ)
    norm_num at this ⊢; linarith
  have hexp : exp (11 / 4 : ℝ) = (exp (11 / 32 : ℝ)) ^ 8 := by
    rw [← exp_natCast_mul]; congr 1; norm_num
  rw [hexp]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 8
  norm_num at h2 ⊢; linarith

private theorem exp_5_div_2_ge : (1218 / 100 : ℝ) ≤ exp (5 / 2) := by
  have h1 : (1868155 / 1000000 : ℝ) ≤ exp (5 / 8) := by
    have := exp_ge_poly5 (5 / 8 : ℝ)
    norm_num at this ⊢; linarith
  have hexp : exp (5 / 2 : ℝ) = (exp (5 / 8 : ℝ)) ^ 4 := by
    rw [← exp_natCast_mul]; congr 1; norm_num
  rw [hexp]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 4
  norm_num at h2 ⊢; linarith

private theorem exp_1_div_4_ge : (1284 / 1000 : ℝ) ≤ exp (1 / 4) := by
  have := exp_ge_poly5 (1 / 4 : ℝ); norm_num at this ⊢; linarith

private theorem exp_11_div_50_ge : (1246 / 1000 : ℝ) ≤ exp (11 / 50) := by
  have := exp_ge_poly5 (11 / 50 : ℝ); norm_num at this ⊢; linarith

theorem thirdHat_ge_neg_R1 {u e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (hu : 0 ≤ u) (heu : e * u ≤ 2) : -(3 / 8 : ℝ) ≤ thirdHat u e := by
  unfold thirdHat
  by_cases hP : 0 ≤ polyP u e
  · have : 0 ≤ √(u * (2 - e * u)) * exp (-u) * polyP u e := by positivity
    linarith
  have hnegP : 0 < -polyP u e := by linarith
  have hu_ge : 7 / 5 ≤ u := by
    by_contra hlt
    have hu' : u < 7 / 5 := not_le.mp hlt
    have : 0 ≤ polyP u e := by
      unfold polyP
      have h1 : 3 - 2 * u > 1 / 5 := by linarith
      have h2 : 1 - 3 * u + u ^ 2 ≥ -(5 / 4) := by nlinarith [sq_nonneg (u - 3 / 2)]
      nlinarith
    linarith
  have hsq : √(u * (2 - e * u)) ≤ 7 / 6 + (3 / 7 - 7 / 12 * e) * u := by
    have h1 := sqrt_mul_le_amgm (a := 6 / 7) (x := u) (y := 2 - e * u) (by norm_num) hu (by linarith)
    linarith
  have hexp : (15642 / 1000 : ℝ) * poly3 (u - 11 / 4) ≤ exp u := by
    have hpos : 0 ≤ poly3 (u - 11 / 4) := by
      unfold poly3
      have : -(27 / 20 : ℝ) ≤ u - 11 / 4 := by linarith
      nlinarith [sq_nonneg (u - 11 / 4 + 1)]
    calc
      (15642 / 1000 : ℝ) * poly3 (u - 11 / 4)
          ≤ exp (11 / 4) * exp (u - 11 / 4) :=
            mul_le_mul exp_11_div_4_ge (poly3_le_exp _) hpos (exp_pos _).le
      _ = exp u := by rw [← exp_add]; congr 1; ring
  have hmain : (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-polyP u e) ≤
      (3 / 8 : ℝ) * (15642 / 1000) * poly3 (u - 11 / 4) := by
    suffices h : 0 ≤ (3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2))) by unfold poly3 polyP; linarith
    by_cases h1 : u ≤ 68 / 25
    ·
      let a := u - (7 / 5 : ℝ); let b := (68 / 25 : ℝ) - u
      let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (35937 / 1562500 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (238110991 / 192000000 : ℝ) * b ^ 3 * q ^ 2
          + (215512591 / 96000000 : ℝ) * b ^ 3 * p * q
          + (64952837 / 64000000 : ℝ) * b ^ 3 * p ^ 2
          + (7874200273 / 2240000000 : ℝ) * a * b ^ 2 * q ^ 2
          + (7176677073 / 1120000000 : ℝ) * a * b ^ 2 * p * q
          + (6573422033 / 2240000000 : ℝ) * a * b ^ 2 * p ^ 2
          + (44770431 / 1600000000 : ℝ) * a ^ 2 * b * q ^ 2
          + (10204031 / 800000000 : ℝ) * a ^ 2 * b * p * q
          + (42183551 / 1600000000 : ℝ) * a ^ 2 * b * p ^ 2
          + (232036193 / 168000000000 : ℝ) * a ^ 3 * q ^ 2
          + (37423088993 / 84000000000 : ℝ) * a ^ 3 * p * q
          + (24659554251 / 56000000000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (35937 / 1562500 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith
    · by_cases h2 : u ≤ 69 / 25
      ·
        let a := u - (68 / 25 : ℝ); let b := (69 / 25 : ℝ) - u
        let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
        have ha : 0 ≤ a := by dsimp only [a]; linarith
        have hb : 0 ≤ b := by dsimp only [b]; linarith
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have h_id : (1 / 1562500 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
            (232036193 / 168000000000 : ℝ) * b ^ 3 * q ^ 2
            + (37423088993 / 84000000000 : ℝ) * b ^ 3 * p * q
            + (24659554251 / 56000000000 : ℝ) * b ^ 3 * p ^ 2
            + (574751407 / 168000000000 : ℝ) * a * b ^ 2 * q ^ 2
            + (115638898607 / 84000000000 : ℝ) * a * b ^ 2 * p * q
            + (228527100847 / 168000000000 : ℝ) * a * b ^ 2 * p ^ 2
            + (987700331 / 168000000000 : ℝ) * a ^ 2 * b * q ^ 2
            + (119603917931 / 84000000000 : ℝ) * a ^ 2 * b * p * q
            + (33680941693 / 24000000000 : ℝ) * a ^ 2 * b * p ^ 2
            + (31214121 / 8000000000 : ℝ) * a ^ 3 * q ^ 2
            + (41398850141 / 84000000000 : ℝ) * a ^ 3 * p * q
            + (81229063261 / 168000000000 : ℝ) * a ^ 3 * p ^ 2 := by
          dsimp only [a, b, p, q]; ring
        have h_nn : 0 ≤ (1 / 1562500 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
        linarith
      ·
        let a := u - (69 / 25 : ℝ)
        let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
        have ha : 0 ≤ a := by dsimp only [a]; linarith
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have h_id : (1 / 100 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
            (31214121 / 8000000000 : ℝ) * q ^ 2
            + (41398850141 / 84000000000 : ℝ) * p * q
            + (81229063261 / 168000000000 : ℝ) * p ^ 2
            + (244697323 / 1680000000 : ℝ) * a * q ^ 2
            + (164022589 / 120000000 : ℝ) * a * p * q
            + (1980149483 / 1680000000 : ℝ) * a * p ^ 2
            + (11788341 / 5600000 : ℝ) * a ^ 2 * q ^ 2
            + (5603689 / 1200000 : ℝ) * a ^ 2 * p * q
            + (42569183 / 16800000 : ℝ) * a ^ 2 * p ^ 2
            + (7821 / 8000 : ℝ) * a ^ 3 * q ^ 2
            + (55947 / 28000 : ℝ) * a ^ 3 * p * q
            + (170461 / 168000 : ℝ) * a ^ 3 * p ^ 2 := by
          dsimp only [a, p, q]; ring
        have h_nn : 0 ≤ (1 / 100 : ℝ) * ((3 / 8 : ℝ) * (15642 / 1000) * (1 + (u - 11 / 4) + (u - 11 / 4) ^ 2 / 2 + (u - 11 / 4) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
        linarith
  have hprod : √(u * (2 - e * u)) * (-polyP u e) ≤ (3 / 8 : ℝ) * exp u := by
    have h1 := mul_le_mul_of_nonneg_right hsq hnegP.le
    linarith
  have := mul_le_mul_of_nonneg_left hprod (exp_pos (-u)).le
  have hc : exp (-u) * ((3 / 8 : ℝ) * exp u) = 3 / 8 := by
    calc exp (-u) * ((3 / 8 : ℝ) * exp u) = (3 / 8 : ℝ) * (exp (-u) * exp u) := by ring
      _ = 3 / 8 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  linarith

private theorem poly_2b_lo {u e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 8 / 5) : 0 ≤ (7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by
  by_cases he45 : e ≤ 4 / 5
  ·
    let a := u - (0 : ℝ); let b := (8 / 5 : ℝ) - u
    let p := e - (1 / 10 : ℝ); let q := (4 / 5 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (6272 / 3125 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
        (69 / 20 : ℝ) * b ^ 3 * q ^ 2
        + (38 / 5 : ℝ) * b ^ 3 * p * q
        + (83 / 20 : ℝ) * b ^ 3 * p ^ 2
        + (4731 / 500 : ℝ) * a * b ^ 2 * q ^ 2
        + (2054 / 125 : ℝ) * a * b ^ 2 * p * q
        + (3289 / 500 : ℝ) * a * b ^ 2 * p ^ 2
        + (16571 / 2500 : ℝ) * a ^ 2 * b * q ^ 2
        + (4754 / 625 : ℝ) * a ^ 2 * b * p * q
        + (5189 / 2500 : ℝ) * a ^ 2 * b * p ^ 2
        + (38987 / 37500 : ℝ) * a ^ 3 * q ^ 2
        + (7198 / 9375 : ℝ) * a ^ 3 * p * q
        + (8033 / 37500 : ℝ) * a ^ 3 * p ^ 2 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (6272 / 3125 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
    linarith
  · by_cases hu1' : u ≤ 1
    ·
      let a := u - (0 : ℝ); let b := (1 : ℝ) - u
      let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (49 / 100 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (83 / 20 : ℝ) * b ^ 3 * q ^ 2
          + (9 : ℝ) * b ^ 3 * p * q
          + (97 / 20 : ℝ) * b ^ 3 * p ^ 2
          + (439 / 50 : ℝ) * a * b ^ 2 * q ^ 2
          + (163 / 10 : ℝ) * a * b ^ 2 * p * q
          + (291 / 40 : ℝ) * a * b ^ 2 * p ^ 2
          + (1129 / 200 : ℝ) * a ^ 2 * b * q ^ 2
          + (87 / 10 : ℝ) * a ^ 2 * b * p * q
          + (33 / 10 : ℝ) * a ^ 2 * b * p ^ 2
          + (173 / 150 : ℝ) * a ^ 3 * q ^ 2
          + (22 / 15 : ℝ) * a ^ 3 * p * q
          + (67 / 120 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (49 / 100 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith
    ·
      let a := u - (1 : ℝ); let b := (8 / 5 : ℝ) - u
      let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (1323 / 12500 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (173 / 150 : ℝ) * b ^ 3 * q ^ 2
          + (22 / 15 : ℝ) * b ^ 3 * p * q
          + (67 / 120 : ℝ) * b ^ 3 * p ^ 2
          + (2149 / 1000 : ℝ) * a * b ^ 2 * q ^ 2
          + (91 / 50 : ℝ) * a * b ^ 2 * p * q
          + (7 / 10 : ℝ) * a * b ^ 2 * p ^ 2
          + (59 / 50 : ℝ) * a ^ 2 * b * q ^ 2
          + (107 / 250 : ℝ) * a ^ 2 * b * p * q
          + (571 / 1000 : ℝ) * a ^ 2 * b * p ^ 2
          + (8033 / 37500 : ℝ) * a ^ 3 * q ^ 2
          + (167 / 1875 : ℝ) * a ^ 3 * p * q
          + (2707 / 7500 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (1323 / 12500 : ℝ) * ((7 / 20 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 / 2) * (u + (2 - e * u)) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith

private theorem poly_2b_hi_lo {u e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 5)
    (hu0 : 8 / 5 ≤ u) : 0 ≤ (7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by
  by_cases h1 : u ≤ 12 / 5
  ·
    let a := u - (8 / 5 : ℝ); let b := (12 / 5 : ℝ) - u
    let p := e - (1 / 10 : ℝ); let q := (3 / 5 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (16 / 125 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
        (14909007 / 14000000 : ℝ) * b ^ 3 * q ^ 2
        + (24999421 / 21000000 : ℝ) * b ^ 3 * p * q
        + (17423821 / 42000000 : ℝ) * b ^ 3 * p ^ 2
        + (28486389 / 14000000 : ℝ) * a * b ^ 2 * q ^ 2
        + (14161989 / 7000000 : ℝ) * a * b ^ 2 * p * q
        + (40476767 / 42000000 : ℝ) * a * b ^ 2 * p ^ 2
        + (27490103 / 42000000 : ℝ) * a ^ 2 * b * q ^ 2
        + (20179303 / 21000000 : ℝ) * a ^ 2 * b * p * q
        + (51284503 / 42000000 : ℝ) * a ^ 2 * b * p ^ 2
        + (2832709 / 42000000 : ℝ) * a ^ 3 * q ^ 2
        + (20444309 / 21000000 : ℝ) * a ^ 3 * p * q
        + (14841303 / 14000000 : ℝ) * a ^ 3 * p ^ 2 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (16 / 125 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
    linarith
  · by_cases h2 : u ≤ 13 / 5
    ·
      let a := u - (12 / 5 : ℝ); let b := (13 / 5 : ℝ) - u
      let p := e - (1 / 10 : ℝ); let q := (3 / 5 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (1 / 500 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (2832709 / 42000000 : ℝ) * b ^ 3 * q ^ 2
          + (20444309 / 21000000 : ℝ) * b ^ 3 * p * q
          + (14841303 / 14000000 : ℝ) * b ^ 3 * p ^ 2
          + (3750133 / 42000000 : ℝ) * a * b ^ 2 * q ^ 2
          + (10231619 / 3000000 : ℝ) * a * b ^ 2 * p * q
          + (154143533 / 42000000 : ℝ) * a * b ^ 2 * p ^ 2
          + (1438207 / 42000000 : ℝ) * a ^ 2 * b * q ^ 2
          + (12268001 / 3000000 : ℝ) * a ^ 2 * b * p * q
          + (179182807 / 42000000 : ℝ) * a ^ 2 * b * p ^ 2
          + (257317 / 14000000 : ℝ) * a ^ 3 * q ^ 2
          + (34976351 / 21000000 : ℝ) * a ^ 3 * p * q
          + (69817751 / 42000000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (1 / 500 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith
    ·
      let a := u - (13 / 5 : ℝ)
      let p := e - (1 / 10 : ℝ); let q := (3 / 5 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (1 / 4 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (257317 / 14000000 : ℝ) * q ^ 2
          + (34976351 / 21000000 : ℝ) * p * q
          + (69817751 / 42000000 : ℝ) * p ^ 2
          + (62689 / 600000 : ℝ) * a * q ^ 2
          + (9526523 / 2100000 : ℝ) * a * p * q
          + (15135223 / 4200000 : ℝ) * a * p ^ 2
          + (797393 / 420000 : ℝ) * a ^ 2 * q ^ 2
          + (1199593 / 210000 : ℝ) * a ^ 2 * p * q
          + (435931 / 140000 : ℝ) * a ^ 2 * p ^ 2
          + (7849 / 10500 : ℝ) * a ^ 3 * q ^ 2
          + (1651 / 1000 : ℝ) * a ^ 3 * p * q
          + (10607 / 14000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, p, q]; ring
      have h_nn : 0 ≤ (1 / 4 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith

private theorem poly_2b_hi_hi {u e : ℝ} (he0 : 3 / 5 ≤ e) (he1 : e ≤ 5 / 4)
    (hu0 : 8 / 5 ≤ u) : 0 ≤ (7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by
  by_cases h1 : u ≤ 12 / 5
  ·
    let a := u - (8 / 5 : ℝ); let b := (12 / 5 : ℝ) - u
    let p := e - (3 / 5 : ℝ); let q := (5 / 4 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (676 / 3125 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
        (17423821 / 42000000 : ℝ) * b ^ 3 * q ^ 2
        + (7575541 / 21000000 : ℝ) * b ^ 3 * p * q
        + (869721 / 2000000 : ℝ) * b ^ 3 * p ^ 2
        + (40476767 / 42000000 : ℝ) * a * b ^ 2 * q ^ 2
        + (37864807 / 21000000 : ℝ) * a * b ^ 2 * p * q
        + (14926001 / 6000000 : ℝ) * a * b ^ 2 * p ^ 2
        + (51284503 / 42000000 : ℝ) * a ^ 2 * b * q ^ 2
        + (91721263 / 21000000 : ℝ) * a ^ 2 * b * p * q
        + (197081063 / 42000000 : ℝ) * a ^ 2 * b * p ^ 2
        + (14841303 / 14000000 : ℝ) * a ^ 3 * q ^ 2
        + (75827389 / 21000000 : ℝ) * a ^ 3 * p * q
        + (118061789 / 42000000 : ℝ) * a ^ 3 * p ^ 2 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (676 / 3125 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
    linarith
  · by_cases h2 : u ≤ 13 / 5
    ·
      let a := u - (12 / 5 : ℝ); let b := (13 / 5 : ℝ) - u
      let p := e - (3 / 5 : ℝ); let q := (5 / 4 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (169 / 50000 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (14841303 / 14000000 : ℝ) * b ^ 3 * q ^ 2
          + (75827389 / 21000000 : ℝ) * b ^ 3 * p * q
          + (118061789 / 42000000 : ℝ) * b ^ 3 * p ^ 2
          + (154143533 / 42000000 : ℝ) * a * b ^ 2 * q ^ 2
          + (261422393 / 21000000 : ℝ) * a * b ^ 2 * p * q
          + (393461443 / 42000000 : ℝ) * a * b ^ 2 * p ^ 2
          + (179182807 / 42000000 : ℝ) * a ^ 2 * b * q ^ 2
          + (100160549 / 7000000 : ℝ) * a ^ 2 * b * p * q
          + (145589699 / 14000000 : ℝ) * a ^ 2 * b * p ^ 2
          + (69817751 / 42000000 : ℝ) * a ^ 3 * q ^ 2
          + (115111571 / 21000000 : ℝ) * a ^ 3 * p * q
          + (53827307 / 14000000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (169 / 50000 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith
    ·
      let a := u - (13 / 5 : ℝ)
      let p := e - (3 / 5 : ℝ); let q := (5 / 4 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (169 / 400 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) =
          (69817751 / 42000000 : ℝ) * q ^ 2
          + (115111571 / 21000000 : ℝ) * p * q
          + (53827307 / 14000000 : ℝ) * p ^ 2
          + (15135223 / 4200000 : ℝ) * a * q ^ 2
          + (7475511 / 700000 : ℝ) * a * p * q
          + (7946111 / 1400000 : ℝ) * a * p ^ 2
          + (435931 / 140000 : ℝ) * a ^ 2 * q ^ 2
          + (1448453 / 210000 : ℝ) * a ^ 2 * p * q
          + (1092253 / 420000 : ℝ) * a ^ 2 * p ^ 2
          + (10607 / 14000 : ℝ) * a ^ 3 * q ^ 2
          + (2343 / 1750 : ℝ) * a ^ 3 * p * q
          + (56239 / 168000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, p, q]; ring
      have h_nn : 0 ≤ (169 / 400 : ℝ) * ((7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2)))) := by rw [h_id]; positivity
      linarith

theorem thirdHat_ge_neg_R2 {u e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 2)
    (hu : 0 ≤ u) (heu : e * u ≤ 2) : -(7 / 20 : ℝ) ≤ thirdHat u e := by
  unfold thirdHat
  by_cases hP : 0 ≤ polyP u e
  · have : 0 ≤ √(u * (2 - e * u)) * exp (-u) * polyP u e := by positivity
    linarith
  have hnegP : 0 < -polyP u e := by linarith
  by_cases hu16 : u ≤ 8 / 5
  · have hsq : √(u * (2 - e * u)) ≤ (1 / 2) * (u + (2 - e * u)) := by
      have h1 := sqrt_mul_le_amgm (a := 1) (x := u) (y := 2 - e * u) (by norm_num) hu (by linarith)
      linarith
    have hmain : (1 / 2) * (u + (2 - e * u)) * (-polyP u e) ≤ (7 / 20 : ℝ) * poly3 u := by
      have := poly_2b_lo he0 he1 hu hu16
      unfold poly3 polyP; linarith
    have hprod : √(u * (2 - e * u)) * (-polyP u e) ≤ (7 / 20 : ℝ) * exp u := by
      have h1 := mul_le_mul_of_nonneg_right hsq hnegP.le
      linarith [poly3_le_exp u]
    have := mul_le_mul_of_nonneg_left hprod (exp_pos (-u)).le
    have hc : exp (-u) * ((7 / 20 : ℝ) * exp u) = 7 / 20 := by
      calc exp (-u) * ((7 / 20 : ℝ) * exp u) = (7 / 20 : ℝ) * (exp (-u) * exp u) := by ring
        _ = 7 / 20 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
    linarith
  · have hu16' : 8 / 5 ≤ u := le_of_not_ge hu16
    have he54 : e ≤ 5 / 4 := by nlinarith
    have hsq : √(u * (2 - e * u)) ≤ 7 / 6 + (3 / 7 - 7 / 12 * e) * u := by
      have h1 := sqrt_mul_le_amgm (a := 6 / 7) (x := u) (y := 2 - e * u) (by norm_num) hu (by linarith)
      linarith
    have hexp : (1218 / 100 : ℝ) * poly3 (u - 5 / 2) ≤ exp u := by
      have hpos : 0 ≤ poly3 (u - 5 / 2) := by
        unfold poly3
        have : -(9 / 10 : ℝ) ≤ u - 5 / 2 := by linarith
        nlinarith [sq_nonneg (u - 5 / 2 + 1)]
      calc
        (1218 / 100 : ℝ) * poly3 (u - 5 / 2)
            ≤ exp (5 / 2) * exp (u - 5 / 2) :=
              mul_le_mul exp_5_div_2_ge (poly3_le_exp _) hpos (exp_pos _).le
        _ = exp u := by rw [← exp_add]; congr 1; ring
    have hmain : (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-polyP u e) ≤
        (7 / 20 : ℝ) * (1218 / 100) * poly3 (u - 5 / 2) := by
      have hraw : 0 ≤ (7 / 20 : ℝ) * (1218 / 100) * (1 + (u - 5 / 2) + (u - 5 / 2) ^ 2 / 2 + (u - 5 / 2) ^ 3 / 6) - (7 / 6 + (3 / 7 - 7 / 12 * e) * u) * (-(3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by
        by_cases he35 : e ≤ 3 / 5
        · exact poly_2b_hi_lo he0 he35 hu16'
        · exact poly_2b_hi_hi (le_of_not_ge he35) he54 hu16'
      unfold poly3 polyP; linarith
    have hprod : √(u * (2 - e * u)) * (-polyP u e) ≤ (7 / 20 : ℝ) * exp u := by
      have h1 := mul_le_mul_of_nonneg_right hsq hnegP.le
      linarith
    have := mul_le_mul_of_nonneg_left hprod (exp_pos (-u)).le
    have hc : exp (-u) * ((7 / 20 : ℝ) * exp u) = 7 / 20 := by
      calc exp (-u) * ((7 / 20 : ℝ) * exp u) = (7 / 20 : ℝ) * (exp (-u) * exp u) := by ring
        _ = 7 / 20 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
    linarith

theorem thirdHat_le_R1 {u e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (hu : 0 ≤ u) (heu : e * u ≤ 2) : thirdHat u e ≤ 1388 / 1000 := by
  unfold thirdHat
  by_cases hP : polyP u e ≤ 0
  · have : √(u * (2 - e * u)) * exp (-u) * polyP u e ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hP
    linarith
  have hPpos : 0 < polyP u e := not_le.mp hP
  have hu32 : u ≤ 3 / 2 := by
    by_contra hgt
    exact (polyP_nonpos_of_ge he0 (le_of_lt (not_le.mp hgt)) heu).not_gt hPpos
  have hsq : √(u * (2 - e * u)) ≤ (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) := by
    have h1 := sqrt_mul_le_amgm (a := 11 / 4) (x := u) (y := 2 - e * u) (by norm_num) hu (by linarith)
    linarith
  have hexp : (1284 / 1000 : ℝ) * poly3 (u - 1 / 4) ≤ exp u := by
    have hpos : 0 ≤ poly3 (u - 1 / 4) := by
      unfold poly3
      have : -(1 / 4 : ℝ) ≤ u - 1 / 4 := by linarith
      nlinarith [sq_nonneg (u - 1 / 4)]
    calc
      (1284 / 1000 : ℝ) * poly3 (u - 1 / 4)
          ≤ exp (1 / 4) * exp (u - 1 / 4) :=
            mul_le_mul exp_1_div_4_ge (poly3_le_exp _) hpos (exp_pos _).le
      _ = exp u := by rw [← exp_add]; congr 1; ring
  have hmain : (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * polyP u e ≤
      (1388 / 1000 : ℝ) * (1284 / 1000) * poly3 (u - 1 / 4) := by
    suffices h : 0 ≤ (1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2)) by unfold poly3 polyP; linarith
    by_cases h1 : u ≤ 6 / 25
    ·
      let a := u - (0 : ℝ); let b := (6 / 25 : ℝ) - u
      let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (54 / 390625 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
          (26117281 / 88000000 : ℝ) * b ^ 3 * q ^ 2
          + (24517281 / 44000000 : ℝ) * b ^ 3 * p * q
          + (22917281 / 88000000 : ℝ) * b ^ 3 * p ^ 2
          + (35998011 / 88000000 : ℝ) * a * b ^ 2 * q ^ 2
          + (31474011 / 44000000 : ℝ) * a * b ^ 2 * p * q
          + (26988411 / 88000000 : ℝ) * a * b ^ 2 * p ^ 2
          + (6856855971 / 55000000000 : ℝ) * a ^ 2 * b * q ^ 2
          + (4740055971 / 27500000000 : ℝ) * a ^ 2 * b * p * q
          + (2653975971 / 55000000000 : ℝ) * a ^ 2 * b * p ^ 2
          + (22680977281 / 1375000000000 : ℝ) * a ^ 3 * q ^ 2
          + (14141677281 / 687500000000 : ℝ) * a ^ 3 * p * q
          + (527721571 / 125000000000 : ℝ) * a ^ 3 * p ^ 2 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (54 / 390625 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
      linarith
    · by_cases h2 : u ≤ 7 / 25
      ·
        let a := u - (6 / 25 : ℝ); let b := (7 / 25 : ℝ) - u
        let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
        have ha : 0 ≤ a := by dsimp only [a]; linarith
        have hb : 0 ≤ b := by dsimp only [b]; linarith
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have h_id : (1 / 1562500 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
            (22680977281 / 1375000000000 : ℝ) * b ^ 3 * q ^ 2
            + (14141677281 / 687500000000 : ℝ) * b ^ 3 * p * q
            + (527721571 / 125000000000 : ℝ) * b ^ 3 * p ^ 2
            + (4619380661 / 125000000000 : ℝ) * a * b ^ 2 * q ^ 2
            + (29745637271 / 687500000000 : ℝ) * a * b ^ 2 * p * q
            + (9259047271 / 1375000000000 : ℝ) * a * b ^ 2 * p ^ 2
            + (41574249787 / 1375000000000 : ℝ) * a ^ 2 * b * q ^ 2
            + (25321899787 / 687500000000 : ℝ) * a ^ 2 * b * p * q
            + (9614669787 / 1375000000000 : ℝ) * a ^ 2 * b * p ^ 2
            + (13468178613 / 1375000000000 : ℝ) * a ^ 3 * q ^ 2
            + (9738028613 / 687500000000 : ℝ) * a ^ 3 * p * q
            + (6174758613 / 1375000000000 : ℝ) * a ^ 3 * p ^ 2 := by
          dsimp only [a, b, p, q]; ring
        have h_nn : 0 ≤ (1 / 1562500 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
        linarith
      ·
        let a := u - (7 / 25 : ℝ); let b := (3 / 2 : ℝ) - u
        let p := e - (0 : ℝ); let q := (1 / 10 : ℝ) - e
        have ha : 0 ≤ a := by dsimp only [a]; linarith
        have hb : 0 ≤ b := by dsimp only [b]; linarith
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have h_id : (226981 / 12500000 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
            (13468178613 / 1375000000000 : ℝ) * b ^ 3 * q ^ 2
            + (9738028613 / 687500000000 : ℝ) * b ^ 3 * p * q
            + (6174758613 / 1375000000000 : ℝ) * b ^ 3 * p ^ 2
            + (189130417 / 55000000000 : ℝ) * a * b ^ 2 * q ^ 2
            + (5917030417 / 27500000000 : ℝ) * a * b ^ 2 * p * q
            + (11610690417 / 55000000000 : ℝ) * a * b ^ 2 * p ^ 2
            + (11960715487 / 2200000000 : ℝ) * a ^ 2 * b * q ^ 2
            + (12804040487 / 1100000000 : ℝ) * a ^ 2 * b * p * q
            + (13630965487 / 2200000000 : ℝ) * a ^ 2 * b * p ^ 2
            + (47859281 / 8000000 : ℝ) * a ^ 3 * q ^ 2
            + (539795841 / 44000000 : ℝ) * a ^ 3 * p * q
            + (552839591 / 88000000 : ℝ) * a ^ 3 * p ^ 2 := by
          dsimp only [a, b, p, q]; ring
        have h_nn : 0 ≤ (226981 / 12500000 : ℝ) * ((1388 / 1000 : ℝ) * (1284 / 1000) * (1 + (u - 1 / 4) + (u - 1 / 4) ^ 2 / 2 + (u - 1 / 4) ^ 3 / 6) - (1 / 2) * ((11 / 4) * u + (4 / 11) * (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
        linarith
  have hprod : √(u * (2 - e * u)) * polyP u e ≤ (1388 / 1000 : ℝ) * exp u := by
    have h1 := mul_le_mul_of_nonneg_right hsq hPpos.le
    linarith
  have := mul_le_mul_of_nonneg_left hprod (exp_pos (-u)).le
  have hc : exp (-u) * ((1388 / 1000 : ℝ) * exp u) = 1388 / 1000 := by
    calc exp (-u) * ((1388 / 1000 : ℝ) * exp u) = (1388 / 1000 : ℝ) * (exp (-u) * exp u) := by ring
      _ = 1388 / 1000 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  linarith

private theorem poly_3b_lo {u e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 4 / 5)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 2) : 0 ≤ 2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2)) := by
  by_cases h1 : u ≤ 1 / 5
  ·
    let a := u - (0 : ℝ); let b := (1 / 5 : ℝ) - u
    let p := e - (1 / 10 : ℝ); let q := (4 / 5 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (343 / 125000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
        (189399397991 / 117187500000 : ℝ) * b ^ 3 * q ^ 3
        + (4663455850939 / 937500000000 : ℝ) * b ^ 3 * p * q ^ 2
        + (3230418133493 / 625000000000 : ℝ) * b ^ 3 * p ^ 2 * q
        + (1131577688819 / 625000000000 : ℝ) * b ^ 3 * p ^ 3
        + (99082950681 / 39062500000 : ℝ) * a * b ^ 2 * q ^ 3
        + (2271180031949 / 312500000000 : ℝ) * a * b ^ 2 * p * q ^ 2
        + (4308214280089 / 625000000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
        + (1340462677087 / 625000000000 : ℝ) * a * b ^ 2 * p ^ 3
        + (42205385471 / 39062500000 : ℝ) * a ^ 2 * b * q ^ 3
        + (912606688859 / 312500000000 : ℝ) * a ^ 2 * b * p * q ^ 2
        + (1528944859599 / 625000000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
        + (364011399417 / 625000000000 : ℝ) * a ^ 2 * b * p ^ 3
        + (19563066361 / 117187500000 : ℝ) * a ^ 3 * q ^ 3
        + (567645302669 / 937500000000 : ℝ) * a ^ 3 * p * q ^ 2
        + (407219510003 / 625000000000 : ℝ) * a ^ 3 * p ^ 2 * q
        + (128409412149 / 625000000000 : ℝ) * a ^ 3 * p ^ 3 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (343 / 125000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
    linarith
  · by_cases h2 : u ≤ 3 / 10
    ·
      let a := u - (1 / 5 : ℝ); let b := (3 / 10 : ℝ) - u
      let p := e - (1 / 10 : ℝ); let q := (4 / 5 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (343 / 1000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
          (19563066361 / 117187500000 : ℝ) * b ^ 3 * q ^ 3
          + (567645302669 / 937500000000 : ℝ) * b ^ 3 * p * q ^ 2
          + (407219510003 / 625000000000 : ℝ) * b ^ 3 * p ^ 2 * q
          + (128409412149 / 625000000000 : ℝ) * b ^ 3 * p ^ 3
          + (4120953403 / 19531250000 : ℝ) * a * b ^ 2 * q ^ 3
          + (197582304787 / 156250000000 : ℝ) * a * b ^ 2 * p * q ^ 2
          + (534007682607 / 312500000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
          + (197918327481 / 312500000000 : ℝ) * a * b ^ 2 * p ^ 3
          + (684944847 / 4882812500 : ℝ) * a ^ 2 * b * q ^ 3
          + (59510863213 / 39062500000 : ℝ) * a ^ 2 * b * p * q ^ 2
          + (191545996643 / 78125000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
          + (81982762769 / 78125000000 : ℝ) * a ^ 2 * b * p ^ 3
          + (11375567771 / 117187500000 : ℝ) * a ^ 3 * q ^ 3
          + (100987609523 / 117187500000 : ℝ) * a ^ 3 * p * q ^ 2
          + (433040483779 / 312500000000 : ℝ) * a ^ 3 * p ^ 2 * q
          + (12034226077 / 19531250000 : ℝ) * a ^ 3 * p ^ 3 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (343 / 1000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
      linarith
    ·
      let a := u - (3 / 10 : ℝ); let b := (3 / 2 : ℝ) - u
      let p := e - (1 / 10 : ℝ); let q := (4 / 5 : ℝ) - e
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hp : 0 ≤ p := by dsimp only [p]; linarith
      have hq : 0 ≤ q := by dsimp only [q]; linarith
      have h_id : (9261 / 15625 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
          (11375567771 / 117187500000 : ℝ) * b ^ 3 * q ^ 3
          + (100987609523 / 117187500000 : ℝ) * b ^ 3 * p * q ^ 2
          + (433040483779 / 312500000000 : ℝ) * b ^ 3 * p ^ 2 * q
          + (12034226077 / 19531250000 : ℝ) * b ^ 3 * p ^ 3
          + (82127675711 / 39062500000 : ℝ) * a * b ^ 2 * q ^ 3
          + (598708565243 / 39062500000 : ℝ) * a * b ^ 2 * p * q ^ 2
          + (7694371028517 / 312500000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
          + (27923316087 / 2441406250 : ℝ) * a * b ^ 2 * p ^ 3
          + (1399683195251 / 39062500000 : ℝ) * a ^ 2 * b * q ^ 3
          + (5612479659263 / 39062500000 : ℝ) * a ^ 2 * b * p * q ^ 2
          + (57399227760897 / 312500000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
          + (743981036193 / 9765625000 : ℝ) * a ^ 2 * b * p ^ 3
          + (4136056750391 / 117187500000 : ℝ) * a ^ 3 * q ^ 3
          + (14599856878583 / 117187500000 : ℝ) * a ^ 3 * p * q ^ 2
          + (45393543292159 / 312500000000 : ℝ) * a ^ 3 * p ^ 2 * q
          + (1096270026517 / 19531250000 : ℝ) * a ^ 3 * p ^ 3 := by
        dsimp only [a, b, p, q]; ring
      have h_nn : 0 ≤ (9261 / 15625 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
      linarith

private theorem poly_3b_hi_left {u e : ℝ} (he0 : 4 / 5 ≤ e) (he1 : e ≤ 3 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 5) : 0 ≤ 2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2)) := by
  by_cases h1 : u ≤ 3 / 20
  ·
    let a := u - (0 : ℝ); let b := (3 / 20 : ℝ) - u
    let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (9261 / 8000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
        (1131577688819 / 625000000000 : ℝ) * b ^ 3 * q ^ 3
        + (3559047999421 / 625000000000 : ℝ) * b ^ 3 * p * q ^ 2
        + (5649345448723 / 937500000000 : ℝ) * b ^ 3 * p ^ 2 * q
        + (100406999141 / 46875000000 : ℝ) * b ^ 3 * p ^ 3
        + (3708060548859 / 1250000000000 : ℝ) * a * b ^ 2 * q ^ 3
        + (10940414672781 / 1250000000000 : ℝ) * a * b ^ 2 * p * q ^ 2
        + (5370964025801 / 625000000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
        + (87337395067 / 31250000000 : ℝ) * a * b ^ 2 * p ^ 3
        + (3678402930933 / 2500000000000 : ℝ) * a ^ 2 * b * q ^ 3
        + (9745156631247 / 2500000000000 : ℝ) * a ^ 2 * b * p * q ^ 2
        + (4045894737487 / 1250000000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
        + (49379839679 / 62500000000 : ℝ) * a ^ 2 * b * p ^ 3
        + (1487015305357 / 5000000000000 : ℝ) * a ^ 3 * q ^ 3
        + (3808280397113 / 5000000000000 : ℝ) * a ^ 3 * p * q ^ 2
        + (4217266874969 / 7500000000000 : ℝ) * a ^ 3 * p ^ 2 * q
        + (17003521949 / 187500000000 : ℝ) * a ^ 3 * p ^ 3 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (9261 / 8000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
    linarith
  ·
    let a := u - (3 / 20 : ℝ); let b := (1 / 5 : ℝ) - u
    let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (343 / 8000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
        (1487015305357 / 5000000000000 : ℝ) * b ^ 3 * q ^ 3
        + (3808280397113 / 5000000000000 : ℝ) * b ^ 3 * p * q ^ 2
        + (4217266874969 / 7500000000000 : ℝ) * b ^ 3 * p ^ 2 * q
        + (17003521949 / 187500000000 : ℝ) * b ^ 3 * p ^ 3
        + (1747896300403 / 2500000000000 : ℝ) * a * b ^ 2 * q ^ 3
        + (4368175250477 / 2500000000000 : ℝ) * a * b ^ 2 * p * q ^ 2
        + (1462879670817 / 1250000000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
        + (6211416039 / 62500000000 : ℝ) * a * b ^ 2 * p ^ 3
        + (759848054379 / 1250000000000 : ℝ) * a ^ 2 * b * q ^ 3
        + (1962128101461 / 1250000000000 : ℝ) * a ^ 2 * b * p * q ^ 2
        + (672939175081 / 625000000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
        + (2871801327 / 31250000000 : ℝ) * a ^ 2 * b * p ^ 3
        + (128409412149 / 625000000000 : ℝ) * a ^ 3 * q ^ 3
        + (363236962891 / 625000000000 : ℝ) * a ^ 3 * p * q ^ 2
        + (435697661333 / 937500000000 : ℝ) * a ^ 3 * p ^ 2 * q
        + (3819098011 / 46875000000 : ℝ) * a ^ 3 * p ^ 3 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (343 / 8000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
    linarith

private theorem poly_3b_hi_right {u e : ℝ} (he0 : 4 / 5 ≤ e) (he1 : e ≤ 3 / 2)
    (hu0 : 1 / 5 ≤ u) (hu1 : u ≤ 3 / 2) : 0 ≤ 2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2)) := by
  by_cases h1 : u ≤ 3 / 10
  ·
    let a := u - (1 / 5 : ℝ); let b := (3 / 10 : ℝ) - u
    let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (343 / 1000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
        (128409412149 / 625000000000 : ℝ) * b ^ 3 * q ^ 3
        + (363236962891 / 625000000000 : ℝ) * b ^ 3 * p * q ^ 2
        + (435697661333 / 937500000000 : ℝ) * b ^ 3 * p ^ 2 * q
        + (3819098011 / 46875000000 : ℝ) * b ^ 3 * p ^ 3
        + (197918327481 / 312500000000 : ℝ) * a * b ^ 2 * q ^ 3
        + (653502282279 / 312500000000 : ℝ) * a * b ^ 2 * p * q ^ 2
        + (317076904459 / 156250000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
        + (4292746353 / 7812500000 : ℝ) * a * b ^ 2 * p ^ 3
        + (81982762769 / 78125000000 : ℝ) * a ^ 2 * b * q ^ 3
        + (300350579971 / 78125000000 : ℝ) * a ^ 2 * b * p * q ^ 2
        + (168315446541 / 39062500000 : ℝ) * a ^ 2 * b * p ^ 2 * q
        + (364882659 / 244140625 : ℝ) * a ^ 2 * b * p ^ 3
        + (12034226077 / 19531250000 : ℝ) * a ^ 3 * q ^ 3
        + (722245219613 / 312500000000 : ℝ) * a ^ 3 * p * q ^ 2
        + (635782322797 / 234375000000 : ℝ) * a ^ 3 * p ^ 2 * q
        + (47472710921 / 46875000000 : ℝ) * a ^ 3 * p ^ 3 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (343 / 1000000 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
    linarith
  ·
    let a := u - (3 / 10 : ℝ); let b := (3 / 2 : ℝ) - u
    let p := e - (4 / 5 : ℝ); let q := (3 / 2 : ℝ) - e
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hp : 0 ≤ p := by dsimp only [p]; linarith
    have hq : 0 ≤ q := by dsimp only [q]; linarith
    have h_id : (9261 / 15625 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) =
        (12034226077 / 19531250000 : ℝ) * b ^ 3 * q ^ 3
        + (722245219613 / 312500000000 : ℝ) * b ^ 3 * p * q ^ 2
        + (635782322797 / 234375000000 : ℝ) * b ^ 3 * p ^ 2 * q
        + (47472710921 / 46875000000 : ℝ) * b ^ 3 * p ^ 3
        + (27923316087 / 2441406250 : ℝ) * a * b ^ 2 * q ^ 3
        + (13750735726299 / 312500000000 : ℝ) * a * b ^ 2 * p * q ^ 2
        + (4225599479377 / 78125000000 : ℝ) * a * b ^ 2 * p ^ 2 * q
        + (336915359861 / 15625000000 : ℝ) * a * b ^ 2 * p ^ 3
        + (743981036193 / 9765625000 : ℝ) * a ^ 2 * b * q ^ 3
        + (85445131188159 / 312500000000 : ℝ) * a ^ 2 * b * p * q ^ 2
        + (25247911032157 / 78125000000 : ℝ) * a ^ 2 * b * p ^ 2 * q
        + (1973222160401 / 15625000000 : ℝ) * a ^ 2 * b * p ^ 3
        + (1096270026517 / 19531250000 : ℝ) * a ^ 3 * q ^ 3
        + (59848379253473 / 312500000000 : ℝ) * a ^ 3 * p * q ^ 2
        + (50881967699137 / 234375000000 : ℝ) * a ^ 3 * p ^ 2 * q
        + (3837721336541 / 46875000000 : ℝ) * a ^ 3 * p ^ 3 := by
      dsimp only [a, b, p, q]; ring
    have h_nn : 0 ≤ (9261 / 15625 : ℝ) * (2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2))) := by rw [h_id]; positivity
    linarith

theorem thirdHat_le_R2 {u e : ℝ} (he0 : 1 / 10 ≤ e) (he1 : e ≤ 3 / 2)
    (hu : 0 ≤ u) (heu : e * u ≤ 2) : thirdHat u e ≤ 1382 / 1000 + 14 / 100 * e := by
  unfold thirdHat
  have ha_pos : 0 < (11 / 4 : ℝ) + e / 2 := by linarith
  by_cases hP : polyP u e ≤ 0
  · have : √(u * (2 - e * u)) * exp (-u) * polyP u e ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hP
    linarith
  have hPpos : 0 < polyP u e := not_le.mp hP
  have hu32 : u ≤ 3 / 2 := by
    by_contra hgt
    exact (polyP_nonpos_of_ge (by linarith) (le_of_lt (not_le.mp hgt)) heu).not_gt hPpos
  have hsq : 2 * (11 / 4 + e / 2) * √(u * (2 - e * u)) ≤
      (11 / 4 + e / 2) ^ 2 * u + (2 - e * u) := by
    have h1 := sqrt_mul_le_amgm (a := 11 / 4 + e / 2) (x := u) (y := 2 - e * u) ha_pos hu (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (11 / 4 + e / 2) by linarith)
    have h3 : 2 * (11 / 4 + e / 2) * (((11 / 4 + e / 2) * u + (2 - e * u) / (11 / 4 + e / 2)) / 2) =
        (11 / 4 + e / 2) ^ 2 * u + (2 - e * u) := by field_simp [ha_pos.ne']
    linarith
  have hexp : (1246 / 1000 : ℝ) * poly3 (u - 11 / 50) ≤ exp u := by
    have hpos : 0 ≤ poly3 (u - 11 / 50) := by
      unfold poly3
      have : -(11 / 50 : ℝ) ≤ u - 11 / 50 := by linarith
      nlinarith [sq_nonneg (u - 11 / 50)]
    calc
      (1246 / 1000 : ℝ) * poly3 (u - 11 / 50)
          ≤ exp (11 / 50) * exp (u - 11 / 50) :=
            mul_le_mul exp_11_div_50_ge (poly3_le_exp _) hpos (exp_pos _).le
      _ = exp u := by rw [← exp_add]; congr 1; ring
  have hmain : ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * polyP u e ≤
      2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * poly3 (u - 11 / 50) := by
    have hraw : 0 ≤ 2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) * (1246 / 1000) * (1 + (u - 11 / 50) + (u - 11 / 50) ^ 2 / 2 + (u - 11 / 50) ^ 3 / 6) - ((11 / 4 + e / 2) ^ 2 * u + (2 - e * u)) * (3 - 2 * u + e * (1 - 3 * u + u ^ 2)) := by
      by_cases he45 : e ≤ 4 / 5
      · exact poly_3b_lo he0 he45 hu hu32
      · by_cases hu15 : u ≤ 1 / 5
        · exact poly_3b_hi_left (le_of_not_ge he45) he1 hu hu15
        · exact poly_3b_hi_right (le_of_not_ge he45) he1 (le_of_not_ge hu15) hu32
    unfold poly3 polyP; linarith
  have hprod2 : 2 * (11 / 4 + e / 2) * (√(u * (2 - e * u)) * polyP u e) ≤
      2 * (11 / 4 + e / 2) * ((1382 / 1000 + 14 / 100 * e) * exp u) := by
    have h1 := mul_le_mul_of_nonneg_right hsq hPpos.le
    have h2 : 2 * (11 / 4 + e / 2) * (1382 / 1000 + 14 / 100 * e) ≥ 0 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hexp h2
    linarith
  have hprod : √(u * (2 - e * u)) * polyP u e ≤ (1382 / 1000 + 14 / 100 * e) * exp u := by
    nlinarith
  have := mul_le_mul_of_nonneg_left hprod (exp_pos (-u)).le
  have hc : exp (-u) * ((1382 / 1000 + 14 / 100 * e) * exp u) = 1382 / 1000 + 14 / 100 * e := by
    calc exp (-u) * ((1382 / 1000 + 14 / 100 * e) * exp u)
        = (1382 / 1000 + 14 / 100 * e) * (exp (-u) * exp u) := by ring
      _ = 1382 / 1000 + 14 / 100 * e := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  linarith

/-! ### Combined tilted-slice second-derivative positivity -/

theorem thirdHat_slice_pos {c uy ua ub : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    let e := (1 - c ^ 2) / c
    let u₀ := c / (1 + c)
    uA e ≤ uy → uy ≤ u₀ → 0 ≤ ua → e * ua ≤ 2 → 0 ≤ ub → e * ub ≤ 2 →
    (u₀ ≤ ua ∨ uB e ≤ uy) →
    0 < thirdHat uy e + (9 / 4 : ℝ) * thirdHat ub e - (1 / 4 : ℝ) * thirdHat ua e := by
  intro e u₀ huyA huy0 hua0 hua2 hub0 hub2 hcase
  have hcpos : 0 < c := by linarith
  have hepos : 0 < e := by dsimp only [e]; exact div_pos (by nlinarith) hcpos
  have he32 : e ≤ 3 / 2 := by
    dsimp only [e]; rw [div_le_iff₀ hcpos]; nlinarith
  have huApos : 0 < uA e := by unfold uA; positivity
  have huBpos : 0 < uB e := by unfold uB; positivity
  by_cases he10 : e ≤ 1 / 10
  · have hc95 : 95 / 100 ≤ c := by
      have : (1 - c ^ 2) / c ≤ 1 / 10 := he10
      have : 1 - c ^ 2 ≤ (1 / 10) * c := (div_le_iff₀ hcpos).mp this
      nlinarith
    have hb := thirdHat_ge_neg_R1 hepos.le he10 hub0 hub2
    have hu0_lo := thirdHat_u0_ge_R1 hc95 hc1.le
    rcases hcase with hA | hB
    · have ha := (thirdHat_le_at_inflection hc0 hc1 hA hua2).trans (thirdHat_u0_le_R1 hc95 hc1.le)
      have hy_min := thirdHat_min_on_Icc hc0 hc1 huApos huyA huy0
      have hyA := thirdHat_uA_ge_R1 hepos.le he10
      have hy : (115 / 100 : ℝ) ≤ thirdHat uy e :=
        (le_min hyA (by linarith)).trans hy_min
      linarith
    · have ha := thirdHat_le_R1 hepos.le he10 hua0 hua2
      have hy_min := thirdHat_min_on_Icc hc0 hc1 huBpos hB huy0
      have hyB := thirdHat_uB_ge_R1 hepos.le he10
      have hy : (1192 / 1000 : ℝ) ≤ thirdHat uy e := (le_min hyB hu0_lo).trans hy_min
      linarith
  · have he10' : 1 / 10 ≤ e := le_of_not_ge he10
    have hb := thirdHat_ge_neg_R2 he10' he32 hub0 hub2
    have hu0_lo := thirdHat_u0_ge_R2 hc0 hc1.le
    rcases hcase with hA | hB
    · have ha := (thirdHat_le_at_inflection hc0 hc1 hA hua2).trans (thirdHat_u0_le_R2 hc0 hc1.le)
      have hy_min := thirdHat_min_on_Icc hc0 hc1 huApos huyA huy0
      have hyA := thirdHat_uA_ge_R2 he10' he32
      have hy : (111 / 100 : ℝ) ≤ thirdHat uy e := by
        have h0 : (111 / 100 : ℝ) ≤ thirdHat u₀ e := by
          have : (111 / 100 : ℝ) ≤ 1135 / 1000 + 35 / 1000 * e := by linarith
          exact this.trans hu0_lo
        exact (le_min hyA h0).trans hy_min
      linarith
    · have ha := thirdHat_le_R2 he10' he32 hua0 hua2
      have hy_min := thirdHat_min_on_Icc hc0 hc1 huBpos hB huy0
      have hyB := thirdHat_uB_ge_R2 he10' he32
      have hy : (1135 / 1000 : ℝ) + (35 / 1000 : ℝ) * e ≤ thirdHat uy e :=
        (le_min hyB hu0_lo).trans hy_min
      linarith

#print axioms curvHat_eq
#print axioms curvD
#print axioms thirdHat_eq
#print axioms curvHat_le_M2
#print axioms sin_div_ge
#print axioms uA_mvt_bound
#print axioms uB_crit_bound
#print axioms uA_lt_uB
#print axioms curvHat_strictMono_le_u0
#print axioms thirdHat_min_on_Icc
#print axioms thirdHat_le_at_inflection
#print axioms thirdHat_at_inflection
#print axioms thirdHat_uA_ge_R1
#print axioms thirdHat_uB_ge_R1
#print axioms thirdHat_uA_ge_R2
#print axioms thirdHat_uB_ge_R2
#print axioms thirdHat_u0_ge_R1
#print axioms thirdHat_u0_le_R1
#print axioms thirdHat_u0_ge_R2
#print axioms thirdHat_u0_le_R2
#print axioms thirdHat_ge_neg_R1
#print axioms thirdHat_ge_neg_R2
#print axioms thirdHat_le_R1
#print axioms thirdHat_le_R2
#print axioms thirdHat_slice_pos
end Minilab.Conjectures.VonMisesCircle.Separation
