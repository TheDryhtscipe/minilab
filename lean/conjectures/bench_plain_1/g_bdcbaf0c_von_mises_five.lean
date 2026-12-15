import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_five_bounds
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_torus

/-! doc-7jg Theorem 4 for n = 5. Analytic verification of `WindowTest 5 k t` for `κ ≥ 69/200`,
covering `κ → ∞` and `σ → 0` explicitly, with full P3, P2, and torus local-minimum consequences. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Separation
open Variation

private theorem secant {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    {a b : ℝ} (h : a < b) : ∃ t ∈ Ioo a b, f b - f a = d t * (b - a) := by
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [(hd t).deriv] at he
  exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

private theorem curv_deriv (k x : ℝ) :
    HasDerivAt (curvature k) (k * exp (k * cos x) * sin x * (1 + 3 * k * cos x - k ^ 2 * sin x ^ 2)) x := by
  convert (((hasDerivAt_cos x).const_mul k).exp.fun_mul
    ((((hasDerivAt_sin x).const_mul k).fun_pow 2).fun_sub
      ((hasDerivAt_cos x).const_mul k))) using 1
  all_goals first | rfl | (norm_num; ring)

private theorem rep_mono_anti {k t : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) :
    StrictMonoOn (repulsion k) (Icc 0 t) ∧ StrictAntiOn (repulsion k) (Icc t π) := by
  obtain ⟨u, hu, heu, hmono, hanti⟩ := inflection hk
  obtain rfl := unique_inflection hk hu ht heu he
  exact ⟨hmono, hanti⟩

private theorem window_five_eq (s : ℝ) : ((↑(5 : ℕ) : ℝ) - 2) * s / 2 = (3 / 2 : ℝ) * s := by
  push_cast; ring

/-! ### Regime 3: `κ ≥ 11/5` (explicit scaled-variable treatment of `κ → ∞` and `σ → 0`) -/

private theorem high_s2_lower {k : ℝ} (hk : 11 / 5 ≤ k) :
    let s2 := (21 / 25 : ℝ) / √k
    (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (k * exp k) * s2 < repulsion k s2 := by
  intro s2
  have hkpos : 0 < k := by linarith
  have hsq : 0 < √k := sqrt_pos.mpr hkpos
  have hs2 : 0 < s2 := div_pos (by norm_num) hsq
  have husq : s2 ^ 2 ≤ 441 / 1375 := by
    unfold s2; rw [div_pow, sq_sqrt hkpos.le]
    have : (21 / 25 : ℝ) ^ 2 / k ≤ (21 / 25 : ℝ) ^ 2 / (11 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
    linarith [show (21 / 25 : ℝ) ^ 2 / (11 / 5) = 441 / 1375 by norm_num]
  have hkz : k * s2 ^ 2 = (21 / 25 : ℝ) ^ 2 := by
    unfold s2; rw [div_pow, sq_sqrt hkpos.le]; field_simp [hkpos.ne']
  have hsin : 1 - s2 ^ 2 / 6 ≤ sin s2 / s2 := by
    rw [le_div_iff₀ hs2]
    linarith [sin_ge_poly3 hs2.le]
  have hcos := cos_ge_poly6 hs2.le
  let u := s2 ^ 2
  have hu0 : 0 ≤ u := sq_nonneg s2
  have hu1 : u ≤ 441 / 1375 := husq
  have harg : -((21 / 25 : ℝ) ^ 2 / 2) + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) ≤
      -(k * (1 - cos s2)) := by
    have h1 : 1 - cos s2 ≤ u / 2 - u ^ 2 / 24 + u ^ 3 / 720 := by
      change 1 - cos s2 ≤ s2 ^ 2 / 2 - (s2 ^ 2) ^ 2 / 24 + (s2 ^ 2) ^ 3 / 720
      linarith [show (s2 ^ 2) ^ 2 = s2 ^ 4 by ring, show (s2 ^ 2) ^ 3 = s2 ^ 6 by ring]
    have h2 : k * (1 - cos s2) ≤ k * (u / 2 - u ^ 2 / 24 + u ^ 3 / 720) :=
      mul_le_mul_of_nonneg_left h1 hkpos.le
    have h3 : k * (u / 2 - u ^ 2 / 24 + u ^ 3 / 720) =
        (21 / 25 : ℝ) ^ 2 / 2 - (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) := by
      have : k * u = (21 / 25 : ℝ) ^ 2 := hkz
      calc
        k * (u / 2 - u ^ 2 / 24 + u ^ 3 / 720)
          = (k * u) * (1 / 2 - u / 24 + u ^ 2 / 720) := by ring
        _ = (21 / 25 : ℝ) ^ 2 * (1 / 2 - u / 24 + u ^ 2 / 720) := by rw [this]
        _ = (21 / 25 : ℝ) ^ 2 / 2 - (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) := by ring
    linarith
  have hexp : exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (1 + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) ≤
      exp (-(k * (1 - cos s2))) := by
    calc
      _ ≤ exp (-((21 / 25 : ℝ) ^ 2 / 2)) * exp ((21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720))])
          (exp_pos _).le
      _ = exp (-((21 / 25 : ℝ) ^ 2 / 2) + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) := (exp_add _ _).symm
      _ ≤ exp (-(k * (1 - cos s2))) := exp_le_exp.mpr harg
  have hpoly : (955 / 1000 : ℝ) < (1 - u / 6) * (1 + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) := by
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have husq_le : u ^ 2 ≤ (441 / 1375 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hprod : (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) <
      (sin s2 / s2) * exp (-(k * (1 - cos s2))) := by
    have h1 : (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) <
        (1 - u / 6) * (exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (1 + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720))) := by
      have := mul_lt_mul_of_pos_right hpoly (exp_pos (-((21 / 25 : ℝ) ^ 2 / 2)))
      linarith
    have hpos : 0 ≤ 1 - u / 6 := by linarith
    have hpos2 : 0 ≤ exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (1 + (21 / 25 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) := by
      have : 0 ≤ u / 24 - u ^ 2 / 720 := by nlinarith
      positivity
    exact h1.trans_le (mul_le_mul hsin hexp hpos2 (hpos.trans hsin))
  calc
    (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (k * exp k) * s2
      < (sin s2 / s2) * exp (-(k * (1 - cos s2))) * (k * exp k) * s2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hprod (by positivity)) hs2
    _ = repulsion k s2 := by
        rw [repulsion_eq]
        have he : exp (-(k * (1 - cos s2))) * exp k = exp (k * cos s2) := by
          rw [← exp_add]; congr 1; ring
        have hs : sin s2 / s2 * s2 = sin s2 := div_mul_cancel₀ _ hs2.ne'
        calc
          sin s2 / s2 * exp (-(k * (1 - cos s2))) * (k * exp k) * s2
            = k * (sin s2 / s2 * s2) * (exp (-(k * (1 - cos s2))) * exp k) := by ring
          _ = k * sin s2 * exp (k * cos s2) := by rw [hs, he]

private theorem high_t1_upper {k : ℝ} (hk : 11 / 5 ≤ k) :
    let t1 := (4 / 3 : ℝ) / √k
    repulsion k t1 ≤ (4 / 3 : ℝ) * exp (-((4 / 3 : ℝ) ^ 2 / 2)) * (√k * exp k) := by
  intro t1
  have hkpos : 0 < k := by linarith
  have hsq : 0 < √k := sqrt_pos.mpr hkpos
  have ht1 : 0 < t1 := div_pos (by norm_num) hsq
  let u := t1 ^ 2
  have hu0 : 0 ≤ u := sq_nonneg t1
  have hu1 : u ≤ 1 := by
    unfold u t1; rw [div_pow, sq_sqrt hkpos.le]
    rw [div_le_one hkpos]; linarith
  have hku : k * u = (4 / 3 : ℝ) ^ 2 := by
    unfold u t1; rw [div_pow, sq_sqrt hkpos.le]; field_simp [hkpos.ne']
  have hsin : sin t1 / t1 ≤ 1 - u / 6 + u ^ 2 / 120 := by
    rw [div_le_iff₀ ht1]
    have := sin_le_poly5 ht1.le
    change sin t1 ≤ t1 - t1 ^ 3 / 6 + t1 ^ 5 / 120 at this
    linarith [show (1 - t1 ^ 2 / 6 + (t1 ^ 2) ^ 2 / 120) * t1 = t1 - t1 ^ 3 / 6 + t1 ^ 5 / 120 by ring]
  have hcos := cos_le_poly4 ht1.le
  have harg : -(k * (1 - cos t1)) ≤ -((4 / 3 : ℝ) ^ 2 / 2) + (4 / 3 : ℝ) ^ 2 * u / 24 := by
    have h1 : u / 2 - u ^ 2 / 24 ≤ 1 - cos t1 := by
      change t1 ^ 2 / 2 - (t1 ^ 2) ^ 2 / 24 ≤ 1 - cos t1
      linarith [show (t1 ^ 2) ^ 2 = t1 ^ 4 by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 hkpos.le
    have h3 : k * (u / 2 - u ^ 2 / 24) = (4 / 3 : ℝ) ^ 2 / 2 - (4 / 3 : ℝ) ^ 2 * u / 24 := by
      calc
        k * (u / 2 - u ^ 2 / 24) = (k * u) * (1 / 2 - u / 24) := by ring
        _ = (4 / 3 : ℝ) ^ 2 * (1 / 2 - u / 24) := by rw [hku]
        _ = (4 / 3 : ℝ) ^ 2 / 2 - (4 / 3 : ℝ) ^ 2 * u / 24 := by ring
    linarith
  have hpoly : 1 - u / 6 + u ^ 2 / 120 ≤ exp (-((4 / 3 : ℝ) ^ 2 * u / 24)) := by
    have h1 : 1 - u / 6 + u ^ 2 / 120 ≤ 1 - (4 / 3 : ℝ) ^ 2 * u / 24 := by nlinarith
    exact h1.trans (by linarith [add_one_le_exp (-((4 / 3 : ℝ) ^ 2 * u / 24))])
  have hprod : (sin t1 / t1) * exp (-(k * (1 - cos t1))) ≤ exp (-((4 / 3 : ℝ) ^ 2 / 2)) := by
    have hexp : exp (-(k * (1 - cos t1))) ≤
        exp (-((4 / 3 : ℝ) ^ 2 / 2)) * exp ((4 / 3 : ℝ) ^ 2 * u / 24) := by
      rw [← exp_add]; exact exp_le_exp.mpr harg
    calc
      (sin t1 / t1) * exp (-(k * (1 - cos t1)))
        ≤ exp (-((4 / 3 : ℝ) ^ 2 * u / 24)) *
            (exp (-((4 / 3 : ℝ) ^ 2 / 2)) * exp ((4 / 3 : ℝ) ^ 2 * u / 24)) :=
          mul_le_mul (hsin.trans hpoly) hexp (exp_pos _).le (exp_pos _).le
      _ = exp (-((4 / 3 : ℝ) ^ 2 / 2)) *
            (exp (-((4 / 3 : ℝ) ^ 2 * u / 24)) * exp ((4 / 3 : ℝ) ^ 2 * u / 24)) := by ring
      _ = exp (-((4 / 3 : ℝ) ^ 2 / 2)) := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hkt1 : k * t1 = (4 / 3 : ℝ) * √k := by
    unfold t1; rw [← mul_div_assoc, mul_comm k, mul_div_assoc, div_sqrt]
  calc
    repulsion k t1
      = (sin t1 / t1) * exp (-(k * (1 - cos t1))) * (k * t1 * exp k) := by
          rw [repulsion_eq]
          have he : exp (-(k * (1 - cos t1))) * exp k = exp (k * cos t1) := by
            rw [← exp_add]; congr 1; ring
          have hs : sin t1 / t1 * t1 = sin t1 := div_mul_cancel₀ _ ht1.ne'
          calc
            k * sin t1 * exp (k * cos t1)
              = k * (sin t1 / t1 * t1) * (exp (-(k * (1 - cos t1))) * exp k) := by rw [hs, he]
            _ = sin t1 / t1 * exp (-(k * (1 - cos t1))) * (k * t1 * exp k) := by ring
    _ ≤ exp (-((4 / 3 : ℝ) ^ 2 / 2)) * (k * t1 * exp k) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (4 / 3 : ℝ) * exp (-((4 / 3 : ℝ) ^ 2 / 2)) * (√k * exp k) := by rw [hkt1]; ring

private theorem high_t3_lower {k : ℝ} (hk : 11 / 5 ≤ k) :
    let t3 := (17 / 6 : ℝ) / √k
    (17 / 6 : ℝ) * exp (-((17 / 6 : ℝ) ^ 2 / 2)) * (√k * exp k) ≤ repulsion k t3 := by
  intro t3
  have hkpos : 0 < k := by linarith
  have hsq : 0 < √k := sqrt_pos.mpr hkpos
  have ht3 : 0 < t3 := div_pos (by norm_num) hsq
  let u := t3 ^ 2
  have hu0 : 0 ≤ u := sq_nonneg t3
  have hu1 : u ≤ 37 / 10 := by
    unfold u t3; rw [div_pow, sq_sqrt hkpos.le]
    have : (17 / 6 : ℝ) ^ 2 / k ≤ (17 / 6 : ℝ) ^ 2 / (11 / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
    linarith [show (17 / 6 : ℝ) ^ 2 / (11 / 5) < 37 / 10 by norm_num]
  have hku : k * u = (17 / 6 : ℝ) ^ 2 := by
    unfold u t3; rw [div_pow, sq_sqrt hkpos.le]; field_simp [hkpos.ne']
  have hsin : 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 ≤ sin t3 / t3 := by
    rw [le_div_iff₀ ht3]
    have := sin_ge_poly7 ht3.le
    change t3 - t3 ^ 3 / 6 + t3 ^ 5 / 120 - t3 ^ 7 / 5040 ≤ sin t3 at this
    linarith [show (1 - t3 ^ 2 / 6 + (t3 ^ 2) ^ 2 / 120 - (t3 ^ 2) ^ 3 / 5040) * t3 =
      t3 - t3 ^ 3 / 6 + t3 ^ 5 / 120 - t3 ^ 7 / 5040 by ring]
  have hcos := cos_ge_poly6 ht3.le
  have harg : -((17 / 6 : ℝ) ^ 2 / 2) + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) ≤
      -(k * (1 - cos t3)) := by
    have h1 : 1 - cos t3 ≤ u / 2 - u ^ 2 / 24 + u ^ 3 / 720 := by
      change 1 - cos t3 ≤ t3 ^ 2 / 2 - (t3 ^ 2) ^ 2 / 24 + (t3 ^ 2) ^ 3 / 720
      linarith [show (t3 ^ 2) ^ 2 = t3 ^ 4 by ring, show (t3 ^ 2) ^ 3 = t3 ^ 6 by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 hkpos.le
    have h3 : k * (u / 2 - u ^ 2 / 24 + u ^ 3 / 720) =
        (17 / 6 : ℝ) ^ 2 / 2 - (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) := by
      calc
        k * (u / 2 - u ^ 2 / 24 + u ^ 3 / 720) = (k * u) * (1 / 2 - u / 24 + u ^ 2 / 720) := by ring
        _ = (17 / 6 : ℝ) ^ 2 * (1 / 2 - u / 24 + u ^ 2 / 720) := by rw [hku]
        _ = (17 / 6 : ℝ) ^ 2 / 2 - (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) := by ring
    linarith
  have hpoly : 1 ≤ (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) *
      (1 + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) := by
    have hexpand : (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) *
        (1 + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) - 1 =
        u * ((145 / 864 : ℝ) - (253 / 4320 : ℝ) * u + (9683 / 2177280 : ℝ) * u ^ 2 -
          (289 / 1814400 : ℝ) * u ^ 3 + (289 / 130636800 : ℝ) * u ^ 4) := by ring
    have hq : 0 ≤ (145 / 864 : ℝ) - (253 / 4320 : ℝ) * u + (9683 / 2177280 : ℝ) * u ^ 2 -
        (289 / 1814400 : ℝ) * u ^ 3 + (289 / 130636800 : ℝ) * u ^ 4 := by
      have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
      have hu3 : u ^ 3 ≤ (37 / 10 : ℝ) * u ^ 2 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)
      have hquad : 0 ≤ (145 / 864 : ℝ) - (253 / 4320 : ℝ) * u +
          ((9683 / 2177280 : ℝ) - (289 / 1814400 : ℝ) * (37 / 10)) * u ^ 2 := by
        have ha : (0 : ℝ) ≤ 37 / 10 - u := by linarith
        have hb : (0 : ℝ) ≤ (253 / 4320 : ℝ) -
            ((9683 / 2177280 : ℝ) - (289 / 1814400 : ℝ) * (37 / 10)) * (37 / 10 + u) := by linarith
        nlinarith [mul_nonneg ha hb]
      linarith
    linarith [mul_nonneg hu0 hq]
  have hpos1 : 0 ≤ 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 := by
    have : u ^ 3 ≤ (37 / 10 : ℝ) * u ^ 2 := by
      have : u ^ 3 = u * u ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)
    nlinarith [sq_nonneg (u - 2)]
  have hpos2 : 0 ≤ 1 + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720) := by
    have : 0 ≤ u / 24 - u ^ 2 / 720 := by nlinarith
    positivity
  have hprod : exp (-((17 / 6 : ℝ) ^ 2 / 2)) ≤ (sin t3 / t3) * exp (-(k * (1 - cos t3))) := by
    have hexp : exp (-((17 / 6 : ℝ) ^ 2 / 2)) * (1 + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) ≤
        exp (-(k * (1 - cos t3))) := by
      calc
        _ ≤ exp (-((17 / 6 : ℝ) ^ 2 / 2)) * exp ((17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [add_one_le_exp ((17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720))]) (exp_pos _).le
        _ = exp (-((17 / 6 : ℝ) ^ 2 / 2) + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720)) := (exp_add _ _).symm
        _ ≤ exp (-(k * (1 - cos t3))) := exp_le_exp.mpr harg
    have h1 : exp (-((17 / 6 : ℝ) ^ 2 / 2)) ≤
        (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040) *
          (exp (-((17 / 6 : ℝ) ^ 2 / 2)) * (1 + (17 / 6 : ℝ) ^ 2 * (u / 24 - u ^ 2 / 720))) := by
      have := mul_le_mul_of_nonneg_right hpoly (exp_pos (-((17 / 6 : ℝ) ^ 2 / 2))).le
      linarith
    exact h1.trans (mul_le_mul hsin hexp (mul_nonneg (exp_pos _).le hpos2) (hpos1.trans hsin))
  have hkt3 : k * t3 = (17 / 6 : ℝ) * √k := by
    unfold t3; rw [← mul_div_assoc, mul_comm k, mul_div_assoc, div_sqrt]
  calc
    (17 / 6 : ℝ) * exp (-((17 / 6 : ℝ) ^ 2 / 2)) * (√k * exp k)
      = exp (-((17 / 6 : ℝ) ^ 2 / 2)) * (k * t3 * exp k) := by rw [hkt3]; ring
    _ ≤ (sin t3 / t3) * exp (-(k * (1 - cos t3))) * (k * t3 * exp k) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = repulsion k t3 := by
        rw [repulsion_eq]
        have he : exp (-(k * (1 - cos t3))) * exp k = exp (k * cos t3) := by
          rw [← exp_add]; congr 1; ring
        have hs : sin t3 / t3 * t3 = sin t3 := div_mul_cancel₀ _ ht3.ne'
        calc
          sin t3 / t3 * exp (-(k * (1 - cos t3))) * (k * t3 * exp k)
            = k * (sin t3 / t3 * t3) * (exp (-(k * (1 - cos t3))) * exp k) := by ring
          _ = k * sin t3 * exp (k * cos t3) := by rw [hs, he]

theorem five_windows_high {k t : ℝ} (hk : 11 / 5 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have hsq : 0 < √k := sqrt_pos.mpr hkpos
  have hsq_ge : (148 / 100 : ℝ) < √k := by
    have : (148 / 100 : ℝ) ^ 2 < k := by norm_num at hk ⊢; linarith
    exact lt_sqrt_of_sq_lt this
  obtain ⟨hmono, hanti⟩ := rep_mono_anti hkpos ht he
  have htinv : t < 1 / √k := t0_lt_inv_sqrt (by linarith) ht he
  let s2 := (21 / 25 : ℝ) / √k
  let t1 := (4 / 3 : ℝ) / √k
  let t3 := (17 / 6 : ℝ) / √k
  have hs2pos : 0 < s2 := div_pos (by norm_num) hsq
  have hs2pi : s2 ≤ π := by
    have : s2 < 1 := by unfold s2; rw [div_lt_one hsq]; linarith
    linarith [pi_gt_d2]
  have ht1gt : t < t1 := lt_trans htinv (div_lt_div_of_pos_right (by norm_num) hsq)
  have ht3lt : t3 < π := by
    have h1 : t3 < (17 / 6 : ℝ) / (148 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq_ge
    linarith [pi_gt_d2]
  have hs2_lo := high_s2_lower hk
  have ht1_hi := high_t1_upper hk
  have ht3_lo := high_t3_lower hk
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  by_cases hs2 : s ≤ s2
  · have hdiv := repulsion_div_anti hkpos hs hs2 hs2pi
    have hs2_div : (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (k * exp k) <
        repulsion k s2 / s2 := (lt_div_iff₀ hs2pos).mpr (by linarith [hs2_lo])
    have hexp_cmp : 3 * exp (-(3 / 2 : ℝ)) <
        (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) := by
      have h1 : (3 : ℝ) < (955 / 1000 : ℝ) * exp (3 / 2 - (21 / 25 : ℝ) ^ 2 / 2) := by
        have := exp_ge_poly5 (3 / 2 - (21 / 25 : ℝ) ^ 2 / 2)
        norm_num at this ⊢; linarith
      have h2 := mul_lt_mul_of_pos_right h1 (exp_pos (-(3 / 2 : ℝ)))
      rw [mul_assoc, ← exp_add] at h2
      have harg : (3 / 2 - (21 / 25 : ℝ) ^ 2 / 2) + -(3 / 2 : ℝ) = -((21 / 25 : ℝ) ^ 2 / 2) := by ring
      rwa [harg] at h2
    have hmvt : (3 / 2 : ℝ) * (2 * exp (-(3 / 2 : ℝ))) * (k * exp k) * s < repulsion k s := by
      have h1 : (3 / 2 : ℝ) * (2 * exp (-(3 / 2 : ℝ))) * (k * exp k) < repulsion k s / s := by
        have hlt := mul_lt_mul_of_pos_right hexp_cmp (show 0 < k * exp k by positivity)
        linarith [hs2_div.trans_le hdiv]
      exact (lt_div_iff₀ hs).mp h1
    exact window_of_mvt hs (curv_ge_one (by linarith)) hmvt
  · replace hs2 : s2 < s := not_le.mp hs2
    have hps : repulsion k s2 < repulsion k s :=
      hmono ⟨hs2pos.le, (hs2.trans hst).le⟩ ⟨hs.le, hst.le⟩ hs2
    have hs2_scaled : (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (√k * exp k) <
        repulsion k s2 := by
      have hks : k * exp k * s2 = (21 / 25 : ℝ) * (√k * exp k) := by
        unfold s2; rw [mul_right_comm, ← mul_div_assoc, mul_comm k, mul_div_assoc, div_sqrt]; ring
      linarith [show (955 / 1000 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (k * exp k) * s2 =
        (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) * (√k * exp k) by
        rw [mul_assoc _ (k * exp k), hks]; ring]
    by_cases ha1 : t1 ≤ a
    · have hnn : 0 ≤ repulsion k (a + (3 / 2 : ℝ) * s) := by
        rw [repulsion_eq]
        exact mul_nonneg (mul_nonneg hkpos.le (sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1])
          (by linarith [ha.2]))) (exp_pos _).le
      have hpa : repulsion k a ≤ repulsion k t1 := by
        rcases ha1.eq_or_lt with rfl | hlt
        · exact le_rfl
        exact (hanti ⟨ht1gt.le, by linarith [ha.2, hs]⟩ ⟨(ht1gt.trans hlt).le, by linarith [ha.2, hs]⟩ hlt).le
      have hcmp : (4 / 3 : ℝ) * exp (-((4 / 3 : ℝ) ^ 2 / 2)) <
          (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) := by
        have h1 : (4 / 3 : ℝ) <
            (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp ((4 / 3 : ℝ) ^ 2 / 2 - (21 / 25 : ℝ) ^ 2 / 2) := by
          have := exp_ge_poly5 ((4 / 3 : ℝ) ^ 2 / 2 - (21 / 25 : ℝ) ^ 2 / 2)
          norm_num at this ⊢; linarith
        have h2 := mul_lt_mul_of_pos_right h1 (exp_pos (-((4 / 3 : ℝ) ^ 2 / 2)))
        rw [mul_assoc, ← exp_add] at h2
        have harg : ((4 / 3 : ℝ) ^ 2 / 2 - (21 / 25 : ℝ) ^ 2 / 2) + -((4 / 3 : ℝ) ^ 2 / 2) =
            -((21 / 25 : ℝ) ^ 2 / 2) := by ring
        rwa [harg] at h2
      have h12 : repulsion k t1 < repulsion k s2 := by
        have hmul := mul_lt_mul_of_pos_right hcmp (show 0 < √k * exp k by positivity)
        linarith
      linarith
    · replace ha1 : a < t1 := not_le.mp ha1
      by_cases hright : a + (3 / 2 : ℝ) * s ≤ t
      · have hinc : repulsion k a < repulsion k (a + (3 / 2 : ℝ) * s) :=
          hmono ⟨ha.1, by linarith⟩ ⟨by linarith [ha.1], hright⟩ (by linarith)
        have hps_pos : 0 < repulsion k s := by
          rw [repulsion_eq]
          exact mul_pos (mul_pos hkpos (sin_pos_of_pos_of_lt_pi hs (by linarith [hst, ht.2, pi_pos])))
            (exp_pos _)
        linarith
      · replace hright : t < a + (3 / 2 : ℝ) * s := not_le.mp hright
        have hr_lt : a + (3 / 2 : ℝ) * s < t3 := by
          have h1 : (3 / 2 : ℝ) * s < (3 / 2 : ℝ) * (1 / √k) :=
            mul_lt_mul_of_pos_left (hst.trans htinv) (by norm_num)
          have h2 : t1 + (3 / 2 : ℝ) * (1 / √k) = t3 := by unfold t1 t3; ring
          linarith
        have hpr : repulsion k t3 < repulsion k (a + (3 / 2 : ℝ) * s) :=
          hanti ⟨hright.le, by linarith [ha.2]⟩ ⟨(hright.trans hr_lt).le, ht3lt.le⟩ hr_lt
        have hpa : repulsion k a ≤ exp (-(1 / 2 : ℝ)) * (√k * exp k) := by
          have := psi_le_gauss_max hkpos a
          rw [show k - 1 / 2 = -(1 / 2 : ℝ) + k by ring, exp_add] at this
          linarith
        have hcmp : exp (-(1 / 2 : ℝ)) - (17 / 6 : ℝ) * exp (-((17 / 6 : ℝ) ^ 2 / 2)) <
            (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp (-((21 / 25 : ℝ) ^ 2 / 2)) := by
          have he3 : (1 / 34 : ℝ) < exp ((1 - (17 / 6 : ℝ) ^ 2) / 2) := by
            have hstep : (1 - (17 / 6 : ℝ) ^ 2) / 2 = (4 : ℕ) * ((1 - (17 / 6 : ℝ) ^ 2) / 8) := by
              push_cast; ring
            rw [hstep, exp_natCast_mul]
            have hb := exp_ge_poly5 ((1 - (17 / 6 : ℝ) ^ 2) / 8)
            have hpos : (0 : ℝ) < 1 + (1 - (17 / 6 : ℝ) ^ 2) / 8 + ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 2 / 2 +
                ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 3 / 6 + ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 4 / 24 +
                ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 5 / 120 := by norm_num
            have hpow : (1 / 34 : ℝ) < (1 + (1 - (17 / 6 : ℝ) ^ 2) / 8 +
                ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 2 / 2 + ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 3 / 6 +
                ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 4 / 24 + ((1 - (17 / 6 : ℝ) ^ 2) / 8) ^ 5 / 120) ^ 4 := by
              norm_num
            exact hpow.trans_le (pow_le_pow_left₀ hpos.le hb 4)
          have he2 := exp_ge_poly5 ((1 - (21 / 25 : ℝ) ^ 2) / 2)
          have h1 : (1 : ℝ) < (17 / 6 : ℝ) * exp ((1 - (17 / 6 : ℝ) ^ 2) / 2) +
              (955 / 1000 : ℝ) * (21 / 25 : ℝ) * exp ((1 - (21 / 25 : ℝ) ^ 2) / 2) := by
            norm_num at he2 ⊢; linarith
          have h2 := mul_lt_mul_of_pos_right h1 (exp_pos (-(1 / 2 : ℝ)))
          rw [one_mul, add_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add] at h2
          have ha1 : (1 - (17 / 6 : ℝ) ^ 2) / 2 + -(1 / 2 : ℝ) = -((17 / 6 : ℝ) ^ 2 / 2) := by ring
          have ha2 : (1 - (21 / 25 : ℝ) ^ 2) / 2 + -(1 / 2 : ℝ) = -((21 / 25 : ℝ) ^ 2 / 2) := by ring
          rw [ha1, ha2] at h2
          linarith
        have hdiff : repulsion k a - repulsion k (a + (3 / 2 : ℝ) * s) < repulsion k s2 := by
          have hmul := mul_lt_mul_of_pos_right hcmp (show 0 < √k * exp k by positivity)
          linarith
        linarith

/-! ### Regime 2: `29/50 ≤ κ ≤ 11/5` (pure MVT via universal inflection lower bound) -/

theorem five_windows_mid {k t : ℝ} (hkl : 29 / 50 ≤ k) (hkr : k ≤ 11 / 5)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (3944 / 10000 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 29 / 50) (kR := 11 / 5) (M := 3944 / 10000)
      (u1 := 82 / 100) (E1 := 1 + (82 / 100 : ℝ) + (82 / 100) ^ 2 / 2 + (82 / 100) ^ 3 / 6 +
        (82 / 100) ^ 4 / 24 + (82 / 100) ^ 5 / 120)
      (u2 := 123 / 100) (E2 := 1 + (123 / 100 : ℝ) + (123 / 100) ^ 2 / 2 + (123 / 100) ^ 3 / 6 +
        (123 / 100) ^ 4 / 24 + (123 / 100) ^ 5 / 120)
      (by norm_num) (by norm_num)
      (by norm_num) (exp_ge_poly5 _)
      (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 82 / 100)])
      (fun u => by nlinarith [sq_nonneg (u - 123 / 100)])
      hkl hkr
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  have hlb := inflection_ratio_lb hkpos ht he hs hst.le
  have hmvt : (3 / 2 : ℝ) * (3944 / 10000 : ℝ) * (k * exp k) * s < repulsion k s := by
    have hpos : 0 < (k * exp k) * s := by positivity
    nlinarith
  exact window_of_mvt hs hcurv hmvt

/-! ### Regime 1: `69/200 ≤ κ ≤ 29/50` (MVT on `(0, s1]` + endpoint reduction & monotone `g` on `[s1, t)`) -/

private theorem curv_mono_left {k b x y : ℝ} (hk : 0 < k) (hb : b < π)
    (hep : curvature k b ≤ curvature k π) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    curvature k x ≤ curvature k y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! h
  have h1 : curvature k b ≤ curvature k y := by
    rcases hy.eq_or_lt with rfl | hlt'
    · exact le_rfl
    exact (single_peak hk hx hlt hlt' hb.le h.le).le
  have h2 : curvature k π < curvature k b := by
    rcases hy.eq_or_lt with rfl | hlt'
    · exact single_peak hk hx hlt hb le_rfl h.le
    exact single_peak hk (hx.trans hlt.le) hlt' hb le_rfl h1
  linarith

private theorem endpoint_monotone_of_deriv {k t s1 : ℝ} (hk : 0 < k)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) (ht5 : t < 2 * π / 5)
    (hs1 : 0 < s1) (hs1t : s1 ≤ t)
    (hep : curvature k (π - (3 / 2 : ℝ) * s1) ≤ curvature k π)
    (hder : ∀ s ∈ Icc s1 t, -curvature k s - (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * s) ≤ 0) :
    ∀ s ∈ Ico s1 t, ∀ a ∈ Icc 0 (π - (3 / 2 : ℝ) * s),
      repulsion k a - repulsion k (a + (3 / 2 : ℝ) * s) < repulsion k s := by
  obtain ⟨_, hanti⟩ := rep_mono_anti hk ht he
  intro s hs a ha
  have hspos : 0 < s := hs1.trans_le hs.1
  have hd : 0 < (3 / 2 : ℝ) * s := by positivity
  have hdu : (3 / 2 : ℝ) * s < π := by linarith [hs.2, ht5, pi_pos]
  have hep_s : curvature k (π - (3 / 2 : ℝ) * s) ≤ curvature k π :=
    (curv_mono_left hk (by linarith [hs1]) hep (by linarith) (by linarith [hs.1]) le_rfl).trans hep
  have hend := endpoint_max hk hd hdu hep_s ha
  let g := fun u => repulsion k u - repulsion k (π - (3 / 2 : ℝ) * u)
  have hgD (u : ℝ) : HasDerivAt g (-curvature k u - (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * u)) u := by
    have h1 : HasDerivAt (repulsion k) (-curvature k u) u := (forceD k u).neg
    have h2 : HasDerivAt (fun x => π - (3 / 2 : ℝ) * x) (-(3 / 2 : ℝ)) u := by
      simpa using ((hasDerivAt_id' u).const_mul (3 / 2 : ℝ)).const_sub π
    have h3 : HasDerivAt (fun x => repulsion k (π - (3 / 2 : ℝ) * x))
        (-(curvature k (π - (3 / 2 : ℝ) * u) * -(3 / 2 : ℝ))) u := by
      simpa only [Function.comp_def, repulsion] using ((forceD k (π - (3 / 2 : ℝ) * u)).comp u h2).fun_neg
    convert h1.fun_sub h3 using 1
    ring
  obtain ⟨ξ, hξ, e⟩ := secant hgD hs.2
  have hξ_mem : ξ ∈ Icc s1 t := ⟨hs.1.trans hξ.1.le, hξ.2.le⟩
  have hle : g t ≤ g s := by
    have := mul_nonpos_of_nonpos_of_nonneg (hder ξ hξ_mem) (sub_nonneg.mpr hs.2.le)
    linarith
  have hgt : 0 < g t := by
    unfold g
    have hlt : t < π - (3 / 2 : ℝ) * t := by linarith [ht5]
    have hpi : π - (3 / 2 : ℝ) * t ≤ π := by linarith [ht.1]
    have := hanti ⟨le_rfl, by linarith [ht.2, pi_pos]⟩ ⟨hlt.le, hpi⟩ hlt
    linarith
  unfold g at hle
  linarith

private theorem endpoint_of_kR {k kR s1 : ℝ} (hk : 0 < k) (hkr : k ≤ kR)
    (hcheck : exp (kR * (1 - cos ((3 / 2 : ℝ) * s1))) *
      (kR * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1)) ≤ 1) :
    curvature k (π - (3 / 2 : ℝ) * s1) ≤ curvature k π := by
  have heq1 : curvature k (π - (3 / 2 : ℝ) * s1) =
      k * exp (-k * cos ((3 / 2 : ℝ) * s1)) * (k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1)) := by
    unfold curvature; rw [cos_pi_sub, sin_pi_sub, mul_neg, ← neg_mul]; ring
  have heq2 : curvature k π = k * exp (-k) := by
    unfold curvature; simp; ring
  rw [heq1, heq2]
  have h1c : 0 ≤ 1 - cos ((3 / 2 : ℝ) * s1) := sub_nonneg.mpr (cos_le_one _)
  have hexp : exp (k * (1 - cos ((3 / 2 : ℝ) * s1))) ≤ exp (kR * (1 - cos ((3 / 2 : ℝ) * s1))) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkr h1c)
  have hbr : k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1) ≤
      kR * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1) := by
    nlinarith [sq_nonneg (sin ((3 / 2 : ℝ) * s1))]
  have hprod : exp (k * (1 - cos ((3 / 2 : ℝ) * s1))) *
      (k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1)) ≤ 1 := by
    by_cases hpos : 0 ≤ k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1)
    · exact (mul_le_mul hexp hbr hpos (exp_pos _).le).trans hcheck
    · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_of_not_ge hpos)).trans zero_le_one
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ k * exp (-k) by positivity)
  have hsimp : k * exp (-k) * exp (k * (1 - cos ((3 / 2 : ℝ) * s1))) =
      k * exp (-k * cos ((3 / 2 : ℝ) * s1)) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  linarith [show k * exp (-k) * (exp (k * (1 - cos ((3 / 2 : ℝ) * s1))) *
      (k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1))) =
      k * exp (-k * cos ((3 / 2 : ℝ) * s1)) *
      (k * sin ((3 / 2 : ℝ) * s1) ^ 2 + cos ((3 / 2 : ℝ) * s1)) by rw [← mul_assoc, hsimp]]

private theorem deriv_nonpos_crude {k s1 sa sb s : ℝ} (hk : 0 < k)
    (hs1 : 0 < s1) (hsa : s1 ≤ sa) (hs : s ∈ Icc sa sb) (hsb_lt : (3 / 2 : ℝ) * sb < π)
    (hs_le : s ≤ π - (3 / 2 : ℝ) * s1)
    (hep : curvature k (π - (3 / 2 : ℝ) * s1) ≤ curvature k π)
    (hcmp : -curvature k sa ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * sb)) :
    -curvature k s - (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * s) ≤ 0 := by
  have h1 : curvature k sa ≤ curvature k s :=
    curv_mono_left hk (by linarith) hep (by linarith) hs.1 hs_le
  have h2 : curvature k (π - (3 / 2 : ℝ) * sb) ≤ curvature k (π - (3 / 2 : ℝ) * s) :=
    curv_mono_left hk (by linarith) hep (by linarith) (by linarith [hs.2]) (by linarith [hs.1, hsa])
  linarith

private theorem deriv_nonpos_k3 {k t s1 smid s : ℝ} (hk : 0 < k)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) (ht5 : t < 2 * π / 5)
    (hs1 : 0 < s1) (hsmid : s1 ≤ smid) (hs : s ∈ Icc smid t)
    (hep : curvature k (π - (3 / 2 : ℝ) * s1) ≤ curvature k π)
    (hk3 : ∀ x ∈ Icc smid t, ∀ y ∈ Icc t (π - (3 / 2 : ℝ) * smid),
      exp (k * cos x) * sin x * (1 + 3 * k * cos x - k ^ 2 * sin x ^ 2) ≤
      (9 / 4 : ℝ) * (exp (k * cos y) * sin y * (1 + 3 * k * cos y - k ^ 2 * sin y ^ 2))) :
    -curvature k s - (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * s) ≤ 0 := by
  have hct : curvature k t = 0 := by
    unfold curvature; rw [show (k * sin t) ^ 2 - k * cos t = k * (k * sin t ^ 2 - cos t) by ring,
      he, sub_self, mul_zero, mul_zero]
  rcases hs.2.eq_or_lt with rfl | hlt
  · rw [hct, neg_zero, zero_sub]
    have h1 : 0 ≤ curvature k (π - (3 / 2 : ℝ) * s) := by
      have hge := curv_mono_left hk (by linarith) hep (x := s) (y := π - (3 / 2 : ℝ) * s)
        ht.1.le (by linarith [ht5]) (by linarith [hs.1, hsmid])
      linarith
    linarith
  let δ := t - s
  have hδ : 0 < δ := sub_pos.mpr hlt
  have htarget : t + (3 / 2 : ℝ) * δ < π - (3 / 2 : ℝ) * s := by unfold δ; linarith [ht5]
  have hstep : curvature k (t + (3 / 2 : ℝ) * δ) ≤ curvature k (π - (3 / 2 : ℝ) * s) :=
    curv_mono_left hk (by linarith) hep (by linarith [ht.1]) htarget.le (by linarith [hs.1, hsmid])
  obtain ⟨ξ1, hξ1, e1⟩ := secant (curv_deriv k) hlt
  obtain ⟨ξ2, hξ2, e2⟩ := secant (curv_deriv k) (show t < t + (3 / 2 : ℝ) * δ by linarith)
  rw [hct, zero_sub] at e1
  rw [hct, sub_zero, add_sub_cancel_left] at e2
  have hcmp := hk3 ξ1 ⟨hs.1.trans hξ1.1.le, hξ1.2.le⟩ ξ2
    ⟨hξ2.1.le, (hξ2.2.trans htarget).le.trans (by linarith [hs.1])⟩
  have hmul := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ k * δ by positivity)
  have hleft : -curvature k s = (k * δ) *
      (exp (k * cos ξ1) * sin ξ1 * (1 + 3 * k * cos ξ1 - k ^ 2 * sin ξ1 ^ 2)) := by
    unfold δ; linarith
  have hright : (3 / 2 : ℝ) * curvature k (t + (3 / 2 : ℝ) * δ) = (k * δ) *
      ((9 / 4 : ℝ) * (exp (k * cos ξ2) * sin ξ2 * (1 + 3 * k * cos ξ2 - k ^ 2 * sin ξ2 ^ 2))) := by
    linarith
  linarith

private theorem crude_point_check {k kL kR sa sb : ℝ}
    (hkl : kL ≤ k) (hkr : k ≤ kR) (hkL : 0 < kL)
    (csa_hi ssa_lo cb_lo cb_hi sb_lo : ℝ)
    (hcsa_hi : cos sa ≤ csa_hi) (hcsa_nn : 0 ≤ csa_hi)
    (hssa_nn : 0 ≤ ssa_lo) (hssa_lo : ssa_lo ≤ sin sa)
    (hcb_lo : cb_lo ≤ cos ((3 / 2 : ℝ) * sb)) (hcb_hi : cos ((3 / 2 : ℝ) * sb) ≤ cb_hi)
    (hsb_nn : 0 ≤ sb_lo) (hsb_lo : sb_lo ≤ sin ((3 / 2 : ℝ) * sb))
    (exp_a_hi exp_b_lo : ℝ)
    (hexp_a : exp (kR * csa_hi) ≤ exp_a_hi)
    (hexp_b : exp_b_lo ≤ exp (-(k * cb_hi))) (hexp_b_nn : 0 ≤ exp_b_lo)
    (hrhs_nn : 0 ≤ cb_lo + kL * sb_lo ^ 2)
    (hnum : exp_a_hi * (csa_hi - kL * ssa_lo ^ 2) ≤ (3 / 2 : ℝ) * exp_b_lo * (cb_lo + kL * sb_lo ^ 2)) :
    -curvature k sa ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * sb) := by
  have hk : 0 < k := hkL.trans_le hkl
  have heq1 : -curvature k sa = k * (exp (k * cos sa) * (cos sa - k * sin sa ^ 2)) := by
    unfold curvature; ring
  have heq2 : (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * sb) =
      k * ((3 / 2 : ℝ) * exp (-(k * cos ((3 / 2 : ℝ) * sb))) *
        (cos ((3 / 2 : ℝ) * sb) + k * sin ((3 / 2 : ℝ) * sb) ^ 2)) := by
    unfold curvature; rw [cos_pi_sub, sin_pi_sub, mul_neg]; ring
  rw [heq1, heq2]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have h1 : exp (k * cos sa) ≤ exp_a_hi := by
    have : k * cos sa ≤ kR * csa_hi := by
      have : k * cos sa ≤ k * csa_hi := mul_le_mul_of_nonneg_left hcsa_hi hk.le
      nlinarith
    exact (exp_le_exp.mpr this).trans hexp_a
  have h2 : cos sa - k * sin sa ^ 2 ≤ csa_hi - kL * ssa_lo ^ 2 := by
    have hsq : ssa_lo ^ 2 ≤ sin sa ^ 2 := pow_le_pow_left₀ hssa_nn hssa_lo 2
    nlinarith
  have h3 : exp_b_lo ≤ exp (-(k * cos ((3 / 2 : ℝ) * sb))) :=
    hexp_b.trans (exp_le_exp.mpr (by nlinarith))
  have h4 : cb_lo + kL * sb_lo ^ 2 ≤ cos ((3 / 2 : ℝ) * sb) + k * sin ((3 / 2 : ℝ) * sb) ^ 2 := by
    have hsq : sb_lo ^ 2 ≤ sin ((3 / 2 : ℝ) * sb) ^ 2 := pow_le_pow_left₀ hsb_nn hsb_lo 2
    nlinarith
  have hrhs : (3 / 2 : ℝ) * exp_b_lo * (cb_lo + kL * sb_lo ^ 2) ≤
      (3 / 2 : ℝ) * exp (-(k * cos ((3 / 2 : ℝ) * sb))) *
        (cos ((3 / 2 : ℝ) * sb) + k * sin ((3 / 2 : ℝ) * sb) ^ 2) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4 hrhs_nn (by positivity)
  by_cases hneg : cos sa - k * sin sa ^ 2 ≤ 0
  · have hl0 : exp (k * cos sa) * (cos sa - k * sin sa ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hneg
    have hr0 : 0 ≤ (3 / 2 : ℝ) * exp_b_lo * (cb_lo + kL * sb_lo ^ 2) := by positivity
    linarith
  · have hpos : 0 < cos sa - k * sin sa ^ 2 := not_le.mp hneg
    have hlhs : exp (k * cos sa) * (cos sa - k * sin sa ^ 2) ≤ exp_a_hi * (csa_hi - kL * ssa_lo ^ 2) :=
      mul_le_mul h1 h2 hpos.le ((exp_pos _).le.trans h1)
    linarith

private theorem mvt_up_to_s1 {k kR M s1 s a : ℝ} (hk : 0 < k) (hkr : k ≤ kR)
    (hs : 0 < s) (hss1 : s ≤ s1) (hs1pi : s1 ≤ π)
    (hcurv : ∀ θ : ℝ, curvature k θ ≤ M * (k * exp k))
    (hsinc_lo exp_s1_lo : ℝ) (hsin_nn : 0 ≤ hsinc_lo)
    (hsin : hsinc_lo ≤ sin s1 / s1)
    (hexp : exp_s1_lo ≤ exp (-(kR * (1 - cos s1)))) (hexp_nn : 0 ≤ exp_s1_lo)
    (hnum : (3 / 2 : ℝ) * M < hsinc_lo * exp_s1_lo) :
    repulsion k a - repulsion k (a + (3 / 2 : ℝ) * s) < repulsion k s := by
  have hs1pos : 0 < s1 := hs.trans_le hss1
  have hanti := repulsion_div_anti hk hs hss1 hs1pi
  have h1c : 0 ≤ 1 - cos s1 := sub_nonneg.mpr (cos_le_one s1)
  have hexp_k : exp_s1_lo ≤ exp (-(k * (1 - cos s1))) :=
    hexp.trans (exp_le_exp.mpr (by nlinarith))
  have hprod : (3 / 2 : ℝ) * M < (sin s1 / s1) * exp (-(k * (1 - cos s1))) :=
    hnum.trans_le (mul_le_mul hsin hexp_k hexp_nn (hsin_nn.trans hsin))
  have hs1_lb : (3 / 2 : ℝ) * M * (k * exp k) < repulsion k s1 / s1 := by
    have hmul := mul_lt_mul_of_pos_right hprod (show 0 < k * exp k by positivity)
    have heq : (sin s1 / s1) * exp (-(k * (1 - cos s1))) * (k * exp k) = repulsion k s1 / s1 := by
      rw [repulsion_eq]
      have he : exp (-(k * (1 - cos s1))) * exp k = exp (k * cos s1) := by
        rw [← exp_add]; congr 1; ring
      calc
        sin s1 / s1 * exp (-(k * (1 - cos s1))) * (k * exp k)
          = k * sin s1 * (exp (-(k * (1 - cos s1))) * exp k) / s1 := by ring
        _ = k * sin s1 * exp (k * cos s1) / s1 := by rw [he]
    linarith
  have hmvt : (3 / 2 : ℝ) * M * (k * exp k) * s < repulsion k s :=
    (lt_div_iff₀ hs).mp (hs1_lb.trans_le hanti)
  exact window_of_mvt hs hcurv hmvt

private theorem k3_box_check {k kL kR smid t_lo t_hi t : ℝ}
    (hkL : 0 < kL) (hkl : kL ≤ k) (hkr : k ≤ kR)
    (ht : t ∈ Ioo 0 (π / 2)) (htlo : t_lo ≤ t) (hthi : t ≤ t_hi)
    (htlo_pos : 0 < t_lo) (hthi_lt : t_hi < π / 2)
    (hsmid_pos : 0 < smid) (hsmid_le : smid ≤ t)
    (hpi_half : π / 2 < (3 / 2 : ℝ) * smid)
    (csm_hi ssm_lo sthi_hi cmin_r_lo stlo_lo exp_l_hi exp_r_lo : ℝ)
    (hcsm : cos smid ≤ csm_hi) (hcsm_nn : 0 ≤ csm_hi)
    (hssm_nn : 0 ≤ ssm_lo) (hssm : ssm_lo ≤ sin smid)
    (hsthi : sin t_hi ≤ sthi_hi)
    (hcmin : cmin_r_lo ≤ -cos ((3 / 2 : ℝ) * smid)) (hcmin_pos : 0 < cmin_r_lo)
    (hstlo : stlo_lo ≤ sin t_lo) (hstlo_nn : 0 ≤ stlo_lo)
    (hexpl : exp (kR * csm_hi) ≤ exp_l_hi)
    (hexpr : exp_r_lo ≤ exp (kL * cmin_r_lo)) (hexpr_nn : 0 ≤ exp_r_lo)
    (hbr_r_nn : 0 ≤ 1 + 3 * kL * cmin_r_lo - kR ^ 2)
    (hnum : exp_l_hi * sthi_hi * (1 + 3 * kR * csm_hi - kL ^ 2 * ssm_lo ^ 2) ≤
      (9 / 4 : ℝ) * (exp_r_lo * stlo_lo * (1 + 3 * kL * cmin_r_lo - kR ^ 2))) :
    ∀ x ∈ Icc smid t, ∀ y ∈ Icc t (π - (3 / 2 : ℝ) * smid),
      exp (k * cos x) * sin x * (1 + 3 * k * cos x - k ^ 2 * sin x ^ 2) ≤
      (9 / 4 : ℝ) * (exp (k * cos y) * sin y * (1 + 3 * k * cos y - k ^ 2 * sin y ^ 2)) := by
  have hk : 0 < k := hkL.trans_le hkl
  intro x hx y hy
  have hx_pi : x ≤ π / 2 := hx.2.trans ht.2.le
  have hy_pi : y ≤ π / 2 := hy.2.trans (by linarith)
  have hcos_x : cos x ≤ csm_hi :=
    (cos_le_cos_of_nonneg_of_le_pi hsmid_pos.le (hx_pi.trans (by linarith [pi_pos])) hx.1).trans hcsm
  have hcos_x_nn : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hsmid_pos, hx.1, pi_pos], hx_pi⟩
  have hsin_x_lo : ssm_lo ≤ sin x :=
    hssm.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hsmid_pos, pi_pos]) hx_pi hx.1)
  have hsin_x_hi : sin x ≤ sthi_hi :=
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hsmid_pos, hx.1, pi_pos]) hthi_lt.le
      (hx.2.trans hthi)).trans hsthi
  have hsin_x_nn : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (hsmid_pos.le.trans hx.1)
    (hx_pi.trans (by linarith [pi_pos]))
  have hexp_x : exp (k * cos x) ≤ exp_l_hi :=
    (exp_le_exp.mpr (by nlinarith)).trans hexpl
  have hbr_x : 1 + 3 * k * cos x - k ^ 2 * sin x ^ 2 ≤
      1 + 3 * kR * csm_hi - kL ^ 2 * ssm_lo ^ 2 := by
    have hsq1 : ssm_lo ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ hssm_nn hsin_x_lo 2
    have hsq2 : kL ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hkL.le hkl 2
    have hsq3 : kL ^ 2 * ssm_lo ^ 2 ≤ k ^ 2 * sin x ^ 2 :=
      mul_le_mul hsq2 hsq1 (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hcos_y : cmin_r_lo ≤ cos y := by
    have h1 := cos_le_cos_of_nonneg_of_le_pi (ht.1.le.trans hy.1) (by linarith [hy_pi, pi_pos]) hy.2
    rw [cos_pi_sub] at h1
    exact hcmin.trans h1
  have hsin_y : stlo_lo ≤ sin y :=
    hstlo.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [htlo_pos, pi_pos]) hy_pi
      (htlo.trans hy.1))
  have hexp_y : exp_r_lo ≤ exp (k * cos y) :=
    hexpr.trans (exp_le_exp.mpr (by nlinarith))
  have hbr_y : 1 + 3 * kL * cmin_r_lo - kR ^ 2 ≤ 1 + 3 * k * cos y - k ^ 2 * sin y ^ 2 := by
    have hsin1 : sin y ^ 2 ≤ 1 := sin_sq_le_one y
    have hk2 : k ^ 2 ≤ kR ^ 2 := pow_le_pow_left₀ hk.le hkr 2
    have hmul : k ^ 2 * sin y ^ 2 ≤ kR ^ 2 := by nlinarith
    nlinarith
  have hrhs : exp_r_lo * stlo_lo * (1 + 3 * kL * cmin_r_lo - kR ^ 2) ≤
      exp (k * cos y) * sin y * (1 + 3 * k * cos y - k ^ 2 * sin y ^ 2) := by
    have hmul1 : exp_r_lo * stlo_lo ≤ exp (k * cos y) * sin y :=
      mul_le_mul hexp_y hsin_y hstlo_nn (exp_pos _).le
    exact mul_le_mul hmul1 hbr_y hbr_r_nn (mul_nonneg (exp_pos _).le (hstlo_nn.trans hsin_y))
  by_cases hbr_nn : 0 ≤ 1 + 3 * k * cos x - k ^ 2 * sin x ^ 2
  · have hmul1 : exp (k * cos x) * sin x ≤ exp_l_hi * sthi_hi :=
      mul_le_mul hexp_x hsin_x_hi hsin_x_nn ((exp_pos _).le.trans hexp_x)
    have hlhs : exp (k * cos x) * sin x * (1 + 3 * k * cos x - k ^ 2 * sin x ^ 2) ≤
        exp_l_hi * sthi_hi * (1 + 3 * kR * csm_hi - kL ^ 2 * ssm_lo ^ 2) :=
      mul_le_mul hmul1 hbr_x hbr_nn (mul_nonneg ((exp_pos _).le.trans hexp_x)
        (hsin_x_nn.trans hsin_x_hi))
    linarith
  · have hneg : 1 + 3 * k * cos x - k ^ 2 * sin x ^ 2 < 0 := not_le.mp hbr_nn
    have h1 : exp (k * cos x) * sin x * (1 + 3 * k * cos x - k ^ 2 * sin x ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le hsin_x_nn) hneg.le
    have h2 : 0 ≤ (9 / 4 : ℝ) * (exp_r_lo * stlo_lo * (1 + 3 * kL * cmin_r_lo - kR ^ 2)) := by
      positivity
    linarith

/-! #### The 7 subintervals covering `[69/200, 29/50]` -/

private theorem band_1 {k t : ℝ} (hkl : 69 / 200 ≤ k) (hkr : k ≤ 3 / 8)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five hkl ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (201 / 400 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 69 / 200) (kR := 3 / 8) (M := 201 / 400)
      (u1 := 67 / 100) (E1 := 1 + (67 / 100 : ℝ) + (67 / 100) ^ 2 / 2 + (67 / 100) ^ 3 / 6 +
        (67 / 100) ^ 4 / 24 + (67 / 100) ^ 5 / 120)
      (u2 := 7 / 10) (E2 := 1 + (7 / 10 : ℝ) + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 +
        (7 / 10) ^ 4 / 24 + (7 / 10) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 676 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 685 / 1000)]) hkl hkr
  have ht_hi : t < 1257 / 1000 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 1257 / 1000) (by norm_num)
    have hs := sin_ge_poly7 (x := 1257 / 1000) (by norm_num)
    have hsq : (95 / 100 : ℝ) ^ 2 ≤ sin (1257 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have ht_lo : 307 / 250 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 307 / 250) (by norm_num)
    have hs := sin_le_poly9 (x := 307 / 250) (by norm_num)
    have hnn : 0 ≤ sin (307 / 250) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (307 / 250) ^ 2 ≤ (942 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (88 / 100)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (88 / 100)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (88 / 100)) (by norm_num)
    have hs_hi := sin_le_poly9 (x := (3 / 2 : ℝ) * (88 / 100)) (by norm_num)
    have hnn : 0 ≤ sin ((3 / 2 : ℝ) * (88 / 100)) :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin ((3 / 2 : ℝ) * (88 / 100)) ^ 2 ≤ (97 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs_hi ⊢; linarith) 2
    have hexp : exp ((3 / 8 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (88 / 100)))) ≤ 34 / 25 := by
      have ha : (3 / 8 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (88 / 100))) ≤ 29 / 100 := by
        norm_num at hc_lo ⊢; linarith
      have hb := exp_le_inv_poly5 (x := 29 / 100) (by norm_num)
      exact (exp_le_exp.mpr ha).trans (hb.trans (by norm_num))
    norm_num at hc_hi hsq hexp ⊢; nlinarith
  have hcrude1 : -curvature k (88 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (98 / 100)) := by
    have hc1_hi := cos_le_poly8 (x := 88 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 88 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (98 / 100)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (98 / 100)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (98 / 100)) (by norm_num)
    have hexpa : exp ((3 / 8 : ℝ) * (64 / 100)) ≤ 128 / 100 :=
      (exp_le_inv_poly5 (x := (3 / 8 : ℝ) * (64 / 100)) (by norm_num)).trans (by norm_num)
    have hexpb : (96 / 100 : ℝ) ≤ exp (-(k * (101 / 1000))) :=
      (by norm_num : (96 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 (-(3 / 8 * (101 / 1000)))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (64 / 100) (77 / 100) (100 / 1000) (101 / 1000) (994 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (128 / 100) (96 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hcrude2 : -curvature k (98 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (107 / 100)) := by
    have hc1_hi := cos_le_poly8 (x := 98 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 98 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hexpa : exp ((3 / 8 : ℝ) * (56 / 100)) ≤ 124 / 100 :=
      (exp_le_inv_poly5 (x := (3 / 8 : ℝ) * (56 / 100)) (by norm_num)).trans (by norm_num)
    have hexpb : (1 : ℝ) ≤ exp (-(k * (-(34 / 1000)))) :=
      (by norm_num : (1 : ℝ) ≤ 1 + 0).trans (by linarith [add_one_le_exp (-(k * (-(34 / 1000))))])
    exact crude_point_check hkl hkr (by norm_num)
      (56 / 100) (83 / 100) (-(36 / 1000)) (-(34 / 1000)) (999 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (124 / 100) 1 hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hk3 := k3_box_check (kL := 69 / 200) (kR := 3 / 8) (smid := 107 / 100)
    (t_lo := 307 / 250) (t_hi := 1257 / 1000) (by norm_num) hkl hkr ht ht_lo.le ht_hi.le
    (by norm_num) (by linarith [pi_gt_d4]) (by norm_num) (by linarith)
    (by linarith [pi_lt_d4])
    (481 / 1000) (877 / 1000) (952 / 1000) (34 / 1000) (941 / 1000) (120 / 100) (101 / 100)
    (by have := cos_le_poly8 (x := 107 / 100) (by norm_num); norm_num at this ⊢; linarith) (by norm_num)
    (by norm_num) (by have := sin_ge_poly7 (x := 107 / 100) (by norm_num); norm_num at this ⊢; linarith)
    (by have := sin_le_poly9 (x := 1257 / 1000) (by norm_num); norm_num at this ⊢; linarith)
    (by have := cos_le_poly8 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num); norm_num at this ⊢; linarith)
    (by norm_num)
    (by have := sin_ge_poly7 (x := 307 / 250) (by norm_num); norm_num at this ⊢; linarith) (by norm_num)
    ((exp_le_inv_poly5 (x := (3 / 8 : ℝ) * (481 / 1000)) (by norm_num)).trans (by norm_num))
    ((by norm_num : (101 / 100 : ℝ) ≤ _).trans (exp_ge_poly5 ((69 / 200 : ℝ) * (34 / 1000))))
    (by norm_num) (by norm_num) (by norm_num)
  have hend := endpoint_monotone_of_deriv hkpos ht he ht5 (s1 := 88 / 100) (by norm_num) (by linarith) hep
    (fun s hs => by
      by_cases h1 : s ≤ 98 / 100
      · exact deriv_nonpos_crude hkpos (by norm_num) le_rfl ⟨hs.1, h1⟩ (by linarith [pi_gt_d2])
          (by linarith [pi_gt_d2]) hep hcrude1
      · by_cases h2 : s ≤ 107 / 100
        · exact deriv_nonpos_crude hkpos (by norm_num) (by norm_num) ⟨by linarith, h2⟩
            (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hep hcrude2
        · exact deriv_nonpos_k3 hkpos ht he ht5 (by norm_num) (by norm_num) ⟨by linarith, hs.2⟩ hep hk3)
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  by_cases hle : s ≤ 88 / 100
  · have hs_lo := sin_ge_poly7 (x := 88 / 100) (by norm_num)
    have hc_lo := cos_ge_poly6 (x := 88 / 100) (by norm_num)
    have hexp : (872 / 1000 : ℝ) ≤ exp (-((3 / 8 : ℝ) * (1 - cos (88 / 100)))) :=
      (by norm_num : (872 / 1000 : ℝ) ≤ _).trans
        ((exp_ge_poly5 (-((3 / 8 : ℝ) * (1 - 637 / 1000)))).trans
          (exp_le_exp.mpr (by norm_num at hc_lo; linarith)))
    exact mvt_up_to_s1 hkpos hkr hs hle (by linarith [pi_gt_d2]) hcurv
      (875 / 1000) (872 / 1000) (by norm_num)
      (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 88 / 100)]; norm_num at hs_lo; linarith)
      hexp (by norm_num) (by norm_num)
  · exact hend s ⟨by linarith, hst⟩ a ha

private theorem band_2 {k t : ℝ} (hkl : 3 / 8 ≤ k) (hkr : k ≤ 83 / 200)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (4773 / 10000 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 3 / 8) (kR := 83 / 200) (M := 4773 / 10000)
      (u1 := 7 / 10) (E1 := 1 + (7 / 10 : ℝ) + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 +
        (7 / 10) ^ 4 / 24 + (7 / 10) ^ 5 / 120)
      (u2 := 18 / 25) (E2 := 1 + (18 / 25 : ℝ) + (18 / 25) ^ 2 / 2 + (18 / 25) ^ 3 / 6 +
        (18 / 25) ^ 4 / 24 + (18 / 25) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 695 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 712 / 1000)]) hkl hkr
  have ht_hi : t < 1233 / 1000 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 1233 / 1000) (by norm_num)
    have hs := sin_ge_poly7 (x := 1233 / 1000) (by norm_num)
    have hsq : (943 / 1000 : ℝ) ^ 2 ≤ sin (1233 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have ht_lo : 1199 / 1000 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 1199 / 1000) (by norm_num)
    have hs := sin_le_poly9 (x := 1199 / 1000) (by norm_num)
    have hnn : 0 ≤ sin (1199 / 1000) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (1199 / 1000) ^ 2 ≤ (932 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (94 / 100)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (94 / 100)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (94 / 100)) (by norm_num)
    have hs_hi := sin_le_poly9 (x := (3 / 2 : ℝ) * (94 / 100)) (by norm_num)
    have hnn : 0 ≤ sin ((3 / 2 : ℝ) * (94 / 100)) :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin ((3 / 2 : ℝ) * (94 / 100)) ^ 2 ≤ (988 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs_hi ⊢; linarith) 2
    have hexp : exp ((83 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (94 / 100)))) ≤ 142 / 100 := by
      have ha : (83 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (94 / 100))) ≤ 35 / 100 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 35 / 100) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hsq hexp ⊢; nlinarith
  have hcrude1 : -curvature k (94 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (107 / 100)) := by
    have hc1_hi := cos_le_poly8 (x := 94 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 94 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num)
    have hexpa : exp ((83 / 200 : ℝ) * (59 / 100)) ≤ 128 / 100 :=
      (exp_le_inv_poly5 (x := (83 / 200 : ℝ) * (59 / 100)) (by norm_num)).trans (by norm_num)
    have hexpb : (1 : ℝ) ≤ exp (-(k * (-(34 / 1000)))) :=
      (by norm_num : (1 : ℝ) ≤ 1 + 0).trans (by linarith [add_one_le_exp (-(k * (-(34 / 1000))))])
    exact crude_point_check hkl hkr (by norm_num)
      (59 / 100) (807 / 1000) (-(36 / 1000)) (-(34 / 1000)) (999 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (128 / 100) 1 hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hk3 := k3_box_check (kL := 3 / 8) (kR := 83 / 200) (smid := 107 / 100)
    (t_lo := 1199 / 1000) (t_hi := 1233 / 1000) (by norm_num) hkl hkr ht ht_lo.le ht_hi.le
    (by norm_num) (by linarith [pi_gt_d4]) (by norm_num) (by linarith)
    (by linarith [pi_lt_d4])
    (481 / 1000) (877 / 1000) (944 / 1000) (34 / 1000) (931 / 1000) (123 / 100) (101 / 100)
    (by have := cos_le_poly8 (x := 107 / 100) (by norm_num); norm_num at this ⊢; linarith) (by norm_num)
    (by norm_num) (by have := sin_ge_poly7 (x := 107 / 100) (by norm_num); norm_num at this ⊢; linarith)
    (by have := sin_le_poly9 (x := 1233 / 1000) (by norm_num); norm_num at this ⊢; linarith)
    (by have := cos_le_poly8 (x := (3 / 2 : ℝ) * (107 / 100)) (by norm_num); norm_num at this ⊢; linarith)
    (by norm_num)
    (by have := sin_ge_poly7 (x := 1199 / 1000) (by norm_num); norm_num at this ⊢; linarith) (by norm_num)
    ((exp_le_inv_poly5 (x := (83 / 200 : ℝ) * (481 / 1000)) (by norm_num)).trans (by norm_num))
    ((by norm_num : (101 / 100 : ℝ) ≤ _).trans (exp_ge_poly5 ((3 / 8 : ℝ) * (34 / 1000))))
    (by norm_num) (by norm_num) (by norm_num)
  have hend := endpoint_monotone_of_deriv hkpos ht he ht5 (s1 := 94 / 100) (by norm_num) (by linarith) hep
    (fun s hs => by
      by_cases h1 : s ≤ 107 / 100
      · exact deriv_nonpos_crude hkpos (by norm_num) le_rfl ⟨hs.1, h1⟩ (by linarith [pi_gt_d2])
          (by linarith [pi_gt_d2]) hep hcrude1
      · exact deriv_nonpos_k3 hkpos ht he ht5 (by norm_num) (by norm_num) ⟨by linarith, hs.2⟩ hep hk3)
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  by_cases hle : s ≤ 94 / 100
  · have hs_lo := sin_ge_poly7 (x := 94 / 100) (by norm_num)
    have hc_lo := cos_ge_poly6 (x := 94 / 100) (by norm_num)
    have hexp : (843 / 1000 : ℝ) ≤ exp (-((83 / 200 : ℝ) * (1 - cos (94 / 100)))) :=
      (by norm_num : (843 / 1000 : ℝ) ≤ _).trans
        ((exp_ge_poly5 (-((83 / 200 : ℝ) * (1 - 589 / 1000)))).trans
          (exp_le_exp.mpr (by norm_num at hc_lo; linarith)))
    exact mvt_up_to_s1 hkpos hkr hs hle (by linarith [pi_gt_d2]) hcurv
      (859 / 1000) (843 / 1000) (by norm_num)
      (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 94 / 100)]; norm_num at hs_lo; linarith)
      hexp (by norm_num) (by norm_num)
  · exact hend s ⟨by linarith, hst⟩ a ha

private theorem band_3 {k t : ℝ} (hkl : 83 / 200 ≤ k) (hkr : k ≤ 91 / 200)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (282 / 625 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 83 / 200) (kR := 91 / 200) (M := 282 / 625)
      (u1 := 18 / 25) (E1 := 1 + (18 / 25 : ℝ) + (18 / 25) ^ 2 / 2 + (18 / 25) ^ 3 / 6 +
        (18 / 25) ^ 4 / 24 + (18 / 25) ^ 5 / 120)
      (u2 := 3 / 4) (E2 := 1 + (3 / 4 : ℝ) + (3 / 4) ^ 2 / 2 + (3 / 4) ^ 3 / 6 +
        (3 / 4) ^ 4 / 24 + (3 / 4) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 723 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 738 / 1000)]) hkl hkr
  have ht_hi : t < 301 / 250 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 301 / 250) (by norm_num)
    have hs := sin_ge_poly7 (x := 301 / 250) (by norm_num)
    have hsq : (933 / 1000 : ℝ) ^ 2 ≤ sin (301 / 250) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (99 / 100)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (99 / 100)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (99 / 100)) (by norm_num)
    have hs_hi := sin_le_poly9 (x := (3 / 2 : ℝ) * (99 / 100)) (by norm_num)
    have hnn : 0 ≤ sin ((3 / 2 : ℝ) * (99 / 100)) :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin ((3 / 2 : ℝ) * (99 / 100)) ^ 2 ≤ (997 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs_hi ⊢; linarith) 2
    have hexp : exp ((91 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (99 / 100)))) ≤ 153 / 100 := by
      have ha : (91 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (99 / 100))) ≤ 42 / 100 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 42 / 100) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hsq hexp ⊢; nlinarith
  have hcrude1 : -curvature k (99 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (104 / 100)) := by
    have hc1_hi := cos_le_poly8 (x := 99 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 99 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (104 / 100)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (104 / 100)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (104 / 100)) (by norm_num)
    have hexpa : exp ((91 / 200 : ℝ) * (55 / 100)) ≤ 129 / 100 :=
      (exp_le_inv_poly5 (x := (91 / 200 : ℝ) * (55 / 100)) (by norm_num)).trans (by norm_num)
    have hexpb : (99 / 100 : ℝ) ≤ exp (-(k * (12 / 1000))) :=
      (by norm_num : (99 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 (-((91 / 200 : ℝ) * (12 / 1000)))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (55 / 100) (836 / 1000) (9 / 1000) (12 / 1000) (999 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (129 / 100) (99 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hcrude2 : -curvature k (104 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (301 / 250)) := by
    have hc1_hi := cos_le_poly8 (x := 104 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 104 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (301 / 250)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (301 / 250)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (301 / 250)) (by norm_num)
    have hexpa : exp ((91 / 200 : ℝ) * (507 / 1000)) ≤ 126 / 100 :=
      (exp_le_inv_poly5 (x := (91 / 200 : ℝ) * (507 / 1000)) (by norm_num)).trans (by norm_num)
    have hexpb : (109 / 100 : ℝ) ≤ exp (-(k * (-(231 / 1000)))) :=
      (by norm_num : (109 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 ((83 / 200 : ℝ) * (231 / 1000))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (507 / 1000) (862 / 1000) (-(236 / 1000)) (-(231 / 1000)) (971 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (126 / 100) (109 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hend := endpoint_monotone_of_deriv hkpos ht he ht5 (s1 := 99 / 100) (by norm_num) (by
    have ht_lo : 99 / 100 < t := by
      apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d2]⟩
      have hc := cos_ge_poly6 (x := 99 / 100) (by norm_num)
      have hs := sin_le_poly9 (x := 99 / 100) (by norm_num)
      have hnn : 0 ≤ sin (99 / 100) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
      have hsq : sin (99 / 100) ^ 2 ≤ (84 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
      norm_num at hc; nlinarith
    exact ht_lo.le) hep
    (fun s hs => by
      by_cases h1 : s ≤ 104 / 100
      · exact deriv_nonpos_crude hkpos (by norm_num) le_rfl ⟨hs.1, h1⟩ (by linarith [pi_gt_d2])
          (by linarith [pi_gt_d2]) hep hcrude1
      · exact deriv_nonpos_crude hkpos (by norm_num) (by norm_num) ⟨by linarith, hs.2.trans ht_hi.le⟩
          (by linarith [pi_gt_d2]) (by linarith [hs.2, ht_hi, pi_gt_d2]) hep hcrude2)
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  by_cases hle : s ≤ 99 / 100
  · have hs_lo := sin_ge_poly7 (x := 99 / 100) (by norm_num)
    have hc_lo := cos_ge_poly6 (x := 99 / 100) (by norm_num)
    have hexp : (814 / 1000 : ℝ) ≤ exp (-((91 / 200 : ℝ) * (1 - cos (99 / 100)))) :=
      (by norm_num : (814 / 1000 : ℝ) ≤ _).trans
        ((exp_ge_poly5 (-((91 / 200 : ℝ) * (1 - 548 / 1000)))).trans
          (exp_le_exp.mpr (by norm_num at hc_lo; linarith)))
    exact mvt_up_to_s1 hkpos hkr hs hle (by linarith [pi_gt_d2]) hcurv
      (844 / 1000) (814 / 1000) (by norm_num)
      (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 99 / 100)]; norm_num at hs_lo; linarith)
      hexp (by norm_num) (by norm_num)
  · exact hend s ⟨by linarith, hst⟩ a ha

private theorem band_crude_single {k t kL kR M s1 t_hi : ℝ}
    (hkL : 0 < kL) (hkl : kL ≤ k) (hkr : k ≤ kR)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) (ht5 : t < 2 * π / 5)
    (hs1 : 0 < s1) (hs1_lt : s1 < t) (hthi : t < t_hi) (hthi_lt : (3 / 2 : ℝ) * t_hi < π)
    (hthi_pi : t_hi ≤ π - (3 / 2 : ℝ) * s1)
    (hcurv : ∀ θ : ℝ, curvature k θ ≤ M * (k * exp k))
    (hsinc_lo exp_s1_lo : ℝ) (hsin_nn : 0 ≤ hsinc_lo) (hsin : hsinc_lo ≤ sin s1 / s1)
    (hexp : exp_s1_lo ≤ exp (-(kR * (1 - cos s1)))) (hexp_nn : 0 ≤ exp_s1_lo)
    (hmvt_num : (3 / 2 : ℝ) * M < hsinc_lo * exp_s1_lo)
    (hep : curvature k (π - (3 / 2 : ℝ) * s1) ≤ curvature k π)
    (hcrude : -curvature k s1 ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * t_hi)) :
    WindowTest 5 k t := by
  have hkpos : 0 < k := hkL.trans_le hkl
  have hend := endpoint_monotone_of_deriv hkpos ht he ht5 hs1 hs1_lt.le hep
    (fun s hs => deriv_nonpos_crude hkpos hs1 le_rfl ⟨hs.1, hs.2.trans hthi.le⟩ hthi_lt
      (hs.2.trans hthi.le |>.trans hthi_pi) hep hcrude)
  intro s hs hsl a ha
  rw [window_five_eq] at ha ⊢
  have hst : s < t := (lt_min_iff.mp hsl).1
  by_cases hle : s ≤ s1
  · exact mvt_up_to_s1 hkpos hkr hs hle (by linarith [hs1_lt, ht.2, pi_pos]) hcurv
      hsinc_lo exp_s1_lo hsin_nn hsin hexp hexp_nn hmvt_num
  · exact hend s ⟨by linarith, hst⟩ a ha

private theorem band_4 {k t : ℝ} (hkl : 91 / 200 ≤ k) (hkr : k ≤ 1 / 2)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (2157 / 5000 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 91 / 200) (kR := 1 / 2) (M := 2157 / 5000)
      (u1 := 3 / 4) (E1 := 1 + (3 / 4 : ℝ) + (3 / 4) ^ 2 / 2 + (3 / 4) ^ 3 / 6 +
        (3 / 4) ^ 4 / 24 + (3 / 4) ^ 5 / 120)
      (u2 := 39 / 50) (E2 := 1 + (39 / 50 : ℝ) + (39 / 50) ^ 2 / 2 + (39 / 50) ^ 3 / 6 +
        (39 / 50) ^ 4 / 24 + (39 / 50) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 747 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 765 / 1000)]) hkl hkr
  have ht_hi : t < 147 / 125 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 147 / 125) (by norm_num)
    have hs := sin_ge_poly7 (x := 147 / 125) (by norm_num)
    have hsq : (923 / 1000 : ℝ) ^ 2 ≤ sin (147 / 125) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hs1_lt : 102 / 100 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 102 / 100) (by norm_num)
    have hs := sin_le_poly9 (x := 102 / 100) (by norm_num)
    have hnn : 0 ≤ sin (102 / 100) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (102 / 100) ^ 2 ≤ (853 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (102 / 100)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (102 / 100)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (102 / 100)) (by norm_num)
    have hs_hi := sin_le_poly9 (x := (3 / 2 : ℝ) * (102 / 100)) (by norm_num)
    have hnn : 0 ≤ sin ((3 / 2 : ℝ) * (102 / 100)) :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin ((3 / 2 : ℝ) * (102 / 100)) ^ 2 ≤ (9992 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs_hi ⊢; linarith) 2
    have hexp : exp ((1 / 2 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (102 / 100)))) ≤ 162 / 100 := by
      have ha : (1 / 2 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (102 / 100))) ≤ 48 / 100 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 48 / 100) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hsq hexp ⊢; nlinarith
  have hcrude : -curvature k (102 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (147 / 125)) := by
    have hc1_hi := cos_le_poly8 (x := 102 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 102 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (147 / 125)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (147 / 125)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (147 / 125)) (by norm_num)
    have hexpa : exp ((1 / 2 : ℝ) * (524 / 1000)) ≤ 130 / 100 :=
      (exp_le_inv_poly5 (x := (1 / 2 : ℝ) * (524 / 1000)) (by norm_num)).trans (by norm_num)
    have hexpb : (109 / 100 : ℝ) ≤ exp (-(k * (-(191 / 1000)))) :=
      (by norm_num : (109 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 ((91 / 200 : ℝ) * (191 / 1000))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (524 / 1000) (852 / 1000) (-(195 / 1000)) (-(191 / 1000)) (980 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (130 / 100) (109 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hs_lo := sin_ge_poly7 (x := 102 / 100) (by norm_num)
  have hc_lo := cos_ge_poly6 (x := 102 / 100) (by norm_num)
  have hexp : (787 / 1000 : ℝ) ≤ exp (-((1 / 2 : ℝ) * (1 - cos (102 / 100)))) :=
    (by norm_num : (787 / 1000 : ℝ) ≤ _).trans
      ((exp_ge_poly5 (-((1 / 2 : ℝ) * (1 - 523 / 1000)))).trans
        (exp_le_exp.mpr (by norm_num at hc_lo ⊢; linarith)))
  exact band_crude_single (kL := 91 / 200) (kR := 1 / 2) (M := 2157 / 5000)
    (s1 := 102 / 100) (t_hi := 147 / 125)
    (by norm_num) hkl hkr ht he ht5 (by norm_num) hs1_lt ht_hi
    (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hcurv
    (835 / 1000) (787 / 1000) (by norm_num)
    (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 102 / 100)]; norm_num at hs_lo ⊢; linarith)
    hexp (by norm_num) (by norm_num) hep hcrude

private theorem band_5 {k t : ℝ} (hkl : 1 / 2 ≤ k) (hkr : k ≤ 27 / 50)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (2073 / 5000 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 1 / 2) (kR := 27 / 50) (M := 2073 / 5000)
      (u1 := 39 / 50) (E1 := 1 + (39 / 50 : ℝ) + (39 / 50) ^ 2 / 2 + (39 / 50) ^ 3 / 6 +
        (39 / 50) ^ 4 / 24 + (39 / 50) ^ 5 / 120)
      (u2 := 4 / 5) (E2 := 1 + (4 / 5 : ℝ) + (4 / 5) ^ 2 / 2 + (4 / 5) ^ 3 / 6 +
        (4 / 5) ^ 4 / 24 + (4 / 5) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 774 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 791 / 1000)]) hkl hkr
  have ht_hi : t < 573 / 500 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 573 / 500) (by norm_num)
    have hs := sin_ge_poly7 (x := 573 / 500) (by norm_num)
    have hsq : (911 / 1000 : ℝ) ^ 2 ≤ sin (573 / 500) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hs1_lt : 105 / 100 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 105 / 100) (by norm_num)
    have hs := sin_le_poly9 (x := 105 / 100) (by norm_num)
    have hnn : 0 ≤ sin (105 / 100) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (105 / 100) ^ 2 ≤ (868 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (105 / 100)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (105 / 100)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (105 / 100)) (by norm_num)
    have hexp : exp ((27 / 50 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (105 / 100)))) ≤ 173 / 100 := by
      have ha : (27 / 50 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (105 / 100))) ≤ 544 / 1000 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 544 / 1000) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hexp ⊢
    have hsq : sin (63 / 40) ^ 2 ≤ 1 := sin_sq_le_one _
    nlinarith [exp_pos ((27 / 50 : ℝ) * (1 - cos (63 / 40)))]
  have hcrude : -curvature k (105 / 100) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (573 / 500)) := by
    have hc1_hi := cos_le_poly8 (x := 105 / 100) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 105 / 100) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (573 / 500)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (573 / 500)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (573 / 500)) (by norm_num)
    have hexpa : exp ((27 / 50 : ℝ) * (498 / 1000)) ≤ 131 / 100 :=
      (exp_le_inv_poly5 (x := (27 / 50 : ℝ) * (498 / 1000)) (by norm_num)).trans (by norm_num)
    have hexpb : (107 / 100 : ℝ) ≤ exp (-(k * (-(146 / 1000)))) :=
      (by norm_num : (107 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 ((1 / 2 : ℝ) * (146 / 1000))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (498 / 1000) (867 / 1000) (-(150 / 1000)) (-(146 / 1000)) (988 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (131 / 100) (107 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hs_lo := sin_ge_poly7 (x := 105 / 100) (by norm_num)
  have hc_lo := cos_ge_poly6 (x := 105 / 100) (by norm_num)
  have hexp : (762 / 1000 : ℝ) ≤ exp (-((27 / 50 : ℝ) * (1 - cos (105 / 100)))) :=
    (by norm_num : (762 / 1000 : ℝ) ≤ _).trans
      ((exp_ge_poly5 (-((27 / 50 : ℝ) * (1 - 497 / 1000)))).trans
        (exp_le_exp.mpr (by norm_num at hc_lo ⊢; linarith)))
  exact band_crude_single (kL := 1 / 2) (kR := 27 / 50) (M := 2073 / 5000)
    (s1 := 105 / 100) (t_hi := 573 / 500)
    (by norm_num) hkl hkr ht he ht5 (by norm_num) hs1_lt ht_hi
    (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hcurv
    (826 / 1000) (762 / 1000) (by norm_num)
    (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 105 / 100)]; norm_num at hs_lo ⊢; linarith)
    hexp (by norm_num) (by norm_num) hep hcrude

private theorem band_6 {k t : ℝ} (hkl : 27 / 50 ≤ k) (hkr : k ≤ 113 / 200)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (4033 / 10000 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 27 / 50) (kR := 113 / 200) (M := 4033 / 10000)
      (u1 := 4 / 5) (E1 := 1 + (4 / 5 : ℝ) + (4 / 5) ^ 2 / 2 + (4 / 5) ^ 3 / 6 +
        (4 / 5) ^ 4 / 24 + (4 / 5) ^ 5 / 120)
      (u2 := 81 / 100) (E2 := 1 + (81 / 100 : ℝ) + (81 / 100) ^ 2 / 2 + (81 / 100) ^ 3 / 6 +
        (81 / 100) ^ 4 / 24 + (81 / 100) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 798 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 809 / 1000)]) hkl hkr
  have ht_hi : t < 1121 / 1000 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 1121 / 1000) (by norm_num)
    have hs := sin_ge_poly7 (x := 1121 / 1000) (by norm_num)
    have hsq : (900 / 1000 : ℝ) ^ 2 ≤ sin (1121 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hs1_lt : 1065 / 1000 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 1065 / 1000) (by norm_num)
    have hs := sin_le_poly9 (x := 1065 / 1000) (by norm_num)
    have hnn : 0 ≤ sin (1065 / 1000) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (1065 / 1000) ^ 2 ≤ (875 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (1065 / 1000)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (1065 / 1000)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (1065 / 1000)) (by norm_num)
    have hexp : exp ((113 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (1065 / 1000)))) ≤ 179 / 100 := by
      have ha : (113 / 200 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (1065 / 1000))) ≤ 581 / 1000 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 581 / 1000) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hexp ⊢
    have hsq : sin (639 / 400) ^ 2 ≤ 1 := sin_sq_le_one _
    nlinarith [exp_pos ((113 / 200 : ℝ) * (1 - cos (639 / 400)))]
  have hcrude : -curvature k (1065 / 1000) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (1121 / 1000)) := by
    have hc1_hi := cos_le_poly8 (x := 1065 / 1000) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 1065 / 1000) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (1121 / 1000)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (1121 / 1000)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (1121 / 1000)) (by norm_num)
    have hexpa : exp ((113 / 200 : ℝ) * (485 / 1000)) ≤ 132 / 100 :=
      (exp_le_inv_poly5 (x := (113 / 200 : ℝ) * (485 / 1000)) (by norm_num)).trans (by norm_num)
    have hexpb : (106 / 100 : ℝ) ≤ exp (-(k * (-(110 / 1000)))) :=
      (by norm_num : (106 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 ((27 / 50 : ℝ) * (110 / 1000))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (485 / 1000) (874 / 1000) (-(113 / 1000)) (-(110 / 1000)) (993 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (132 / 100) (106 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hs_lo := sin_ge_poly7 (x := 1065 / 1000) (by norm_num)
  have hc_lo := cos_ge_poly6 (x := 1065 / 1000) (by norm_num)
  have hexp : (747 / 1000 : ℝ) ≤ exp (-((113 / 200 : ℝ) * (1 - cos (1065 / 1000)))) :=
    (by norm_num : (747 / 1000 : ℝ) ≤ _).trans
      ((exp_ge_poly5 (-((113 / 200 : ℝ) * (1 - 484 / 1000)))).trans
        (exp_le_exp.mpr (by norm_num at hc_lo ⊢; linarith)))
  exact band_crude_single (kL := 27 / 50) (kR := 113 / 200) (M := 4033 / 10000)
    (s1 := 1065 / 1000) (t_hi := 1121 / 1000)
    (by norm_num) hkl hkr ht he ht5 (by norm_num) hs1_lt ht_hi
    (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hcurv
    (821 / 1000) (747 / 1000) (by norm_num)
    (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1065 / 1000)]; norm_num at hs_lo ⊢; linarith)
    hexp (by norm_num) (by norm_num) hep hcrude

private theorem band_7 {k t : ℝ} (hkl : 113 / 200 ≤ k) (hkr : k ≤ 29 / 50)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  have hkpos : 0 < k := by linarith
  have ht5 := t0_lt_two_pi_div_five (by linarith) ht he
  have hcurv : ∀ θ : ℝ, curvature k θ ≤ (159 / 400 : ℝ) * (k * exp k) :=
    curv_le_of_tangent (kL := 113 / 200) (kR := 29 / 50) (M := 159 / 400)
      (u1 := 81 / 100) (E1 := 1 + (81 / 100 : ℝ) + (81 / 100) ^ 2 / 2 + (81 / 100) ^ 3 / 6 +
        (81 / 100) ^ 4 / 24 + (81 / 100) ^ 5 / 120)
      (u2 := 41 / 50) (E2 := 1 + (41 / 50 : ℝ) + (41 / 50) ^ 2 / 2 + (41 / 50) ^ 3 / 6 +
        (41 / 50) ^ 4 / 24 + (41 / 50) ^ 5 / 120)
      (by norm_num) (by norm_num) (by norm_num) (exp_ge_poly5 _) (by norm_num) (exp_ge_poly5 _)
      (fun u => by nlinarith [sq_nonneg (u - 813 / 1000)])
      (fun u => by nlinarith [sq_nonneg (u - 818 / 1000)]) hkl hkr
  have ht_hi : t < 553 / 500 := by
    apply t0_lt_of_bracket_pos hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_le_poly8 (x := 553 / 500) (by norm_num)
    have hs := sin_ge_poly7 (x := 553 / 500) (by norm_num)
    have hsq : (893 / 1000 : ℝ) ^ 2 ≤ sin (553 / 500) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hs1_lt : 1075 / 1000 < t := by
    apply lt_t0_of_bracket_neg hkpos ht he ⟨by norm_num, by linarith [pi_gt_d4]⟩
    have hc := cos_ge_poly6 (x := 1075 / 1000) (by norm_num)
    have hs := sin_le_poly9 (x := 1075 / 1000) (by norm_num)
    have hnn : 0 ≤ sin (1075 / 1000) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_d2])
    have hsq : sin (1075 / 1000) ^ 2 ≤ (880 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn (by norm_num at hs; linarith) 2
    norm_num at hc; nlinarith
  have hep : curvature k (π - (3 / 2 : ℝ) * (1075 / 1000)) ≤ curvature k π := by
    apply endpoint_of_kR hkpos hkr
    have hc_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (1075 / 1000)) (by norm_num)
    have hc_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (1075 / 1000)) (by norm_num)
    have hexp : exp ((29 / 50 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (1075 / 1000)))) ≤ 184 / 100 := by
      have ha : (29 / 50 : ℝ) * (1 - cos ((3 / 2 : ℝ) * (1075 / 1000))) ≤ 606 / 1000 := by
        norm_num at hc_lo ⊢; linarith
      exact (exp_le_exp.mpr ha).trans ((exp_le_inv_poly5 (x := 606 / 1000) (by norm_num)).trans (by norm_num))
    norm_num at hc_hi hexp ⊢
    have hsq : sin (129 / 80) ^ 2 ≤ 1 := sin_sq_le_one _
    nlinarith [exp_pos ((29 / 50 : ℝ) * (1 - cos (129 / 80)))]
  have hcrude : -curvature k (1075 / 1000) ≤ (3 / 2 : ℝ) * curvature k (π - (3 / 2 : ℝ) * (553 / 500)) := by
    have hc1_hi := cos_le_poly8 (x := 1075 / 1000) (by norm_num)
    have hs1_lo := sin_ge_poly7 (x := 1075 / 1000) (by norm_num)
    have hcb_lo := cos_ge_poly6 (x := (3 / 2 : ℝ) * (553 / 500)) (by norm_num)
    have hcb_hi := cos_le_poly8 (x := (3 / 2 : ℝ) * (553 / 500)) (by norm_num)
    have hsb_lo := sin_ge_poly7 (x := (3 / 2 : ℝ) * (553 / 500)) (by norm_num)
    have hexpa : exp ((29 / 50 : ℝ) * (476 / 1000)) ≤ 132 / 100 :=
      (exp_le_inv_poly5 (x := (29 / 50 : ℝ) * (476 / 1000)) (by norm_num)).trans (by norm_num)
    have hexpb : (104 / 100 : ℝ) ≤ exp (-(k * (-(87 / 1000)))) :=
      (by norm_num : (104 / 100 : ℝ) ≤ _).trans
        ((exp_ge_poly5 ((113 / 200 : ℝ) * (87 / 1000))).trans (exp_le_exp.mpr (by nlinarith)))
    exact crude_point_check hkl hkr (by norm_num)
      (476 / 1000) (879 / 1000) (-(90 / 1000)) (-(87 / 1000)) (995 / 1000)
      (by norm_num at hc1_hi ⊢; linarith) (by norm_num)
      (by norm_num) (by norm_num at hs1_lo ⊢; linarith)
      (by norm_num at hcb_lo ⊢; linarith) (by norm_num at hcb_hi ⊢; linarith)
      (by norm_num) (by norm_num at hsb_lo ⊢; linarith)
      (132 / 100) (104 / 100) hexpa hexpb (by norm_num) (by norm_num) (by norm_num)
  have hs_lo := sin_ge_poly7 (x := 1075 / 1000) (by norm_num)
  have hc_lo := cos_ge_poly6 (x := 1075 / 1000) (by norm_num)
  have hexp : (737 / 1000 : ℝ) ≤ exp (-((29 / 50 : ℝ) * (1 - cos (1075 / 1000)))) :=
    (by norm_num : (737 / 1000 : ℝ) ≤ _).trans
      ((exp_ge_poly5 (-((29 / 50 : ℝ) * (1 - 475 / 1000)))).trans
        (exp_le_exp.mpr (by norm_num at hc_lo ⊢; linarith)))
  exact band_crude_single (kL := 113 / 200) (kR := 29 / 50) (M := 159 / 400)
    (s1 := 1075 / 1000) (t_hi := 553 / 500)
    (by norm_num) hkl hkr ht he ht5 (by norm_num) hs1_lt ht_hi
    (by linarith [pi_gt_d2]) (by linarith [pi_gt_d2]) hcurv
    (818 / 1000) (737 / 1000) (by norm_num)
    (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1075 / 1000)]; norm_num at hs_lo ⊢; linarith)
    hexp (by norm_num) (by norm_num) hep hcrude

theorem five_windows_low {k t : ℝ} (hkl : 69 / 200 ≤ k) (hkr : k ≤ 29 / 50)
    (ht : t ∈ Ioo 0 (π / 2)) (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  by_cases h1 : k ≤ 3 / 8
  · exact band_1 hkl h1 ht he
  by_cases h2 : k ≤ 83 / 200
  · exact band_2 (by linarith) h2 ht he
  by_cases h3 : k ≤ 91 / 200
  · exact band_3 (by linarith) h3 ht he
  by_cases h4 : k ≤ 1 / 2
  · exact band_4 (by linarith) h4 ht he
  by_cases h5 : k ≤ 27 / 50
  · exact band_5 (by linarith) h5 ht he
  by_cases h6 : k ≤ 113 / 200
  · exact band_6 (by linarith) h6 ht he
  exact band_7 (by linarith) hkr ht he

/-! ### Main five-label window theorem and P3 / P2 / torus consequences -/

/-- The scalar window inequality (W₅) of doc-7jg Theorem 4 holds for all `κ ≥ 69/200`. -/
theorem five_windows {k t : ℝ} (hk : 69 / 200 ≤ k) (ht : t ∈ Ioo 0 (π / 2))
    (he : k * sin t ^ 2 = cos t) : WindowTest 5 k t := by
  by_cases h1 : k ≤ 29 / 50
  · exact five_windows_low hk h1 ht he
  by_cases h2 : k ≤ 11 / 5
  · exact five_windows_mid (by linarith) h2 ht he
  exact five_windows_high (by linarith) ht he

theorem p3_five_high {k : ℝ} (hk : 69 / 200 ≤ k) : P3 5 k := by
  have hkpos : 0 < k := by linarith
  obtain ⟨t, ht, he, _, _⟩ := inflection hkpos
  exact p3_of_windows (by decide) hkpos ht he (five_windows hk ht he)

theorem p2_five_high {k : ℝ} (hk : 69 / 200 ≤ k) : P2 5 k := by
  have hkpos : 0 < k := by linarith
  have hlog : log (3 / 2) / 2 ≤ k := by
    have h1 : log (3 / 2) ≤ (3 / 2 : ℝ) - 1 := log_le_sub_one_of_pos (by norm_num)
    linarith
  obtain ⟨t, ht, he, _, _⟩ := inflection hkpos
  exact five_of_windows hlog ht he (five_windows hk ht he)

theorem part_a_five_high {k : ℝ} (hk : 69 / 200 ≤ k) :
    ∀ x : Fin 5 → ℝ, IsLocalMin (energy 5 k) x → IsEquispacedRotation 5 x :=
  part_a_of_p2 (p2_five_high hk)

theorem part_a_five_torus_high {k : ℝ} (hk : 69 / 200 ≤ k) (z : Fin 5 → Angle)
    (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2_five_high hk) z hm

#print axioms five_windows_high
#print axioms five_windows_mid
#print axioms five_windows_low
#print axioms five_windows
#print axioms p3_five_high
#print axioms p2_five_high
#print axioms part_a_five_high
#print axioms part_a_five_torus_high
end Minilab.Conjectures.VonMisesCircle.Separation
