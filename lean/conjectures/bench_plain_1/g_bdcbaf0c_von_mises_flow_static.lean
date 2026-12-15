import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_clump

/-! Static estimates for the gradient flow of the original energy at high
concentration. No trajectory appears in this file. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Flow
open Variation Clump
variable {n : ℕ}

/-- Minus the gradient of the energy, written out. -/
def push (k : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 / (n:ℝ)^2 * ∑ j, repulsion k (x i - x j)

/-- The squared length of the gradient. -/
def speed (k : ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, push k x i ^ 2

/-- Translation of each label by whole turns. -/
def turn (x : Fin n → ℝ) (m : Fin n → ℤ) : Fin n → ℝ := fun i => x i + m i * (2*π)

theorem grad_eq (k : ℝ) (x : Fin n → ℝ) (i : Fin n) : gradEnergy n k x i = -push k x i := by
  have hd : DifferentiableAt ℝ (energy n k) x := by
    unfold energy vonMises
    fun_prop
  let v : Fin n → ℝ := fun j => if j = i then (1 : ℝ) else 0
  have hv : (Pi.single i 1 : Fin n → ℝ) = v := by
    funext j
    simp [v, Pi.single_apply]
  have e : deriv (path k x v) 0 = gradEnergy n k x i := by
    unfold gradEnergy
    rw [hv]
    exact hd.lineDeriv_eq_fderiv
  rw [← e, (pathD k x v 0).deriv]
  unfold velocity push
  simp only [zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => force k (x a - x b) * v b)]
  simp only [← Finset.sum_mul]
  simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he : (∑ j, force k (x j - x i)) = -∑ j, force k (x i - x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => force_swap _ _ _
  rw [he]
  simp only [repulsion, Finset.sum_neg_distrib]
  ring

theorem rep_abs {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : |repulsion k t| ≤ k * exp k := by
  rw [repulsion_eq, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_pos (exp_pos _)]
  have h1 := abs_sin_le_one t
  have h2 : exp (k * cos t) ≤ exp k := exp_le_exp.mpr (by nlinarith [cos_le_one t])
  calc k * |sin t| * exp (k * cos t) ≤ k * 1 * exp k :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hk) h2 (exp_pos _).le (by linarith)
    _ = k * exp k := by ring

/-- A Lipschitz constant of the profile. -/
def lip (k : ℝ) : ℝ := k * (k+1) * exp k

/-- A Lipschitz constant of the curvature. -/
def lip2 (k : ℝ) : ℝ := k * exp k * (k^2 + k) + exp k * (2 * k^2 + k)

theorem lip_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ lip k := by
  unfold lip
  positivity

theorem lip2_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ lip2 k := by
  unfold lip2
  positivity

theorem rep_lip {k : ℝ} (hk : 0 ≤ k) (u v : ℝ) :
    |repulsion k u - repulsion k v| ≤ lip k * |u - v| := by
  have hb : ∀ t ∈ (univ : Set ℝ), ‖-curvature k t‖ ≤ lip k := fun t _ => by
    rw [norm_neg, Real.norm_eq_abs]
    have := curv_le hk (cos_le_one t)
    rwa [mul_one] at this
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (repD k t).hasDerivWithinAt) hb convex_univ (mem_univ v) (mem_univ u)
  simpa [Real.norm_eq_abs] using h

theorem curvD (k t : ℝ) : HasDerivAt (curvature k)
    (force k t * ((k * sin t)^2 - k * cos t) +
      vonMises k t * (2 * (k * sin t) * (k * cos t) + k * sin t)) t := by
  have h2 : HasDerivAt (fun x => (k * sin x)^2 - k * cos x)
      (2 * (k * sin t) * (k * cos t) + k * sin t) t := by
    convert (((hasDerivAt_sin t).const_mul k).pow 2).sub ((hasDerivAt_cos t).const_mul k) using 1
    ring
  exact (kernelD k t).mul h2

theorem curv_lip {k : ℝ} (hk : 0 ≤ k) (u v : ℝ) :
    |curvature k u - curvature k v| ≤ lip2 k * |u - v| := by
  have hb : ∀ t ∈ (univ : Set ℝ), ‖force k t * ((k * sin t)^2 - k * cos t) +
      vonMises k t * (2 * (k * sin t) * (k * cos t) + k * sin t)‖ ≤ lip2 k := fun t _ => by
    rw [Real.norm_eq_abs]
    obtain ⟨s1, s2⟩ := abs_le.mp (abs_sin_le_one t)
    obtain ⟨c1, c2⟩ := abs_le.mp (abs_cos_le_one t)
    have hk2 : 0 ≤ k^2 := sq_nonneg k
    have hf : |force k t| ≤ k * exp k := by
      have := rep_abs hk t
      rwa [repulsion, abs_neg] at this
    have he : |vonMises k t| ≤ exp k := by
      unfold vonMises
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (by nlinarith [cos_le_one t])
    have h1 : |(k * sin t)^2 - k * cos t| ≤ k^2 + k := by
      have hsq : (k * sin t)^2 ≤ k^2 := by
        rw [mul_pow]
        nlinarith [sin_sq_le_one t, sq_nonneg (sin t)]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (k * sin t)]
    have h2 : |2 * (k * sin t) * (k * cos t) + k * sin t| ≤ 2 * k^2 + k := by
      have hxy : |sin t * cos t| ≤ 1 := by
        rw [abs_mul]
        calc |sin t| * |cos t| ≤ 1 * 1 :=
              mul_le_mul (abs_sin_le_one t) (abs_cos_le_one t) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      obtain ⟨p1, p2⟩ := abs_le.mp hxy
      rw [show 2 * (k * sin t) * (k * cos t) + k * sin t =
        2 * k^2 * (sin t * cos t) + k * sin t by ring, abs_le]
      constructor <;> nlinarith
    calc |force k t * ((k * sin t)^2 - k * cos t) +
          vonMises k t * (2 * (k * sin t) * (k * cos t) + k * sin t)|
        ≤ |force k t| * |(k * sin t)^2 - k * cos t| +
          |vonMises k t| * |2 * (k * sin t) * (k * cos t) + k * sin t| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ lip2 k := by
          unfold lip2
          exact add_le_add (mul_le_mul hf h1 (abs_nonneg _) (by positivity))
            (mul_le_mul he h2 (abs_nonneg _) (exp_pos _).le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (curvD k t).hasDerivWithinAt) hb convex_univ (mem_univ v) (mem_univ u)
  simpa [Real.norm_eq_abs] using h

/-- Second-order expansion of the profile. -/
theorem rep_taylor {k : ℝ} (hk : 0 ≤ k) (u d : ℝ) :
    |repulsion k (u + d) - repulsion k u + curvature k u * d| ≤ lip2 k * d^2 := by
  let φ : ℝ → ℝ := fun s => repulsion k (u + s) + curvature k u * s
  have hφ : ∀ s, HasDerivAt φ (-curvature k (u + s) + curvature k u) s := fun s => by
    have h1 : HasDerivAt (fun s => repulsion k (u + s)) (-curvature k (u + s)) s :=
      HasDerivAt.comp_const_add u s (repD k (u + s))
    have h2 := h1.add ((hasDerivAt_id' s).const_mul (curvature k u))
    rw [mul_one] at h2
    exact h2
  have hb : ∀ s ∈ uIcc 0 d, ‖-curvature k (u + s) + curvature k u‖ ≤ lip2 k * |d| :=
    fun s hs => by
      rw [Real.norm_eq_abs, neg_add_eq_sub]
      have h := curv_lip hk u (u + s)
      have hs' : |s| ≤ |d| := by simpa using abs_sub_left_of_mem_uIcc hs
      rw [show u - (u + s) = -s by ring, abs_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left hs' (lip2_nonneg hk))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hφ s).hasDerivWithinAt) hb (convex_uIcc 0 d) left_mem_uIcc right_mem_uIcc
  simp only [φ, add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at h
  rw [mul_assoc, abs_mul_abs_self, ← sq] at h
  rw [show repulsion k (u + d) - repulsion k u + curvature k u * d =
    repulsion k (u + d) + curvature k u * d - repulsion k u by ring]
  exact h

theorem curv_cycle (k x : ℝ) (m : ℤ) : curvature k (x + m * (2*π)) = curvature k x := by
  unfold curvature
  rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem push_cycle (k : ℝ) (x : Fin n → ℝ) (m : Fin n → ℤ) (i : Fin n) :
    push k (turn x m) i = push k x i := by
  have e : ∀ j, repulsion k (turn x m i - turn x m j) = repulsion k (x i - x j) := fun j => by
    rw [show turn x m i - turn x m j = (x i - x j) + ((m i - m j : ℤ) : ℝ) * (2*π) by
      simp only [turn]
      push_cast
      ring]
    exact rep_cycle k _ _
  simp only [push, e]

theorem speed_cycle (k : ℝ) (x : Fin n → ℝ) (m : Fin n → ℤ) :
    speed k (turn x m) = speed k x := by
  simp [speed, push_cycle]

theorem push_continuous (k : ℝ) (i : Fin n) : Continuous fun x : Fin n → ℝ => push k x i := by
  unfold push
  simp only [repulsion_eq]
  fun_prop

theorem speed_continuous (k : ℝ) : Continuous (speed (n := n) k) := by
  unfold speed push
  simp only [repulsion_eq]
  fun_prop

theorem speed_nonneg (k : ℝ) (x : Fin n → ℝ) : 0 ≤ speed k x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem critical_of_speed {k : ℝ} {x : Fin n → ℝ} (h : speed k x ≤ 0) : Critical k x := by
  rw [critical_iff_grad_zero]
  funext i
  have h0 : speed k x = 0 := le_antisymm h (speed_nonneg k x)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (push k x i))).mp h0 i (Finset.mem_univ i)
  rw [grad_eq, pow_eq_zero_iff (by norm_num) |>.mp h1]
  simp

/-- Compactness modulo whole turns. A continuous quantity that is negative on the
zero set of a nonnegative gauge is uniformly negative where the gauge is small. -/
theorem periodic_gap {A : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hA : IsClosed A) (hf : Continuous f) (hg : Continuous g)
    (pA : ∀ x m, x ∈ A → turn x m ∈ A)
    (pf : ∀ x m, f (turn x m) = f x) (pg : ∀ x m, g (turn x m) = g x)
    (h : ∀ x ∈ A, g x ≤ 0 → f x < 0) :
    ∃ δ > 0, ∀ x ∈ A, g x ≤ δ → f x ≤ -δ := by
  let K : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => 2*π) ∩ A
  have hK : IsCompact K := isCompact_Icc.inter_right hA
  have red : ∀ x ∈ A, ∃ y ∈ K, f y = f x ∧ g y = g x := by
    intro x hx
    let m : Fin n → ℤ := fun i => -⌊x i / (2*π)⌋
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨turn x m, ⟨⟨fun i => ?_, fun i => ?_⟩, pA x m hx⟩, pf x m, pg x m⟩
    · have := Int.sub_floor_div_mul_nonneg (x i) h2
      simp only [turn, m, Int.cast_neg]
      linarith
    · have := Int.sub_floor_div_mul_lt (x i) h2
      simp only [turn, m, Int.cast_neg]
      linarith
  let M : (Fin n → ℝ) → ℝ := fun x => max (g x) (-f x)
  have hM : Continuous M := hg.max hf.neg
  have pos : ∀ x ∈ A, 0 < M x := fun x hx => by
    rcases le_or_gt (g x) 0 with h0 | h0
    · exact lt_max_of_lt_right (by linarith [h x hx h0])
    · exact lt_max_of_lt_left h0
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    obtain ⟨y, hy, -⟩ := red x hx
    rw [he] at hy
    exact absurd hy (notMem_empty y)
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hM.continuousOn
    refine ⟨M y / 2, half_pos (pos y hy.2), fun x hx hgx => ?_⟩
    obtain ⟨z, hz, ef, eg⟩ := red x hx
    have h1 : M y ≤ M z := hmin hz
    have h2 := pos y hy.2
    rw [← ef]
    rw [← eg] at hgx
    rcases le_max_iff.mp h1 with h3 | h3 <;> linarith

private theorem cos_quad {d : ℝ} (hd : |d| ≤ π) : cos d ≤ 1 - 2 / π^2 * d^2 := by
  have hπ := pi_pos
  have key : ∀ e : ℝ, 0 ≤ e → e ≤ π → cos e ≤ 1 - 2 / π^2 * e^2 := by
    intro e h0 h1
    have hs : 2 / π * (e / 2) ≤ sin (e / 2) := mul_le_sin (by linarith) (by linarith)
    have hnn : 0 ≤ 2 / π * (e / 2) := mul_nonneg (by positivity) (by linarith)
    have hsq : (2 / π * (e / 2))^2 ≤ sin (e / 2)^2 := pow_le_pow_left₀ hnn hs 2
    have hc := cos_two_mul (e / 2)
    rw [show 2 * (e / 2) = e by ring, cos_sq'] at hc
    have e2 : (2 / π * (e / 2))^2 = e^2 / π^2 := by
      field_simp
    have e3 : 2 / π^2 * e^2 = 2 * (e^2 / π^2) := by ring
    rw [e2] at hsq
    rw [hc, e3]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  rcases le_total 0 d with h0 | h0
  · exact key d h0 h2
  · have := key (-d) (by linarith) (by linarith)
    rwa [cos_neg, neg_sq] at this

/-- Reduce an angle to the nearest whole turn. -/
theorem reduce (D : ℝ) : ∃ (m : ℤ) (d : ℝ), D = d + m * (2*π) ∧ |d| ≤ π ∧
    sin D = sin d ∧ cos D = cos d ∧ 2 / π^2 * d^2 ≤ 1 - cos D ∧ 1 - cos D ≤ d^2 / 2 := by
  have hπ := pi_pos
  let m : ℤ := round (D / (2*π))
  have hd : |D - m * (2*π)| ≤ π := by
    have h := abs_sub_round (D / (2*π))
    have e : D - m * (2*π) = (D / (2*π) - m) * (2*π) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
    nlinarith [abs_nonneg (D / (2*π) - m)]
  have hs : sin (D - m * (2*π)) = sin D := sin_sub_int_mul_two_pi D m
  have hc : cos (D - m * (2*π)) = cos D := cos_sub_int_mul_two_pi D m
  refine ⟨m, D - m * (2*π), by ring, hd, hs.symm, hc.symm, ?_, ?_⟩
  · have := cos_quad hd
    rw [hc] at this
    linarith
  · have := one_sub_sq_div_two_le_cos (x := D - m * (2*π))
    rw [hc] at this
    linarith

private theorem sin_mul_self {d : ℝ} (hd : |d| ≤ 1) : d^2 / 2 ≤ sin d * d := by
  have key : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → e^2 / 2 ≤ sin e * e := by
    intro e h0 h1
    rcases h0.eq_or_lt with rfl | hpos
    · simp
    · have := sin_gt_sub_cube hpos
      nlinarith [mul_pos hpos hpos, mul_pos (mul_pos hpos hpos) hpos]
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  rcases le_total 0 d with h0 | h0
  · exact key d h0 h2
  · have := key (-d) (by linarith) (by linarith)
    rw [sin_neg] at this
    nlinarith

/-- The difference of the drifts of two labels, with the angle between them reduced. -/
theorem pair_push (k : ℝ) (x : Fin n → ℝ) (a b : Fin n) (m : ℤ) (d : ℝ)
    (hd : x a - x b = d + m * (2*π)) :
    push k x a - push k x b =
      2 / (n:ℝ)^2 * ∑ j, (repulsion k (x b - x j + d) - repulsion k (x b - x j)) := by
  have e : ∀ j, repulsion k (x a - x j) = repulsion k (x b - x j + d) := fun j => by
    rw [show x a - x j = (x b - x j + d) + m * (2*π) by linarith, rep_cycle]
  unfold push
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [e]

theorem pair_lip {k : ℝ} (hk : 0 ≤ k) (x : Fin n → ℝ) (a b : Fin n) (m : ℤ) (d : ℝ)
    (hd : x a - x b = d + m * (2*π)) :
    |push k x a - push k x b| ≤ 2 / (n:ℝ) * lip k * |d| := by
  have hn : (0:ℝ) < n := by exact_mod_cast a.pos
  rw [pair_push k x a b m d hd, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / (n:ℝ)^2)]
  have h1 : |∑ j, (repulsion k (x b - x j + d) - repulsion k (x b - x j))| ≤
      ∑ _j : Fin n, lip k * |d| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have := rep_lip hk (x b - x j + d) (x b - x j)
    rwa [show x b - x j + d - (x b - x j) = d by ring] at this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc 2 / (n:ℝ)^2 * |∑ j, (repulsion k (x b - x j + d) - repulsion k (x b - x j))|
      ≤ 2 / (n:ℝ)^2 * (n * (lip k * |d|)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 / (n:ℝ) * lip k * |d| := by
        field_simp

theorem pair_low {k : ℝ} (hk : 0 ≤ k) (x : Fin n → ℝ) (a b : Fin n) (m : ℤ) (d : ℝ)
    (hd : x a - x b = d + m * (2*π)) :
    2 / (n:ℝ)^2 * ((-∑ j, curvature k (x b - x j)) * d^2 - n * lip2 k * |d|^3) ≤
      (push k x a - push k x b) * d := by
  rw [pair_push k x a b m d hd, mul_assoc (2 / (n:ℝ)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  have h1 : ∀ j : Fin n, -curvature k (x b - x j) * d^2 - lip2 k * |d|^3 ≤
      (repulsion k (x b - x j + d) - repulsion k (x b - x j)) * d := fun j => by
    have h := rep_taylor hk (x b - x j) d
    have h2 : |(repulsion k (x b - x j + d) - repulsion k (x b - x j) +
        curvature k (x b - x j) * d) * d| ≤ lip2 k * d^2 * |d| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg d)
    have h3 := (abs_le.mp h2).1
    have e : |d|^3 = d^2 * |d| := by
      rw [← sq_abs d]
      ring
    rw [e]
    nlinarith
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_neg_distrib] at h2
  linarith

/-- Near a critical configuration in which labels a and b share a site, the two
labels move apart at a rate proportional to their separation. -/
theorem repel (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) (a b : Fin n) (hab : a ≠ b) :
    ∃ v0 > 0, ∃ c > 0, ∀ x : Fin n → ℝ, speed k x ≤ v0 → 1 - cos (x a - x b) ≤ v0 →
      c * (1 - cos (x a - x b)) ≤ sin (x a - x b) * (push k x a - push k x b) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast a.pos
  obtain ⟨δ, hδ, hgap⟩ := periodic_gap (A := univ)
    (f := fun x : Fin n → ℝ => ∑ j, curvature k (x b - x j))
    (g := fun x : Fin n → ℝ => speed k x + (1 - cos (x a - x b))) isClosed_univ
    (by unfold curvature; fun_prop)
    ((speed_continuous k).add (by fun_prop))
    (fun _ _ _ => mem_univ _)
    (fun x m => by
      show ∑ j, curvature k (turn x m b - turn x m j) = ∑ j, curvature k (x b - x j)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show turn x m b - turn x m j = (x b - x j) + ((m b - m j : ℤ) : ℝ) * (2*π) by
        simp only [turn]
        push_cast
        ring]
      exact curv_cycle k _ _)
    (fun x m => by
      have e : cos (turn x m a - turn x m b) = cos (x a - x b) := by
        rw [show turn x m a - turn x m b = (x a - x b) + ((m a - m b : ℤ) : ℝ) * (2*π) by
          simp only [turn]
          push_cast
          ring]
        exact cos_add_int_mul_two_pi _ _
      simp only [speed_cycle, e])
    (fun x _ hx => by
      have h1 := speed_nonneg k x
      have h2 : 0 ≤ 1 - cos (x a - x b) := by linarith [cos_le_one (x a - x b)]
      have hc : Critical k x := critical_of_speed (by linarith)
      have hcos : cos (x a - x b) = 1 := by linarith
      obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hcos
      have hs : SameSite (x b) (x a) := ⟨-m, by push_cast; linarith⟩
      have := pair_negative hn hk h hc b a hab.symm hs
      rwa [potentialD2] at this)
  set L := lip2 k with hL
  have hL0 : 0 ≤ L := lip2_nonneg hk.le
  set ρ := min 1 (δ / (2 * (n * L + 1))) with hρ
  have hden : (0:ℝ) < 2 * (n * L + 1) := by positivity
  have hρ0 : 0 < ρ := lt_min one_pos (div_pos hδ hden)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : n * L * ρ ≤ δ / 2 := by
    have h1 : ρ ≤ δ / (2 * (n * L + 1)) := min_le_right _ _
    have h2 : n * L * (δ / (2 * (n * L + 1))) ≤ δ / 2 := by
      rw [show n * L * (δ / (2 * (n * L + 1))) = δ / 2 * (n * L / (n * L + 1)) by
        field_simp]
      have : n * L / (n * L + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  refine ⟨min (δ / 2) (2 / π^2 * ρ^2), lt_min (half_pos hδ) (by positivity),
    δ / (n:ℝ)^2, by positivity, fun x hsp hv => ?_⟩
  obtain ⟨m, d, hD, hdπ, hsin, hcos, hlow, hup⟩ := reduce (x a - x b)
  rw [hsin]
  have hv1 : 1 - cos (x a - x b) ≤ δ / 2 := hv.trans (min_le_left _ _)
  have hv2 : 1 - cos (x a - x b) ≤ 2 / π^2 * ρ^2 := hv.trans (min_le_right _ _)
  have hdρ : |d| ≤ ρ := by
    refine abs_le_of_sq_le_sq ?_ hρ0.le
    have h1 : 2 / π^2 * d^2 ≤ 2 / π^2 * ρ^2 := hlow.trans hv2
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hS : ∑ j, curvature k (x b - x j) ≤ -δ :=
    hgap x (mem_univ _) (by linarith [hsp.trans (min_le_left _ _)])
  have hlowP := pair_low hk.le x a b m d hD
  have hd2 : 0 ≤ d^2 := sq_nonneg d
  have habs3 : |d|^3 = d^2 * |d| := by
    rw [← sq_abs d]
    ring
  have hPd : δ / (n:ℝ)^2 * d^2 ≤ (push k x a - push k x b) * d := by
    refine le_trans ?_ hlowP
    have h1 : n * L * |d|^3 ≤ δ / 2 * d^2 := by
      rw [habs3]
      have : n * L * |d| ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left hdρ (by positivity)).trans hρ2
      nlinarith
    have h2 : δ / 2 * d^2 ≤ (-∑ j, curvature k (x b - x j)) * d^2 - n * L * |d|^3 := by
      nlinarith
    calc δ / (n:ℝ)^2 * d^2 = 2 / (n:ℝ)^2 * (δ / 2 * d^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsd := sin_mul_self (hdρ.trans hρ1)
  have hc0 : 0 ≤ δ / (n:ℝ)^2 := by positivity
  -- compare through the product with d²
  rcases eq_or_ne d 0 with rfl | hd0
  · have : 1 - cos (x a - x b) ≤ 0 := by simpa using hup
    simp only [sin_zero, zero_mul]
    nlinarith
  · have hdpos : 0 < d^2 := by positivity
    have hprod : δ / (n:ℝ)^2 * (1 - cos (x a - x b)) * d^2 ≤
        sin d * (push k x a - push k x b) * d^2 := by
      have e : sin d * (push k x a - push k x b) * d^2 =
          (sin d * d) * ((push k x a - push k x b) * d) := by ring
      rw [e]
      have h1 : d^2 / 2 * (δ / (n:ℝ)^2 * d^2) ≤
          (sin d * d) * ((push k x a - push k x b) * d) :=
        mul_le_mul hsd hPd (by positivity) (by nlinarith)
      have h2 : δ / (n:ℝ)^2 * (1 - cos (x a - x b)) * d^2 ≤
          d^2 / 2 * (δ / (n:ℝ)^2 * d^2) := by
        have := mul_le_mul_of_nonneg_left hup (mul_nonneg hc0 hd2)
        nlinarith
      exact h2.trans h1
    exact le_of_mul_le_mul_right hprod hdpos

/-- The same quantity is bounded by the separation, with no condition on the gradient. -/
theorem pair_bound {k : ℝ} (hk : 0 ≤ k) (x : Fin n → ℝ) (a b : Fin n) :
    |sin (x a - x b) * (push k x a - push k x b)| ≤
      π^2 / (n:ℝ) * lip k * (1 - cos (x a - x b)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast a.pos
  obtain ⟨m, d, hD, hdπ, hsin, hcos, hlow, hup⟩ := reduce (x a - x b)
  have hl := lip_nonneg hk
  have h1 := pair_lip hk x a b m d hD
  have h2 : |sin d| ≤ |d| := abs_sin_le_abs
  rw [hsin, abs_mul]
  have h3 : |sin d| * |push k x a - push k x b| ≤ |d| * (2 / (n:ℝ) * lip k * |d|) :=
    mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
  have h4 : d^2 ≤ π^2 / 2 * (1 - cos (x a - x b)) := by
    have : π^2 / 2 * (2 / π^2 * d^2) = d^2 := by
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have e : |d| * (2 / (n:ℝ) * lip k * |d|) = 2 / (n:ℝ) * lip k * d^2 := by
    rw [← sq_abs d]
    ring
  rw [e] at h3
  refine h3.trans ?_
  have h5 : 2 / (n:ℝ) * lip k * d^2 ≤ 2 / (n:ℝ) * lip k * (π^2 / 2 * (1 - cos (x a - x b))) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  refine h5.trans (le_of_eq ?_)
  ring

#print axioms grad_eq
#print axioms rep_lip
#print axioms curv_lip
#print axioms rep_taylor
#print axioms periodic_gap
#print axioms reduce
#print axioms pair_lip
#print axioms pair_low
#print axioms repel
#print axioms pair_bound
end Minilab.Conjectures.VonMisesCircle.Flow
