import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_separation
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_torus
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_positive

/-! doc-j7t §3 and doc-cn8 §2, every label count n ≥ 3 at high concentration.
One force-balance cut across a free arc replaces the march over clumps. -/
noncomputable section
open Real Set
namespace Minilab.Conjectures.VonMisesCircle.Clump
open Variation
variable {n : ℕ}

/-- The hypothesis on the concentration, always used together with 0 < k.
`high_sharp` derives it from the threshold of doc-cn8 §2 and `high_log` from
k ≥ (8/9) n² log n. -/
def High (n : ℕ) (k : ℝ) : Prop :=
  ((n : ℝ) - 2) * (k + 1) ≤ exp (k * (1 - cos (π / n)))

theorem rep_cycle (k x : ℝ) (m : ℤ) : repulsion k (x + m * (2*π)) = repulsion k x := by
  rw [repulsion_eq, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, repulsion_eq]

theorem rep_neg (k x : ℝ) : repulsion k (-x) = -repulsion k x := by
  rw [repulsion_eq, repulsion_eq, cos_neg, sin_neg]
  ring

theorem rep_zero (k : ℝ) : repulsion k 0 = 0 := by simp [repulsion_eq]

theorem rep_nonneg {k x : ℝ} (hk : 0 ≤ k) (h0 : 0 ≤ x) (h1 : x ≤ π) :
    0 ≤ repulsion k x := by
  rw [repulsion_eq]
  exact mul_nonneg (mul_nonneg hk (sin_nonneg_of_nonneg_of_le_pi h0 h1)) (exp_pos _).le

theorem rep_reflect (k x : ℝ) : repulsion k (2*π - x) = -repulsion k x := by
  rw [repulsion_eq, repulsion_eq, sin_two_pi_sub, cos_two_pi_sub]
  ring

theorem repD (k t : ℝ) : HasDerivAt (repulsion k) (-curvature k t) t :=
  (forceD k t).neg

/-- Sorted points in one turn leave a free arc of length 2π/(N+1). -/
private theorem free_arc {N : ℕ} (y : Fin (N+1) → ℝ) (hm : Monotone y)
    (hr : ∀ i, y i ∈ Ico 0 (2*π)) :
    ∃ b : ℝ, ∀ j, ∃ e : ℤ, 0 ≤ y j - b + e * (2*π) ∧
      y j - b + e * (2*π) ≤ 2*π - 2*(π/((N+1 : ℕ) : ℝ)) := by
  set g : ℝ := 2*(π/((N+1 : ℕ) : ℝ)) with hg
  have hN : (0:ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have gpos : 0 < g := by positivity
  by_cases h : ∃ i : Fin N, g ≤ y i.succ - y i.castSucc
  · obtain ⟨i, hi⟩ := h
    refine ⟨y i.succ, fun j => ?_⟩
    rcases le_or_gt i.succ j with hj | hj
    · refine ⟨0, ?_, ?_⟩
      · have := hm hj
        simp only [Int.cast_zero, zero_mul, add_zero]
        linarith
      · have h1 := (hr j).2
        have h2 := (hr i.castSucc).1
        simp only [Int.cast_zero, zero_mul, add_zero]
        linarith
    · have hj' : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hj
      refine ⟨1, ?_, ?_⟩
      · have h1 := (hr j).1
        have h2 := (hr i.succ).2
        simp only [Int.cast_one, one_mul]
        linarith
      · have := hm hj'
        simp only [Int.cast_one, one_mul]
        linarith
  · push Not at h
    have hb : ∀ j : Fin (N+1), y j ≤ y 0 + j.val * g := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := h i
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        simp only [Fin.val_castSucc] at ih
        linarith
    refine ⟨y 0, fun j => ⟨0, ?_, ?_⟩⟩
    · have := hm (Fin.zero_le j)
      simp only [Int.cast_zero, zero_mul, add_zero]
      linarith
    · have h1 := hb j
      have h2 : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp j.2
      have h3 : (N : ℝ) * g = 2*π - g := by
        rw [hg]
        push_cast
        field_simp
        ring
      simp only [Int.cast_zero, zero_mul, add_zero]
      nlinarith

/-- A frame for the lifts. Each label keeps its index, moves by whole turns
after a common rotation, and all labels avoid an arc of length 2π/n. -/
theorem frame (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ (q : Fin n → ℝ) (θ : ℝ) (m : Fin n → ℤ),
      (∀ i, 0 ≤ q i ∧ q i ≤ 2*π - 2*(π/n)) ∧ ∀ i, q i = x i - θ + m i * (2*π) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+1 := ⟨n-1, by omega⟩
  have ex (i) : ∃ m : ℤ, x i - m * (2*π) ∈ Ico 0 (2*π) := by
    simpa [zsmul_eq_mul] using
      (existsUnique_sub_zsmul_mem_Ico (by positivity : (0:ℝ) < 2*π) (x i) 0).exists
  choose m hm using ex
  let r := fun i => x i - m i * (2*π)
  let p := Tuple.sort r
  obtain ⟨b, hb⟩ := free_arc (r ∘ p) (Tuple.monotone_sort r) (fun i => hm (p i))
  have hb' (i) : ∃ e : ℤ, 0 ≤ r i - b + e * (2*π) ∧
      r i - b + e * (2*π) ≤ 2*π - 2*(π/((N+1 : ℕ) : ℝ)) := by
    simpa using hb (p.symm i)
  choose e he using hb'
  refine ⟨fun i => r i - b + e i * (2*π), b, fun i => e i - m i, fun i => he i, fun i => ?_⟩
  simp only [r]
  push_cast
  ring

/-- The cut. Labels fill a frame that avoids an arc of length g, and the profile
decreases on [g, π]. Split the labels at q a. Pairs across the split at frame
distance at most π push the two sides apart. The other pairs act across the free
arc with force at most ψ(g). The forces on one side sum to zero. The bound is
trivial for q b - q a > π, where the left side is not positive. -/
theorem cut {k g : ℝ} (hk : 0 ≤ k) (hg0 : 0 ≤ g) (hg : g ≤ π)
    (hanti : AntitoneOn (repulsion k) (Icc g π)) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 2*π - g)
    (hb : ∀ i, ∑ j, repulsion k (q j - q i) = 0) (a b : Fin n)
    (hab : q a < q b) :
    repulsion k (q b - q a) ≤ (n:ℝ)^2/4 * repulsion k g := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => q i ≤ q a)
  let f := fun i j => repulsion k (q j - q i)
  have anti (i j) : f i j = -f j i := by
    unfold f
    rw [← neg_sub (q i) (q j), rep_neg]
  have hSS : ∑ i ∈ S, ∑ j ∈ S, f i j = 0 := by
    have e : ∑ i ∈ S, ∑ j ∈ S, f i j = -∑ i ∈ S, ∑ j ∈ S, f i j := by
      calc ∑ i ∈ S, ∑ j ∈ S, f i j = ∑ i ∈ S, ∑ j ∈ S, -f j i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti i j
        _ = -∑ i ∈ S, ∑ j ∈ S, f j i := by simp only [Finset.sum_neg_distrib]
        _ = -∑ i ∈ S, ∑ j ∈ S, f i j := by rw [Finset.sum_comm]
    linarith
  have hcross : ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j = 0 := by
    have h1 : ∑ i ∈ S, ∑ j, f i j = 0 := Finset.sum_eq_zero fun i _ => hb i
    have h2 : ∑ i ∈ S, ∑ j, f i j =
        ∑ i ∈ S, ∑ j ∈ S, f i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S _).symm
    linarith
  have hG : 0 ≤ repulsion k g := rep_nonneg hk hg0 hg
  have low (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) : 0 ≤ f i j + repulsion k g := by
    have hi' : q i ≤ q a := (Finset.mem_filter.mp hi).2
    have hj' : q a < q j := by
      by_contra h
      exact (Finset.mem_compl.mp hj)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
    rcases le_or_gt (q j - q i) π with h | h
    · have := rep_nonneg hk (by linarith : 0 ≤ q j - q i) h
      unfold f
      linarith
    · have e : f i j = -repulsion k (2*π - (q j - q i)) := by
        unfold f
        rw [rep_reflect, neg_neg]
      have := hanti (show g ∈ Icc g π from ⟨le_rfl, hg⟩)
        (show 2*π - (q j - q i) ∈ Icc g π from
          ⟨by linarith [(hq j).2, (hq i).1], by linarith⟩)
        (by linarith [(hq j).2, (hq i).1])
      rw [e]
      linarith
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hbm : b ∈ Sᶜ :=
    Finset.mem_compl.mpr fun h => absurd (Finset.mem_filter.mp h).2 (not_le.mpr hab)
  have h1 : f a b + repulsion k g ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, (f i j + repulsion k g) :=
    (Finset.single_le_sum (f := fun j => f a j + repulsion k g)
      (fun j hj => low a ha j hj) hbm).trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Sᶜ, (f i j + repulsion k g))
        (fun i hi => Finset.sum_nonneg fun j hj => low i hi j hj) ha)
  have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (f i j + repulsion k g) =
      ((S.card : ℝ) * Sᶜ.card) * repulsion k g := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hcross]
    ring
  have hc : (S.card : ℝ) + Sᶜ.card = n := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h3 : (S.card : ℝ) * Sᶜ.card ≤ (n:ℝ)^2/4 := by
    nlinarith [sq_nonneg ((S.card:ℝ) - Sᶜ.card)]
  have h4 : f a b = repulsion k (q b - q a) := rfl
  nlinarith [mul_le_mul_of_nonneg_right h3 hG]

private theorem beta_bounds (hn : 3 ≤ n) : 0 < π/n ∧ π/n ≤ π/3 := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) h3⟩

private theorem half_le_cos (hn : 3 ≤ n) : 1/2 ≤ cos (π/n) := by
  obtain ⟨h0, h1⟩ := beta_bounds hn
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [pi_pos]) h1

/-- The exponent in `High` is at least 1. -/
theorem depth (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    1 ≤ k * (1 - cos (π/n)) := by
  have hc := half_le_cos hn
  have hc1 := cos_le_one (π/n)
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  set u := k * (1 - cos (π/n)) with hu
  have hu0 : 0 ≤ u := mul_nonneg hk.le (by linarith)
  have hku : 2*u ≤ k := by rw [hu]; nlinarith
  by_contra hlt
  push Not at hlt
  have he : exp u ≤ 1 + u + u^2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg hu0]; exact hlt.le)
    linarith [(abs_le.mp this).2]
  unfold High at h
  have hk1 : k + 1 ≤ ((n:ℝ) - 2) * (k+1) := by nlinarith
  have hu' : u ≤ 0 := by
    by_contra hp
    push Not at hp
    nlinarith [mul_pos hp (sub_pos.mpr hlt)]
  nlinarith

theorem two_le (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) : 2 ≤ k := by
  have hd := depth hn hk h
  have hc := half_le_cos hn
  nlinarith

private theorem exp_depth (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    (n:ℝ) ≤ exp (k * (1 - cos (π/n))) := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_le hn hk h
  unfold High at h
  nlinarith

/-- The profile decreases from π/n on. -/
theorem rep_anti (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    StrictAntiOn (repulsion k) (Icc (π/n) π) := by
  obtain ⟨t, ht, he, _, hanti⟩ := inflection hk
  refine hanti.mono (Icc_subset_Icc_left ?_)
  by_contra hlt
  push Not at hlt
  obtain ⟨h0, h1⟩ := beta_bounds hn
  have hd := depth hn hk h
  have hc := half_le_cos hn
  have ct := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1, pi_pos], ht.2⟩)
  have cl := cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [ht.2, pi_pos]) hlt
  rw [Real.sin_sq] at he
  nlinarith [mul_pos hk (show 0 < cos (π/n)^2 - cos t^2 by nlinarith)]

/-- The force at π/n beats n²/4 times the force across the free arc. -/
theorem far_force (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    (n:ℝ)^2/4 * repulsion k (2*(π/n)) < repulsion k (π/n) := by
  obtain ⟨h0, h1⟩ := beta_bounds hn
  have hc := half_le_cos hn
  have hc1 := cos_le_one (π/n)
  have hs : 0 < sin (π/n) := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd := depth hn hk h
  have hx := exp_depth hn hk h
  set c := cos (π/n) with hcdef
  set s := sin (π/n) with hsdef
  have hsq : (n:ℝ)^2 ≤ exp (k * (c - (2*c^2 - 1))) := by
    calc (n:ℝ)^2 ≤ exp (k*(1-c))^2 := pow_le_pow_left₀ (by linarith) hx 2
      _ = exp (2*(k*(1-c))) := by rw [sq, ← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.mpr (by nlinarith)
  have e1 : exp (k*c) = exp (k*(2*c^2-1)) * exp (k*(c - (2*c^2-1))) := by
    rw [← exp_add]
    ring_nf
  rw [repulsion_eq, repulsion_eq, sin_two_mul, cos_two_mul, ← hcdef, ← hsdef, e1]
  have hp : 0 < k * s * exp (k*(2*c^2-1)) := by positivity
  have hlt : (n:ℝ)^2/4 * (2*c) < exp (k * (c - (2*c^2 - 1))) := by nlinarith
  calc (n:ℝ)^2/4 * (k * (2*s*c) * exp (k*(2*c^2-1)))
      = (k * s * exp (k*(2*c^2-1))) * ((n:ℝ)^2/4 * (2*c)) := by ring
    _ < (k * s * exp (k*(2*c^2-1))) * exp (k * (c - (2*c^2 - 1))) :=
        mul_lt_mul_of_pos_left hlt hp
    _ = _ := by ring

/-- So does the force at the small distance 1/(k+1). -/
theorem near_scale (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    (n:ℝ)^2/4 * repulsion k (2*(π/n)) < repulsion k (1/(k+1)) := by
  have hc := half_le_cos hn
  have hc1 := cos_le_one (π/n)
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd := depth hn hk h
  have h2 := two_le hn hk h
  set c := cos (π/n) with hcdef
  set a := 1/(k+1) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1/3 := by
    rw [hadef]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hka : k * a^2 ≤ 1/4 := by
    rw [hadef, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k-1)]
  have hsin : a * (35/36) < sin a := by
    have := Real.sin_gt_sub_cube ha0
    nlinarith [mul_pos ha0 ha0, mul_pos ha0 (mul_pos ha0 ha0)]
  have hcosa : 1 - a^2/2 ≤ cos a := Real.one_sub_sq_div_two_le_cos
  have hE : (((n:ℝ) - 2) * (k+1))^2 ≤ exp (k * (cos a - (2*c^2 - 1))) := by
    unfold High at h
    calc (((n:ℝ) - 2) * (k+1))^2 ≤ exp (k*(1-c))^2 :=
          pow_le_pow_left₀ (by nlinarith) h 2
      _ = exp (2*(k*(1-c))) := by rw [sq, ← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.mpr (by nlinarith)
  have e1 : exp (k * cos a) = exp (k*(2*c^2-1)) * exp (k * (cos a - (2*c^2-1))) := by
    rw [← exp_add]
    ring_nf
  have hs2 : sin (2*(π/n)) ≤ 1 := sin_le_one _
  rw [repulsion_eq, repulsion_eq, cos_two_mul, ← hcdef, e1]
  have hE2 : 0 < exp (k*(2*c^2-1)) := exp_pos _
  have hw : (n:ℝ)^2/4 < sin a * exp (k * (cos a - (2*c^2 - 1))) := by
    have hak : a * (k+1) = 1 := by rw [hadef]; field_simp
    have h5 : a * (35/36) * (((n:ℝ) - 2) * (k+1))^2 ≤
        sin a * exp (k * (cos a - (2*c^2 - 1))) :=
      mul_le_mul hsin.le hE (by positivity) (by linarith [mul_pos ha0 (show (0:ℝ) < 35/36 by norm_num)])
    have h6 : a * (35/36) * (((n:ℝ) - 2) * (k+1))^2 = 35/36 * ((n:ℝ)-2)^2 * (k+1) := by
      have : a * (k+1)^2 = k+1 := by rw [sq, ← mul_assoc, hak, one_mul]
      calc a * (35/36) * (((n:ℝ) - 2) * (k+1))^2
          = 35/36 * ((n:ℝ)-2)^2 * (a * (k+1)^2) := by ring
        _ = _ := by rw [this]
    nlinarith [sq_nonneg ((n:ℝ)-3)]
  calc (n:ℝ)^2/4 * (k * sin (2*(π/n)) * exp (k*(2*c^2-1)))
      ≤ (n:ℝ)^2/4 * (k * 1 * exp (k*(2*c^2-1))) := by
        gcongr
    _ = (k * exp (k*(2*c^2-1))) * ((n:ℝ)^2/4) := by ring
    _ < (k * exp (k*(2*c^2-1))) * (sin a * exp (k * (cos a - (2*c^2 - 1)))) :=
        mul_lt_mul_of_pos_left hw (by positivity)
    _ = _ := by ring

/-- Two small distances fit below π/n. -/
theorem two_near (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    2 * (1/(k+1)) ≤ π/n := by
  obtain ⟨h0, _⟩ := beta_bounds hn
  have hd := depth hn hk h
  have hcos : 1 - (π/n)^2/2 ≤ cos (π/n) := Real.one_sub_sq_div_two_le_cos
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  by_contra hlt
  push Not at hlt
  have := mul_self_lt_mul_self (by positivity : 0 ≤ π/n * (k+1)) hlt
  nlinarith [sq_nonneg (k-1), mul_pos hk (mul_pos h0 h0)]

/-- A linear lower bound for the profile below 1/(k+1). -/
theorem near_force {k d : ℝ} (hk : 0 < k) (hd0 : 0 < d) (hd : d ≤ 1/(k+1)) :
    d * (k * exp k) < 2 * repulsion k d := by
  have hd1 : d ≤ 1 := hd.trans (by rw [div_le_one (by linarith)]; linarith)
  have hkd : k * d^2 ≤ 1/4 := by
    have h1 : d * (k+1) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hd
    have h2 : (d * (k+1))^2 ≤ 1 := by nlinarith [mul_pos hd0 (show 0 < k+1 by linarith)]
    nlinarith [sq_nonneg (k-1), mul_nonneg (sq_nonneg d) (sq_nonneg (k-1)), sq_nonneg d]
  have hsin : d * (3/4) ≤ sin d := by
    have := Real.sin_gt_sub_cube hd0
    nlinarith [mul_pos hd0 hd0, mul_pos hd0 (mul_pos hd0 hd0)]
  have hcos : 1 - d^2/2 ≤ cos d := Real.one_sub_sq_div_two_le_cos
  have hexp : 7/8 * exp k ≤ exp (k * cos d) := by
    have e : exp (k * cos d) = exp k * exp (-(k*(1 - cos d))) := by
      rw [← exp_add]
      ring_nf
    rw [e]
    have := add_one_le_exp (-(k*(1 - cos d)))
    have hk1 : k * (1 - cos d) ≤ 1/8 := by nlinarith
    nlinarith [exp_pos k]
  rw [repulsion_eq]
  have h1 : d * (3/4) * (7/8 * exp k) ≤ sin d * exp (k * cos d) :=
    mul_le_mul hsin hexp (by positivity) (by nlinarith)
  nlinarith [mul_pos hd0 (exp_pos k), mul_pos hk (mul_pos hd0 (exp_pos k))]

/-- Curvature bound where the cosine is at most c. -/
theorem curv_le {k v c : ℝ} (hk : 0 ≤ k) (hc : cos v ≤ c) :
    |curvature k v| ≤ k * (k+1) * exp (k*c) := by
  have hs : sin v ^ 2 ≤ 1 := sin_sq_le_one v
  have h1 : |(k * sin v)^2 - k * cos v| ≤ k * (k+1) := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (k * sin v), cos_le_one v]
    · nlinarith [neg_one_le_cos v, mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) (sub_nonneg.mpr hs)]
  unfold curvature
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul h1 (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hk)) (exp_pos _).le
    (by positivity)

theorem outer {k : ℝ} (hk : 0 < k) (h : High n k) :
    ((n:ℝ) - 2) * (k * (k+1) * exp (k * cos (π/n))) ≤ k * exp k := by
  unfold High at h
  have e : exp k = exp (k * (1 - cos (π/n))) * exp (k * cos (π/n)) := by
    rw [← exp_add]
    ring_nf
  rw [e]
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ k * exp (k * cos (π/n)) by positivity)
  nlinarith

theorem cos_far {b d : ℝ} (hb0 : 0 ≤ b) (h1 : b ≤ |d|) (h2 : |d| ≤ 2*π - b) :
    cos d ≤ cos b := by
  rw [← cos_abs d]
  rcases le_or_gt |d| π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi hb0 h h1
  · rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith) (by linarith)

theorem cos_far_lt {b d : ℝ} (hb0 : 0 ≤ b) (h1 : b < |d|) (h2 : |d| < 2*π - b) :
    cos d < cos b := by
  rw [← cos_abs d]
  rcases le_or_gt |d| π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi hb0 h h1
  · rw [← cos_two_pi_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi hb0 (by linarith) (by linarith)

/-- In a frame, two labels share a position or are more than π/n apart. -/
theorem frame_sites (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 2*π - 2*(π/n))
    (hb : ∀ i, ∑ j, repulsion k (q j - q i) = 0) (a b : Fin n) :
    q a = q b ∨ π/n < |q a - q b| := by
  classical
  obtain ⟨hβ0, hβ3⟩ := beta_bounds hn
  have h2a := two_near hn hk h
  have hanti := rep_anti hn hk h
  have hfar := far_force hn hk h
  have hnear := near_scale hn hk h
  have hout := outer hk h
  set β := π/n with hβ
  set a₀ := 1/(k+1) with ha₀
  set M := k * (k+1) * exp (k * cos β) with hM
  have ha₀pos : 0 < a₀ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hβπ : β ≤ π := by linarith [pi_pos]
  -- an ordered pair is near or far
  have dich : ∀ i j, q i ≤ q j → q j - q i < a₀ ∨ β < q j - q i := by
    intro i j hij
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have hlt : q i < q j := by linarith
    have hcut := cut hk.le (by linarith : (0:ℝ) ≤ 2*β) (by linarith [pi_pos] : 2*β ≤ π)
      (hanti.antitoneOn.mono (Icc_subset_Icc_left (by linarith))) q hq hb i j hlt
    obtain ⟨t, ht, _, hmono, hanti'⟩ := inflection hk
    rcases le_total (q j - q i) t with hd | hd
    · have := hmono.monotoneOn (show a₀ ∈ Icc 0 t from ⟨ha₀pos.le, h1.trans hd⟩)
        (show q j - q i ∈ Icc 0 t from ⟨by linarith, hd⟩) h1
      linarith
    · have := hanti'.antitoneOn (show q j - q i ∈ Icc t π from ⟨hd, by linarith⟩)
        (show β ∈ Icc t π from ⟨hd.trans h2, hβπ⟩) h2
      linarith
  have dichs : ∀ i j, |q i - q j| < a₀ ∨ β < |q i - q j| := by
    intro i j
    rcases le_total (q i) (q j) with hij | hij
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact dich i j hij
    · rw [abs_of_nonneg (by linarith)]
      exact dich j i hij
  -- no two labels at a positive near distance: take the widest such pair
  have nonear : ∀ i j, 0 < q j - q i → ¬ q j - q i < a₀ := by
    intro i0 j0 hpos hlt0
    let P : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => 0 < q p.2 - q p.1 ∧ q p.2 - q p.1 < a₀)
    obtain ⟨⟨L, R⟩, hLR, hmax⟩ := Finset.exists_max_image P (fun p => q p.2 - q p.1)
      ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt0⟩⟩
    obtain ⟨-, hΔ0, hΔ1⟩ := Finset.mem_filter.mp hLR
    simp only at hΔ0 hΔ1 hmax
    have maxp : ∀ i j, 0 < q j - q i → q j - q i < a₀ → q j - q i ≤ q R - q L :=
      fun i j h1 h2 => hmax (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    have hne : L ≠ R := by
      rintro rfl
      simp at hΔ0
    set Δ := q R - q L with hΔ
    let c := fun p => repulsion k (q p - q L) - repulsion k (q p - q R)
    have hsum : ∑ p, c p = 0 := by
      simp only [c, Finset.sum_sub_distrib, hb L, hb R, sub_zero]
    have cL : c L = repulsion k Δ := by
      simp only [c, sub_self, rep_zero]
      rw [← neg_sub (q R) (q L), rep_neg]
      ring
    have cR : c R = repulsion k Δ := by
      simp only [c, sub_self, rep_zero, sub_zero, hΔ]
    have others : ∀ p, -(Δ * M) ≤ c p := by
      intro p
      rcases dichs p L with hnr | hfr
      · have hnr' := abs_lt.mp hnr
        have hpL : q L ≤ q p := by
          by_contra hlt
          push Not at hlt
          have h1 : q R - q p < a₀ := by
            rcases dich p R (by linarith) with h' | h'
            · exact h'
            · linarith
          have := maxp p R (by linarith) h1
          linarith
        have hpR : q p ≤ q R := by
          by_contra hlt
          push Not at hlt
          have := maxp L p (by linarith) (by linarith)
          linarith
        have e : c p = repulsion k (q p - q L) + repulsion k (q R - q p) := by
          simp only [c]
          rw [← neg_sub (q R) (q p), rep_neg]
          ring
        have h1 := rep_nonneg hk.le (by linarith : 0 ≤ q p - q L) (by linarith [pi_pos])
        have h2 := rep_nonneg hk.le (by linarith : 0 ≤ q R - q p) (by linarith [pi_pos])
        rw [e]
        nlinarith [mul_nonneg hΔ0.le hM0]
      · have hfR : β < |q p - q R| := by
          rcases dichs p R with h' | h'
          · exfalso
            have := abs_sub_le (q p) (q R) (q L)
            rw [abs_of_pos (show 0 < q R - q L from hΔ0)] at this
            linarith
          · exact h'
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (repulsion k)
          (fun t => -curvature k t) (show q p - q R < q p - q L by linarith)
          (fun t _ => (repD k t).continuousAt.continuousWithinAt) (fun t _ => repD k t)
        have hcurv : |curvature k ξ| ≤ M := by
          refine curv_le hk.le (cos_far hβ0.le ?_ ?_)
          · rcases le_or_gt 0 (q p - q L) with hs | hs
            · rw [abs_of_nonneg hs] at hfr
              rw [abs_of_pos (by linarith)] at hfR
              rw [abs_of_pos (by linarith [hξ.1])]
              linarith [hξ.1]
            · rw [abs_of_neg hs] at hfr
              rw [abs_of_neg (by linarith [hξ.2])]
              linarith [hξ.2]
          · rw [abs_le]
            constructor <;> linarith [hξ.1, hξ.2, (hq p).1, (hq p).2, (hq L).1, (hq L).2,
              (hq R).1, (hq R).2]
        have e : c p = -curvature k ξ * Δ := by
          have hd : (q p - q L) - (q p - q R) = Δ := by rw [hΔ]; ring
          rw [hslope, hd, div_mul_cancel₀ _ hΔ0.ne']
        rw [e]
        nlinarith [(abs_le.mp hcurv).2]
    have hcard : (({L, R} : Finset (Fin n))ᶜ.card : ℝ) = (n:ℝ) - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hne,
        Nat.cast_sub (by omega)]
      norm_num
    have hlow := Finset.card_nsmul_le_sum ({L, R} : Finset (Fin n))ᶜ c (-(Δ * M))
      (fun p _ => others p)
    rw [nsmul_eq_mul, hcard] at hlow
    have hsplit := Finset.sum_add_sum_compl ({L, R} : Finset (Fin n)) c
    rw [Finset.sum_pair hne, cL, cR, hsum] at hsplit
    have hnf := near_force hk hΔ0 hΔ1.le
    have := mul_le_mul_of_nonneg_left hout hΔ0.le
    nlinarith
  rcases dichs a b with hnr | hfr
  · left
    have hnr' := abs_lt.mp hnr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact nonear a b (by linarith) (by linarith)
    · exact nonear b a (by linarith) (by linarith)
  · exact Or.inr hfr

/-- At a critical configuration two labels share a site or their angular
distance exceeds π/n. The statement does not depend on the lifts. -/
theorem sites (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) {x : Fin n → ℝ}
    (hc : Critical k x) (a b : Fin n) :
    SameSite (x a) (x b) ∨ cos (x a - x b) < cos (π/n) := by
  obtain ⟨q, θ, m, hq, he⟩ := frame (by omega) x
  have hb (i) : ∑ j, repulsion k (q j - q i) = 0 := by
    have e (j) : repulsion k (q j - q i) = force k (x i - x j) := by
      rw [he j, he i, show x j - θ + m j * (2*π) - (x i - θ + m i * (2*π)) =
        x j - x i + (↑(m j - m i : ℤ) : ℝ) * (2*π) by push_cast; ring, rep_cycle]
      unfold repulsion
      rw [force_swap k (x i) (x j)]
    simp_rw [e]
    exact Cyclic.rows hc i
  obtain ⟨hβ0, hβ3⟩ := beta_bounds hn
  rcases frame_sites hn hk h q hq hb a b with heq | hfar
  · left
    refine ⟨m b - m a, ?_⟩
    have h1 := he a
    have h2 := he b
    push_cast
    linarith
  · right
    have e : cos (x a - x b) = cos (q a - q b) := by
      rw [he a, he b, show x a - θ + m a * (2*π) - (x b - θ + m b * (2*π)) =
        x a - x b + (↑(m a - m b : ℤ) : ℝ) * (2*π) by push_cast; ring,
        cos_add_int_mul_two_pi]
    rw [e]
    refine cos_far_lt hβ0.le hfar ?_
    have : |q a - q b| ≤ 2*π - 2*(π/n) :=
      abs_le.mpr ⟨by linarith [(hq a).1, (hq b).2], by linarith [(hq a).2, (hq b).1]⟩
    linarith

private theorem far_of_cos {b d : ℝ} (hbπ : b ≤ π) (h0 : 0 ≤ d) (h1 : d ≤ 2*π)
    (hc : cos d < cos b) : b < d ∧ d < 2*π - b := by
  constructor
  · by_contra hlt
    push Not at hlt
    exact hc.not_ge (cos_le_cos_of_nonneg_of_le_pi h0 hbπ hlt)
  · by_contra hlt
    push Not at hlt
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*π - d) hbπ (by linarith)
    rw [cos_two_pi_sub] at this
    exact hc.not_ge this

/-- Conjecture P3: distinct sites and zero gradient force a regular polygon. -/
theorem p3 (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) : P3 n k := by
  intro x hc hd
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p, y, m, hy, hr, he⟩ := ordered_lifts x hd
  obtain ⟨hβ0, hβ3⟩ := beta_bounds hn
  have hβπ : π/n ≤ π := by linarith [pi_pos]
  have hb (i) : ∑ j, repulsion k (y j - y i) = 0 := by
    have e (j) : repulsion k (y j - y i) = -repulsion k (y i - y j) := by
      rw [← neg_sub, rep_neg]
    simp_rw [e, Finset.sum_neg_distrib, lifted_balance hc p m he, neg_zero]
  have hcos (i j) (hij : i ≠ j) : cos (y i - y j) < cos (π/n) := by
    rcases sites hn hk h hc (p i) (p j) with hs | hs
    · exact absurd hs (hd _ _ (p.injective.ne hij))
    · rwa [he i, he j, show y i + m i * (2*π) - (y j + m j * (2*π)) =
        y i - y j + (↑(m i - m j : ℤ) : ℝ) * (2*π) by push_cast; ring,
        cos_add_int_mul_two_pi] at hs
  have hs : ∀ i j, i ≠ j → min (π/n) (Separation.step n) ≤ Separation.arc y i j := by
    intro i j hij
    refine (min_le_left _ _).trans ?_
    unfold Separation.arc
    split
    · rename_i hlt
      have hd' := sub_pos.mpr (hy hlt)
      have := far_of_cos hβπ hd'.le (by linarith [(hr i).2, (hr j).1]) (hcos i j hij)
      linarith
    · rename_i hnlt
      have hlt : i < j := lt_of_le_of_ne (not_lt.mp hnlt) hij
      have hd' := sub_pos.mpr (hy hlt)
      have := far_of_cos hβπ hd'.le (by linarith [(hr j).2, (hr i).1]) (hcos j i hij.symm)
      linarith
  obtain ⟨c, hc'⟩ := Separation.rigidity hβπ (rep_anti hn hk h) y hb hs
  refine ⟨p, c, m, fun i => ?_⟩
  rw [he, hc', Spectral.angle]
  ring

/-- At a critical configuration every shared site has negative potential curvature. -/
theorem pair_negative (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) {x : Fin n → ℝ}
    (hc : Critical k x) (a b : Fin n) (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    deriv (deriv (potential k x)) (x a) < 0 := by
  classical
  have hout := outer hk h
  set M := k * (k+1) * exp (k * cos (π/n)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hB : 0 < k * exp k := by positivity
  have same (j) (hj : SameSite (x a) (x j)) : curvature k (x a - x j) = -(k * exp k) := by
    obtain ⟨m, hm⟩ := hj
    rw [show x a - x j = 0 + m * (2*π) by linarith, curvature, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
    simp
    ring
  have bound (j) : curvature k (x a - x j) ≤ M := by
    rcases sites hn hk h hc a j with hj | hj
    · rw [same j hj]
      linarith
    · exact (le_abs_self _).trans (curv_le hk.le hj.le)
  have hcard : (({a, b} : Finset (Fin n))ᶜ.card : ℝ) = (n:ℝ) - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab, Nat.cast_sub (by omega)]
    norm_num
  have hle := Finset.sum_le_card_nsmul ({a, b} : Finset (Fin n))ᶜ
    (fun j => curvature k (x a - x j)) M (fun j _ => bound j)
  rw [nsmul_eq_mul, hcard] at hle
  rw [potentialD2, ← Finset.sum_add_sum_compl ({a, b} : Finset (Fin n)),
    Finset.sum_pair hab, same a ⟨0, by simp⟩, same b hs]
  linarith

/-- Conjecture C, for the given repeated pair. -/
theorem collision (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) : C n k := by
  rintro x hc ⟨a, b, hab, hs⟩
  exact ⟨a, b, hab, hs, pair_negative hn hk h hc a b hab hs⟩

theorem split_negative (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) {x : Fin n → ℝ}
    (hc : Critical k x) (a b : Fin n) (hab : a ≠ b) (hs : SameSite (x a) (x b)) :
    fderiv ℝ (fderiv ℝ (energy n k)) x (split a b) (split a b) < 0 := by
  rw [← hessian, Variation.collision k x a b hab hs]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_neg_of_pos_of_neg (by positivity) (pair_negative hn hk h hc a b hab hs)

theorem p2 (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) : P2 n k :=
  p2_of_p3_and_c (p3 hn hk h) (collision hn hk h)

theorem part_a (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    ∀ x : Fin n → ℝ, IsLocalMin (energy n k) x → IsEquispacedRotation n x :=
  part_a_of_p2 (p2 hn hk h)

theorem part_a_torus (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k)
    (z : Fin n → Angle) (hm : IsLocalMin (torusEnergy k) z) : torusRegular z :=
  part_a_torus_of_p2 (p2 hn hk h) z hm

/-- Regular polygons are critical for every label count and concentration. -/
theorem regular_critical [NeZero n] (k : ℝ) {x : Fin n → ℝ}
    (hx : IsEquispacedRotation n x) : Critical k x := by
  obtain ⟨p, c, m, h⟩ := hx
  have col (i : Fin n) : ∑ j, force k (x j - x i) = 0 := by
    obtain ⟨i, rfl⟩ := p.surjective i
    have e (j : Fin n) : force k (x (p j) - x (p i)) =
        force k (Spectral.angle j - Spectral.angle i) := by
      rw [show x (p j) - x (p i) = Spectral.angle j - Spectral.angle i +
            (↑(m j - m i : ℤ) : ℝ) * (2*π) by rw [h, h]; unfold Spectral.angle; push_cast; ring,
          force, force, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rw [← Equiv.sum_comp p (fun j => force k (x j - x (p i)))]
    simp_rw [e]
    simpa [repulsion, Finset.sum_neg_distrib] using Separation.regular_row k i
  have row0 (i : Fin n) : ∑ j, force k (x i - x j) = 0 := by
    simp_rw [force_swap k (x i) _, Finset.sum_neg_distrib, col, neg_zero]
  intro v
  rw [(pathD k x v 0).deriv]
  simp only [velocity, zero_mul, add_zero, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => force k (x i - x j) * v j)]
  simp only [← Finset.sum_mul, row0, col, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero]

/-- Zero gradient and positive semidefinite Hessian of the original energy hold
exactly at the regular polygons. -/
theorem classification (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) (x : Fin n → ℝ) :
    (gradEnergy n k x = 0 ∧ ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (energy n k)) x v v) ↔
      IsEquispacedRotation n x := by
  let _ : NeZero n := ⟨by omega⟩
  constructor
  · exact fun hx => p2 hn hk h x ((secondOrder_iff k x).mpr hx)
  · intro hx
    refine ⟨(critical_iff_grad_zero k x).mp (regular_critical k hx), fun v => ?_⟩
    by_cases hv : ∃ c, ∀ i, v i = c
    · obtain ⟨c, hv⟩ := hv
      rw [← Spectral.pairing, show v = fun _ => c from funext hv, Spectral.rotation]
      simp
    exact (Spectral.strict_nonconstant (by omega) hk hx v hv).le

theorem witness (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (h : High n k) :
    SecondOrder k (Spectral.angle (n := n)) :=
  (secondOrder_iff _ _).mpr ((classification hn hk h _).mpr (Spectral.canonical_regular n))

#print axioms frame
#print axioms cut
#print axioms depth
#print axioms two_le
#print axioms rep_anti
#print axioms far_force
#print axioms near_scale
#print axioms two_near
#print axioms near_force
#print axioms curv_le
#print axioms outer
#print axioms frame_sites
#print axioms sites
#print axioms p3
#print axioms pair_negative
#print axioms collision
#print axioms split_negative
#print axioms p2
#print axioms part_a
#print axioms part_a_torus
#print axioms regular_critical
#print axioms classification
#print axioms witness
end Minilab.Conjectures.VonMisesCircle.Clump
