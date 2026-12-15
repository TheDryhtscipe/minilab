import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_separation
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_six

/-! doc-7jg Theorem 2. A continuous threshold and a monotone primitive for the excess. -/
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

private def bracket (k c : ℝ) := 1 + 3*k*c - k^2*(1-c^2)

private theorem drop {k a b : ℝ} (hk : 0 < k) (hb : -1 ≤ b) (hl : b < a)
    (ha : bracket k a ≤ 0) : bracket k b < 0 := by
  by_contra! h
  unfold bracket at ha h
  have hs : 3+k*(a+b) ≤ 0 := by
    by_contra! hp
    nlinarith [mul_pos (mul_pos hk (sub_pos.mpr hl)) hp]
  have hk' : 1 < k := by nlinarith
  have ht : 3+k*(b-1) ≤ 0 := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le
    (show 0 ≤ b+1 by linarith)) ht]

private theorem third (k x : ℝ) : HasDerivAt (curvature k)
    (k * exp (k*cos x) * sin x * bracket k (cos x)) x := by
  convert (((hasDerivAt_cos x).const_mul k).exp.fun_mul
    ((((hasDerivAt_sin x).const_mul k).fun_pow 2).fun_sub
      ((hasDerivAt_cos x).const_mul k))) using 1
  all_goals first | rfl | (unfold bracket; rw [← Real.sin_sq]; norm_num; ring)

/-- Once an interval ceases to rise, each subsequent interval falls strictly. -/
theorem single_peak {k x y z : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y)
    (hyz : y < z) (hz : z ≤ π) (h : curvature k y ≤ curvature k x) :
    curvature k z < curvature k y := by
  obtain ⟨a,ha,e⟩ := secant (third k) hxy
  obtain ⟨b,hb,f⟩ := secant (third k) hyz
  have sa := sin_pos_of_pos_of_lt_pi (hx.trans_lt ha.1) (ha.2.trans (hyz.trans_le hz))
  have sb := sin_pos_of_pos_of_lt_pi ((hx.trans_lt hxy).trans hb.1) (hb.2.trans_le hz)
  have h1 : bracket k (cos a) ≤ 0 := by
    by_contra! h1
    have hp := mul_pos (mul_pos (mul_pos (mul_pos hk (exp_pos (k*cos a))) sa) h1)
      (sub_pos.mpr hxy)
    linarith
  have h2 := drop hk (neg_one_le_cos b)
    (cos_lt_cos_of_nonneg_of_le_pi (hx.trans ha.1.le) (hb.2.le.trans hz) (ha.2.trans hb.1)) h1
  apply sub_neg.mp
  rw [f]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h2) (sub_pos.mpr hyz)

theorem top_interval {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (hu : d < π) :
    ∃ a ∈ Icc 0 (π-d), ∃ l : ℝ,
      (∀ x ∈ Ioo 0 a, curvature k x ≤ l) ∧
      (∀ x ∈ Ioo a (a+d), l ≤ curvature k x) ∧
      (∀ x ∈ Ioo (a+d) π, curvature k x ≤ l) := by
  have h0 : curvature k 0 ≤ curvature k d := by
    have h1 := exp_le_exp.mpr (mul_le_of_le_one_right hk.le (cos_le_one d))
    have h2 : -k ≤ (k * sin d)^2 - k*cos d := by nlinarith [cos_le_one d, sq_nonneg (k*sin d)]
    simpa [curvature] using (show exp k * -k ≤ exp (k*cos d) * ((k*sin d)^2 - k*cos d) from
      (mul_le_mul_of_nonpos_right h1 (neg_nonpos.mpr hk.le)).trans
        (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))
  have ex : ∃ a ∈ Icc 0 (π-d), curvature k a ≤ curvature k (a+d) ∧
      (a+d = π ∨ curvature k a = curvature k (a+d)) := by
    rcases le_total (curvature k (π-d)) (curvature k π) with e | e
    · exact ⟨π-d, ⟨by linarith, le_rfl⟩, by simpa, Or.inl (by ring)⟩
    let f := fun x => curvature k x - curvature k (x+d)
    have hf : Continuous f := by unfold f curvature; fun_prop
    have hz : 0 ∈ Icc (f 0) (f (π-d)) := by
      simp only [f, zero_add, sub_add_cancel, mem_Icc]; constructor <;> linarith
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by linarith : 0 ≤ π-d) hf.continuousOn hz
    have h := sub_eq_zero.mp he
    exact ⟨a,ha,h.le,Or.inr h⟩
  obtain ⟨a,ha,he,hr⟩ := ex
  have hb : a+d ≤ π := by linarith [ha.2]
  refine ⟨a,ha,curvature k a,?_,?_,?_⟩
  · intro x hx
    by_contra! h
    exact he.not_gt (single_peak hk hx.1.le hx.2 (by linarith) hb h.le)
  · intro x hx
    by_contra! h
    linarith [single_peak hk ha.1 hx.1 hx.2 hb h.le]
  · intro x hx
    rcases hr with h | h
    · linarith [hx.1,hx.2]
    · linarith [single_peak hk ha.1 (by linarith : a < a+d) hx.1 hx.2.le h.ge]


private def excess (k l t : ℝ) := max 0 (curvature k t - l)

private def prim (k l x : ℝ) := ∫ t in (0:ℝ)..x, excess k l t

private theorem primD (k l t : ℝ) : HasDerivAt (prim k l) (excess k l t) t := by
  have hc : Continuous (excess k l) := by unfold excess curvature; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem increasing (k l : ℝ) : Monotone (prim k l) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨t,_,e⟩ := secant (primD k l) h
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr h.le))

private theorem sec_diff (k l : ℝ) {x y : ℝ} (h : x < y) :
    ∃ t ∈ Ioo x y,
      prim k l y - prim k l x - (repulsion k x - repulsion k y - l*(y-x)) =
      (excess k l t - (curvature k t - l)) * (y-x) := by
  have he (t) := (primD k l t).fun_sub ((forceD k t).fun_sub ((hasDerivAt_id' t).const_mul l))
  obtain ⟨t,ht,e⟩ := secant he h
  refine ⟨t,ht,?_⟩
  unfold repulsion
  linarith

private theorem flat (k l : ℝ) {x y : ℝ} (h : x ≤ y)
    (hf : ∀ t ∈ Ioo x y, curvature k t ≤ l) : prim k l y = prim k l x := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  obtain ⟨t,ht,e⟩ := secant (primD k l) h
  rw [excess, max_eq_left (sub_nonpos.mpr (hf t ht)), zero_mul] at e
  exact sub_eq_zero.mp e

private theorem reflect (k l : ℝ) :
    prim k l (2*π) - prim k l 0 = 2 * (prim k l π - prim k l 0) := by
  have he (t : ℝ) : HasDerivAt (fun z => prim k l z + prim k l (2*π-z)) 0 t := by
    have h := (primD k l t).fun_add
      ((primD k l (2*π-t)).comp t ((hasDerivAt_id' t).const_sub (2*π)))
    have e : excess k l (2*π-t) = excess k l t := by
      unfold excess curvature
      rw [cos_two_pi_sub, sin_two_pi_sub, mul_neg, neg_sq]
    rw [e] at h
    simpa [Function.comp_def] using h
  obtain ⟨t,_,e⟩ := secant (d := fun _ => 0) he pi_pos
  rw [show 2*π-π = π by ring, sub_zero] at e
  linarith

private theorem pack {n : ℕ} (k l s : ℝ) (hs : 0 < s) (S : Finset (Fin n))
    (q : Fin n → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ i ∈ S, s ≤ q i ∧ q i ≤ u)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i ≤ q j-s ∨ q j ≤ q i-s) :
    (∑ j ∈ S, (prim k l (q j) - prim k l (q j-s))) ≤ prim k l u - prim k l 0 := by
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [Finset.sum_empty]; exact sub_nonneg.mpr (increasing k l hu)
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S q hS
    have ht : ∀ i ∈ S.erase j, s ≤ q i ∧ q i ≤ q j-s := by
      intro i hi
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
      refine ⟨(h i hi).1,?_⟩
      rcases dis i hi j hj hne with he | he
      · exact he
      · linarith [hmax i hi]
    have e := ih (S.erase j) (Finset.erase_ssubset hj) (q j-s) (sub_nonneg.mpr (h j hj).1)
      ht (fun i hi b hb => dis i (Finset.mem_of_mem_erase hi) b (Finset.mem_of_mem_erase hb))
    rw [← Finset.add_sum_erase _ _ hj]
    linarith [increasing k l (h j hj).2]

theorem rearrangement {n : ℕ} {k s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hw : Windows n k s) (d : ℝ) (hd : 0 < d) (hu : d < π)
    (hlen : ((n-2:ℕ):ℝ)*s = 2*d) :
    ∃ a ∈ Icc 0 (π-d), repulsion k s ≤ repulsion k a - repulsion k (a+d) := by
  obtain ⟨a,ha,l,hl,hm,hr⟩ := top_interval hk hd hu
  obtain ⟨S,q,hc,hq,dis,hforce⟩ := hw
  have hb := pack k l s hs S q (2*π) (by positivity) (by
    intro j hj
    obtain ⟨h1,h2⟩ := hq j hj
    constructor <;> linarith) dis
  have e : (∑ j ∈ S, (repulsion k (q j-s) - repulsion k (q j) - l*s)) ≤
      ∑ j ∈ S, (prim k l (q j) - prim k l (q j-s)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨t,_,he⟩ := sec_diff k l (show q j-s < q j by linarith)
    have hp := mul_nonneg (sub_nonneg.mpr (show curvature k t - l ≤ excess k l t from
      le_max_right _ _)) hs.le
    rw [sub_sub_cancel] at he
    linarith
  rw [Finset.sum_sub_distrib, ← hforce, Finset.sum_const, nsmul_eq_mul, hc] at e
  have e1 := flat k l ha.1 hl
  have e2 := flat k l (show a+d ≤ π by linarith [ha.2]) hr
  obtain ⟨t,ht,he⟩ := sec_diff k l (show a < a+d by linarith)
  rw [excess, max_eq_right (sub_nonneg.mpr (hm t ht)), sub_self, zero_mul] at he
  refine ⟨a,ha,?_⟩
  linarith [reflect k l, congrArg (fun z : ℝ => z*l) hlen]

#print axioms single_peak
#print axioms top_interval
#print axioms rearrangement

/-- The kernel inequality (W_n) of doc-7jg. No configuration appears in it. -/
def WindowTest (n : ℕ) (k t : ℝ) :=
  ∀ s : ℝ, 0 < s → s < min t (2*π/n) →
    ∀ a ∈ Icc 0 (π - ((n:ℝ)-2)*s/2),
      repulsion k a - repulsion k (a + ((n:ℝ)-2)*s/2) < repulsion k s

theorem unique_inflection {k x y : ℝ} (hk : 0 < k)
    (hx : x ∈ Ioo 0 (π/2)) (hy : y ∈ Ioo 0 (π/2))
    (ex : k*sin x^2 = cos x) (ey : k*sin y^2 = cos y) : x = y := by
  have h (a b : ℝ) (ha : a ∈ Ioo 0 (π/2)) (hb : b ∈ Ioo 0 (π/2))
      (ea : k*sin a^2 = cos a) (eb : k*sin b^2 = cos b) (hab : a < b) : False := by
    have h1 := cos_lt_cos_of_nonneg_of_le_pi ha.1.le (by linarith [hb.1,hb.2]) hab
    have h2 := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hb.1,hb.2], hb.2⟩)
    rw [Real.sin_sq] at ea eb
    nlinarith [mul_pos hk (show 0 < cos a^2 - cos b^2 by nlinarith)]
  exact le_antisymm (le_of_not_gt (h y x hy hx ey ex)) (le_of_not_gt (h x y hx hy ex ey))

theorem p3_of_windows {n : ℕ} (hn : 3 ≤ n) {k t : ℝ} (hk : 0 < k)
    (ht : t ∈ Ioo 0 (π/2)) (he : k*sin t^2 = cos t)
    (hw : WindowTest n k t) : P3 n k := by
  intro x hc hd
  by_contra hi
  obtain ⟨u,hu,heu,s,hs,hl,h⟩ := short_windows (by omega : 2 ≤ n) hk hc hd hi
  obtain rfl := unique_inflection hk hu ht heu he
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h1 := (lt_min_iff.mp hl).2
  unfold step at h1
  have h2 := (lt_div_iff₀ (by linarith : (0:ℝ) < n)).mp h1
  let d := ((n:ℝ)-2)*s/2
  have hp : 0 < d := by unfold d; exact half_pos (mul_pos (sub_pos.mpr hn') hs)
  have hb : d < π := by unfold d; linarith
  have len : ((n-2:ℕ):ℝ)*s = 2*d := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    unfold d
    push_cast
    ring
  obtain ⟨a,ha,hf⟩ := rearrangement hk hs h d hp hb len
  exact (hw s hs hl a ha).not_ge hf

theorem five_of_windows {k t : ℝ} (hk : log (3/2)/2 ≤ k) (ht : t ∈ Ioo 0 (π/2))
    (he : k*sin t^2 = cos t) (hw : WindowTest 5 k t) : P2 5 k := by
  have hp : 0 < k := by linarith [log_pos (by norm_num : (1:ℝ) < 3/2)]
  exact p2_of_p3_and_c (p3_of_windows (by decide) hp ht he hw) (c_five hk)

theorem six_of_windows {k t : ℝ} (hk : 2/5 ≤ k) (ht : t ∈ Ioo 0 (π/2))
    (he : k*sin t^2 = cos t) (hw : WindowTest 6 k t) : P2 6 k :=
  p2_of_p3_and_c (p3_of_windows (by decide) (by linarith) ht he hw) (c_six hk)

/-- Nonvacuity of the general reduction via the proven four-point inequality. -/
theorem four_windows {k t : ℝ} (hk : 0 < k) (ht : t ∈ Ioo 0 (π/2))
    (he : k*sin t^2 = cos t) : WindowTest 4 k t := by
  intro s hs hl a ha
  have h := (lt_min_iff.mp hl).1
  have ct := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,ht.2],ht.2⟩)
  have cs := cos_lt_cos_of_nonneg_of_le_pi hs.le (by linarith [ht.1,ht.2]) h
  have hb : k*sin s^2 ≤ cos s := by
    rw [Real.sin_sq] at he ⊢
    nlinarith [mul_pos hk (show 0 < cos s^2 - cos t^2 by nlinarith)]
  have eq : ((↑(4:ℕ):ℝ)-2)*s/2 = s := by push_cast; ring
  rw [eq] at ha ⊢
  exact window_lt hk hs (h.trans ht.2) hb ha.1 (by linarith [ha.2])

#print axioms unique_inflection
#print axioms p3_of_windows
#print axioms five_of_windows
#print axioms six_of_windows
#print axioms four_windows
end Minilab.Conjectures.VonMisesCircle.Separation
