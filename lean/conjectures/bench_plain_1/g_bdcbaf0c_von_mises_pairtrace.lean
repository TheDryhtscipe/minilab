import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_harmonics
import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_cyclic

/-! Symmetric pair test. At equal sites it evaluates the actual split curvature.
No lower bound on angular separation is used. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Pentagon
open Variation

abbrev Labels := Fin 5
def points (x : Labels → ℝ) (i : Labels) := Complex.exp (x i * Complex.I)
def P (z : Labels → ℂ) (m : ℕ) := ∑ i, z i ^ m
def triple (z : Labels → ℂ) (m l : ℕ) :=
  (P z l * P z (m-l) * conj (P z m)).re
def D (z : Labels → ℂ) (m : ℕ) :=
  (∑ l ∈ Finset.range m, triple z m l) - (m:ℝ) * ‖P z m‖^2

theorem unit (x : Labels → ℝ) (i : Labels) : ‖points x i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem same (x : Labels → ℝ) (i j : Labels) :
    points x i = points x j ↔ SameSite (x i) (x j) := by
  rw [points, points, Complex.exp_eq_exp_iff_exists_int, SameSite]
  refine exists_congr fun m => ?_
  constructor
  · intro h
    simpa using congrArg Complex.im h
  · intro h
    rw [h]
    push_cast
    ring

private theorem phase (x : Labels → ℝ) (i j : Labels) (m : ℕ) :
    (points x i)^m * conj ((points x j)^m) =
      Complex.exp ((↑((m:ℝ) * (x i-x j)) : ℂ) * Complex.I) := by
  unfold points
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private def row (z : Labels → ℂ) (i : Labels) (m : ℕ) := z i ^ m * conj (P z m)

private theorem row_series (k : ℝ) (x : Labels → ℝ) (hc : Critical k x) (i : Labels) :
    HasSum (fun m : ℕ => weight k m * (row (points x) i m).im) 0 ∧
    HasSum (fun m : ℕ => weight k m * (m * (row (points x) i m).re))
      (-deriv (deriv (potential k x)) (x i)) := by
  have e (m : ℕ) : row (points x) i m =
      ∑ j, Complex.exp ((↑((m:ℝ) * (x i-x j)) : ℂ) * Complex.I) := by
    unfold row P
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => phase x i j m
  constructor
  · have h := hasSum_sum (s := Finset.univ) (fun j _ => force_series k (x i-x j))
    rw [Finset.sum_neg_distrib, Cyclic.rows hc i, neg_zero] at h
    simpa only [e, Complex.im_sum, Complex.exp_ofReal_mul_I_im, Finset.mul_sum] using h
  · have h := hasSum_sum (s := Finset.univ) (fun j _ => bend_series k (x i-x j))
    simpa only [e, Complex.re_sum, Complex.exp_ofReal_mul_I_re, Finset.mul_sum,
      Finset.sum_neg_distrib, potentialD2] using h

private def Z (u v : ℂ) (m : ℕ) := ∑ l ∈ Finset.range m, u^l * v^(m-l)

private theorem diag (u : ℂ) (m : ℕ) : Z u u m = m * u^m := by
  have e (l) (hl : l ∈ Finset.range m) : u^l * u^(m-l) = u^m := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hl).le]
  rw [Z, Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem geo (u v : ℂ) (m : ℕ) : Z u v m * (u-v) = v * (u^m-v^m) := by
  rw [← geom_sum₂_mul, ← mul_assoc, Finset.mul_sum, Z]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := Finset.mem_range.mp hl
  rw [show m-l = m-1-l+1 by omega, pow_succ]
  ring

private theorem skew {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u ≠ v) :
    ((u+v)/(u-v)).re = 0 := by
  have eu : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have ev : v * conj v = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  have e : conj ((u+v)/(u-v)) = -((u+v)/(u-v)) := by
    rw [map_div₀, map_add, map_sub, ← neg_div]
    apply (div_eq_div_iff (sub_ne_zero.mpr (fun he => h (by simpa using congrArg conj he)))
      (sub_ne_zero.mpr h)).mpr
    linear_combination 2 * eu - 2 * ev
  have hr := congrArg Complex.re e
  rw [Complex.conj_re, Complex.neg_re] at hr
  linarith

private def pair (z : Labels → ℂ) (i j : Labels) (m : ℕ) :=
  if i = j then 0 else
    ((Z (z i) (z j) m + Z (z j) (z i) m) * conj (P z m)).re / 2

private theorem pair_sum (z : Labels → ℂ) (m : ℕ) :
    ∑ i, ∑ j, pair z i j m = D z m := by
  let f := fun i j => (Z (z i) (z j) m * conj (P z m)).re
  have e (i j) : pair z i j m = (f i j + f j i)/2 - if i = j then f i j else 0 := by
    unfold pair f
    rw [add_mul, Complex.add_re]
    split
    · subst j; ring
    · ring
  have sum : (∑ i, ∑ j, f i j) = ∑ l ∈ Finset.range m, triple z m l := by
    simp only [f, ← Complex.re_sum, ← Finset.sum_mul]
    unfold triple
    rw [← Complex.re_sum, ← Finset.sum_mul]
    have ez : (∑ i, ∑ j, Z (z i) (z j) m) =
        ∑ l ∈ Finset.range m, P z l * P z (m-l) := by
      unfold Z P
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [ez]
  have sub : (∑ i, f i i) = (m:ℝ) * ‖P z m‖^2 := by
    simp only [f, diag, ← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    change ((m:ℂ) * P z m * conj (P z m)).re = _
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero]
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm (f := fun i j => f j i), sum, sub, D]
  ring


/-- The only second-order tests needed are splits of coincident pairs. -/
def StablePairs (k : ℝ) (x : Labels → ℝ) :=
  Critical k x ∧ ∀ i j, i ≠ j → SameSite (x i) (x j) →
    0 ≤ deriv (deriv (potential k x)) (x i)

theorem stable_of_second {k : ℝ} {x : Labels → ℝ} (hx : SecondOrder k x) :
    StablePairs k x := by
  refine ⟨hx.1,fun i j hij he => ?_⟩
  have h := hx.2 (split i j)
  rw [collision k x i j hij he] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem pair_test (k : ℝ) (x : Labels → ℝ) (hx : StablePairs k x) (i j : Labels) :
    ∃ r : ℝ, r ≤ 0 ∧ HasSum (fun m => weight k m * pair (points x) i j m) r := by
  by_cases hij : i = j
  · exact ⟨0, le_rfl, by simp [pair, hij]⟩
  obtain ⟨hi,hi'⟩ := row_series k x hx.1 i
  by_cases e : points x i = points x j
  · refine ⟨_, neg_nonpos.mpr (hx.2 i j hij ((same x i j).mp e)), ?_⟩
    apply hi'.congr_fun
    intro m
    rw [pair, ite_eq_right hij, ← e, diag, add_mul, Complex.add_re, mul_assoc]
    unfold row
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    ring
  · let u := points x i
    let v := points x j
    let c := (u+v)/(u-v)
    have cr : c.re = 0 := skew (unit _ _) (unit _ _) e
    have eq (m) : Z u v m + Z v u m = c * (u^m - v^m) := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (show u ≠ v from e))
      have h : c * (u-v) = u+v := div_mul_cancel₀ _ (sub_ne_zero.mpr e)
      linear_combination geo u v m - geo v u m + (v^m-u^m) * h
    refine ⟨0,le_rfl,?_⟩
    have h := (hi.sub (row_series k x hx.1 j).1).mul_left (-c.im/2)
    rw [sub_self,mul_zero] at h
    apply h.congr_fun
    intro m
    rw [pair, ite_eq_right hij, eq, mul_assoc, sub_mul, Complex.mul_re c,
      cr, Complex.sub_im]
    unfold row u v
    ring

theorem trace_nonpos {k : ℝ} {x : Labels → ℝ} (hx : StablePairs k x) :
    ∃ r : ℝ, r ≤ 0 ∧ HasSum (fun m => weight k m * D (points x) m) r := by
  choose r hr hs using pair_test k x hx
  refine ⟨∑ i, ∑ j, r i j, Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => hr i j)), ?_⟩
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => hs i j))
  simpa only [← Finset.mul_sum, pair_sum] using h

#print axioms unit
#print axioms same
#print axioms stable_of_second
#print axioms trace_nonpos
end Minilab.Conjectures.VonMisesCircle.Pentagon
