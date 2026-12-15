import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_operator

/-! doc-uvx and doc-ebz. Real and imaginary parts of the discrete Fourier modes. -/
noncomputable section
open Real
namespace Minilab.Conjectures.VonMisesCircle.Spectral
open Variation
variable {n : ℕ} [NeZero n]

def co (r : ℕ) (i : Fin n) := cos (r * angle i)
def si (r : ℕ) (i : Fin n) := sin (r * angle i)
def eigen (n : ℕ) (k : ℝ) (r : ℕ) := 2 / (n:ℝ) * (modeSum n k r - modeSum n k 0)

private theorem shift (r : ℕ) (i j : Fin n) :
    co r (i-j) = co r i * co r j + si r i * si r j ∧
    si r (i-j) = si r i * co r j - co r i * si r j := by
  obtain ⟨m,h⟩ := wrap i j
  have e : (r:ℝ)*angle (i-j) = r*angle i - r*angle j + (↑((r:ℤ)*m) : ℝ) * (2*π) := by
    rw [h]
    push_cast
    ring
  unfold co si
  rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_sub, sin_sub]
  exact ⟨rfl,rfl⟩

theorem sine_cancel (k : ℝ) (r : ℕ) :
    ∑ j : Fin n, curvature k (angle j) * si r j = 0 := by
  let f := fun j : Fin n => curvature k (angle j) * si r j
  have h (j : Fin n) : f (-j) = -f j := by
    have es := (shift r 0 j).2
    have ec := (shift 1 0 j).1
    have ed := (shift 1 0 j).2
    simp only [zero_sub, show angle (0:Fin n) = 0 by simp [angle], co, si,
      mul_zero, cos_zero, sin_zero, Nat.cast_one, one_mul, zero_mul, add_zero] at es ec ed
    unfold f curvature si
    rw [es, ec, ed]
    ring
  have eq : ∑ j, f (-j) = ∑ j, f j := Equiv.sum_comp (Equiv.neg _) f
  simp_rw [h, Finset.sum_neg_distrib] at eq
  change ∑ j, f j = 0
  linarith

theorem normalization (k : ℝ) (r : ℕ) :
    2 / (n:ℝ)^2 * ∑ j : Fin n, curvature k (angle j) * (1 - co r j) = eigen n k r := by
  have hn := NeZero.pos n
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eigen, modeSum_eq n hn, modeSum_eq n hn, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_range, ← mul_assoc, show (2:ℝ)/n*(1/n) = 2/(n:ℝ)^2 by field_simp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [co, angle, curvature, psi_two, Nat.cast_zero, zero_mul, cos_zero]
  ring

private theorem eval_mode {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k : ℝ) (r : ℕ) (v : Fin n → ℝ) (i : Fin n) (a b : ℝ)
    (hi : v (p i) = a) (hj : ∀ j, v (p (i-j)) = a * co r j + b * si r j) :
    H k x v (p i) = eigen n k r * a := by
  rw [circulant hx, ← normalization, hi]
  have eq (j : Fin n) : curvature k (angle j) * (a - v (p (i-j))) =
      curvature k (angle j) * (1 - co r j) * a -
      curvature k (angle j) * si r j * b := by rw [hj]; ring
  simp_rw [eq, Finset.sum_sub_distrib, ← Finset.sum_mul, sine_cancel, zero_mul, sub_zero]
  ring

theorem fourier_pair {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k : ℝ) (r : ℕ) (i : Fin n) :
    H k x (co r ∘ p.symm) (p i) = eigen n k r * co r i ∧
    H k x (si r ∘ p.symm) (p i) = eigen n k r * si r i := by
  constructor
  · exact eval_mode hx k r _ i _ (si r i) (by simp) (fun j => by simpa using (shift r i j).1)
  · exact eval_mode hx k r _ i _ (-co r i) (by simp) (fun j => by
      simp only [Function.comp_apply, Equiv.symm_apply_apply, (shift r i j).2]; ring)

/-- The complexification is defined coordinatewise from the same real Hessian. -/
def complexH (k : ℝ) (x : Fin n → ℝ) (v : Fin n → ℂ) (i : Fin n) :=
  (H k x (fun j => (v j).re) i : ℂ) + H k x (fun j => (v j).im) i * Complex.I

def wave (p : Equiv.Perm (Fin n)) (r : ℕ) (i : Fin n) :=
  Complex.exp (((r * angle (p.symm i) : ℝ) : ℂ) * Complex.I)

theorem fourier_mode {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k : ℝ) (r : ℕ) : wave p r ≠ 0 ∧
    complexH k x (wave p r) = (eigen n k r : ℂ) • wave p r := by
  constructor
  · intro he
    exact Complex.exp_ne_zero _ (congrFun he 0)
  funext j
  obtain ⟨i,rfl⟩ := p.surjective j
  have h := fourier_pair hx k r i
  have hr : (fun j => (wave p r j).re) = co r ∘ p.symm :=
    funext fun j => Complex.exp_ofReal_mul_I_re _
  have hi : (fun j => (wave p r j).im) = si r ∘ p.symm :=
    funext fun j => Complex.exp_ofReal_mul_I_im _
  rw [complexH, hr, hi, h.1, h.2, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (wave p r (p i))]
  simp only [wave, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Equiv.symm_apply_apply, co, si]
  simp only [Complex.ofReal_mul]
  ring

theorem orthogonal (i j : Fin n) :
    (∑ r : Fin n, (co r.val i * co r.val j + si r.val i * si r.val j)) =
      if i = j then (n:ℝ) else 0 := by
  have h := congrArg Complex.re (root_sum n (NeZero.pos n) ((i.val:ℤ) - j.val))
  have hd : (n:ℤ) ∣ (i.val:ℤ) - j.val ↔ i = j := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp only [Complex.re_sum, hd, apply_ite Complex.re, Complex.natCast_re,
    Complex.zero_re, Finset.sum_range] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold co si
  rw [← cos_sub, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold angle
  push_cast
  ring

def coeff (v w : Fin n → ℝ) := ∑ j, v j * w j

theorem inversion (p : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    (∑ r : Fin n, (co r.val i * coeff v (co r.val ∘ p.symm) +
      si r.val i * coeff v (si r.val ∘ p.symm))) = n * v (p i) := by
  have e (w : Fin n → ℝ) : coeff v (w ∘ p.symm) = ∑ j, v (p j) * w j := by
    unfold coeff
    rw [← Equiv.sum_comp p (fun j => v j * (w ∘ p.symm) j)]
    simp
  simp_rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have he (j : Fin n) : ∑ r : Fin n, (co r.val i * (v (p j) * co r.val j) +
      si r.val i * (v (p j) * si r.val j)) = (if i = j then (n:ℝ) else 0) * v (p j) := by
    rw [← orthogonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp_rw [he]
  simp [ite_mul]

#print axioms sine_cancel
#print axioms normalization
#print axioms fourier_pair
#print axioms fourier_mode
#print axioms orthogonal
#print axioms inversion

open scoped ComplexConjugate

private theorem wave_sum (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    (∑ r : Fin n, wave p r.val i * conj (wave p r.val j)) = if i = j then (n:ℂ) else 0 := by
  let a := p.symm i
  let b := p.symm j
  have hd : (n:ℤ) ∣ (a.val:ℤ) - b.val ↔ i = j := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    have he : a = b ↔ i = j := p.symm.injective.eq_iff
    omega
  have e := root_sum n (NeZero.pos n) ((a.val:ℤ) - b.val)
  simp only [hd, Finset.sum_range] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [wave, wave, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, angle, a, b]
  push_cast
  ring

theorem complex_inversion (p : Equiv.Perm (Fin n)) (v : Fin n → ℂ) (i : Fin n) :
    (∑ r : Fin n, wave p r.val i * ∑ j, conj (wave p r.val j) * v j) = n * v i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, wave_sum]
  simp [ite_mul]

#print axioms complex_inversion
end Minilab.Conjectures.VonMisesCircle.Spectral
