import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_sevenpowers

/-! Phase-sensitive finite form for seven labels, by rational squares and summation by parts. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Minilab.Conjectures.VonMisesCircle.Heptagon
open Pentagon Variation

variable {z : Labels → ℂ}

def budget (a b c d e f : ℝ) : ℝ :=
  3/2*a^2 + b^2 + 3/5*c^2 + d^2/8 + e^2/48 + f^2/480

set_option maxHeartbeats 2000000 in
theorem absorb (a b c d e f : ℝ) :
    let S := 3*a+2*b+c
    (a^2+b^2+c^2)/20 + 14/720*(a*f+b*e+c*d) +
      32/1000*S^2 + 27/1000*(a+b+c+d+e)*S ≤ budget a b c d e f := by
  dsimp [budget]
  linarith only [
    sq_nonneg (19458*a + (-4671)*b + (-2700)*c + (-729)*d + (-729)*e + (-175)*f),
    sq_nonneg (27463239*b + (-5468022)*c + (-1429083)*d + (-1807433)*e + (-90825)*f),
    sq_nonneg (971562096*c + (-79431465)*d + (-62324074)*e + (-3984897)*f),
    sq_nonneg (82974811137*d + (-4374357622)*e + (-443482599)*f),
    sq_nonneg (7586608037363*e + (-358961602188)*f),
    sq_nonneg (191311858499869*f)]

-- The two coefficients with indices l and m-l sum to 14.
-- Keeping their relative phases is important in the last two rows.
set_option maxHeartbeats 2000000 in
private theorem matrix (a b c d e f : ℝ) :
    0 ≤ (9/2*a^2)/1 +
      (4*b^2 + 7*a*b)/1 +
      (14/5*c^2 + 7*a*c + 7*b*c)/2 +
      (9/4*d^2 + 7*a*d + 7*b*d + 7*c*d)/6 +
      (3/2*e^2 + 9*a*e + 7*b*e + 7*c*e + 5*d*e)/24 +
      (3/4*f^2 + 10*a*f + 9*b*f + 7*c*f + 5*d*f + 4*e*f)/120 := by
  linarith only [
    sq_nonneg (216*a + 168*b + 84*c + 28*d + 9*e + 2*f),
    sq_nonneg (2760*b + 840*c + 280*d + 11*f),
    sq_nonneg (6636*c + 3500*d + 805*e + 126*f),
    sq_nonneg (6770*d + 2355*e + 506*f),
    sq_nonneg (30650*e + 10189*f),
    sq_nonneg (131339*f)]

set_option maxHeartbeats 3000000 in
private theorem weighted (a b c d e f u v w x y t : ℝ)
    (h1 : v ≤ u) (h2 : 2*w ≤ v) (h3 : 3*x ≤ w)
    (h4 : 4*y ≤ x) (h5 : 5*t ≤ y) (ht : 0 ≤ t) :
    0 ≤ u*(9/2*a^2) +
      v*(4*b^2 + 7*a*b) +
      w*(14/5*c^2 + 7*a*c + 7*b*c) +
      x*(9/4*d^2 + 7*a*d + 7*b*d + 7*c*d) +
      y*(3/2*e^2 + 9*a*e + 7*b*e + 7*c*e + 5*d*e) +
      t*(3/4*f^2 + 10*a*f + 9*b*f + 7*c*f + 5*d*f + 4*e*f) := by
  have p0 := mul_nonneg (sub_nonneg.mpr h1) (matrix a 0 0 0 0 0)
  have p1 := mul_nonneg (sub_nonneg.mpr h2) (matrix a b 0 0 0 0)
  have p2 := mul_nonneg (sub_nonneg.mpr h3) (matrix a b c 0 0 0)
  have p3 := mul_nonneg (sub_nonneg.mpr h4) (matrix a b c d 0 0)
  have p4 := mul_nonneg (sub_nonneg.mpr h5) (matrix a b c d e 0)
  have p5 := mul_nonneg (ht) (matrix a b c d e f)
  linarith only [p0,p1,p2,p3,p4,p5]

private def dot (a b : ℂ) := (a * conj b).re

set_option maxHeartbeats 2000000 in
private theorem complex_form (a b c d e f : ℂ) (u v w x y t : ℝ)
    (h1 : v ≤ u) (h2 : 2*w ≤ v) (h3 : 3*x ≤ w)
    (h4 : 4*y ≤ x) (h5 : 5*t ≤ y) (ht : 0 ≤ t) :
    0 ≤ u*(9/2*‖a‖^2) +
      v*(4*‖b‖^2 + 7*dot a b) +
      w*(14/5*‖c‖^2 + 7*dot a c + 7*dot b c) +
      x*(9/4*‖d‖^2 + 7*dot a d + 7*dot b d + 7*dot c d) +
      y*(3/2*‖e‖^2 + 9*dot a e + 7*dot b e + 7*dot c e + 5*dot d e) +
      t*(3/4*‖f‖^2 + 10*dot a f + 9*dot b f + 7*dot c f + 5*dot d f + 4*dot e f) := by
  have hr := weighted a.re b.re c.re d.re e.re f.re u v w x y t h1 h2 h3 h4 h5 ht
  have hi := weighted a.im b.im c.im d.im e.im f.im u v w x y t h1 h2 h3 h4 h5 ht
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith only [hr,hi]

private def row (z : Labels → ℂ) (j : Labels) (m : ℕ) := z j ^ m * conj (P z m)

private theorem row_norm (hz : ∀ i, ‖z i‖ = 1) (j : Labels) (m : ℕ) :
    ‖row z j m‖ = ‖P z m‖ := by simp [row,norm_pow,hz]

private theorem dots (hz : ∀ i, ‖z i‖ = 1) (l m : ℕ) (hl : l ≤ m) :
    ∑ j, dot (row z j l) (row z j m) = triple z m l := by
  have h (j) : dot (row z j l) (row z j m) =
      (P z l * z j ^ (m-l) * conj (P z m)).re := by
    have he : z j ^ m * conj (z j ^ l) = z j ^ (m-l) := by
      rw [show z j ^ m = z j ^ (m-l) * z j ^ l by rw [← pow_add,Nat.sub_add_cancel hl],
        mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz]
      simp
    rw [dot, ← Complex.conj_re (row z j l * conj (row z j m)), row, row,
      map_mul,starRingEnd_self_apply, map_mul,starRingEnd_self_apply, ← he]
    congr 1
    ring
  simp_rw [h]
  rw [← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

private theorem swap (z : Labels → ℂ) (m l : ℕ) (h : l ≤ m) :
    triple z m (m-l) = triple z m l := by
  rw [triple,Nat.sub_sub_self h,mul_comm (P z (m-l))]
  rfl

private theorem head (z : Labels → ℂ) (m : ℕ) : triple z m 0 = 7 * ‖P z m‖^2 := by
  have he : P z 0 = 7 := by simp [P]
  rw [triple, he, Nat.sub_zero, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (7:ℂ) = (↑(7:ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

def reserve (z : Labels → ℂ) :=
  budget ‖P z 1‖ ‖P z 2‖ ‖P z 3‖ ‖P z 4‖ ‖P z 5‖ ‖P z 6‖

set_option maxHeartbeats 4000000 in
theorem finite (hz : ∀ i, ‖z i‖ = 1) (u v w x y t r : ℝ)
    (h1 : v ≤ u) (h2 : 2*w ≤ v) (h3 : 3*x ≤ w)
    (h4 : 4*y ≤ x) (h5 : 5*t ≤ y) (h6 : 6*r ≤ t) (hr : 0 ≤ r) :
    720*r*reserve z ≤
      u*D z 1 + v*D z 2 + w*D z 3 + x*D z 4 + y*D z 5 + t*D z 6 := by
  have ht : 0 ≤ t := by linarith
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    complex_form (row z j 1) (row z j 2) (row z j 3) (row z j 4) (row z j 5)
      (row z j 6) u v w x y t h1 h2 h3 h4 h5 ht)
  simp only [row_norm hz, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [dots hz 1 2 (by decide)] at h
  rw [dots hz 1 3 (by decide), dots hz 2 3 (by decide)] at h
  rw [dots hz 1 4 (by decide), dots hz 2 4 (by decide), dots hz 3 4 (by decide)] at h
  rw [dots hz 1 5 (by decide), dots hz 2 5 (by decide), dots hz 3 5 (by decide), dots hz 4 5 (by decide)] at h
  rw [dots hz 1 6 (by decide), dots hz 2 6 (by decide), dots hz 3 6 (by decide), dots hz 4 6 (by decide), dots hz 5 6 (by decide)] at h
  simp only [Finset.sum_const, Finset.card_univ, Labels, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  norm_num [reserve,budget,D,Finset.sum_range_succ,head]
  have b1 := mul_le_mul_of_nonneg_right (show 720*r ≤ u by linarith) (sq_nonneg ‖P z 1‖)
  have b2 := mul_le_mul_of_nonneg_right (show 720*r ≤ v by linarith) (sq_nonneg ‖P z 2‖)
  have b3 := mul_le_mul_of_nonneg_right (show 360*r ≤ w by linarith) (sq_nonneg ‖P z 3‖)
  have b4 := mul_le_mul_of_nonneg_right (show 120*r ≤ x by linarith) (sq_nonneg ‖P z 4‖)
  have b5 := mul_le_mul_of_nonneg_right (show 30*r ≤ y by linarith) (sq_nonneg ‖P z 5‖)
  have b6 := mul_le_mul_of_nonneg_right (show 6*r ≤ t by linarith) (sq_nonneg ‖P z 6‖)
  have s51 : triple z 5 4 = triple z 5 1 := swap z 5 1 (by decide)
  have s52 : triple z 5 3 = triple z 5 2 := swap z 5 2 (by decide)
  have s61 : triple z 6 5 = triple z 6 1 := swap z 6 1 (by decide)
  have s62 : triple z 6 4 = triple z 6 2 := swap z 6 2 (by decide)
  rw [s51,s52,s61,s62] at h ⊢
  linarith only [h,b1,b2,b3,b4,b5,b6]

#print axioms absorb
#print axioms finite
end Minilab.Conjectures.VonMisesCircle.Heptagon
