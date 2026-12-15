import conjectures.bench_plain_1.g_bdcbaf0c_von_mises_modes

/-! doc-ebz, Part (b), for the actual Hessian at every regular lift. -/
noncomputable section
namespace Minilab.Conjectures.VonMisesCircle.Spectral
variable {n : ℕ} [NeZero n]

def power (p : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (r : Fin n) :=
  coeff v (co r.val ∘ p.symm) ^ 2 + coeff v (si r.val ∘ p.symm) ^ 2

omit [NeZero n] in
private theorem transfer (k : ℝ) (x v w : Fin n → ℝ) (a : ℝ)
    (he : ∀ i, H k x w i = a * w i) :
    coeff (H k x v) w = a * coeff v w := by
  unfold coeff
  simp_rw [mul_comm (H k x v _) _, symmetric k x v w, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem spectral_form {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k : ℝ) (v : Fin n → ℝ) :
    n * fderiv ℝ (fderiv ℝ (energy n k)) x v v =
      ∑ r : Fin n, eigen n k r.val * power p v r := by
  let C := fun r : Fin n => co r.val ∘ p.symm
  let S := fun r : Fin n => si r.val ∘ p.symm
  have inv (i : Fin n) : (n:ℝ) * v i = ∑ r : Fin n,
      (C r i * coeff v (C r) + S r i * coeff v (S r)) := by
    simpa [C,S] using (inversion p v (p.symm i)).symm
  rw [← pairing, Finset.mul_sum]
  simp_rw [← mul_assoc, inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hc : ∀ i, H k x (C r) i = eigen n k r.val * C r i := by
    intro i
    simpa [C] using (fourier_pair hx k r.val (p.symm i)).1
  have hs : ∀ i, H k x (S r) i = eigen n k r.val * S r i := by
    intro i
    simpa [S] using (fourier_pair hx k r.val (p.symm i)).2
  calc
    _ = coeff (H k x v) (C r) * coeff v (C r) + coeff (H k x v) (S r) * coeff v (S r) := by
      conv_rhs => unfold coeff
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold coeff
      ring
    _ = _ := by
      rw [transfer _ _ _ _ _ hc, transfer _ _ _ _ _ hs]
      unfold C S power
      ring

theorem eigen_pos (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) (r : Fin n) (hr : r ≠ 0) :
    0 < eigen n k r.val := by
  have h : 0 < n := by omega
  have hr' : r.val ≠ 0 := by simpa using hr
  exact mul_pos (by positivity)
    (modeSum_sub_modeSum_zero_pos_all n k hk hn r.val (by omega) (by omega))

private theorem some_power (p : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (hv : ¬ ∃ c, ∀ i, v i = c) : ∃ r : Fin n, r ≠ 0 ∧ 0 < power p v r := by
  by_contra! h
  apply hv
  refine ⟨coeff v (co 0 ∘ p.symm) / n, ?_⟩
  intro j
  obtain ⟨i,rfl⟩ := p.surjective j
  have e := inversion p v i
  rw [Finset.sum_eq_single (0 : Fin n)] at e
  · apply (eq_div_iff (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)).mpr
    simpa [co, si, mul_comm, eq_comm] using e.symm
  · intro r _ hr
    have hp := h r hr
    unfold power at hp
    have h1 : coeff v (co r.val ∘ p.symm) = 0 := by nlinarith [sq_nonneg (coeff v (si r.val ∘ p.symm))]
    have h2 : coeff v (si r.val ∘ p.symm) = 0 := by nlinarith [sq_nonneg (coeff v (co r.val ∘ p.symm))]
    rw [h1,h2]
    ring
  · simp

theorem strict_nonconstant (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) {x : Fin n → ℝ}
    (hx : IsEquispacedRotation n x) (v : Fin n → ℝ) (hv : ¬ ∃ c, ∀ i, v i = c) :
    0 < fderiv ℝ (fderiv ℝ (energy n k)) x v v := by
  obtain ⟨p,hp⟩ := (regular_iff _).mp hx
  obtain ⟨r,hr,hv'⟩ := some_power p v hv
  have hn' : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply pos_of_mul_pos_right _ hn'.le
  rw [spectral_form hp]
  apply Finset.sum_pos'
  · intro s _
    by_cases h : s = 0
    · simp [h, eigen]
    exact mul_nonneg (eigen_pos hn hk s h).le (by unfold power; positivity)
  · exact ⟨r, Finset.mem_univ _, mul_pos (eigen_pos hn hk r hr) hv'⟩

theorem kernel (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) {x : Fin n → ℝ}
    (hx : IsEquispacedRotation n x) (v : Fin n → ℝ) :
    H k x v = 0 ↔ ∃ c, ∀ i, v i = c := by
  constructor
  · intro h
    by_contra hv
    have e := strict_nonconstant hn hk hx v hv
    rw [← pairing, h] at e
    simp at e
  · rintro ⟨c,h⟩
    rw [show v = fun _ => c from funext h, rotation]

theorem part_b_hessian {N : ℕ} (hn : 2 ≤ N) {k : ℝ} (hk : 0 < k)
    {x : Fin N → ℝ} (hx : IsEquispacedRotation N x) (v : Fin N → ℝ)
    (hz : ∑ i, v i = 0) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (energy N k)) x v v := by
  let : NeZero N := ⟨by omega⟩
  apply strict_nonconstant hn hk hx
  rintro ⟨c,h⟩
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [h, hp] at hz
  exact hv (funext fun i => (h i).trans hz)

#print axioms spectral_form
#print axioms eigen_pos
#print axioms strict_nonconstant
#print axioms kernel
#print axioms part_b_hessian

/-- Every real eigenvalue is attained by a cosine mode and there are no others. -/
theorem spectrum {x : Fin n → ℝ} {p : Equiv.Perm (Fin n)} (hx : Regular x p)
    (k a : ℝ) :
    (∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, H k x v i = a * v i) ↔
    ∃ r : Fin n, a = eigen n k r.val := by
  constructor
  · rintro ⟨v,hv,h⟩
    by_contra! ha
    have orth (w : Fin n → ℝ) (r : Fin n) (hw : ∀ i, H k x w i = eigen n k r.val * w i) :
        coeff v w = 0 := by
      have e := transfer k x v w _ hw
      have e' : coeff (H k x v) w = a * coeff v w := by
        simp only [coeff, h, Finset.mul_sum, mul_assoc]
      exact (mul_eq_zero.mp (show (a - eigen n k r.val) * coeff v w = 0 by
        rw [sub_mul, ← e', e, sub_self])).resolve_left (sub_ne_zero.mpr (ha r))
    apply hv
    funext j
    obtain ⟨i,rfl⟩ := p.surjective j
    have e := inversion p v i
    have he (r : Fin n) :
        co r.val i * coeff v (co r.val ∘ p.symm) + si r.val i * coeff v (si r.val ∘ p.symm) = 0 := by
      rw [orth _ r (fun j => by simpa using (fourier_pair hx k r.val (p.symm j)).1),
        orth _ r (fun j => by simpa using (fourier_pair hx k r.val (p.symm j)).2)]
      ring
    rw [Finset.sum_eq_zero (fun r _ => he r)] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast NeZero.ne n)
  · rintro ⟨r,rfl⟩
    refine ⟨co r.val ∘ p.symm, ?_, fun j => by
      simpa using (fourier_pair hx k r.val (p.symm j)).1⟩
    intro h
    have e := congrFun h (p 0)
    simp [co,angle] at e

theorem canonical_regular (n : ℕ) : IsEquispacedRotation n angle :=
  ⟨Equiv.refl _, 0, fun _ => 0, fun i => by simp [angle]⟩

#print axioms spectrum
#print axioms canonical_regular
end Minilab.Conjectures.VonMisesCircle.Spectral
