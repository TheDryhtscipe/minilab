import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
Crossed one- and two-tick feedback with a constant first free input.
The reduction counts solutions of local constraints modulo three. The time
is a product of moduli. Storage uses only the individual local periods.
For two varying free inputs, the second part factors the dynamics at low
first-input ticks and evaluates a terminal high interval by a signed sum.
Complexity-class membership, machine encoding and cost estimates are
outside the formal statements.
-/
namespace Crossed
abbrev Bit := ZMod 2
abbrev Tri := ZMod 3

def sign (x : Bit) : Tri := if x = 0 then 1 else -1

lemma sign_add : ∀ x y : Bit, sign (x+y) = sign x * sign y := by decide

lemma sign_sum {I : Type} [Fintype I] (f : I → Bit) :
    sign (∑ i, f i) = ∏ i, sign (f i) := by
  classical
  suffices ∀ s : Finset I, sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, sign_add, ih]

section Machine
variable {V : Type} [AddCommGroup V] [Module Bit V]
abbrev State (V : Type) := V × Bit × Bit × Bit × Bit

/-- Driver, constant bit, older emission, newer emission, their XOR. -/
def seed (x : V) : State V := (x, 1, 0, 0, 0)
def answer (s : State V) := s.2.2.2.2
def old (s : State V) := s.2.2.1
def newBit (s : State V) := s.2.2.2.1

variable (D : V →ₗ[Bit] V) (h : V →ₗ[Bit] Bit)

def A : State V →ₗ[Bit] State V where
  toFun s := (D s.1, s.2.1, newBit s, 0, newBit s)
  map_add' s t := by simp [newBit]
  map_smul' a s := by simp [newBit]

def b (V : Type) [AddCommGroup V] : State V := (0,0,0,1,1)

def u : State V →ₗ[Bit] Bit where
  toFun s := s.2.1 + newBit s
  map_add' s t := by simp only [newBit, Prod.snd_add, Prod.fst_add]; ac_rfl
  map_smul' a s := by simp [newBit, mul_add]

def v : State V →ₗ[Bit] Bit where
  toFun s := s.2.1 + h s.1 + h (D s.1) + old s
  map_add' s t := by simp [old]; ac_rfl
  map_smul' a s := by simp [old, mul_add]

def step (s : State V) : State V := A D s + (u s * v D h s) • b V

theorem crossed : A D (A D (b V)) = 0 ∧ u (b V) = 1 ∧ u (A D (b V)) = 0 ∧
    v D h (b V) = 0 ∧ v D h (A D (b V)) = 1 := by
  simp [A, b, u, v, old, newBit]

def code (a c : Bit) : Tri :=
  if a = 0 then (if c = 0 then 0 else 1) else 2

def emit (a c i j : Bit) : Bit := (1+c) * (1+i+j+a)

/-- On 00,01,10 the second free bit chooses a rotation or a reflection. -/
lemma transition : ∀ a c i j : Bit, a*c = 0 →
    c * emit a c i j = 0 ∧
    sign j * (code c (emit a c i j) + 1) =
      sign i * (code a c + 1) + sign i := by decide

theorem run (x : V) (k : ℕ) :
    let s := (step D h)^[k] (seed x)
    s.1 = D^[k] x ∧ s.2.1 = 1 ∧ old s * newBit s = 0 ∧
    answer s = old s + newBit s ∧
    sign (h s.1) * (code (old s) (newBit s) + 1) =
      sign (h x) + ∑ t ∈ Finset.range k, sign (h (D^[t] x)) := by
  induction k with
  | zero => simp [seed, old, newBit, answer, code]
  | succ k ih =>
    let y := (step D h)^[k] (seed x)
    obtain ⟨hy, hc, hp, _, ht⟩ := ih
    let q := emit (old y) (newBit y) (h y.1) (h (D y.1))
    have next : step D h y = (D y.1, 1, newBit y, q, newBit y + q) := by
      change y.2.1 = 1 at hc
      simp [step, A, b, u, v, hc, q, emit, newBit, old, smul_eq_mul]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' D]
    change let s := step D h y; _
    rw [next]
    have r := transition (old y) (newBit y) (h y.1) (h (D y.1)) hp
    refine ⟨congrArg D hy, rfl, r.1, rfl, ?_⟩
    exact r.2.trans (by
      rw [Finset.sum_range_succ, ← add_assoc, ← ht, ← hy])

theorem readout (x : V) (k : ℕ) (period : h (D^[k] x) = h x) :
    answer ((step D h)^[k] (seed x)) = 1 ↔
      (∑ t ∈ Finset.range k, sign (h (D^[t] x))) ≠ 0 := by
  obtain ⟨hd, _, hz, ha, e⟩ := run D h x k
  have law : ∀ a c i : Bit, ∀ z : Tri, a*c=0 →
      sign i * (code a c + 1) = sign i + z → (a+c = 1 ↔ z ≠ 0) := by decide
  rw [hd, period] at e
  rw [ha]
  exact law _ _ _ _ hz e
end Machine

/-- A private selector clock normalises a satisfied constraint to weight one,
and cancels an unsatisfied one in characteristic three. -/
def tag {q : ℕ} (ok : Bool) (y : ZMod q) : Bit :=
  if ok then (if (q : Tri) = 1 then 0 else 1)
  else if y = 0 then 1 else if y = 1 ∧ (q : Tri) = 1 then 1 else 0

theorem tag_sum {q : ℕ} [NeZero q] (hq : 1 < q) (hn : (q : Tri) ≠ 0) (ok : Bool) :
    ∑ y : ZMod q, sign (tag ok y) = if ok then 1 else 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  have neq : (0 : ZMod q) ≠ 1 := zero_ne_one
  have alt : (q : Tri) = 1 ∨ (q : Tri) = 2 :=
    (by decide : ∀ z : Tri, z ≠ 0 → z = 1 ∨ z = 2) q hn
  cases ok
  · have e (y : ZMod q) : sign (tag false y) =
        1 + (if 0 = y then 1 else 0) +
          (if 1 = y then (if (q : Tri) = 1 then 1 else 0) else 0) := by
      by_cases h : y = 0
      · subst y
        simp [tag, sign, neq.symm]
        decide
      by_cases h' : y = 1
      · subst y
        rcases alt with H|H <;> simp [tag, sign, h, neq, H] <;> decide
      simp [tag, sign, h, h', Ne.symm h, Ne.symm h']
    simp_rw [e, Finset.sum_add_distrib]
    rw [Fintype.sum_ite_eq, Fintype.sum_ite_eq, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_one]
    rcases alt with H|H <;> rw [H] <;> decide
  · rcases alt with H|H <;> simp [tag, sign, H, ZMod.card]; decide

section Counting
variable {J : Type} [Fintype J] [DecidableEq J] (q : J → ℕ) [∀ j, NeZero (q j)]
variable {X : Type} [Fintype X] (ok : X → J → Bool)

def phase (x : X) (y : ∀ j, ZMod (q j)) : Bit :=
  ∑ j, tag (ok x j) (y j)

def countSolutions : ℕ :=
  ∑ x : X, if ∀ j, ok x j = true then 1 else 0

theorem cancel (hq : ∀ j, 1 < q j) (hn : ∀ j, (q j : Tri) ≠ 0) :
    ∑ x : X, ∑ y : (∀ j, ZMod (q j)), sign (phase q ok x y) =
    (countSolutions ok : Tri) := by
  unfold countSolutions phase
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [sign_sum]
  rw [← Fintype.prod_sum (fun j (y : ZMod (q j)) => sign (tag (ok x j) y))]
  simp_rw [tag_sum (hq _) (hn _)]
  rw [Finset.prod_ite_zero]
  simp
end Counting

section Clocks
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (p : I → ℕ) (q : J → ℕ)

abbrev horizon := (∏ i, p i) * ∏ j, q j
abbrev Assignment := ∀ i, ZMod (p i)
def residues (t : ℕ) : Assignment p := fun _ => t

variable (scope : J → Finset I)

abbrev length (j : J) := q j * ∏ i ∈ scope j, p i
abbrev Bank := ∀ j, ZMod (length p q scope j) → Bit

def rotate : Bank p q scope →ₗ[Bit] Bank p q scope where
  toFun x j a := x j (a+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sense : Bank p q scope →ₗ[Bit] Bit where
  toFun x := ∑ j, x j 0
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a x := by simp [Finset.mul_sum]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma turning (z : Bank p q scope) (t : ℕ) (j : J) (a : ZMod (length p q scope j)) :
    ((rotate p q scope)^[t] z) j a = z j (a+t) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change ((rotate p q scope)^[t] z) j (a+1) = _
    rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod _)]

variable (ok : Assignment p → J → Bool)

/-- Each register uses the selector modulus and only variables read by that constraint. -/
def tables : Bank p q scope :=
  fun j z => tag (ok (residues p z.val) j) ((z.val : ℕ) : ZMod (q j))

def Local : Prop :=
  ∀ j x y, (∀ i ∈ scope j, x i = y i) → ok x j = ok y j

variable [∀ i, NeZero (p i)] [∀ j, NeZero (q j)]

lemma project {m n : ℕ} [NeZero n] (hd : m ∣ n) (t : ℕ) :
    (((t : ZMod n).val : ℕ) : ZMod m) = (t : ZMod m) := by
  have e := congrArg (ZMod.castHom hd (ZMod m)) (ZMod.natCast_zmod_val (t : ZMod n))
  simpa only [map_natCast] using e

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma bank_read (loc : Local p scope ok) (t : ℕ) :
    sense p q scope ((rotate p q scope)^[t] (tables p q scope ok)) =
      phase q ok (residues p t) (residues q t) := by
  change (∑ j, ((rotate p q scope)^[t] (tables p q scope ok)) j 0) = _
  unfold phase
  apply Finset.sum_congr rfl
  intro j _
  have : NeZero (length p q scope j) := ⟨ne_of_gt (Nat.mul_pos (NeZero.pos _)
    (Finset.prod_pos (fun i _ => NeZero.pos (p i))))⟩
  rw [turning, zero_add]
  unfold tables
  rw [loc j (residues p (t : ZMod (length p q scope j)).val) (residues p t) (fun i hi =>
    project (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hi) (q j)) t)]
  rw [project (n := length p q scope j) (dvd_mul_right (q j) (∏ i ∈ scope j, p i)) t]
  rfl

omit [∀ i, NeZero (p i)] [∀ j, NeZero (q j)] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma full_turn (t : ℕ) (ht : ∀ j, length p q scope j ∣ t) (z : Bank p q scope) :
    (rotate p q scope)^[t] z = z := by
  funext j a
  rw [turning, (ZMod.natCast_eq_zero_iff _ _).mpr (ht j), add_zero]

omit [∀ i, NeZero (p i)] [∀ j, NeZero (q j)] [DecidableEq I] [DecidableEq J] in
lemma divides (j : J) : length p q scope j ∣ horizon p q := by
  unfold length horizon
  rw [mul_comm (q j)]
  exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ p (Finset.subset_univ _))
    (Finset.dvd_prod_of_mem q (Finset.mem_univ j))

lemma total (hp : Pairwise (Function.onFun Nat.Coprime p))
    (hq : Pairwise (Function.onFun Nat.Coprime q))
    (hpq : ∀ i j, (p i).Coprime (q j)) (f : Assignment p → Assignment q → Tri) :
    ∑ t ∈ Finset.range (horizon p q), f (residues p t) (residues q t) =
      ∑ x, ∑ y, f x y := by
  have pos : NeZero (horizon p q) := ⟨ne_of_gt (Nat.mul_pos
    (Finset.prod_pos (fun i _ => NeZero.pos (p i))) (Finset.prod_pos (fun j _ => NeZero.pos (q j))))⟩
  have cop : Nat.Coprime (∏ i, p i) (∏ j, q j) :=
    Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun j _ => hpq i j))
  let e := (ZMod.chineseRemainder cop).toEquiv.trans
    (Equiv.prodCongr (ZMod.prodEquivPi p hp).toEquiv (ZMod.prodEquivPi q hq).toEquiv)
  have he (t : ℕ) : e (t : ZMod (horizon p q)) = (residues p t, residues q t) := by
    change (ZMod.prodEquivPi p hp ((ZMod.chineseRemainder cop) _).1,
      ZMod.prodEquivPi q hq ((ZMod.chineseRemainder cop) _).2) = _
    rw [map_natCast, Prod.fst_natCast, Prod.snd_natCast, map_natCast, map_natCast]
    rfl
  rw [← Fin.sum_univ_eq_sum_range]
  let pairs := (ZMod.finEquiv (horizon p q)).toEquiv.trans e
  refine Eq.trans (Fintype.sum_equiv pairs _ (fun a => f a.1 a.2) ?_)
    (Fintype.sum_prod_type _)
  intro t
  have eq : (ZMod.finEquiv (horizon p q)) t = (t.val : ZMod (horizon p q)) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt t.isLt]
    exact (show ∀ (n : ℕ) [NeZero n] (u : Fin n), (ZMod.finEquiv n u).val = u.val from by
      intro n hn u
      cases n with
      | zero => exact Fin.elim0 u
      | succ n => rfl) _ t
  change _ = f (e (ZMod.finEquiv (horizon p q) t)).1 (e (ZMod.finEquiv (horizon p q) t)).2
  rw [eq, he]

theorem reduction (hp : Pairwise (Function.onFun Nat.Coprime p))
    (hq : Pairwise (Function.onFun Nat.Coprime q))
    (hpq : ∀ i j, (p i).Coprime (q j)) (large : ∀ j, 1 < q j)
    (nz : ∀ j, (q j : Tri) ≠ 0) (loc : Local p scope ok) :
    answer ((step (rotate p q scope) (sense p q scope))^[horizon p q]
      (seed (tables p q scope ok))) = 1 ↔ ¬ 3 ∣ countSolutions ok := by
  rw [readout _ _ _ _ (by rw [full_turn p q scope _ (divides p q scope)])]
  simp_rw [bank_read p q scope ok loc]
  rw [total p q hp hq hpq (fun x y => sign (phase q ok x y)), cancel q ok large nz,
    Ne, ZMod.natCast_eq_zero_iff]

end Clocks

section Boolean
variable {I J : Type} (p : I → ℕ) (scope : J → Finset I)
variable (C : (I → Bool) → J → Bool)

def encode (z : I → Bool) : Assignment p := fun i => if z i then 1 else 0
def decode (x : Assignment p) : I → Bool := fun i => decide (x i = 1)

def test (x : Assignment p) : I ⊕ J → Bool
  | .inl i => decide (x i = 0 ∨ x i = 1)
  | .inr j => C (decode p x) j

def support : I ⊕ J → Finset I
  | .inl i => {i}
  | .inr j => scope j

theorem local_test (loc : ∀ j x y, (∀ i ∈ scope j, x i = y i) → C x j = C y j) :
    Local p (support scope) (test p C) := by
  intro j x y h
  cases j with
  | inl i =>
    simp only [test]
    rw [h i (by simp [support])]
  | inr j =>
    apply loc
    intro i hi
    simp [decode, h i hi]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [∀ i, NeZero (p i)]

omit [DecidableEq J] in
theorem exact_count (large : ∀ i, 1 < p i) :
    countSolutions (test p C) = countSolutions C := by
  have left (z : I → Bool) : decode p (encode p z) = z := by
    funext i
    have : Fact (1 < p i) := ⟨large i⟩
    unfold decode encode
    cases z i <;> simp
  have right (x : Assignment p) (hx : ∀ k, test p C x k = true) :
      encode p (decode p x) = x := by
    funext i
    have e : x i = 0 ∨ x i = 1 := of_decide_eq_true (hx (.inl i))
    have : Fact (1 < p i) := ⟨large i⟩
    rcases e with e|e <;> simp [encode, decode, e]
  let e : {x : Assignment p // ∀ k, test p C x k = true} ≃
      {z : I → Bool // ∀ j, C z j = true} :=
    { toFun := fun x => ⟨decode p x.val, fun j => x.property (.inr j)⟩
      invFun := fun z => ⟨encode p z.val, by
        intro k
        cases k with
        | inl i =>
          apply decide_eq_true
          unfold encode
          split <;> simp
        | inr j => simp [test, left, z.property]⟩
      left_inv := fun x => Subtype.ext (right _ x.property)
      right_inv := fun z => Subtype.ext (left _) }
  unfold countSolutions
  rw [← Finset.card_filter, ← Finset.card_filter]
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

/-- The target is a single bit, even for formulas with zero or multiple solutions. -/
theorem boolean_reduction (q : I ⊕ J → ℕ) [∀ j, NeZero (q j)]
    (hp : Pairwise (Function.onFun Nat.Coprime p))
    (hq : Pairwise (Function.onFun Nat.Coprime q))
    (hpq : ∀ i j, (p i).Coprime (q j)) (lp : ∀ i, 1 < p i)
    (lq : ∀ j, 1 < q j) (nz : ∀ j, (q j : Tri) ≠ 0)
    (loc : ∀ j x y, (∀ i ∈ scope j, x i = y i) → C x j = C y j) :
    answer ((step (rotate p q (support scope)) (sense p q (support scope)))^[horizon p q]
      (seed (tables p q (support scope) (test p C)))) = 1 ↔ ¬ 3 ∣ countSolutions C := by
  rw [reduction _ _ _ _ hp hq hpq lq nz (local_test p scope C loc), exact_count p C lp]
end Boolean

/-- Four extra state bits cover the constant, delay pair and XOR output.
The bank has one bit for each entry of each local truth table. -/
theorem storage {I J : Type} [Fintype J] (p : I → ℕ) (q : I ⊕ J → ℕ) [Fintype I]
    (scope : J → Finset I) (small : ∀ j, (scope j).card ≤ 3)
    (M : ℕ) (pos : 0 < M) (hp : ∀ i, p i ≤ M) (hq : ∀ j, q j ≤ M) :
    4 + (∑ j, length p q (support scope) j) ≤
      4 + (Fintype.card I + Fintype.card J) * M^4 := by
  have h (j : I ⊕ J) : length p q (support scope) j ≤ M^4 := by
    have hcard : (support scope j).card ≤ 3 := by
      cases j with
      | inl i => simp [support]
      | inr j => exact small j
    have k := Finset.prod_le_pow_card (support scope j) p M (fun i _ => hp i)
    exact (Nat.mul_le_mul (hq j) (k.trans (Nat.pow_le_pow_right pos hcard))).trans
      (by rw [show M^4 = M*M^3 by ring])
  have tot := Finset.sum_le_card_nsmul Finset.univ (length p q (support scope))
    (M^4) (fun j _ => h j)
  simpa [Fintype.card_sum] using Nat.add_le_add_left tot 4

section Variable
abbrev Pair := Bit × Bit

def move (a b : Bit) (z : Pair) : Pair := (z.2, (a+z.2)*(b+z.1))

variable (α β : ℕ → Bit)

def history : ℕ → Pair
  | 0 => (0,0)
  | t+1 => move (α t) (β t) (history t)

/-- This reduction holds for every linear driver, initial vector and injection
with the stated crossed impulse responses. -/
theorem variable_input {V : Type} [AddCommGroup V] [Module Bit V]
    (L : V →ₗ[Bit] V) (B : V) (U W : V →ₗ[Bit] Bit) (x : V)
    (h₂ : L (L B) = 0) (hu : U B = 1) (hu' : U (L B) = 0)
    (hw : W B = 0) (hw' : W (L B) = 1) (t : ℕ) :
    let z := history (fun k => U (L^[k] x)) (fun k => W (L^[k] x)) t
    (fun y => L y + (U y * W y) • B)^[t] x =
      L^[t] x + z.1 • L B + z.2 • B := by
  induction t with
  | zero => simp [history]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' L, history]
    simp only [move, map_add, map_smul, h₂, smul_zero, hu, hu', hw, hw', smul_eq_mul,
      mul_one, mul_zero, add_zero]

/-- After a low first input the older bit selects one of at most two histories. -/
def expand (t : ℕ) (s : Bit) : Pair :=
  (s, s * (β t + (1 + α (t-1))))

lemma after_cut (t : ℕ) (h : α t = 0) :
    history α β (t+1) = expand α β t (history α β t).2 := by
  rw [history, h]
  cases t with
  | zero => simp [history, move, expand]
  | succ t =>
    rw [history]
    exact (by decide : ∀ a b c : Bit, ∀ z : Pair,
      move 0 c (move a b z) =
        ((move a b z).2, (move a b z).2 * (c + (1+a)))) _ _ _ _

/-- Each cut discards the old block. At all other times the block just
composes one more ordinary transition. -/
def block : ℕ → Bit → Pair
  | 0 => fun _ => (0,0)
  | t+1 => if α t = 0 then expand α β t else move (α t) (β t) ∘ block t

def row (t : ℕ) (s : Bit) : Bit :=
  if α t = 0 then (block α β t s).2 else s

def track : ℕ → Bit
  | 0 => 0
  | t+1 => row α β t (track t)

theorem reconstruct (t : ℕ) :
    history α β t = block α β t (track α β t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : α t = 0
    · rw [after_cut _ _ _ h, ih, block, track, row, ite_eq_left h, ite_eq_left h]
    · rw [history, ih, block, track, row, ite_eq_right h, ite_eq_right h]
      rfl

lemma bit_bijection : ∀ f : Bit → Bit, f 0 ≠ f 1 → ∀ x, f x = f 0 + x := by
  intro f h x
  have bits : ∀ a : Bit, a=0 ∨ a=1 := by decide
  rcases bits x with rfl|rfl
  · simp
  · exact (by decide : ∀ a b : Bit, a ≠ b → b = a + 1) _ _ h

/-- The last constant row erases all earlier one-bit choices. -/
theorem final_bit (a t : ℕ) (le : a ≤ t)
    (start : ∀ j, a = j+1 → row α β j 0 = row α β j 1)
    (keep : ∀ i, a ≤ i → i < t → row α β i 0 ≠ row α β i 1) :
    track α β t = (if a = 0 then 0 else row α β (a-1) 0) +
      ∑ i ∈ Finset.Ico a t, row α β i 0 := by
  induction t, le using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    cases a with
    | zero => rfl
    | succ j =>
      have eq := start j rfl
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, track]
      rcases (show ∀ x : Bit, x=0 ∨ x=1 by decide) (track α β j) with h|h <;> rw [h]
      exact eq.symm
  | succ t le ih =>
    rw [track, bit_bijection _ (keep t le (by omega)),
      ih (fun i h₁ h₂ => keep i h₁ (by omega)), Finset.sum_Ico_succ_top le]
    ac_rfl

/-- The phase is an F₂ prefix sum. The accumulated coordinate lives in F₃. -/
def phaseAt (t : ℕ) := ∑ i ∈ Finset.range t, (1 + β i)

def value (z : Pair) := code z.1 z.2

theorem high_segment (a t : ℕ) (le : a ≤ t)
    (ready : (history α β a).1 * (history α β a).2 = 0)
    (high : ∀ i, a ≤ i → i < t → α i = 1) :
    let y := history α β t
    y.1*y.2 = 0 ∧
    sign (phaseAt β t) * (value y + 1) =
      sign (phaseAt β a) * (value (history α β a) + 1) +
        ∑ i ∈ Finset.Ico a t, sign (phaseAt β i) := by
  induction t, le using Nat.le_induction with
  | base => simp [ready]
  | succ t le ih =>
    obtain ⟨h,e⟩ := ih (fun i h₁ h₂ => high i h₁ (by omega))
    have ht : 1 + phaseAt β t + phaseAt β (t+1) = β t := by
      unfold phaseAt
      rw [Finset.sum_range_succ]
      exact (by decide : ∀ a b : Bit, 1+a+(a+(1+b))=b) _ _
    have hv := transition _ _ (phaseAt β t) (phaseAt β (t+1)) h
    unfold emit at hv
    rw [ht] at hv
    rw [history, high t le (by omega), Finset.sum_Ico_succ_top le, ← add_assoc, ← e]
    exact hv

end Variable

section Gaps
/- A delayed first hit gives a triangular family of independent binary choices.
Use differences of adjacent states to turn a high run into a zero run. -/
variable {V : Type} [AddCommGroup V] [Module Bit V]
variable (D : V →ₗ[Bit] V) (h : V →ₗ[Bit] Bit)

def probe : ℕ → V →ₗ[Bit] Bit
  | 0 => h
  | i+1 => (probe i).comp D

lemma probe_apply (y : V) (i : ℕ) : probe D h i y = h (D^[i] y) := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => rw [probe, LinearMap.comp_apply, ih, Function.iterate_succ_apply]

variable [Fintype V]

lemma first_hit (x : V) (d : ℕ) (silent : ∀ j < d, h (D^[j] x) = 0)
    (hit : h (D^[d] x) ≠ 0) : 2^(d+1) ≤ Fintype.card V := by
  let pack (a : Fin (d+1) → Bit) : V := ∑ j, a j • D^[j.val] x
  have inj : Function.Injective pack := by
    intro a b eq
    by_contra ne
    let s := Finset.univ.filter (fun j => a j ≠ b j)
    have hs : s.Nonempty := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      exact ⟨j, by simp [s, hj]⟩
    let k := s.max' hs
    have hne := (Finset.mem_filter.mp (s.max'_mem hs)).2
    have e := congrArg (probe D h (d-k.val)) (sub_eq_zero.mpr eq)
    simp only [pack, map_sub, map_zero, map_sum, map_smul, probe_apply,
      ← Function.iterate_add_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul] at e
    rw [Finset.sum_eq_single k] at e
    · rw [show d - k.val + k.val = d by omega] at e
      have nz : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by decide
      exact nz _ _ (sub_ne_zero.mpr hne) hit e
    · intro i _ hik
      by_cases hi : a i = b i
      · simp [hi]
      have : i ≤ k := s.le_max' i (by simp [s, hi])
      rw [silent _ (by omega), mul_zero]
    · simp
  simpa [Bit, ZMod.card] using Fintype.card_le_of_injective pack inj

/-- A cut cannot follow more than n consecutive high symbols. This
bounds the work needed to evaluate any single cut row. -/
theorem bounded_gap (n : ℕ) (size : Fintype.card V = 2^n) (x : V)
    (a t : ℕ) (le : a ≤ t) (high : ∀ i, a ≤ i → i < t → h (D^[i] x) = 1)
    (cut : h (D^[t] x) = 0) : t - a ≤ n := by
  by_cases empty : a = t
  · omega
  let y := D^[a+1] x - D^[a] x
  have e (i : ℕ) : h (D^[i] y) = h (D^[i+(a+1)] x) - h (D^[i+a] x) := by
    rw [← probe_apply]
    unfold y
    rw [map_sub, probe_apply, probe_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  have r := first_hit D h y (t-a-1)
    (fun i hi => by rw [e, high _ (by omega) (by omega), high _ (by omega) (by omega), sub_self])
    (by rw [e, show t-a-1+(a+1) = t by omega, cut, high _ (by omega) (by omega)]; decide)
  rw [size, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at r
  omega

end Gaps

/-- A high step always enters the three-state set, even from 11. -/
theorem high_entry : ∀ c : Bit, ∀ z : Pair,
    (move 1 c z).1 * (move 1 c z).2 = 0 := by decide

/-- The signed coordinate and its known phase select a unique pair. -/
theorem high_unique : ∀ p : Bit, ∀ y z : Pair,
    y.1*y.2=0 → z.1*z.2=0 →
    sign p * (value y + 1) = sign p * (value z + 1) → y=z := by decide

/-- Endpoint correction for a non-periodic query. Each summand requires
only linear powering on the driver. -/
theorem endpoint {V : Type} [AddCommGroup V] [Module Bit V]
    (D : V →ₗ[Bit] V) (h : V →ₗ[Bit] Bit) (x : V) (k : ℕ) :
    answer ((step D h)^[k] (seed x)) = 1 ↔
      sign (h x) + (∑ t ∈ Finset.range k, sign (h (D^[t] x))) -
        sign (h (D^[k] x)) ≠ 0 := by
  obtain ⟨hd, _, hz, ha, e⟩ := run D h x k
  rw [ha, ← e, ← hd]
  exact (by decide : ∀ a c i : Bit, a*c=0 →
      (a+c = 1 ↔ sign i * (code a c + 1) - sign i ≠ 0)) _ _ _ hz

/-- Row evaluation at a low tick needs only the updates since the preceding
low tick, or the initial pair if this is the first low tick. -/
def segment (α β : ℕ → Bit) (a : ℕ) (z : Pair) : ℕ → Pair
  | 0 => z
  | k+1 => move (α (a+k)) (β (a+k)) (segment α β a z k)

def basePair (α β : ℕ → Bit) (a : ℕ) (s : Bit) :=
  if a = 0 then (0,0) else expand α β (a-1) s

theorem local_block (α β : ℕ → Bit) (a t : ℕ) (le : a ≤ t)
    (beginning : ∀ i, a = i+1 → α i = 0)
    (high : ∀ i, a ≤ i → i < t → α i = 1) (s : Bit) :
    block α β t s = segment α β a (basePair α β a s) (t-a) := by
  induction t, le using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, segment]
    cases a with
    | zero => rfl
    | succ i => simp [block, beginning i rfl, basePair]
  | succ t le ih =>
    rw [block, ite_eq_right (by rw [high t le (by omega)]; decide),
      Function.comp_apply, ih (fun i ha ht => high i ha (by omega)),
      show t+1-a = (t-a)+1 by omega, segment, show a+(t-a) = t by omega]

theorem local_row {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
    (D : V →ₗ[Bit] V) (h : V →ₗ[Bit] Bit) (x : V) (β : ℕ → Bit)
    (n : ℕ) (size : Fintype.card V = 2^n)
    (a t : ℕ) (le : a ≤ t) (beginning : ∀ i, a = i+1 → h (D^[i] x) = 0)
    (high : ∀ i, a ≤ i → i < t → h (D^[i] x) = 1)
    (cut : h (D^[t] x) = 0) :
    let α := fun i => h (D^[i] x)
    t-a ≤ n ∧ ∀ s, row α β t s =
      (segment α β a (basePair α β a s) (t-a)).2 := by
  refine ⟨bounded_gap D h n size x a t le high cut, fun s => ?_⟩
  rw [row, ite_eq_left cut, local_block _ _ _ _ le beginning high]

#print axioms crossed
#print axioms endpoint
#print axioms boolean_reduction
#print axioms storage
#print axioms variable_input
#print axioms after_cut
#print axioms reconstruct
#print axioms final_bit
#print axioms high_segment
#print axioms local_row
#print axioms high_entry
#print axioms high_unique
end Crossed
