import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact prediction for a synchronous NOR network via one recurrent AND.
All arithmetic on data and the clock is in F₂. Times, delays and slots are naturals.
The second part proves prefix parity identities, a sufficient condition for linear
block powering and an exact criterion for equality with a free linear output trace.
The complexity classes, machine encodings and running times are outside this file.
-/
namespace OneAnd

abbrev Bit := ZMod 2

/-- Pack the first three powers without carries in sums of three slots. -/
def base (n : ℕ) := 3 * (n+1)^3 + 1
def slot {n : ℕ} (i : Fin n) :=
  i.val + base n * (i.val^2 + base n * i.val^3)
def period (n : ℕ) := (base n)^3

variable {n : ℕ}

private theorem small (i : Fin n) :
    3 * i.val < base n ∧ 3 * i.val^2 < base n ∧ 3 * i.val^3 < base n := by
  have h := Nat.pow_le_pow_left (show i.val ≤ n+1 by omega) 3
  unfold base
  have h' : i.val^2 ≤ i.val^3 := by
    by_cases e : i.val = 0
    · simp [e]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have h'' : i.val ≤ i.val^2 := by nlinarith
  omega

theorem slot_bound (i : Fin n) : 3 * slot i < period n := by
  obtain ⟨h,k,l⟩ := small i
  have b : 0 < base n := by omega
  have r := Nat.mul_le_mul_left (base n) (show 3 * i.val^3 ≤ base n - 1 by omega)
  have er : base n * (base n - 1) + base n = (base n)^2 := by
    rw [sq, ← Nat.mul_succ, show (base n - 1).succ = base n by omega]
  have m : 3 * (i.val^2 + base n * i.val^3) < (base n)^2 := by nlinarith
  have q := Nat.mul_le_mul_left (base n) (show 3 * (i.val^2 + base n * i.val^3) + 1 ≤ (base n)^2 by omega)
  unfold slot period
  nlinarith

private lemma unpack {B x y u v : ℕ} (h : x + B*u = y + B*v)
    (hx : x < B) (hy : y < B) : x = y ∧ u = v := by
  have he := congrArg (· % B) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he
  subst y
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_left_cancel h)⟩

private theorem roots (a b c d e f : ℤ)
    (h₁ : a+b+c=d+e+f) (h₂ : a^2+b^2+c^2=d^2+e^2+f^2)
    (h₃ : a^3+b^3+c^3=d^3+e^3+f^3) : a=d ∨ a=e ∨ a=f := by
  let u := a+b+c
  let v := d+e+f
  have h : 6*(a-d)*(a-e)*(a-f) = 0 := by
    linear_combination (6*a^2-3*a*(u+v)+u^2+u*v+v^2-3*(d^2+e^2+f^2))*h₁ +
      (3*a-3*u)*h₂ + 2*h₃
  simpa [mul_eq_zero, sub_eq_zero, or_assoc] using h

theorem slot_collision (a b c d e f : Fin n)
    (h : slot a + slot b + slot c = slot d + slot e + slot f) :
    a=d ∨ a=e ∨ a=f := by
  have ha := small a
  have hb := small b
  have hc := small c
  have hd := small d
  have he := small e
  have hf := small f
  have pack (i j k : Fin n) : slot i + slot j + slot k =
      i.val+j.val+k.val + base n * ((i.val^2+j.val^2+k.val^2) +
        base n * (i.val^3+j.val^3+k.val^3)) := by unfold slot; ring
  rw [pack, pack] at h
  obtain ⟨h₁,h'⟩ := unpack h (by omega) (by omega)
  obtain ⟨h₂,h₃⟩ := unpack h' (by omega) (by omega)
  have r := roots a.val b.val c.val d.val e.val f.val
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
  simpa [Fin.ext_iff] using r

theorem slot_inj : Function.Injective (@slot n) := by
  intro i j h
  simpa using slot_collision i i i j j j (by rw [h])

/-- A source map selects one tap per destination. The two source ranges are
disjoint, and inputs cannot be their own target. -/
structure Wiring (n : ℕ) where
  l : Fin n → Fin n
  r : Fin n → Fin n
  left : ∀ i, l i ≠ i
  right : ∀ i, r i ≠ i
  apart : ∀ i j, l i ≠ r j

variable (w : Wiring n)

def network (x : Fin n → Bit) (i : Fin n) :=
  (1 + x (w.l i)) * (1 + x (w.r i))

def pack (x : Fin n → Bit) (p : ℕ) : Bit :=
  ∑ i, if p = slot i then x i else 0

theorem packed (x : Fin n → Bit) (i : Fin n) : pack x (slot i) = x i := by
  unfold pack
  simp [slot_inj.eq_iff]

lemma vacant (x : Fin n → Bit) {p : ℕ} (h : ∀ i : Fin n, p ≠ slot i) : pack x p = 0 := by
  simp [pack, h]

abbrev Frames (n : ℕ) := ℕ → Fin n → Bit

def tape (X : Frames n) (t : ℕ) := pack (X (t / period n)) (t % period n)
def clock (n t : ℕ) := pack (n := n) (fun _ => 1) (t % period n)
/-- Offset in the oldest-first buffer of length 2L. -/
def tap (a : Fin n → Fin n) (i : Fin n) :=
  period n + slot (a i) - slot i

lemma tap_bound (a : Fin n → Fin n) (i : Fin n) : tap a i < 2 * period n := by
  have := slot_bound (a i)
  unfold tap
  omega

lemma arrives {t : ℕ} {a : Fin n → Fin n} {i p : Fin n}
    (h : (t + tap a i) % period n = slot p) :
    slot p + slot i ≡ t + slot (a i) [MOD period n] := by
  have v := slot_bound i
  unfold Nat.ModEq
  rw [← h, Nat.mod_add_mod,
    show t + tap a i + slot i = t + slot (a i) + period n by unfold tap; omega,
    Nat.add_mod_right]

lemma only_target (a : Fin n → Fin n) (ha : ∀ i, a i ≠ i) {i k p : Fin n}
    {t : ℕ} (hk : t % period n = slot k)
    (hp : (t + tap a i) % period n = slot p) : i = k := by
  have h := (arrives hp).trans
    ((show t ≡ slot k [MOD period n] from
      (Nat.mod_modEq t _).symm.trans (by rw [hk])).add_right (slot (a i)))
  have e := h.eq_of_lt_of_lt (by have := slot_bound p; have := slot_bound i; omega)
    (by have := slot_bound k; have := slot_bound (a i); omega)
  exact (slot_collision i p (a i) k (a i) (a i) (by omega)).resolve_right
    (not_or.mpr ⟨(ha i).symm, (ha i).symm⟩)

lemma no_cross {t : ℕ} {i j p r : Fin n}
    (hp : (t + tap w.l i) % period n = slot p)
    (hr : (t + tap w.r j) % period n = slot r) :
    t % period n = slot i := by
  have hl := arrives hp
  have hu := arrives hr
  have hm : slot (w.l i) + slot r + slot j ≡ slot p + slot i + slot (w.r j)
      [MOD period n] := by
    rw [add_assoc]
    exact ((hu.add_left _).trans (by rw [show slot (w.l i) + (t + slot (w.r j)) =
      t + slot (w.l i) + slot (w.r j) by omega])).trans (hl.add_right _).symm
  have h := hm.eq_of_lt_of_lt
    (by have := slot_bound (w.l i); have := slot_bound r; have := slot_bound j; omega)
    (by have := slot_bound p; have := slot_bound i; have := slot_bound (w.r j); omega)
  have eq := (slot_collision _ _ _ _ _ _ h).resolve_right
    (not_or.mpr ⟨w.left i, w.apart i j⟩)
  subst p
  rw [add_comm (slot (w.l i))] at hl
  have ht : slot i ≡ t [MOD period n] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hl
  exact Eq.trans ht.symm (Nat.mod_eq_of_lt (by have := slot_bound i; omega))

def arm (a : Fin n → Fin n) (X : Frames n) (t : ℕ) :=
  clock n t + ∑ i, tape X (t + tap a i)

lemma arm_target (a : Fin n → Fin n) (ha : ∀ i, a i ≠ i) (X : Frames n)
    {t : ℕ} {k : Fin n} (hk : t % period n = slot k) :
    arm a X t = 1 + X (t / period n + 1) (a k) := by
  have hL : 0 < period n := by have := slot_bound k; omega
  have ht := Nat.div_add_mod t (period n)
  have e : t + tap a k = slot (a k) + period n * (t / period n + 1) := by
    have := slot_bound k
    unfold tap
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold arm clock
  rw [hk, packed, Finset.sum_eq_single k]
  · have h : slot (a k) < period n := by have := slot_bound (a k); omega
    rw [e, tape, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, packed]
  · intro i _ hi
    apply vacant
    intro p hp
    exact hi (only_target a ha hk hp)
  · simp

theorem tick (X : Frames n) (evo : ∀ k, X (k+1) = network w (X k)) (t : ℕ) :
    arm w.l X t * arm w.r X t = tape X (t + 2 * period n) := by
  have hL : 0 < period n := by unfold period base; positivity
  rw [tape, Nat.add_mul_div_right _ _ hL, Nat.add_mul_mod_self_right]
  by_cases h : ∃ k : Fin n, t % period n = slot k
  · obtain ⟨k, hk⟩ := h
    rw [arm_target _ w.left X hk, arm_target _ w.right X hk, hk, packed,
      evo (t / period n + 1)]
    rfl
  · push Not at h
    rw [vacant _ h]
    unfold arm clock
    rw [vacant _ h, zero_add, zero_add, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases l : ∃ p : Fin n, (t + tap w.l i) % period n = slot p
    · obtain ⟨p,hp⟩ := l
      have hr : ∀ r : Fin n, (t + tap w.r j) % period n ≠ slot r :=
        fun _ he => h i (no_cross w hp he)
      unfold tape
      rw [vacant _ hr, mul_zero]
    · push Not at l
      rw [tape, vacant _ l, zero_mul]

abbrev Cell (n : ℕ) := Fin (2 * period n) ⊕ Fin (period n)
abbrev State (n : ℕ) := Cell n → Bit

lemma positive (n : ℕ) : 0 < period n := by unfold period base; positivity

def window (X : Frames n) (t : ℕ) : State n
  | .inl i => tape X (t + i.val)
  | .inr j => clock n (t + j.val)

def input (a : Fin n → Fin n) (x : State n) :=
  x (.inr ⟨0, positive n⟩) + ∑ i, x (.inl ⟨tap a i, tap_bound a i⟩)

def shift (x : State n) : State n
  | .inl i => if h : i.val + 1 < 2 * period n then x (.inl ⟨i.val + 1, h⟩) else 0
  | .inr j => x (.inr ⟨(j.val+1) % period n, Nat.mod_lt _ (positive n)⟩)

def injectBit : State n
  | .inl i => if i.val + 1 < 2 * period n then 0 else 1
  | .inr _ => 0

/-- The same product of two linear forms is used in every output cell. -/
def step (x : State n) : State n :=
  shift x + (input w.l x * input w.r x) • injectBit

lemma window_step (X : Frames n) (evo : ∀ k, X (k+1) = network w (X k)) (t : ℕ) :
    step w (window X t) = window X (t+1) := by
  funext c
  have eq (a : Fin n → Fin n) : input a (window X t) = arm a X t := by
    simp [input, window, arm]
  simp only [step, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eq, tick w X evo]
  cases c with
  | inl i =>
    by_cases h : i.val + 1 < 2 * period n
    · simp [shift, injectBit, h, window, show t + (i.val+1) = t+1+i.val by omega]
    · simp [shift, injectBit, h, window, show t + 2 * period n = t+1+i.val by omega]
  | inr j =>
    simp [shift, injectBit, window, clock, Nat.add_mod_mod,
      show t + (j.val+1) = t+1+j.val by omega]

def orbit (x : Fin n → Bit) : Frames n := fun k => (network w)^[k] x

/-- Only the input and one simultaneous NOR round are needed to initialise. -/
def seed (x : Fin n → Bit) : State n
  | .inl i => pack (if i.val < period n then x else network w x) (i.val % period n)
  | .inr j => clock n j.val

theorem seed_eq (x : Fin n → Bit) : seed w x = window (orbit w x) 0 := by
  funext c
  cases c with
  | inl i =>
    simp only [seed, window, zero_add, tape, orbit]
    split
    · rename_i h
      rw [Nat.div_eq_of_lt h]
      rfl
    · rename_i h
      have hi : i.val / period n = 1 := by
        have h₁ : i.val / period n < 2 := (Nat.div_lt_iff_lt_mul (positive n)).mpr i.isLt
        have h₂ : 1 ≤ i.val / period n := (Nat.le_div_iff_mul_le (positive n)).mpr (by omega)
        omega
      rw [hi]
      rfl
  | inr j => simp [seed, window]

theorem run (x : Fin n → Bit) (t : ℕ) :
    (step w)^[t] (seed w x) = window (orbit w x) t := by
  induction t with
  | zero => exact seed_eq w x
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, window_step]
    intro k
    exact Function.iterate_succ_apply' _ _ _

theorem readout (x : Fin n → Bit) (k : ℕ) (i : Fin n) :
    (step w)^[k * period n] (seed w x)
      (.inl ⟨slot i, by have := slot_bound i; omega⟩) = (network w)^[k] x i := by
  have h : slot i < period n := by have := slot_bound i; omega
  rw [run, window, tape, add_comm, Nat.add_mul_div_right _ _ (positive n),
    Nat.div_eq_of_lt h, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, packed]
  rfl

def linearPart (n : ℕ) : State n →ₗ[Bit] State n where
  toFun := shift
  map_add' x y := by
    funext c
    cases c with
    | inl i => by_cases h : i.val + 1 < 2 * period n <;> simp [shift, h]
    | inr j => rfl
  map_smul' a x := by
    funext c
    cases c with
    | inl i => by_cases h : i.val + 1 < 2 * period n <;> simp [shift, h]
    | inr j => rfl

def form (a : Fin n → Fin n) : State n →ₗ[Bit] Bit where
  toFun := input a
  map_add' x y := by simp [input, Finset.sum_add_distrib]; ac_rfl
  map_smul' c x := by simp [input, smul_eq_mul, mul_add, Finset.mul_sum]

theorem one_product (x : State n) :
    step w x = linearPart n x + (form w.l x * form w.r x) • injectBit := rfl

/-- Each unrestricted NOR node receives two phase copies and two source banks.
Changing phase removes self-loops, even for a NOR with both inputs tied to itself. -/
abbrev copies (n : ℕ) := n * (2 * 2)

def label (n : ℕ) : (Fin n × Bool × Bool) ≃ Fin (copies n) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans
    finProdFinEquiv)).trans finProdFinEquiv

def src (a : Fin n → Fin n) (bank : Bool) (i : Fin (copies n)) :=
  let z := (label n).symm i
  label n (a z.1, !z.2.1, bank)

lemma src_ne (a : Fin n → Fin n) (b : Bool) (i : Fin (copies n)) : src a b i ≠ i := by
  obtain ⟨⟨k,p,q⟩,rfl⟩ := (label n).surjective i
  simp [src]

def wire (a b : Fin n → Fin n) : Wiring (copies n) where
  l := src a false
  r := src b true
  left := src_ne _ _
  right := src_ne _ _
  apart i j := by simp [src]

def dup (x : Fin n → Bit) (i : Fin (copies n)) := x ((label n).symm i).1

theorem nor_truth : ∀ x y : Bit, (1+x)*(1+y) = if x = 0 ∧ y = 0 then 1 else 0 := by
  decide

theorem width (n : ℕ) : Fintype.card (Cell (copies n)) =
    3 * (3 * (4*n+1)^3 + 1)^3 := by
  unfold Cell
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  unfold period base copies
  rw [show n * (2 * 2) = 4*n by omega]
  omega

def nor (a b : Fin n → Fin n) (x : Fin n → Bit) (i : Fin n) :=
  (1 + x (a i)) * (1 + x (b i))

lemma duplicated (a b : Fin n → Fin n) (x : Fin n → Bit) (k : ℕ) :
    (network (wire a b))^[k] (dup x) = dup ((nor a b)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext i
    simp [network, wire, src, dup, nor]

def outCell (i : Fin n) : Cell (copies n) :=
  .inl ⟨slot (label n (i,false,false)), by
    have := slot_bound (label n (i,false,false))
    omega⟩

theorem simulate (a b : Fin n → Fin n) (x : Fin n → Bit) (k : ℕ) (i : Fin n) :
    (step (wire a b))^[k * period (copies n)] (seed (wire a b) (dup x)) (outCell i) =
      (nor a b)^[k] x i := by
  unfold outCell
  rw [readout, duplicated]
  simp [dup]

/-- Observe just the product bit emitted at tick t, before shifting. -/
def emitted (a b : Fin n → Fin n) (x : Fin n → Bit) (t : ℕ) : Bit :=
  let y := (step (wire a b))^[t] (seed (wire a b) (dup x))
  input (wire a b).l y * input (wire a b).r y

theorem emission (a b : Fin n → Fin n) (x : Fin n → Bit) (k p : ℕ)
    (hp : p < period (copies n)) :
    emitted a b x (k * period (copies n) + p) = pack (dup ((nor a b)^[k+2] x)) p := by
  let w := wire a b
  let X := orbit w (dup x)
  have evo (m : ℕ) : X (m+1) = network w (X m) := Function.iterate_succ_apply' _ _ _
  have eq (d : Fin (copies n) → Fin (copies n)) (t : ℕ) :
      input d (window X t) = arm d X t := by simp [input, window, arm]
  unfold emitted
  rw [run]
  change input w.l (window X _) * input w.r (window X _) = _
  rw [eq, eq, tick w X evo, tape, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (positive _), add_comm (k * period _) p,
    Nat.add_mul_div_right _ _ (positive _), Nat.div_eq_of_lt hp, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  unfold X orbit w
  rw [duplicated]

lemma frame_sum (x : Fin n → Bit) :
    ∑ p ∈ Finset.range (period (copies n)), pack (dup x) p = 0 := by
  unfold pack
  rw [Finset.sum_comm]
  have hs (i : Fin (copies n)) : slot i < period (copies n) := by
    have := slot_bound i
    omega
  simp only [Finset.sum_ite_eq', Finset.mem_range, hs, ite_true]
  rw [← (label n).sum_comp (dup x)]
  have twice : ∀ y : Bit, y + y = 0 := by decide
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, dup, Equiv.symm_apply_apply, twice, Finset.sum_const_zero]

/-- All complete frames of emissions cancel, for every initial state. -/
theorem parity_frames (a b : Fin n → Fin n) (x : Fin n → Bit) (k : ℕ) :
    ∑ t ∈ Finset.range (k * period (copies n)), emitted a b x t = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
    refine Eq.trans (Finset.sum_congr rfl ?_) (frame_sum ((nor a b)^[k+2] x))
    intro p hp
    exact emission a b x k p (Finset.mem_range.mp hp)

/-- One more tick recovers the first node, two NOR generations ahead.
The observable is a plain prefix parity, with no addressing inside the sum. -/
theorem parity_plus_one {m : ℕ} (a b : Fin (m+1) → Fin (m+1))
    (x : Fin (m+1) → Bit) (k : ℕ) :
    ∑ t ∈ Finset.range (k * period (copies (m+1)) + 1), emitted a b x t =
      (nor a b)^[k+2] x 0 := by
  rw [Finset.sum_range_succ, parity_frames, zero_add]
  have h := emission a b x k 0 (positive _)
  rw [Nat.add_zero (k * period (copies (m+1))), show 0 = slot (label (m+1) (0,false,false)) by
    change 0 = 0 + base (copies (m+1)) * (0^2 + base (copies (m+1)) * 0^3)
    ring, packed] at h
  simpa [dup] using h

section Recovery
variable {V : Type} [AddCommGroup V] [Module Bit V]
variable (A : V →ₗ[Bit] V) (b : V) (u v : V →ₗ[Bit] Bit)

/-- The unrestricted one-product transition. -/
def evolve (x : V) := A x + (u x * v x) • b

/-- Propagate the difference from a free trajectory inside a subspace.
This requires only linear closure and containment of the injection. -/
theorem stays (K : Submodule Bit V) (hb : b ∈ K)
    (inv : ∀ z ∈ K, A z ∈ K) (x y : V) (hy : y - x ∈ K) (t : ℕ) :
    (evolve A b u v)^[t] y - A^[t] x ∈ K := by
  induction t with
  | zero => exact hy
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evolve,
      add_sub_right_comm, ← map_sub]
    exact K.add_mem (inv _ ih) (K.smul_mem _ hb)

theorem observable (K : Submodule Bit V) (hb : b ∈ K)
    (inv : ∀ z ∈ K, A z ∈ K) (h : V →ₗ[Bit] Bit) (hz : ∀ z ∈ K, h z = 0)
    (x : V) (t : ℕ) : h ((evolve A b u v)^[t] x) = h (A^[t] x) := by
  have r := hz _ (stays A b u v K hb inv x x (by simp) t)
  rwa [map_sub, sub_eq_zero] at r

/-- Once the XOR of the two inputs is known, the AND becomes linear. -/
def switched (d : Bit) : V →ₗ[Bit] V where
  toFun y := A y + ((1+d) * u y) • b
  map_add' x y := by simp only [map_add, mul_add, add_smul]; ac_rfl
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]
    rw [mul_left_comm]

def block (x : V) : ℕ → (V →ₗ[Bit] V)
  | 0 => LinearMap.id
  | k+1 => (switched A b u ((u+v) (A^[k] x))).comp (block x k)

lemma apply_block (K : Submodule Bit V) (hb : b ∈ K)
    (inv : ∀ z ∈ K, A z ∈ K) (agree : ∀ z ∈ K, (u+v) z = 0)
    (x y : V) (hy : y - x ∈ K) (k : ℕ) :
    (evolve A b u v)^[k] y = block A b u v x k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have r := agree _ (stays A b u v K hb inv x y hy k)
    rw [map_sub, sub_eq_zero] at r
    have truth : ∀ a c : Bit, (1+(a+c))*a = a*c := by decide
    rw [Function.iterate_succ_apply', block, LinearMap.comp_apply, ← ih, ← r]
    simp only [switched, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, truth, evolve]

/-- A certificate for exact prediction by powering one linear block.
Only the quotient modulo K must return after p ticks. To use this as
a shortcut, take a positive, short p. At p = 0 this identity is tautological. -/
theorem fastForward (K : Submodule Bit V) (hb : b ∈ K)
    (inv : ∀ z ∈ K, A z ∈ K) (agree : ∀ z ∈ K, (u+v) z = 0)
    (x : V) (p : ℕ) (back : A^[p] x - x ∈ K) (t : ℕ) :
    (evolve A b u v)^[t] x =
      block A b u v x (t % p) ((block A b u v x p)^[t / p] x) := by
  let F := evolve A b u v
  have loop (k : ℕ) : (F^[p])^[k] x - x ∈ K ∧
      (F^[p])^[k] x = (block A b u v x p)^[k] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (block A b u v x p)]
      constructor
      · have r := K.add_mem (stays A b u v K hb inv _ _ ih.1 p) back
        rw [sub_add_sub_cancel] at r
        exact r
      · rw [← ih.2]
        exact apply_block A b u v K hb inv agree _ _ ih.1 p
  conv_lhs => rw [← Nat.mod_add_div t p, Function.iterate_add_apply, Function.iterate_mul]
  rw [← (loop (t/p)).2]
  exact apply_block A b u v K hb inv agree _ _ (loop (t/p)).1 _

/-- Isolate the earliest possible contribution of a nonzero product. -/
private lemma transport (h : V →ₗ[Bit] Bit) (x : V) (k : ℕ) :
    h (A^[k] (evolve A b u v x)) =
      h (A^[k+1] x) + u x * v x * h (A^[k] b) := by
  have linear : A^[k] (evolve A b u v x) =
      A^[k+1] x + (u x * v x) • A^[k] b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' A (k+1) x, Function.iterate_succ_apply' A k b,
          Function.iterate_succ_apply' A k (evolve A b u v x), ih, map_add, map_smul]
  rw [linear, map_add, map_smul, smul_eq_mul]

lemma invisible_until (h : V →ₗ[Bit] Bit) (k : ℕ)
    (hz : ∀ j < k, h (A^[j] b) = 0) (x : V) :
    h ((evolve A b u v)^[k] x) = h (A^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (fun j hj => hz j (by omega)),
        transport, hz k (by omega), mul_zero, add_zero]

lemma before_emission (x : V) (d : ℕ)
    (off : ∀ i < d, u (A^[i] x) * v (A^[i] x) = 0) :
    (evolve A b u v)^[d] x = A^[d] x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => off i (by omega)),
        evolve, off d (by omega), zero_smul, add_zero, Function.iterate_succ_apply']

theorem first_difference (h : V →ₗ[Bit] Bit) (x : V) (d k : ℕ)
    (off : ∀ i < d, u (A^[i] x) * v (A^[i] x) = 0)
    (start : u (A^[d] x) * v (A^[d] x) ≠ 0)
    (hz : ∀ j < k, h (A^[j] b) = 0) (stop : h (A^[k] b) ≠ 0) :
    (∀ t < d+k+1, h ((evolve A b u v)^[t] x) = h (A^[t] x)) ∧
    h ((evolve A b u v)^[d+k+1] x) ≠ h (A^[d+k+1] x) := by
  constructor
  · intro t ht
    by_cases early : t < d
    · rw [before_emission A b u v x t (fun i hi => off i (by omega))]
    rw [show t = t-d+d by omega, Function.iterate_add_apply, Function.iterate_add_apply,
        before_emission A b u v x d off]
    exact invisible_until A b u v h _ (fun j hj => hz j (by omega)) _
  · rw [show d+k+1 = k+1+d by omega, Function.iterate_add_apply _ (k+1) d,
        Function.iterate_add_apply A (k+1) d,
        before_emission A b u v x d off, Function.iterate_succ_apply,
        invisible_until A b u v h k hz, transport, Ne, add_eq_left]
    have nz : ∀ a c : Bit, a ≠ 0 → c ≠ 0 → a*c ≠ 0 := by decide
    exact nz _ _ start stop

/-- Exact criterion for the entire output trace of a fixed seed to agree
with the free trajectory. It makes no claim about a single late horizon. -/
theorem equal_iff (h : V →ₗ[Bit] Bit) (x : V) :
    (∀ t, h ((evolve A b u v)^[t] x) = h (A^[t] x)) ↔
    (∀ i, u (A^[i] x) * v (A^[i] x) = 0) ∨ (∀ j, h (A^[j] b) = 0) := by
  classical
  constructor
  · intro same
    by_contra! bad
    obtain ⟨e,f⟩ := bad
    have r := first_difference A b u v h x (Nat.find e) (Nat.find f)
      (fun i hi => not_ne_iff.mp (Nat.find_min e hi)) (Nat.find_spec e)
      (fun j hj => not_ne_iff.mp (Nat.find_min f hj)) (Nat.find_spec f)
    exact r.2 (same _)
  · rintro (off | hz) t
    · rw [before_emission A b u v x t (fun i _ => off i)]
    · exact invisible_until A b u v h t (fun j _ => hz j) x

end Recovery


section FiniteTest
/-- A late first nonzero entry gives a triangular family of independent
observations. Count their possible binary combinations. -/
private lemma zero_test {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
    {m : ℕ} (size : Fintype.card V = 2^m) (g : ℕ → Bit)
    (P : ℕ → V →ₗ[Bit] Bit) (R : ℕ → V) (pair : ∀ i j, P i (R j) = g (i+j))
    (test : ∀ j < m, g j = 0) : ∀ j, g j = 0 := by
  classical
  by_contra! fail
  let d := Nat.find fail
  have hit : g d ≠ 0 := Nat.find_spec fail
  have early : ∀ j < d, g j = 0 := fun j hj => not_ne_iff.mp (Nat.find_min fail hj)
  let encode (a : Fin (d+1) → Bit) : V := ∑ i, a i • R i.val
  have inj : Function.Injective encode := by
    intro a b hab
    by_contra neq
    let S := Finset.univ.filter (fun i => a i ≠ b i)
    have hS : S.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k := S.max' hS
    have hk : a k ≠ b k := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have total := congrArg (P (d-k.val)) (sub_eq_zero.mpr hab)
    simp only [encode, map_sub, map_sum, map_smul, pair, smul_eq_mul, map_zero,
      ← Finset.sum_sub_distrib, ← sub_mul] at total
    rw [Finset.sum_eq_single k] at total
    · rw [show d - k.val + k.val = d by omega] at total
      have nz : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by decide
      exact nz _ _ (sub_ne_zero.mpr hk) hit total
    · intro i _ hne
      by_cases e : a i = b i
      · simp [e]
      have lt : i ≤ k := S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
      rw [early _ (by omega), mul_zero]
    · simp
  have count := Fintype.card_le_of_injective encode inj
  rw [size, Fintype.card_fun, Fintype.card_fin, ZMod.card] at count
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp count
  exact hit (test d (by omega))

abbrev Vec (n : ℕ) := Fin n → Bit

def future (A : Vec n →ₗ[Bit] Vec n) (h : Vec n →ₗ[Bit] Bit) :
    ℕ → Vec n →ₗ[Bit] Bit
  | 0 => h
  | k+1 => (future A h k).comp A

lemma future_apply (A : Vec n →ₗ[Bit] Vec n) (h : Vec n →ₗ[Bit] Bit) (x : Vec n) (k : ℕ) :
    future A h k x = h (A^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [future, LinearMap.comp_apply, ih, Function.iterate_succ_apply]

def paired (u v : Vec n →ₗ[Bit] Bit) : (Fin n → Vec n) →ₗ[Bit] Bit where
  toFun M := u (fun i => v (M i))
  map_add' M N := by
    simp only [Pi.add_apply, map_add]
    exact map_add u (fun i => v (M i)) (fun i => v (N i))
  map_smul' c M := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact map_smul u c (fun i => v (M i))

lemma paired_square (u v : Vec n →ₗ[Bit] Bit) (x : Vec n) :
    paired u v (fun i => x i • x) = u x * v x := by
  have e : (fun i => v (x i • x)) = v x • x := by
    funext i
    simp [smul_eq_mul, mul_comm]
  change u (fun i => v (x i • x)) = _
  rw [e, map_smul, smul_eq_mul, mul_comm]

/-- At most n² tests of the free orbit and n impulse tests decide whether
the complete scalar output trace agrees with its linear prediction. -/
theorem finite_trace (A : Vec n →ₗ[Bit] Vec n) (b : Vec n)
    (u v h : Vec n →ₗ[Bit] Bit) (x : Vec n) :
    (∀ t, h ((evolve A b u v)^[t] x) = h (A^[t] x)) ↔
    (∀ i < n*n, u (A^[i] x) * v (A^[i] x) = 0) ∨
    (∀ j < n, h (A^[j] b) = 0) := by
  rw [equal_iff]
  constructor
  · rintro (off | quiet)
    · exact Or.inl (fun i _ => off i)
    · exact Or.inr (fun i _ => quiet i)
  · rintro (off | quiet)
    · left
      exact zero_test (V := Fin n → Vec n)
        (by simp [Vec, Bit, ZMod.card, pow_mul]) _
        (fun i => paired (future A u i) (future A v i))
        (fun j r => (A^[j] x r) • (A^[j] x))
        (fun i j => by rw [paired_square, future_apply, future_apply, Function.iterate_add_apply]) off
    · right
      exact zero_test (V := Vec n) (by simp [Vec, Bit, ZMod.card]) _
        (future A h) (fun j => A^[j] b)
        (fun i j => by rw [future_apply, Function.iterate_add_apply]) quiet

end FiniteTest


section Delay
variable (A : Vec n →ₗ[Bit] Vec n) (b : Vec n) (u v : Vec n →ₗ[Bit] Bit) (x : Vec n)

/-- The genuine nonlinear emission, with neither input presumed free. -/
def productAt (t : ℕ) : Bit :=
  let y := (evolve A b u v)^[t] x
  u y * v y

lemma gate_formula (same : ∀ j, (u+v) (A^[j] b) = 0) (t : ℕ) :
    productAt A b u v x t =
      (1 + (u+v) (A^[t] x)) * u ((evolve A b u v)^[t] x) := by
  have truth : ∀ a c : Bit, (1+(a+c))*a = a*c := by decide
  rw [← invisible_until A b u v (u+v) t (fun j _ => same j) x, LinearMap.add_apply, truth]
  rfl

/-- The return to either input is a single pulse at lag d+1.
Both arms can still see every emitted bit. -/
structure Delay (d : ℕ) : Prop where
  same : ∀ j, (u+v) (A^[j] b) = 0
  pulse : ∀ j, u (A^[j] b) = if j = d then 1 else 0

variable {d : ℕ}

theorem delay_step (H : Delay A b u v d) (t : ℕ) :
    productAt A b u v x (t + (d+1)) =
      (1 + (u+v) (A^[t+(d+1)] x)) *
        (u (A^[t+(d+1)] x) + productAt A b u v x t) := by
  have tail (j : ℕ) : future A u (d+1) (A^[j] b) = 0 := by
    rw [future_apply, ← Function.iterate_add_apply, H.pulse, ite_eq_right (by omega)]
  have he := invisible_until A b u v (future A u (d+1)) t (fun j _ => tail j) x
  rw [future_apply, future_apply, ← Function.iterate_add_apply] at he
  have low : ∀ j < d, u (A^[j] b) = 0 := fun j hj => by
    rw [H.pulse, ite_eq_right (by omega)]
  rw [gate_formula A b u v x H.same, add_comm t (d+1),
    Function.iterate_add_apply (evolve A b u v) (d+1) t,
    Function.iterate_succ_apply _ d, invisible_until A b u v u d low,
    transport, H.pulse d, ite_eq_left rfl, mul_one, he]
  rfl

/-- A suffix of a strided linear stream is zero iff the first min(n,len)
entries vanish. Works even when A is singular. -/
theorem suffix_test (h : Vec n →ₗ[Bit] Bit) (s r a len : ℕ) :
    (∀ i < len, h (A^[s+(a+i)*r] x) = 0) ↔
    (∀ i < min n len, h (A^[s+(a+i)*r] x) = 0) := by
  constructor
  · exact fun ht i hi => ht i (by omega)
  · intro ht
    by_cases short : len ≤ n
    · rwa [min_eq_right short] at ht
    rw [min_eq_left (by omega : n ≤ len)] at ht
    have all := zero_test (V := Vec n) (m := n) (by simp [Vec, Bit, ZMod.card])
      (fun i => h (A^[s+(a+i)*r] x)) (fun i => future A h (i*r))
      (fun j => A^[s+(a+j)*r] x)
      (fun i j => by
        rw [future_apply, ← Function.iterate_add_apply,
          show i*r+(s+(a+j)*r) = s+(a+(i+j))*r by ring]) ht
    exact fun i _ => all i

/-- Take a to be the start of the final run of zeros of the free XOR on
one residue class. If the last XOR is one the product is zero directly.
Otherwise the following strided sum uses only the linear trajectory. -/
theorem delay_prediction (H : Delay A b u v d) (s a k : ℕ) (hs : s ≤ d)
    (reset : ∀ j, a = j+1 → (u+v) (A^[s+j*(d+1)] x) = 1)
    (clear : ∀ i < min n (k+1), (u+v) (A^[s+(a+i)*(d+1)] x) = 0) :
    productAt A b u v x (s+(a+k)*(d+1)) =
      ∑ i ∈ Finset.range (k+1), u (A^[s+(a+i)*(d+1)] x) := by
  have quiet := (suffix_test A x (u+v) s (d+1) a (k+1)).mpr clear
  clear clear
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    have beginRun := quiet 0 (by omega)
    cases a with
    | zero =>
      have low : ∀ j < s, u (A^[j] b) = 0 := fun j hj => by
        rw [H.pulse, ite_eq_right (by omega)]
      rw [gate_formula A b u v x H.same, beginRun, add_zero, one_mul]
      simpa using invisible_until A b u v u s low x
    | succ j =>
      have endRun := reset j rfl
      have one : (1:Bit) + 1 = 0 := by decide
      rw [Nat.add_zero, Nat.succ_mul, ← Nat.add_assoc s (j * (d+1)) (d+1)] at beginRun ⊢
      rw [delay_step A b u v x H, beginRun, add_zero, one_mul,
        gate_formula A b u v x H.same, endRun, one, zero_mul, add_zero]
  | succ k ih =>
    have endRun := quiet (k+1) (by omega)
    have eq : s + (a + (k+1))*(d+1) = s + (a+k)*(d+1) + (d+1) := by ring
    rw [eq] at endRun
    rw [Finset.sum_range_succ, eq, delay_step A b u v x H, endRun, add_zero, one_mul,
        ih (fun i hi => quiet i (by omega)), add_comm]

end Delay

#print axioms nor_truth
#print axioms width
#print axioms simulate
#print axioms one_product
#print axioms parity_frames
#print axioms parity_plus_one
#print axioms observable
#print axioms fastForward
#print axioms first_difference
#print axioms equal_iff
#print axioms finite_trace
#print axioms delay_step
#print axioms suffix_test
#print axioms delay_prediction
end OneAnd
