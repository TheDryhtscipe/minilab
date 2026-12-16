import conjectures.Crossed

/-!
An interval of Crossed.row maps detects existence of a satisfying frame.
The same schedule writes the complement of this answer into an actual delay cell.
All indices are tick indices. The initial R K occupies ticks 0 and 1.
-/
open Crossed
namespace CrossedSearch

/-- The two independent high symbols and the low symbol used below. -/
def R : Pair := (1,1)
def S : Pair := (1,0)
def K : Pair := (0,0)
def act (c : Pair) := move c.1 c.2

section Rows
variable (d : ℕ → Pair)
abbrev A (t : ℕ) := (d t).1
abbrev B (t : ℕ) := (d t).2

/-- Start immediately after the header, independently varying its retained bit. -/
def path (s : Bit) : ℕ → Pair
  | 0 => (s,0)
  | i+1 => act (d (i+2)) (path s i)

def walk (s : Bit) : ℕ → Bit
  | 0 => s
  | i+1 => row (A d) (B d) (i+2) (walk s i)

lemma lifts (h₀ : d 0 = R) (h₁ : d 1 = K) (s : Bit) (i : ℕ) :
    path d s i = block (A d) (B d) (i+2) (walk d s i) := by
  induction i with
  | zero =>
    rw [path, walk, block]
    simp [A, B, h₀, h₁, K, R, expand, show (1:Bit)+1=0 by decide]
  | succ i ih =>
    rw [path, walk, show i+1+2 = i+2+1 by omega, block, row]
    by_cases cut : A d (i+2) = 0
    · rw [ite_eq_left cut, ite_eq_left cut, ← ih]
      change move (A d (i+2)) (B d (i+2)) _ = _
      rw [cut, expand]
      cases i with
      | zero =>
        rw [path]
        exact (by decide : ∀ b c s : Bit, move 0 b (s,0) =
          (0, 0 * (b + (1+c)))) _ _ _
      | succ i =>
        rw [path]
        exact (by decide : ∀ a b c : Bit, ∀ z : Pair, move 0 c (move a b z) =
          ((move a b z).2, (move a b z).2 * (c + (1+a)))) _ _ _ _
    · rw [ite_eq_right cut, ite_eq_right cut, Function.comp_apply, ← ih]
      rfl

def erased (n : ℕ) : Prop :=
  ∃ t, 2 ≤ t ∧ t < n+2 ∧ row (A d) (B d) t 0 = row (A d) (B d) t 1

theorem collision (n : ℕ) : walk d 0 n = walk d 1 n ↔ erased d n := by
  induction n with
  | zero =>
    simp only [walk, erased]
    exact iff_of_false (by decide) (by rintro ⟨t,h,k,_⟩; omega)
  | succ n ih =>
    have split : erased d (n+1) ↔ erased d n ∨
        row (A d) (B d) (n+2) 0 = row (A d) (B d) (n+2) 1 := by
      constructor
      · rintro ⟨t,h,k,e⟩
        by_cases ht : t = n+2
        · subst t; exact Or.inr e
        · exact Or.inl ⟨t,h,by omega,e⟩
      · rintro (⟨t,h,k,e⟩|e)
        · exact ⟨t,h,by omega,e⟩
        · exact ⟨n+2,by omega,by omega,e⟩
    rw [split, ← ih, walk, walk]
    exact (by decide : ∀ a b : Bit, ∀ f : Bit → Bit,
      f a = f b ↔ a = b ∨ f 0 = f 1) _ _ _

lemma actual (h₀ : d 0 = R) (h₁ : d 1 = K) (i : ℕ) :
    history (A d) (B d) (i+2) = path d 1 i := by
  induction i with
  | zero =>
    rw [path, history, history, history]
    unfold A B
    rw [h₀,h₁]
    decide
  | succ i ih =>
    rw [show i+1+2 = i+2+1 by omega, history, ih, path]
    rfl
end Rows

def width (m : ℕ) := 4+2*m
def slot (j : ℕ) := 4+2*j

/-- Each frame begins with the closing R K of the preceding computation. -/
structure Schedule {m : ℕ} (d : ℕ → Pair) (ok : ℕ → Fin m → Bool) : Prop where
  rot : ∀ k, d (width m*k) = R
  cut : ∀ k, d (width m*k+1) = K
  init : ∀ k, d (width m*k+2) = S
  turn : ∀ k, d (width m*k+3) = R
  test : ∀ k j, d (width m*k+slot j.val) = if ok k j then S else K
  back : ∀ k j, d (width m*k+slot (j : Fin m).val+1) = S

section Frames
variable {m : ℕ} {d : ℕ → Pair} {ok : ℕ → Fin m → Bool}

def middle (s : Bit) (good : Bool) : Pair :=
  if s = 0 then (0,1) else if good then (1,0) else (0,0)

lemma pair_step : ∀ s : Bit, ∀ g b : Bool,
    act S (act (if b then S else K) (middle s g)) = middle s (g && b) := by decide

lemma frame (h : Schedule d ok) (s : Bit) (k : ℕ) :
    path d s (width m*(k+1)) =
      (if ∀ j, ok k j = true then 0 else (path d s (width m*k)).1, 0) := by
  let a := width m*k
  have start : path d s a = ((path d s a).1,0) := by
    cases k with
    | zero => simp [a,path]
    | succ k =>
      have e : a = (width m*k+2+2*m)+1+1 := by unfold a width; ring
      rw [e,path,path, show width m*k+2+2*m+1+2 = width m*(k+1)+1 by
        unfold width; ring, show width m*k+2+2*m+2 = width m*(k+1) by unfold width; ring,
        h.rot,h.cut]
      exact (by decide : ∀ z : Pair, act K (act R z) = ((act K (act R z)).1,0)) _
  have core (i : ℕ) (hi : i ≤ m) :
      path d s (a+2+2*i) = middle (path d s a).1
        (decide (∀ j : Fin m, j.val < i → ok k j = true)) := by
    induction i with
    | zero =>
      simp only [path]
      rw [show a+1+2 = width m*k+3 by rfl, h.turn,h.init, start]
      simp only [Nat.not_lt_zero, false_implies, implies_true, decide_true]
      exact (by decide : ∀ b : Bit, act R (act S (b,0)) = middle b true) _
    | succ i ih =>
      let j : Fin m := ⟨i,hi⟩
      rw [show a+2+2*(i+1) = a+2+2*i+1+1 by omega,path,path,
        show a+2+2*i+1+2 = width m*k+slot j.val+1 by unfold a slot j; simp; omega,
        show a+2+2*i+2 = width m*k+slot j.val by unfold a slot j; simp; omega,
        h.back,h.test,ih (by omega), pair_step]
      have split : (∀ r : Fin m, r.val < i+1 → ok k r = true) ↔
          (∀ r : Fin m, r.val < i → ok k r = true) ∧ ok k j = true := by
        constructor
        · intro H; exact ⟨fun r hr => H r (by omega),H j (by unfold j; simp)⟩
        · rintro ⟨H,J⟩ r hr
          by_cases e : r.val < i
          · exact H r e
          · have : r = j := Fin.ext (by unfold j; simp; omega)
            rwa [this]
      apply congrArg
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,split]
  have last := core m le_rfl
  simp only [Fin.isLt, true_implies] at last
  rw [show width m*(k+1) = a+2+2*m+1+1 by unfold a width; ring,path,path,
    show a+2+2*m+1+2 = width m*(k+1)+1 by unfold a width; ring,
    show a+2+2*m+2 = width m*(k+1) by unfold a width; ring,h.cut,h.rot,last]
  by_cases all : ∀ j, ok k j = true
  · rw [ite_eq_left all,decide_eq_true all]
    exact (by decide : ∀ b : Bit, act K (act R (middle b true)) = (0,0)) _
  · rw [ite_eq_right all,decide_eq_false all]
    exact (by decide : ∀ b : Bit, act K (act R (middle b false)) = (b,0)) _

def hit (ok : ℕ → Fin m → Bool) (N : ℕ) := ∃ k < N, ∀ j, ok k j = true

open Classical in
theorem frames (h : Schedule d ok) (s : Bit) (N : ℕ) :
    path d s (width m*N) = (if hit ok N then 0 else s, 0) := by
  classical
  induction N with
  | zero => simp [path, hit]
  | succ n ih =>
    have e : hit ok (n+1) ↔ hit ok n ∨ ∀ j, ok n j = true := by
      unfold hit
      constructor
      · rintro ⟨k,hk,H⟩
        by_cases eq : k = n
        · subst k; exact Or.inr H
        · exact Or.inl ⟨k,by omega,H⟩
      · rintro (⟨k,hk,H⟩ | H)
        · exact ⟨k,by omega,H⟩
        · exact ⟨n,by omega,H⟩
    rw [frame h,ih]
    by_cases q : ∀ j, ok n j = true <;> simp [e,q]
end Frames

theorem detect {m : ℕ} {d : ℕ → Pair} {ok : ℕ → Fin m → Bool}
    (h : Schedule d ok) (N : ℕ) :
    (erased d (width m*N) ↔ hit ok N) ∧
    ((history (A d) (B d) (width m*N+2)).1 = 0 ↔ hit ok N) := by
  have r : d 0 = R := by simpa using h.rot 0
  have c : d 1 = K := by simpa using h.cut 0
  have read (s : Bit) : walk d s (width m*N) = (path d s (width m*N)).1 := by
    rw [lifts d r c s,block]
    simp [A,h.cut,K,expand]
  rw [← collision,read,read,actual d r c,frames h,frames h]
  by_cases H : hit ok N <;> simp [H]


section Driver
variable {m : ℕ} {I : Type} (p : I → ℕ) (scope : Fin m → Finset I)
  (C : (I → Bool) → Fin m → Bool)

def base (r : ℕ) : Pair :=
  if r = 1 then K else if r = 0 ∨ r = 3 then R else S

def checkAt (k : ℕ) := C (decode p (residues p k))

def delta (j : Fin m) (r k : ℕ) : Pair :=
  if r = slot j.val then (if checkAt p C k j then 0 else (1,0)) else 0

def signal (t : ℕ) : Pair := base (t % width m) +
  ∑ j, delta p C j (t % width m) (t / width m)

lemma atSlot (k r : ℕ) (hr : r < width m) :
    signal p C (width m*k+r) = base r + ∑ j, delta p C j r k := by
  rw [signal,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,
    Nat.mul_add_div (show width m > 0 by unfold width; omega),Nat.div_eq_of_lt hr,add_zero]

lemma plain (k r : ℕ) (hr : r < width m) (skip : ∀ j : Fin m, r ≠ slot j.val) :
    signal p C (width m*k+r) = base r := by
  rw [atSlot p C k r hr]
  simp [delta,skip]

theorem schedule : Schedule (signal p C) (checkAt p C) := by
  have low (k r : ℕ) (hr : r < 4) : signal p C (width m*k+r) = base r :=
    plain p C k r (by unfold width; omega) (by intro j; unfold slot; omega)
  constructor
  · intro k; exact low k 0 (by decide)
  · intro k; exact low k 1 (by decide)
  · intro k; exact low k 2 (by decide)
  · intro k; exact low k 3 (by decide)
  · intro k j
    rw [atSlot p C k _ (by unfold width slot; omega),Finset.sum_eq_single j]
    · have large : ∀ r, 4 ≤ r → base r = S := by
        intro r h
        rw [base,ite_eq_right (by omega),ite_eq_right (by omega)]
      rw [large _ (by unfold slot; omega),delta,ite_eq_left rfl]
      cases checkAt p C k j <;> decide
    · intro i _ ne
      unfold delta
      rw [ite_eq_right (show slot j.val ≠ slot i.val by
        intro e; apply ne; apply Fin.ext; unfold slot at e; omega)]
    · simp
  · intro k j
    rw [add_assoc,plain p C _ _ (by unfold width slot; omega)
      (by intro i; unfold slot; omega)]
    unfold base slot
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- One pair of bits per local clock cell. The extra clock gives the base schedule. -/
def supportAt : Option (Fin m) → Finset I
  | none => ∅
  | some j => scope j

abbrev period (j : Option (Fin m)) := width m * ∏ i ∈ supportAt scope j, p i
abbrev Registers := ∀ j, ZMod (period p scope j) → Pair

def initial : Registers p scope
  | none, z => base (z.val % width m)
  | some j, z => delta p C j (z.val % width m) (z.val / width m)

def shift : Registers p scope →ₗ[Bit] Registers p scope where
  toFun x j z := x j (z+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read : Registers p scope →ₗ[Bit] Pair where
  toFun x := ∑ j, x j 0
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.smul_sum]

def driven (t : ℕ) := read p scope ((shift p scope)^[t] (initial p scope C))

lemma spin (x : Registers p scope) (t : ℕ) (j) (z : ZMod (period p scope j)) :
    ((shift p scope)^[t] x) j z = x j (z+t) := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change ((shift p scope)^[t] x) j (z+1) = _
    rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod _)]

variable [∀ i, NeZero (p i)]
instance nonzero (j : Option (Fin m)) : NeZero (period p scope j) :=
  ⟨ne_of_gt (Nat.mul_pos (by unfold width; omega) (Finset.prod_pos
    (fun i _ => NeZero.pos (p i))))⟩

def LocalC := ∀ j x y, (∀ i ∈ scope j, x i = y i) → C x j = C y j

theorem driver_eq (loc : LocalC scope C) : driven p scope C = signal p C := by
  funext t
  change (∑ j, ((shift p scope)^[t] (initial p scope C)) j 0) = _
  simp only [spin,zero_add,Fintype.sum_option,initial,signal,ZMod.val_natCast,
    period,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have eq : checkAt p C (t / width m % ∏ i ∈ supportAt scope (some j), p i) j =
      checkAt p C (t / width m) j := by
    apply loc
    intro i hi
    let n := ∏ a ∈ scope j, p a
    have : NeZero n := ⟨ne_of_gt (Finset.prod_pos (fun a _ => NeZero.pos (p a)))⟩
    have e := project (n := n) (Finset.dvd_prod_of_mem p hi) (t / width m)
    rw [ZMod.val_natCast] at e
    unfold decode residues
    change decide (((t / width m % n : ℕ) : ZMod (p i)) = 1) = _
    rw [e]
  unfold delta
  rw [eq]


variable [Fintype I]

theorem coverage (hp : Pairwise (Function.onFun Nat.Coprime p)) (large : ∀ i, 1 < p i) :
    hit (checkAt p C) (∏ i, p i) ↔ ∃ x, ∀ j, C x j = true := by
  constructor
  · rintro ⟨k,_,H⟩
    exact ⟨decode p (residues p k),H⟩
  · rintro ⟨x,hx⟩
    have : NeZero (∏ i, p i) :=
      ⟨ne_of_gt (Finset.prod_pos (fun i _ => NeZero.pos (p i)))⟩
    let e := ZMod.prodEquivPi p hp
    let z := e.symm (encode p x)
    have eq : residues p z.val = encode p x := by
      have h := e.apply_symm_apply (encode p x)
      change e z = _ at h
      calc
        _ = e (z.val : ZMod (∏ i, p i)) := by rw [map_natCast]; rfl
        _ = _ := by rw [ZMod.natCast_zmod_val,h]
    refine ⟨z.val,z.val_lt,?_⟩
    have back : decode p (encode p x) = x := by
      funext i
      have : Fact (1 < p i) := ⟨large i⟩
      unfold decode encode
      cases x i <;> simp
    unfold checkAt
    rwa [eq, back]

/-- No promise on multiplicity. The existential predicate uses an ordinary Boolean witness. -/
theorem sat (hp : Pairwise (Function.onFun Nat.Coprime p)) (large : ∀ i, 1 < p i)
    (loc : LocalC scope C) :
    let n := width m * ∏ i, p i
    let d := driven p scope C
    (erased d n ↔ ∃ x, ∀ j, C x j = true) ∧
    ((history (A d) (B d) (n+2)).1 = 0 ↔ ∃ x, ∀ j, C x j = true) := by
  rw [driver_eq p scope C loc]
  exact ⟨(detect (schedule p C) _).1.trans (coverage p C hp large),
    (detect (schedule p C) _).2.trans (coverage p C hp large)⟩

omit [Fintype I] [∀ i, NeZero (p i)] in
theorem cells (small : ∀ j, (scope j).card ≤ 3)
    (M : ℕ) (pos : 0 < M) (bound : ∀ i, p i ≤ M) :
    2 + 2 * (∑ j, period p scope j) ≤ 2 + 2 * ((m+1) * (width m * M^3)) := by
  have bound' (j : Option (Fin m)) : period p scope j ≤ width m * M^3 := by
    apply Nat.mul_le_mul_left
    have hs : (supportAt scope j).card ≤ 3 := by
      cases j with
      | none => simp [supportAt]
      | some j => exact small j
    exact (Finset.prod_le_pow_card _ p M (fun i _ => bound i)).trans
      (Nat.pow_le_pow_right pos hs)
  have hl := Finset.sum_le_card_nsmul Finset.univ (period p scope) (width m * M^3)
    (fun j _ => bound' j)
  simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul] at hl
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) 2
end Driver

section Machine
variable {V : Type} [AddCommGroup V] [Module Bit V]
  (D : V →ₗ[Bit] V) (readout : V →ₗ[Bit] Pair)

def linear : V × Pair →ₗ[Bit] V × Pair where
  toFun y := (D y.1,y.2.2,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def inject (V : Type) [AddCommGroup V] : V × Pair := (0,0,1)
def left : V × Pair →ₗ[Bit] Bit where
  toFun y := (readout y.1).1 + y.2.2
  map_add' _ _ := by simp; ac_rfl
  map_smul' _ _ := by simp [mul_add]
def right : V × Pair →ₗ[Bit] Bit where
  toFun y := (readout y.1).2 + y.2.1
  map_add' _ _ := by simp; ac_rfl
  map_smul' _ _ := by simp [mul_add]

def tick (y : V × Pair) :=
  linear D y + (left readout y * right readout y) • inject V

theorem impulses :
    linear D (linear D (inject V)) = 0 ∧ left readout (inject V) = 1 ∧
    left readout (linear D (inject V)) = 0 ∧ right readout (inject V) = 0 ∧
    right readout (linear D (inject V)) = 1 := by
  simp [left,right,linear,inject]

theorem evolve (x : V) (t : ℕ) :
    let d := fun i => readout (D^[i] x)
    (tick D readout)^[t] (x,0) = (D^[t] x,history (A d) (B d) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    simp [tick,linear,left,right,inject,history,move,A,B,Function.iterate_succ_apply']
end Machine

theorem coordinate {m : ℕ} {I : Type} [Fintype I] (p : I → ℕ) [∀ i, NeZero (p i)]
    (scope : Fin m → Finset I) (C : (I → Bool) → Fin m → Bool)
    (hp : Pairwise (Function.onFun Nat.Coprime p)) (large : ∀ i, 1 < p i)
    (loc : LocalC scope C) :
    ((tick (shift p scope) (read p scope))^[width m * (∏ i, p i) + 2]
      (initial p scope C,0)).2.1 = 0 ↔ ∃ x, ∀ j, C x j = true := by
  rw [evolve]
  exact (sat p scope C hp large loc).2


/-- Discover coordinates by first visit along the rotation orbit.
The search bound is the size of the binary history space. -/
def orbit := (List.range 4).map fun k => (act R)^[k] (0,0)
def number (z : Pair) := orbit.idxOf z

theorem discover :
    orbit.dedup.length = 3 ∧
    (∀ z : Pair, z ∈ orbit ↔ z.1*z.2 = 0) ∧
    (∀ z : Pair, act R z ∈ orbit ∧ act S z ∈ orbit) ∧
    (∀ z : Pair, z ∈ orbit →
      (number z : Tri) = value z ∧
      (number (act R z) : Tri) = (number z : Tri) + 1 ∧
      (number (act S z) : Tri) = -(number z : Tri) ∧
      (number (act S (act K z)) : Tri) =
        (if number z = 1 then 1 else 0)) := by decide

/-- The normalisation at 00 and the advancing generator force all labels. -/
theorem forced (f : Pair → Tri) (zero : f (0,0) = 0)
    (advance : ∀ z ∈ orbit, f (act R z) = f z + 1) (z : Pair) (hz : z ∈ orbit) :
    f z = (number z : Tri) := by
  obtain ⟨k,km,rfl⟩ := List.mem_map.mp hz
  have byIndex (j : ℕ) (h : j < 4) : f ((act R)^[j] (0,0)) = (j : Tri) := by
    induction j with
    | zero => simpa using zero
    | succ j ih =>
      rw [Function.iterate_succ_apply',advance _ (List.mem_map.mpr
        ⟨j,List.mem_range.mpr (by omega),rfl⟩),ih (by omega),Nat.cast_succ]
  have hk := List.mem_range.mp km
  rw [byIndex k hk]
  have small : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> decide

/-- An arbitrary frame, including one after a previous reset, is checked with
two fresh choices. This excludes spurious resets even after a successful frame. -/
theorem frame_interval {m : ℕ} {d : ℕ → Pair} {ok : ℕ → Fin m → Bool}
    (h : Schedule d ok) (k : ℕ) :
    (∃ t, width m*k+2 ≤ t ∧ t < width m*(k+1)+2 ∧
      row (A d) (B d) t 0 = row (A d) (B d) t 1) ↔ ∀ j, ok k j = true := by
  let a := width m*k
  let e := fun t => d (a+t)
  have sched : Schedule e (fun i => ok (k+i)) := by
    constructor
    · intro i; unfold e a; rw [← Nat.mul_add,h.rot]
    · intro i; unfold e a; rw [← add_assoc,← Nat.mul_add,h.cut]
    · intro i; unfold e a; rw [← add_assoc,← Nat.mul_add,h.init]
    · intro i; unfold e a; rw [← add_assoc,← Nat.mul_add,h.turn]
    · intro i j; unfold e a; rw [← add_assoc,← Nat.mul_add,h.test]
    · intro i j; unfold e a; rw [← add_assoc,← add_assoc,← Nat.mul_add,h.back]
  have bl (i : ℕ) : block (A e) (B e) (i+2) = block (A d) (B d) (a+(i+2)) := by
    induction i with
    | zero =>
      rw [show a+(0+2)=a+1+1 by omega, block]
      conv_rhs => rw [block]
      funext s
      simp [A,B,e,a,h.cut,expand,K]
    | succ i ih =>
      rw [show i+1+2=i+2+1 by omega,← add_assoc,block,ih]
      conv_rhs => rw [block]
      unfold expand A B e
      rw [show a+(i+2)-1=a+(i+2-1) by omega]
  have rows (t : ℕ) (ht : 2 ≤ t) (s : Bit) :
      row (A e) (B e) t s = row (A d) (B d) (a+t) s := by
    obtain ⟨i,rfl⟩ : ∃ i, t = i+2 := ⟨t-2,by omega⟩
    rw [row,row,bl]
  have one := (detect sched 1).1
  simp only [mul_one,hit,Nat.lt_one_iff,exists_eq_left,add_zero] at one
  rw [← one,Nat.mul_succ]
  change (∃ t, a+2 ≤ t ∧ t < a+width m+2 ∧ _) ↔ _
  constructor
  · rintro ⟨t,l,u,H⟩
    refine ⟨t-a,by omega,by omega,?_⟩
    rw [rows _ (by omega),rows _ (by omega),show a+(t-a)=t by omega,H]
  · rintro ⟨t,l,u,H⟩
    rw [rows t l,rows t l] at H
    exact ⟨a+t,by omega,by omega,H⟩

#print axioms discover
#print axioms forced
#print axioms frame_interval
#print axioms lifts
#print axioms collision
#print axioms frame
#print axioms detect
#print axioms schedule
#print axioms driver_eq
#print axioms coverage
#print axioms sat
#print axioms cells
#print axioms impulses
#print axioms coordinate
end CrossedSearch
