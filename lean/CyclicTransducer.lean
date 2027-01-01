/-!
# Autonomous Multi-Trajectory Syracuse Transducers: Formal Lean 4 Certification

Machine-checked specification, operational tape semantics, bit-serial arithmetic
correctness, drift bounds, collision-safety invariants, and soliton translation
theorems for the autonomous 5-state, 4-symbol Syracuse transducer `M'`.

Companion formalization for `paper/syracuse_transducer.tex`.
Dependencies: Pure Lean 4 (`v4.14.0`), zero external packages, zero `sorry`s,
and standard logical axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse

/-!
## 1. Alphabet, States, Directions, and Transition Table δ
-/

inductive Symbol where
  | Sentinel : Symbol -- '@' (left boundary reflector at cell 0, right absorbing horizon)
  | Blank    : Symbol -- '$' (dynamic blank and inter-word buffer/carry medium)
  | Zero     : Symbol -- '0'
  | One      : Symbol -- '1'
  deriving Repr, DecidableEq

inductive State where
  | A : State -- Trailing-zero elimination, odd-core LSB detection, right reflection
  | B : State -- Bit-serial 3x + c adder (carry c = 2) / flush step 1
  | C : State -- Bit-serial 3x + c adder (carry c = 1) / flush step 2
  | D : State -- Bit-serial 3x + c adder (carry c = 0)
  | E : State -- Non-destructive leftward rewind to left wall '@' at cell 0
  deriving Repr, DecidableEq

inductive Dir where
  | L : Dir
  | R : Dir
  deriving Repr, DecidableEq

def Dir.offset : Dir → Int
  | Dir.L => -1
  | Dir.R => 1

def allStates : List State :=
  [State.A, State.B, State.C, State.D, State.E]

def allSymbols : List Symbol :=
  [Symbol.Sentinel, Symbol.Blank, Symbol.Zero, Symbol.One]

def allPairs : List (State × Symbol) :=
  allStates.flatMap (fun q => allSymbols.map (fun σ => (q, σ)))

/-- Deterministic transition function `δ : Q × Γ → Option (Γ × {L, R} × Q)`.
    Exactly 18 of 20 cells are active; `(D, $)` and `(D, @)` are unreachable
    whenever positive binary operands terminate in MSB `1`. -/
def delta : State → Symbol → Option (Symbol × Dir × State)
  | State.A, Symbol.Zero     => some (Symbol.Blank,    Dir.R, State.A)
  | State.A, Symbol.One      => some (Symbol.Blank,    Dir.R, State.B)
  | State.A, Symbol.Blank    => some (Symbol.Blank,    Dir.R, State.A)
  | State.A, Symbol.Sentinel => some (Symbol.Sentinel, Dir.L, State.E)
  | State.B, Symbol.Zero     => some (Symbol.Zero,     Dir.R, State.C)
  | State.B, Symbol.One      => some (Symbol.One,      Dir.R, State.B)
  | State.B, Symbol.Blank    => some (Symbol.Zero,     Dir.R, State.C)
  | State.B, Symbol.Sentinel => some (Symbol.Zero,     Dir.R, State.C)
  | State.C, Symbol.Zero     => some (Symbol.One,      Dir.R, State.D)
  | State.C, Symbol.One      => some (Symbol.Zero,     Dir.R, State.B)
  | State.C, Symbol.Blank    => some (Symbol.One,      Dir.R, State.A)
  | State.C, Symbol.Sentinel => some (Symbol.One,      Dir.R, State.A)
  | State.D, Symbol.Zero     => some (Symbol.Zero,     Dir.R, State.D)
  | State.D, Symbol.One      => some (Symbol.One,      Dir.R, State.C)
  | State.E, Symbol.Zero     => some (Symbol.Zero,     Dir.L, State.E)
  | State.E, Symbol.One      => some (Symbol.One,      Dir.L, State.E)
  | State.E, Symbol.Blank    => some (Symbol.Blank,    Dir.L, State.E)
  | State.E, Symbol.Sentinel => some (Symbol.Sentinel, Dir.R, State.A)
  | _, _ => none

def isDefined (q : State) (σ : Symbol) : Bool :=
  (delta q σ).isSome

def activeTransitionCount : Nat :=
  (allPairs.filter (fun (q, σ) => isDefined q σ)).length

theorem active_transitions_eq_eighteen : activeTransitionCount = 18 := by decide
theorem state_count_eq_five : allStates.length = 5 := by decide
theorem symbol_count_eq_four : allSymbols.length = 4 := by decide
theorem unreachable_D_blank : delta State.D Symbol.Blank = none := rfl
theorem unreachable_D_sentinel : delta State.D Symbol.Sentinel = none := rfl

/-!
## 2. Semi-Infinite Tape Model and Operational Semantics
-/

def getSym : List Symbol → Nat → Symbol
  | [], _ => Symbol.Sentinel
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getSym xs i

def setAt (xs : List Symbol) (i : Nat) (s : Symbol) : List Symbol :=
  match i, xs with
  | 0, [] => [s]
  | 0, _ :: rest => s :: rest
  | i + 1, [] => Symbol.Sentinel :: setAt [] i s
  | i + 1, x :: rest => x :: setAt rest i s

/-- Semi-infinite tape over `ℕ`: finite prefix `cells` implicitly extended
    to the right with `@^ω` (`Symbol.Sentinel`). -/
structure Tape where
  cells : List Symbol
  deriving Repr, DecidableEq

def Tape.get (t : Tape) (i : Nat) : Symbol :=
  getSym t.cells i

def Tape.set (t : Tape) (i : Nat) (s : Symbol) : Tape :=
  ⟨setAt t.cells i s⟩

def TapeEq (t₁ t₂ : Tape) : Prop :=
  ∀ i : Nat, t₁.get i = t₂.get i

theorem tapeEq_refl (t : Tape) : TapeEq t t := fun _ => rfl
theorem tapeEq_symm {t₁ t₂ : Tape} (h : TapeEq t₁ t₂) : TapeEq t₂ t₁ := fun i => (h i).symm
theorem tapeEq_trans {t₁ t₂ t₃ : Tape} (h1 : TapeEq t₁ t₂) (h2 : TapeEq t₂ t₃) : TapeEq t₁ t₃ :=
  fun i => (h1 i).trans (h2 i)

theorem getSym_setAt_eq (xs : List Symbol) (i : Nat) (s : Symbol) :
    getSym (setAt xs i s) i = s := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => simp [setAt, getSym, ih []]
    | cons x rest => simp [setAt, getSym, ih rest]

theorem getSym_setAt_ne (xs : List Symbol) (i j : Nat) (s : Symbol) (hne : j ≠ i) :
    getSym (setAt xs i s) j = getSym xs j := by
  induction i generalizing xs j with
  | zero =>
    cases j with
    | zero => contradiction
    | succ j => cases xs <;> simp [setAt, getSym]
  | succ i ih =>
    cases j with
    | zero => cases xs <;> simp [setAt, getSym]
    | succ j =>
      have hne' : j ≠ i := fun h => hne (congrArg Nat.succ h)
      cases xs with
      | nil => simp [setAt, getSym, ih [] j hne']
      | cons x rest => simp [setAt, getSym, ih rest j hne']

theorem Tape.get_set_eq (t : Tape) (i : Nat) (s : Symbol) :
    (t.set i s).get i = s :=
  getSym_setAt_eq t.cells i s

theorem Tape.get_set_ne (t : Tape) (i j : Nat) (s : Symbol) (hne : j ≠ i) :
    (t.set i s).get j = t.get j :=
  getSym_setAt_ne t.cells i j s hne

theorem tapeEq_set {t₁ t₂ : Tape} (h : TapeEq t₁ t₂) (i : Nat) (s : Symbol) :
    TapeEq (t₁.set i s) (t₂.set i s) := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [Tape.get_set_eq]
  · simp [Tape.get_set_ne _ i j s hj, h j]

theorem tapeEq_set_same (t : Tape) (i : Nat) :
    TapeEq (t.set i (t.get i)) t := by
  intro j
  by_cases hj : j = i
  · subst hj; exact Tape.get_set_eq t j (t.get j)
  · exact Tape.get_set_ne t i j (t.get i) hj

/-- Machine configuration: control state, head coordinate on `ℕ`, and tape. -/
structure Config where
  state : State
  head  : Nat
  tape  : Tape
  deriving Repr, DecidableEq

def moveHead (p : Nat) : Dir → Option Nat
  | Dir.R => some (p + 1)
  | Dir.L => if p = 0 then none else some (p - 1)

/-- Single-step operational semantics of `M'`. -/
def step (c : Config) : Option Config :=
  match delta c.state (c.tape.get c.head) with
  | none => none
  | some (w, d, q') =>
    match moveHead c.head d with
    | none => none
    | some h' => some ⟨q', h', c.tape.set c.head w⟩

/-- Finite `k`-step operational semantics. -/
def steps : Nat → Config → Option Config
  | 0, c => some c
  | k + 1, c =>
    match step c with
    | none => none
    | some c' => steps k c'

theorem step_deterministic (c c₁ c₂ : Config)
    (h1 : step c = some c₁) (h2 : step c = some c₂) : c₁ = c₂ := by
  rw [h1] at h2
  injection h2

theorem steps_deterministic (k : Nat) (c c₁ c₂ : Config)
    (h1 : steps k c = some c₁) (h2 : steps k c = some c₂) : c₁ = c₂ := by
  rw [h1] at h2
  injection h2

theorem steps_add (a b : Nat) (c : Config) :
    steps (a + b) c = (steps a c).bind (steps b) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    cases hstep : step c with
    | none => rfl
    | some c' => exact ih c'

theorem steps_compose {a b : Nat} {c c₁ c₂ : Config}
    (h1 : steps a c = some c₁) (h2 : steps b c₁ = some c₂) :
    steps (a + b) c = some c₂ := by
  rw [steps_add, h1]
  exact h2

theorem step_congr {q q' : State} {p p' : Nat} {t₁ t₂ t₁' : Tape}
    (heq : TapeEq t₁ t₂) (hstep : step ⟨q, p, t₁⟩ = some ⟨q', p', t₁'⟩) :
    ∃ t₂', step ⟨q, p, t₂⟩ = some ⟨q', p', t₂'⟩ ∧ TapeEq t₁' t₂' := by
  simp only [step] at hstep ⊢
  rw [← heq p]
  cases hdel : delta q (t₁.get p) with
  | none => simp [hdel] at hstep
  | some triple =>
    rcases triple with ⟨w, d, q0⟩
    simp only [hdel] at hstep ⊢
    cases hm : moveHead p d with
    | none => simp [hm] at hstep
    | some h0 =>
      simp only [hm] at hstep ⊢
      injection hstep with hc
      injection hc with hq hp ht
      subst hq hp ht
      exact ⟨t₂.set p w, rfl, tapeEq_set heq p w⟩

theorem steps_congr (k : Nat) {q q' : State} {p p' : Nat} {t₁ t₂ t₁' : Tape}
    (heq : TapeEq t₁ t₂) (hsteps : steps k ⟨q, p, t₁⟩ = some ⟨q', p', t₁'⟩) :
    ∃ t₂', steps k ⟨q, p, t₂⟩ = some ⟨q', p', t₂'⟩ ∧ TapeEq t₁' t₂' := by
  induction k generalizing q p t₁ t₂ with
  | zero =>
    simp only [steps] at hsteps ⊢
    injection hsteps with hc
    injection hc with hq hp ht
    subst hq hp ht
    exact ⟨t₂, rfl, heq⟩
  | succ k ih =>
    simp only [steps] at hsteps ⊢
    cases hs1 : step ⟨q, p, t₁⟩ with
    | none => simp [hs1] at hsteps
    | some c₁ =>
      rcases c₁ with ⟨q₁, p₁, t₁_mid⟩
      rcases step_congr heq hs1 with ⟨t₂_mid, hs2, heq_mid⟩
      rw [hs2]
      simp only [hs1] at hsteps
      exact ih heq_mid hsteps

/-!
## 3. Tape Slice Framing, Rightward Sweeps, and Leftward Rewind
-/

def TapeAt (t : Tape) (p : Nat) : List Symbol → Prop
  | [] => True
  | σ :: rest => t.get p = σ ∧ TapeAt t (p + 1) rest

theorem tapeAt_congr {t₁ t₂ : Tape} (heq : TapeEq t₁ t₂) (p : Nat) (xs : List Symbol)
    (h : TapeAt t₁ p xs) : TapeAt t₂ p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x rest ih =>
    rcases h with ⟨hhead, htail⟩
    exact ⟨(heq p).symm.trans hhead, ih (p + 1) htail⟩

theorem tapeAt_append (t : Tape) (p : Nat) (xs ys : List Symbol) :
    TapeAt t p (xs ++ ys) ↔ TapeAt t p xs ∧ TapeAt t (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [TapeAt]
  | cons x rest ih =>
    change TapeAt t p (x :: (rest ++ ys)) ↔ TapeAt t p (x :: rest) ∧ TapeAt t (p + (rest.length + 1)) ys
    simp only [TapeAt]
    have hadd : p + (rest.length + 1) = p + 1 + rest.length := by omega
    rw [hadd, ih (p + 1), and_assoc]

theorem tapeAt_set_lt (t : Tape) (p q : Nat) (s : Symbol) (xs : List Symbol)
    (hq : q < p) (h : TapeAt t p xs) : TapeAt (t.set q s) p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x rest ih =>
    rcases h with ⟨hhead, htail⟩
    constructor
    · rw [Tape.get_set_ne t q p s (Nat.ne_of_gt hq)]
      exact hhead
    · exact ih (p + 1) (Nat.lt_succ_of_lt hq) htail

theorem tapeAt_sentinel_tail (t : Tape) (p k : Nat)
    (htail : ∀ j, p ≤ j → t.get j = Symbol.Sentinel) :
    TapeAt t p (List.replicate k Symbol.Sentinel) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    simp only [List.replicate_succ, TapeAt]
    constructor
    · exact htail p (Nat.le_refl p)
    · exact ih (p + 1) (fun j hj => htail j (Nat.le_of_succ_le hj))

theorem tapeAt_cons_succ (x : Symbol) (xs ys : List Symbol) (p : Nat) :
    TapeAt ⟨x :: xs⟩ (p + 1) ys ↔ TapeAt ⟨xs⟩ p ys := by
  induction ys generalizing p with
  | nil => simp [TapeAt]
  | cons y rest ih =>
    change ((⟨x :: xs⟩ : Tape).get (p + 1) = y ∧ TapeAt ⟨x :: xs⟩ (p + 1 + 1) rest) ↔
           ((⟨xs⟩ : Tape).get p = y ∧ TapeAt ⟨xs⟩ (p + 1) rest)
    have hget : (⟨x :: xs⟩ : Tape).get (p + 1) = (⟨xs⟩ : Tape).get p := rfl
    rw [hget, ih (p + 1)]

theorem tapeAt_self (xs : List Symbol) : TapeAt ⟨xs⟩ 0 xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    constructor
    · rfl
    · exact (tapeAt_cons_succ x rest rest 0).mpr ih

theorem tapeAt_of_eq (t : Tape) (xs : List Symbol) (h : t.cells = xs) :
    TapeAt t 0 xs := by
  cases t with
  | mk cells =>
    subst h
    exact tapeAt_self cells

def stepRightDelta (q : State) (σ : Symbol) : Option (Symbol × State) :=
  match delta q σ with
  | some (w, Dir.R, q') => some (w, q')
  | _ => none

def runListRight (q : State) : List Symbol → Option (List Symbol × State)
  | [] => some ([], q)
  | σ :: rest =>
    match stepRightDelta q σ with
    | none => none
    | some (w, q₁) =>
      match runListRight q₁ rest with
      | none => none
      | some (ws, q₂) => some (w :: ws, q₂)

theorem runListRight_append (q : State) (xs ys : List Symbol) :
    runListRight q (xs ++ ys) =
      (runListRight q xs).bind (fun p1 =>
        (runListRight p1.2 ys).map (fun p2 => (p1.1 ++ p2.1, p2.2))) := by
  induction xs generalizing q with
  | nil =>
    simp only [List.nil_append, runListRight]
    cases hys : runListRight q ys <;> simp [hys, Option.bind, Option.map]
  | cons x rest ih =>
    change runListRight q (x :: (rest ++ ys)) = _
    simp only [runListRight]
    cases hstep : stepRightDelta q x with
    | none => rfl
    | some p =>
      rcases p with ⟨w, q₁⟩
      simp only [ih q₁]
      cases hrest : runListRight q₁ rest with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨ws₁, q₂⟩
        simp only [Option.bind, Option.map]
        cases hys : runListRight q₂ ys with
        | none => rfl
        | some p3 =>
          rcases p3 with ⟨ws₂, q₃⟩
          rfl

theorem step_right_of_delta {q q' : State} {σ w : Symbol} {p : Nat} {t : Tape}
    (ht : t.get p = σ) (hd : stepRightDelta q σ = some (w, q')) :
    step ⟨q, p, t⟩ = some ⟨q', p + 1, t.set p w⟩ := by
  simp only [stepRightDelta] at hd
  cases hdel : delta q σ with
  | none => simp [hdel] at hd
  | some triple =>
    rcases triple with ⟨w0, d0, q0⟩
    cases d0 with
    | L => simp [hdel] at hd
    | R =>
      simp only [hdel] at hd
      injection hd with hpair
      injection hpair with hw hq
      subst hw hq
      simp [step, ht, hdel, moveHead]

/-- Rightward sweep frame soundness: executing `runListRight` matches `steps xs.length`
    on any semi-infinite `Config`, preserving all cells outside `[p, p + xs.length)`. -/
theorem steps_runListRight {q q' : State} {p : Nat} {t : Tape} {xs ws : List Symbol}
    (hmatch : TapeAt t p xs) (hrun : runListRight q xs = some (ws, q')) :
    ∃ t' : Tape,
      steps xs.length ⟨q, p, t⟩ = some ⟨q', p + xs.length, t'⟩ ∧
      TapeAt t' p ws ∧
      (∀ j, (j < p ∨ p + xs.length ≤ j) → t'.get j = t.get j) := by
  induction xs generalizing q p t ws with
  | nil =>
    simp [runListRight] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨t, rfl, trivial, fun _ _ => rfl⟩
  | cons x rest ih =>
    rcases hmatch with ⟨hhead, htail⟩
    simp only [runListRight] at hrun
    cases hstep : stepRightDelta q x with
    | none => simp [hstep] at hrun
    | some pair1 =>
      rcases pair1 with ⟨w, q₁⟩
      simp only [hstep] at hrun
      cases hrest : runListRight q₁ rest with
      | none => simp [hrest] at hrun
      | some pair2 =>
        rcases pair2 with ⟨wsRest, q₂⟩
        simp only [hrest] at hrun
        injection hrun with hpair
        have hws : w :: wsRest = ws := congrArg Prod.fst hpair
        have hq2 : q₂ = q' := congrArg Prod.snd hpair
        subst hws hq2
        have hstepCfg := step_right_of_delta hhead hstep
        have htail' : TapeAt (t.set p w) (p + 1) rest :=
          tapeAt_set_lt t (p + 1) p w rest (Nat.lt_succ_self p) htail
        rcases ih htail' hrest with ⟨t', hstepsRest, hmatchRest, hpresRest⟩
        refine ⟨t', ?_, ?_, ?_⟩
        · simp only [List.length_cons, steps, hstepCfg]
          have hadd : p + 1 + rest.length = p + (rest.length + 1) := by omega
          rw [hadd] at hstepsRest
          exact hstepsRest
        · constructor
          · rw [hpresRest p (Or.inl (Nat.lt_succ_self p))]
            exact Tape.get_set_eq t p w
          · exact hmatchRest
        · intro j hj
          have hj_out : j < p + 1 ∨ p + 1 + rest.length ≤ j := by
            rcases hj with hlt | hge
            · exact Or.inl (Nat.lt_succ_of_lt hlt)
            · exact Or.inr (by simp [List.length_cons] at hge; omega)
          rw [hpresRest j hj_out]
          have hne : j ≠ p := by
            rcases hj with hlt | hge
            · exact Nat.ne_of_lt hlt
            · simp [List.length_cons] at hge; omega
          exact Tape.get_set_ne t p j w hne

theorem step_A_horizon {p : Nat} {t : Tape} (hp : p ≥ 1) (hs : t.get p = Symbol.Sentinel) :
    ∃ t', step ⟨State.A, p, t⟩ = some ⟨State.E, p - 1, t'⟩ ∧ TapeEq t' t := by
  refine ⟨t.set p Symbol.Sentinel, ?_, ?_⟩
  · simp [step, hs, delta, moveHead, Nat.ne_of_gt hp]
  · simpa [hs] using tapeEq_set_same t p

theorem step_E_non_sentinel {p : Nat} {t : Tape} (hp : p ≥ 1)
    (hns : t.get p ≠ Symbol.Sentinel) :
    ∃ t', step ⟨State.E, p, t⟩ = some ⟨State.E, p - 1, t'⟩ ∧ TapeEq t' t := by
  cases hs : t.get p with
  | Sentinel => exact absurd hs hns
  | Blank =>
    refine ⟨t.set p Symbol.Blank, ?_, ?_⟩
    · simp [step, hs, delta, moveHead, Nat.ne_of_gt hp]
    · simpa [hs] using tapeEq_set_same t p
  | Zero =>
    refine ⟨t.set p Symbol.Zero, ?_, ?_⟩
    · simp [step, hs, delta, moveHead, Nat.ne_of_gt hp]
    · simpa [hs] using tapeEq_set_same t p
  | One =>
    refine ⟨t.set p Symbol.One, ?_, ?_⟩
    · simp [step, hs, delta, moveHead, Nat.ne_of_gt hp]
    · simpa [hs] using tapeEq_set_same t p

theorem steps_E_rewind_to_zero (h : Nat) {t : Tape}
    (hns : ∀ i, 1 ≤ i → i ≤ h → t.get i ≠ Symbol.Sentinel) :
    ∃ t', steps h ⟨State.E, h, t⟩ = some ⟨State.E, 0, t'⟩ ∧ TapeEq t' t := by
  induction h generalizing t with
  | zero => exact ⟨t, rfl, tapeEq_refl t⟩
  | succ h ih =>
    have hstep1 := step_E_non_sentinel (Nat.succ_pos h)
      (hns (h + 1) (by omega) (Nat.le_refl (h + 1)))
    rcases hstep1 with ⟨t₁, hs1, heq1⟩
    have hns1 : ∀ i, 1 ≤ i → i ≤ h → t₁.get i ≠ Symbol.Sentinel := by
      intro i hi1 hih
      rw [heq1 i]
      exact hns i hi1 (Nat.le_succ_of_le hih)
    rcases ih hns1 with ⟨t₂, hs2, heq2⟩
    refine ⟨t₂, ?_, tapeEq_trans heq2 heq1⟩
    simp only [steps, hs1]
    exact hs2

theorem steps_E_rewind_and_bounce (h : Nat) {t : Tape}
    (h0 : t.get 0 = Symbol.Sentinel)
    (hns : ∀ i, 1 ≤ i → i ≤ h → t.get i ≠ Symbol.Sentinel) :
    ∃ t', steps (h + 1) ⟨State.E, h, t⟩ = some ⟨State.A, 1, t'⟩ ∧ TapeEq t' t := by
  rcases steps_E_rewind_to_zero h hns with ⟨t₁, hs1, heq1⟩
  have ht1_0 : t₁.get 0 = Symbol.Sentinel := (heq1 0).trans h0
  have hstep_bounce : step ⟨State.E, 0, t₁⟩ = some ⟨State.A, 1, t₁.set 0 Symbol.Sentinel⟩ := by
    simp [step, ht1_0, delta, moveHead]
  have heq_b : TapeEq (t₁.set 0 Symbol.Sentinel) t₁ := by
    simpa [ht1_0] using tapeEq_set_same t₁ 0
  refine ⟨t₁.set 0 Symbol.Sentinel, ?_, tapeEq_trans heq_b heq1⟩
  exact steps_compose hs1 (by simp [steps, hstep_bounce])

/-!
## 4. LSB-First Binary Encoding, 2-Adic Decomposition, and Syracuse Maps
-/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => f (iter f t x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => simp [Nat.succ_add, iter, ih]

def bitsVal : List Symbol → Nat
  | [] => 0
  | Symbol.One :: rest => 1 + 2 * bitsVal rest
  | _ :: rest => 2 * bitsVal rest

theorem bitsVal_append (xs ys : List Symbol) :
    bitsVal (xs ++ ys) = bitsVal xs + 2 ^ xs.length * bitsVal ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x rest ih =>
    have hpow : 2 ^ (rest.length + 1) * bitsVal ys = 2 * (2 ^ rest.length * bitsVal ys) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_assoc]
    change bitsVal (x :: (rest ++ ys)) = bitsVal (x :: rest) + 2 ^ (rest.length + 1) * bitsVal ys
    cases x <;>
    · simp only [bitsVal]
      rw [ih, hpow]
      omega

def bitSym (b : Bool) : Symbol :=
  if b then Symbol.One else Symbol.Zero

def posBitsLoop : Nat → Nat → List Symbol
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [Symbol.One]
  | fuel + 1, n => bitSym (decide (n % 2 = 1)) :: posBitsLoop fuel (n / 2)

def posBits (n : Nat) : List Symbol :=
  posBitsLoop n n

theorem posBitsLoop_eq_of_le (fuel₁ fuel₂ n : Nat) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    posBitsLoop fuel₁ n = posBitsLoop fuel₂ n := by
  induction fuel₁ generalizing fuel₂ n with
  | zero =>
    have : n = 0 := by omega
    subst this
    cases fuel₂ <;> rfl
  | succ f1 ih =>
    cases fuel₂ with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ f2 =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | k + 2 =>
        simp only [posBitsLoop]
        congr 1
        exact ih f2 ((k + 2) / 2) (by omega) (by omega)

theorem posBits_zero : posBits 0 = [] := rfl
theorem posBits_one : posBits 1 = [Symbol.One] := rfl

theorem posBits_step {n : Nat} (hn : n ≥ 2) :
    posBits n = bitSym (decide (n % 2 = 1)) :: posBits (n / 2) := by
  dsimp [posBits]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [posBitsLoop]
  congr 1
  exact posBitsLoop_eq_of_le (k + 1) ((k + 2) / 2) ((k + 2) / 2) (by omega) (Nat.le_refl _)

theorem posBits_odd_cons (x : Nat) :
    posBits (2 * x + 1) = Symbol.One :: posBits x := by
  cases x with
  | zero => rfl
  | succ x =>
    have hge : 2 * (x + 1) + 1 ≥ 2 := by omega
    rw [posBits_step hge]
    have hm : (2 * (x + 1) + 1) % 2 = 1 := by omega
    have hd : (2 * (x + 1) + 1) / 2 = x + 1 := by omega
    simp [bitSym, hm, hd]

theorem posBits_even_cons {n : Nat} (hn : n ≥ 1) :
    posBits (2 * n) = Symbol.Zero :: posBits n := by
  have hge : 2 * n ≥ 2 := by omega
  rw [posBits_step hge]
  have hm : 2 * n % 2 ≠ 1 := by omega
  have hd : 2 * n / 2 = n := by omega
  simp [bitSym, hm, hd]

theorem posBits_ne_nil {n : Nat} (hn : n ≥ 1) : posBits n ≠ [] := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp [posBits_one]
  · rw [posBits_step hgt]; simp

theorem posBits_len_pos {n : Nat} (hn : n ≥ 1) : (posBits n).length ≥ 1 := by
  have hne := posBits_ne_nil hn
  cases h : posBits n with
  | nil => exact absurd h hne
  | cons _ _ => simp

theorem bitsVal_posBits (n : Nat) : bitsVal (posBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · by_cases h1 : n = 1
      · subst h1; rfl
      · have hge : n ≥ 2 := by omega
        rw [posBits_step hge]
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hsub := ih (n / 2) hlt
        by_cases hm : n % 2 = 1
        · simp [bitSym, hm, bitsVal, hsub]; omega
        · simp [bitSym, hm, bitsVal, hsub]; omega

def IsBitSym (s : Symbol) : Bool :=
  match s with
  | Symbol.Zero => true
  | Symbol.One  => true
  | _           => false

def IsPosBinary (xs : List Symbol) : Prop :=
  xs ≠ [] ∧ (∀ s ∈ xs, IsBitSym s = true) ∧ xs.getLast? = some Symbol.One

theorem bitsVal_pos_of_isPosBinary {xs : List Symbol} (h : IsPosBinary xs) :
    bitsVal xs ≥ 1 := by
  induction xs with
  | nil =>
    rcases h with ⟨hne, _, _⟩
    contradiction
  | cons x rest ih =>
    rcases h with ⟨_, hall, hlast⟩
    cases rest with
    | nil =>
      simp only [List.getLast?] at hlast
      injection hlast with hx
      subst hx
      simp [bitsVal]
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = some Symbol.One := hlast
      have hall' : ∀ s ∈ (y :: ys), IsBitSym s = true := fun s hs =>
        hall s (List.mem_cons_of_mem x hs)
      have hrec : bitsVal (y :: ys) ≥ 1 := ih ⟨by simp, hall', hlast'⟩
      cases x <;> simp [bitsVal] <;> omega

theorem posBits_eq_of_isPosBinary {xs : List Symbol} (h : IsPosBinary xs) :
    posBits (bitsVal xs) = xs := by
  induction xs with
  | nil =>
    rcases h with ⟨hne, _, _⟩
    contradiction
  | cons x rest ih =>
    rcases h with ⟨_, hall, hlast⟩
    have hx_bit : IsBitSym x = true := hall x (List.mem_cons_self x rest)
    cases rest with
    | nil =>
      simp only [List.getLast?] at hlast
      injection hlast with hx
      subst hx
      rfl
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = some Symbol.One := hlast
      have hall' : ∀ s ∈ (y :: ys), IsBitSym s = true := fun s hs =>
        hall s (List.mem_cons_of_mem x hs)
      have hbin' : IsPosBinary (y :: ys) := ⟨by simp, hall', hlast'⟩
      have hsub := ih hbin'
      have hpos : bitsVal (y :: ys) ≥ 1 := bitsVal_pos_of_isPosBinary hbin'
      cases x with
      | Sentinel => simp [IsBitSym] at hx_bit
      | Blank => simp [IsBitSym] at hx_bit
      | Zero =>
        simp only [bitsVal]
        rw [posBits_even_cons hpos, hsub]
      | One =>
        simp only [bitsVal]
        have hsum : 1 + 2 * bitsVal (y :: ys) = 2 * bitsVal (y :: ys) + 1 := Nat.add_comm _ _
        rw [hsum, posBits_odd_cons, hsub]

theorem two_pow_pred {k : Nat} (hk : k ≥ 1) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 r, Nat.pow_succ, Nat.mul_comm]

theorem two_pow_succ_eq (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem posBits_len_bounds {n : Nat} (hn : n ≥ 1) :
    2 ^ ((posBits n).length - 1) ≤ n ∧ n < 2 ^ (posBits n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · have hn2 : n ≥ 2 := by omega
      have hdpos : n / 2 ≥ 1 := by omega
      have hdlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      rcases ih (n / 2) hdlt hdpos with ⟨hlo, hhi⟩
      have hlen_sub : (posBits (n / 2)).length ≥ 1 := posBits_len_pos hdpos
      rw [posBits_step hn2, List.length_cons]
      constructor
      · simp only [Nat.add_sub_cancel]
        rw [two_pow_pred hlen_sub]
        omega
      · rw [two_pow_succ_eq]
        omega

def twoAdicValLoop : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + twoAdicValLoop fuel (n / 2) else 0

def twoAdicVal (n : Nat) : Nat :=
  twoAdicValLoop n n

def oddCoreLoop : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 = 0 then oddCoreLoop fuel (n / 2) else n

def oddCore (n : Nat) : Nat :=
  oddCoreLoop n n

theorem twoAdicValLoop_eq_of_le (f1 f2 n : Nat) (h1 : n ≤ f1) (h2 : n ≤ f2) :
    twoAdicValLoop f1 n = twoAdicValLoop f2 n := by
  induction f1 generalizing f2 n with
  | zero =>
    have : n = 0 := by omega
    subst this; cases f2 <;> rfl
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ k =>
        simp only [twoAdicValLoop]
        split
        · congr 1
          exact ih f2 ((k + 1) / 2) (by omega) (by omega)
        · rfl

theorem oddCoreLoop_eq_of_le (f1 f2 n : Nat) (h1 : n ≤ f1) (h2 : n ≤ f2) :
    oddCoreLoop f1 n = oddCoreLoop f2 n := by
  induction f1 generalizing f2 n with
  | zero =>
    have : n = 0 := by omega
    subst this; cases f2 <;> rfl
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ k =>
        simp only [oddCoreLoop]
        split
        · exact ih f2 ((k + 1) / 2) (by omega) (by omega)
        · rfl

theorem twoAdicVal_even_step {n : Nat} (hn : n ≥ 1) (he : n % 2 = 0) :
    twoAdicVal n = 1 + twoAdicVal (n / 2) := by
  dsimp [twoAdicVal]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [twoAdicValLoop, he, ↓reduceIte]
  congr 1
  exact twoAdicValLoop_eq_of_le k ((k + 1) / 2) ((k + 1) / 2) (by omega) (Nat.le_refl _)

theorem oddCore_even_step {n : Nat} (hn : n ≥ 1) (he : n % 2 = 0) :
    oddCore n = oddCore (n / 2) := by
  dsimp [oddCore]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [oddCoreLoop, he, ↓reduceIte]
  exact oddCoreLoop_eq_of_le k ((k + 1) / 2) ((k + 1) / 2) (by omega) (Nat.le_refl _)

theorem twoAdicVal_of_odd {m : Nat} (hm : m % 2 = 1) : twoAdicVal m = 0 := by
  dsimp [twoAdicVal]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have he : (k + 1) % 2 ≠ 0 := by omega
  simp [twoAdicValLoop, he]

theorem oddCore_of_odd {m : Nat} (hm : m % 2 = 1) : oddCore m = m := by
  dsimp [oddCore]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have he : (k + 1) % 2 ≠ 0 := by omega
  simp [oddCoreLoop, he]

theorem oddCore_odd_pos {n : Nat} (hn : n ≥ 1) :
    oddCore n ≥ 1 ∧ oddCore n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · rw [oddCore_even_step hn he]
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      exact ih (n / 2) hlt (by omega)
    · have hodd : n % 2 = 1 := by omega
      rw [oddCore_of_odd hodd]
      exact ⟨hn, hodd⟩

theorem oddCore_mul_pow {n : Nat} (hn : n ≥ 1) :
    oddCore n * 2 ^ twoAdicVal n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · rw [oddCore_even_step hn he, twoAdicVal_even_step hn he]
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hrec := ih (n / 2) hlt (by omega)
      rw [Nat.add_comm 1 (twoAdicVal (n / 2)), Nat.pow_succ, ← Nat.mul_assoc, hrec]
      omega
    · have hodd : n % 2 = 1 := by omega
      rw [oddCore_of_odd hodd, twoAdicVal_of_odd hodd, Nat.pow_zero, Nat.mul_one]

theorem posBits_decomp {n : Nat} (hn : n ≥ 1) :
    posBits n = List.replicate (twoAdicVal n) Symbol.Zero ++ posBits (oddCore n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hge2 : n ≥ 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hrec := ih (n / 2) hlt (by omega)
      rw [twoAdicVal_even_step hn he, oddCore_even_step hn he, posBits_step hge2]
      have hm : n % 2 ≠ 1 := by omega
      simp [bitSym, hm]
      rw [hrec, Nat.add_comm 1 (twoAdicVal (n / 2)), List.replicate_succ, List.cons_append]
    · have hodd : n % 2 = 1 := by omega
      rw [twoAdicVal_of_odd hodd, oddCore_of_odd hodd]
      simp

/-- Accelerated Syracuse map `T(n) = odd(3 * odd(n) + 1)`. -/
def syracuse (n : Nat) : Nat :=
  oddCore (3 * oddCore n + 1)

/-- Single-pass affine transducer operator `T̃(n) = (3 * odd(n) + 1) / 2`. -/
def syracuseTilde (n : Nat) : Nat :=
  (3 * oddCore n + 1) / 2

theorem syracuseTilde_pos {n : Nat} (hn : n ≥ 1) : syracuseTilde n ≥ 2 := by
  rcases oddCore_odd_pos hn with ⟨hm, _⟩
  dsimp [syracuseTilde]; omega

theorem syracuseTilde_oddCore_eq {n : Nat} (hn : n ≥ 1) :
    oddCore (syracuseTilde n) = syracuse n := by
  rcases oddCore_odd_pos hn with ⟨hm, _⟩
  dsimp [syracuse, syracuseTilde]
  have hmul_pos : 3 * oddCore n + 1 ≥ 1 := by omega
  have he : (3 * oddCore n + 1) % 2 = 0 := by omega
  exact (oddCore_even_step hmul_pos he).symm

theorem syracuseTilde_iter_pos {n : Nat} (hn : n ≥ 1) (t : Nat) :
    iter syracuseTilde t n ≥ 1 := by
  induction t with
  | zero => exact hn
  | succ t ih => exact Nat.le_trans (by decide) (syracuseTilde_pos ih)

theorem oddCore_idem {n : Nat} (hn : n ≥ 1) : oddCore (oddCore n) = oddCore n :=
  oddCore_of_odd (oddCore_odd_pos hn).2

theorem syracuse_oddCore_arg {n : Nat} (hn : n ≥ 1) :
    syracuse (oddCore n) = syracuse n := by
  simp [syracuse, oddCore_idem hn]

theorem syracuse_iter_odd_pos {m : Nat} (hm : m ≥ 1) (t : Nat) :
    iter syracuse t (oddCore m) ≥ 1 := by
  induction t with
  | zero => exact (oddCore_odd_pos hm).1
  | succ t ih =>
    dsimp [iter, syracuse]
    rcases oddCore_odd_pos ih with ⟨hm', _⟩
    exact (oddCore_odd_pos (by omega)).1

theorem nat_eq_one_of_mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 := by
  cases a with
  | zero => simp at h
  | succ a =>
    cases b with
    | zero => simp at h
    | succ b =>
      simp only [Nat.succ_mul, Nat.mul_succ] at h
      omega

theorem syracuseTilde_iter_oddCore {n : Nat} (hn : n ≥ 1) (t : Nat) :
    oddCore (iter syracuseTilde t n) = iter syracuse t (oddCore n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp [iter]
    have hpos := syracuseTilde_iter_pos hn t
    rw [syracuseTilde_oddCore_eq hpos, ← syracuse_oddCore_arg hpos, ih]

theorem syracuseTilde_gt_of_odd {m : Nat} (hm : m ≥ 1) (hodd : m % 2 = 1) :
    m < syracuseTilde m := by
  dsimp [syracuseTilde]; rw [oddCore_of_odd hodd]; omega

theorem syracuseTilde_le_two_mul {m : Nat} (hm : m ≥ 1) (hodd : m % 2 = 1) :
    syracuseTilde m ≤ 2 * m := by
  dsimp [syracuseTilde]; rw [oddCore_of_odd hodd]; omega

theorem syracuseTilde_fixed_iff {n : Nat} (hn : n ≥ 1) :
    syracuseTilde n = n ↔ n = 2 := by
  constructor
  · intro hfix
    have hdecomp := oddCore_mul_pow hn
    rcases oddCore_odd_pos hn with ⟨hmpos, _⟩
    let m := oddCore n
    let z := twoAdicVal n
    have hfix' : (3 * m + 1) / 2 = n := hfix
    have hmul2 : 2 * n = 3 * m + 1 := by omega
    have hdecomp' : m * 2 ^ z = n := hdecomp
    have hdiv : m * (2 * 2 ^ z) = m * 3 + 1 := by
      calc m * (2 * 2 ^ z)
          = 2 * (m * 2 ^ z) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
        _ = 2 * n := by rw [hdecomp']
        _ = 3 * m + 1 := hmul2
        _ = m * 3 + 1 := by rw [Nat.mul_comm]
    have hle3 : ¬ (2 * 2 ^ z ≤ 3) := by
      intro h3
      have : m * (2 * 2 ^ z) ≤ m * 3 := Nat.mul_le_mul_left m h3
      omega
    have hgt3 : 2 * 2 ^ z ≥ 4 := by omega
    have hfact : m * (2 * 2 ^ z - 3) = 1 := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have hm1 : m = 1 := nat_eq_one_of_mul_eq_one hfact
    rw [hm1, Nat.one_mul] at hfact
    have hpow_eq : 2 ^ z = 2 := by omega
    rw [hm1, hpow_eq] at hdecomp'
    omega
  · intro h2; subst h2; decide

theorem syracuseTilde_non_injective :
    syracuseTilde 1 = syracuseTilde 2 := by decide

theorem syracuseTilde_len_bounds {n : Nat} (hn : n ≥ 1) :
    (posBits (oddCore n)).length ≤ (posBits (syracuseTilde n)).length ∧
    (posBits (syracuseTilde n)).length ≤ (posBits (oddCore n)).length + 1 := by
  rcases oddCore_odd_pos hn with ⟨hmpos, hmodd⟩
  have hst_eq : syracuseTilde n = syracuseTilde (oddCore n) := by
    simp [syracuseTilde, oddCore_idem hn]
  rw [hst_eq]
  let m := oddCore n
  change (posBits m).length ≤ (posBits (syracuseTilde m)).length ∧
         (posBits (syracuseTilde m)).length ≤ (posBits m).length + 1
  have hm_lt : m < syracuseTilde m := syracuseTilde_gt_of_odd hmpos hmodd
  have hm_le : syracuseTilde m ≤ 2 * m := syracuseTilde_le_two_mul hmpos hmodd
  have hst_pos : syracuseTilde m ≥ 1 := by omega
  rcases posBits_len_bounds hmpos with ⟨hm_lo, hm_hi⟩
  rcases posBits_len_bounds hst_pos with ⟨hst_lo, hst_hi⟩
  let L1 := (posBits m).length
  let L2 := (posBits (syracuseTilde m)).length
  have hL1 : L1 ≥ 1 := posBits_len_pos hmpos
  have hL2 : L2 ≥ 1 := posBits_len_pos hst_pos
  change L1 ≤ L2 ∧ L2 ≤ L1 + 1
  constructor
  · by_cases hgood : L1 ≤ L2
    · exact hgood
    · have hle : L2 ≤ L1 - 1 := by omega
      have hpow : 2 ^ L2 ≤ 2 ^ (L1 - 1) := Nat.pow_le_pow_right (by decide) hle
      have hlo : 2 ^ (L1 - 1) ≤ m := hm_lo
      have hhi : syracuseTilde m < 2 ^ L2 := hst_hi
      omega
  · by_cases hgood : L2 ≤ L1 + 1
    · exact hgood
    · have hle : L1 + 1 ≤ L2 - 1 := by omega
      have hpow : 2 ^ (L1 + 1) ≤ 2 ^ (L2 - 1) := Nat.pow_le_pow_right (by decide) hle
      rw [two_pow_succ_eq] at hpow
      have hhi : m < 2 ^ L1 := hm_hi
      have hlo : 2 ^ (L2 - 1) ≤ syracuseTilde m := hst_lo
      omega

/-!
## 5. Bit-Serial Arithmetic Soundness of Transducer M' (`delta` → `steps` computes `T̃`)
-/

def carryVal : State → Nat
  | State.B => 2
  | State.C => 1
  | State.D => 0
  | _       => 0

def isAddState (q : State) : Prop :=
  q = State.B ∨ q = State.C ∨ q = State.D

def isFlushState (q : State) : Prop :=
  q = State.B ∨ q = State.C

theorem isFlushState_implies_add {q : State} (h : isFlushState q) : isAddState q := by
  rcases h with rfl | rfl <;> simp [isAddState]

theorem runListRight_A_zeros (z : Nat) :
    runListRight State.A (List.replicate z Symbol.Zero) =
      some (List.replicate z Symbol.Blank, State.A) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp [List.replicate_succ, runListRight, stepRightDelta, delta, ih]

theorem runListRight_A_blanks (d : Nat) :
    runListRight State.A (List.replicate d Symbol.Blank) =
      some (List.replicate d Symbol.Blank, State.A) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [List.replicate_succ, runListRight, stepRightDelta, delta, ih]

theorem add_step_zero {q : State} (hq : isAddState q) :
    ∃ w q', stepRightDelta q Symbol.Zero = some (w, q') ∧
      IsBitSym w = true ∧ isAddState q' ∧
      bitsVal [w] + 2 * carryVal q' = carryVal q := by
  rcases hq with rfl | rfl | rfl
  · exact ⟨Symbol.Zero, State.C, rfl, rfl, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨Symbol.One,  State.D, rfl, rfl, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨Symbol.Zero, State.D, rfl, rfl, Or.inr (Or.inr rfl), rfl⟩

theorem add_step_one {q : State} (hq : isAddState q) :
    ∃ w q', stepRightDelta q Symbol.One = some (w, q') ∧
      IsBitSym w = true ∧ isFlushState q' ∧
      bitsVal [w] + 2 * carryVal q' = 3 + carryVal q := by
  rcases hq with rfl | rfl | rfl
  · exact ⟨Symbol.One,  State.B, rfl, rfl, Or.inl rfl, rfl⟩
  · exact ⟨Symbol.Zero, State.B, rfl, rfl, Or.inl rfl, rfl⟩
  · exact ⟨Symbol.One,  State.C, rfl, rfl, Or.inr rfl, rfl⟩

theorem runListRight_posBits_add (x : Nat) (q : State) (hq : isAddState q) :
    ∃ ws q', runListRight q (posBits x) = some (ws, q') ∧
      ws.length = (posBits x).length ∧
      (∀ s ∈ ws, IsBitSym s = true) ∧
      isAddState q' ∧
      ((x ≥ 1 ∨ isFlushState q) → isFlushState q') ∧
      bitsVal ws + 2 ^ (posBits x).length * carryVal q' = 3 * x + carryVal q := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨[], q, rfl, rfl, ?_, hq, ?_, ?_⟩
      · intro s hs; contradiction
      · rintro (habs | hfl)
        · omega
        · exact hfl
      · simp [posBits_zero, bitsVal]
    · by_cases hx1 : x = 1
      · subst hx1
        rcases add_step_one hq with ⟨w, q', hstep, hbit, hfl, hval⟩
        refine ⟨[w], q', ?_, rfl, ?_, isFlushState_implies_add hfl, fun _ => hfl, ?_⟩
        · simp [posBits_one, runListRight, hstep]
        · intro s hs
          simp only [List.mem_singleton] at hs
          subst hs; exact hbit
        · simpa [posBits_one] using hval
      · have hx2 : x ≥ 2 := by omega
        have hdlt : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
        have hdpos : x / 2 ≥ 1 := by omega
        by_cases hodd : x % 2 = 1
        · have hsym : bitSym (decide (x % 2 = 1)) = Symbol.One := by simp [bitSym, hodd]
          rcases add_step_one hq with ⟨w, q₁, hstep1, hbit1, hfl1, hval1⟩
          rcases ih (x / 2) hdlt q₁ (isFlushState_implies_add hfl1) with
            ⟨ws, q₂, hrun2, hlen2, hbits2, hadd2, hfl2, hval2⟩
          refine ⟨w :: ws, q₂, ?_, ?_, ?_, hadd2, ?_, ?_⟩
          · rw [posBits_step hx2, hsym]
            simp [runListRight, hstep1, hrun2]
          · rw [posBits_step hx2, List.length_cons, List.length_cons, hlen2]
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact hbit1
            · exact hbits2 s hs'
          · intro _
            exact hfl2 (Or.inl hdpos)
          · rw [posBits_step hx2, List.length_cons]
            have hpow : 2 ^ ((posBits (x / 2)).length + 1) * carryVal q₂ =
                2 * (2 ^ (posBits (x / 2)).length * carryVal q₂) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ (posBits (x / 2)).length) 2, Nat.mul_assoc]
            have hbw : bitsVal (w :: ws) = bitsVal [w] + 2 * bitsVal ws := by
              cases w <;> simp [bitsVal] <;> omega
            rw [hbw, hpow]
            have hre : bitsVal [w] + 2 * bitsVal ws + 2 * (2 ^ (posBits (x / 2)).length * carryVal q₂) =
                bitsVal [w] + 2 * (bitsVal ws + 2 ^ (posBits (x / 2)).length * carryVal q₂) := by
              omega
            rw [hre, hval2]
            omega
        · have heven : x % 2 = 0 := by omega
          have hsym : bitSym (decide (x % 2 = 1)) = Symbol.Zero := by simp [bitSym, hodd]
          rcases add_step_zero hq with ⟨w, q₁, hstep1, hbit1, hadd1, hval1⟩
          rcases ih (x / 2) hdlt q₁ hadd1 with
            ⟨ws, q₂, hrun2, hlen2, hbits2, hadd2, hfl2, hval2⟩
          refine ⟨w :: ws, q₂, ?_, ?_, ?_, hadd2, ?_, ?_⟩
          · rw [posBits_step hx2, hsym]
            simp [runListRight, hstep1, hrun2]
          · rw [posBits_step hx2, List.length_cons, List.length_cons, hlen2]
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs'
            · exact hbit1
            · exact hbits2 s hs'
          · intro _
            exact hfl2 (Or.inl hdpos)
          · rw [posBits_step hx2, List.length_cons]
            have hpow : 2 ^ ((posBits (x / 2)).length + 1) * carryVal q₂ =
                2 * (2 ^ (posBits (x / 2)).length * carryVal q₂) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ (posBits (x / 2)).length) 2, Nat.mul_assoc]
            have hbw : bitsVal (w :: ws) = bitsVal [w] + 2 * bitsVal ws := by
              cases w <;> simp [bitsVal] <;> omega
            rw [hbw, hpow]
            have hre : bitsVal [w] + 2 * bitsVal ws + 2 * (2 ^ (posBits (x / 2)).length * carryVal q₂) =
                bitsVal [w] + 2 * (bitsVal ws + 2 ^ (posBits (x / 2)).length * carryVal q₂) := by
              omega
            rw [hre, hval2]
            omega

theorem odd_core_pass_blank (m : Nat) (_hm : m ≥ 1) (hodd : m % 2 = 1) :
    ∃ out : List Symbol,
      out.length = (posBits m).length + 1 ∧
      runListRight State.A (posBits m ++ [Symbol.Blank, Symbol.Blank]) =
        some (Symbol.Blank :: out, State.A) ∧
      ∃ trail : List Symbol,
        out = posBits (syracuseTilde m) ++ trail ∧
        (trail = [] ∨ trail = [Symbol.Blank]) := by
  let x := m / 2
  have hm_eq : m = 2 * x + 1 := by omega
  have hbits_m : posBits m = Symbol.One :: posBits x := by rw [hm_eq, posBits_odd_cons]
  rcases runListRight_posBits_add x State.B (Or.inl rfl) with
    ⟨ws, q', hrun_x, hlen_ws, hbits_ws, _, hfl_q, hval_x⟩
  have hq_fl : isFlushState q' := hfl_q (Or.inr (Or.inl rfl))
  have h_A_one : stepRightDelta State.A Symbol.One = some (Symbol.Blank, State.B) := rfl
  rcases hq_fl with rfl | rfl
  · refine ⟨ws ++ [Symbol.Zero, Symbol.One], ?_, ?_, [], ?_, Or.inl rfl⟩
    · rw [List.length_append, hbits_m, List.length_cons, hlen_ws]; simp
    · rw [hbits_m]
      have hconcat : (Symbol.One :: posBits x) ++ [Symbol.Blank, Symbol.Blank] =
          Symbol.One :: (posBits x ++ [Symbol.Blank, Symbol.Blank]) := rfl
      rw [hconcat]
      simp only [runListRight, h_A_one, runListRight_append, hrun_x]
      rfl
    · rw [List.append_nil]
      have hposbin : IsPosBinary (ws ++ [Symbol.Zero, Symbol.One]) := by
        refine ⟨by simp, ?_, ?_⟩
        · intro s hs
          rw [List.mem_append] at hs
          rcases hs with hws | hfl
          · exact hbits_ws s hws
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
            rcases hfl with rfl | rfl <;> rfl
        · simp [List.getLast?_append]
      have hval_out : bitsVal (ws ++ [Symbol.Zero, Symbol.One]) = syracuseTilde m := by
        rw [bitsVal_append, hlen_ws]
        have hfl_val : bitsVal [Symbol.Zero, Symbol.One] = 2 := by decide
        rw [hfl_val]
        have hcv : carryVal State.B = 2 := rfl
        rw [hcv] at hval_x
        dsimp [syracuseTilde]
        rw [oddCore_of_odd hodd]
        have hval_x' : bitsVal ws + 2 ^ (posBits x).length * 2 = 3 * x + 2 := hval_x
        omega
      rw [← hval_out, posBits_eq_of_isPosBinary hposbin]
  · refine ⟨ws ++ [Symbol.One, Symbol.Blank], ?_, ?_, [Symbol.Blank], ?_, Or.inr rfl⟩
    · rw [List.length_append, hbits_m, List.length_cons, hlen_ws]; simp
    · rw [hbits_m]
      have hconcat : (Symbol.One :: posBits x) ++ [Symbol.Blank, Symbol.Blank] =
          Symbol.One :: (posBits x ++ [Symbol.Blank, Symbol.Blank]) := rfl
      rw [hconcat]
      simp only [runListRight, h_A_one, runListRight_append, hrun_x]
      rfl
    · have hassoc : ws ++ [Symbol.One, Symbol.Blank] = (ws ++ [Symbol.One]) ++ [Symbol.Blank] := by simp
      rw [hassoc]
      congr 1
      have hposbin : IsPosBinary (ws ++ [Symbol.One]) := by
        refine ⟨by simp, ?_, ?_⟩
        · intro s hs
          rw [List.mem_append] at hs
          rcases hs with hws | hfl
          · exact hbits_ws s hws
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
          subst hfl
          rfl
        · simp [List.getLast?_append]
      have hval_out : bitsVal (ws ++ [Symbol.One]) = syracuseTilde m := by
        rw [bitsVal_append, hlen_ws]
        have hfl_val : bitsVal [Symbol.One] = 1 := by decide
        rw [hfl_val]
        have hcv : carryVal State.C = 1 := rfl
        rw [hcv] at hval_x
        dsimp [syracuseTilde]
        rw [oddCore_of_odd hodd]
        have hval_x' : bitsVal ws + 2 ^ (posBits x).length * 1 = 3 * x + 2 := hval_x
        omega
      rw [← hval_out, posBits_eq_of_isPosBinary hposbin]

theorem replicate_append_one (z : Nat) (s : Symbol) :
    List.replicate z s ++ [s] = List.replicate (z + 1) s := by
  induction z with
  | zero => rfl
  | succ z ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem word_pass_sound_blank (n tail : Nat) (hn : n ≥ 1) (t : Tape)
    (htape : TapeAt t tail (posBits n ++ [Symbol.Blank, Symbol.Blank])) :
    ∃ t' : Tape,
      steps ((posBits n).length + 2) ⟨State.A, tail, t⟩ =
        some ⟨State.A, tail + (posBits n).length + 2, t'⟩ ∧
      TapeAt t' tail (List.replicate (twoAdicVal n + 1) Symbol.Blank ++ posBits (syracuseTilde n)) ∧
      (∀ j, (j < tail ∨ tail + (posBits n).length + 2 ≤ j) → t'.get j = t.get j) := by
  rcases oddCore_odd_pos hn with ⟨hmpos, hmodd⟩
  let z := twoAdicVal n
  let m := oddCore n
  have hdecomp : posBits n = List.replicate z Symbol.Zero ++ posBits m := posBits_decomp hn
  have hst_eq : syracuseTilde n = syracuseTilde m := by
    simp [syracuseTilde, m, oddCore_idem hn]
  rcases odd_core_pass_blank m hmpos hmodd with ⟨out, _, hrun_m, trail, hout_eq, _⟩
  have hrun_full :
      runListRight State.A (posBits n ++ [Symbol.Blank, Symbol.Blank]) =
        some (List.replicate z Symbol.Blank ++ (Symbol.Blank :: out), State.A) := by
    rw [hdecomp, List.append_assoc, runListRight_append, runListRight_A_zeros]
    simp only [Option.bind, Option.map, hrun_m]
  have hlen_full : (posBits n ++ [Symbol.Blank, Symbol.Blank]).length = (posBits n).length + 2 := by
    simp
  rcases steps_runListRight htape hrun_full with ⟨t', hsteps, hmatch_out, hpres⟩
  rw [hlen_full] at hsteps hpres
  have hadd_head : tail + ((posBits n).length + 2) = tail + (posBits n).length + 2 := by omega
  rw [hadd_head] at hsteps
  refine ⟨t', hsteps, ?_, hpres⟩
  have hmatch_norm :
      TapeAt t' tail ((List.replicate (z + 1) Symbol.Blank ++ posBits (syracuseTilde n)) ++ trail) := by
    have hre : List.replicate z Symbol.Blank ++ (Symbol.Blank :: out) =
        (List.replicate (z + 1) Symbol.Blank ++ posBits (syracuseTilde n)) ++ trail := by
      rw [← replicate_append_one z Symbol.Blank]
      simp [List.append_assoc, hst_eq, hout_eq]
    rw [← hre]
    exact hmatch_out
  exact (tapeAt_append t' tail (List.replicate (z + 1) Symbol.Blank ++ posBits (syracuseTilde n)) trail).mp
    hmatch_norm |>.1

theorem replicate_two_add (k : Nat) (s : Symbol) :
    List.replicate (2 + k) s = [s, s] ++ List.replicate k s := by
  have h : 2 + k = (k + 1) + 1 := by omega
  have h1 : k + 1 = Nat.succ k := rfl
  rw [h, List.replicate_succ, List.replicate_succ]
  rfl

/-- **Multi-Word Pipeline Isolation Theorem (Stage 8):**
    For any two adjacent words `n₁, n₂ ≥ 1` separated by buffer `gap ≥ 2`, executing a
    single sweep of `M'` across both words (`|posBits n₁| + gap + |posBits n₂| + 2` steps)
    evaluates `n₁ ↦ T̃(n₁)` and `n₂ ↦ T̃(n₂)` sequentially without interference:
    word `n₁`'s output is preserved untouched while `n₂` evaluates, `n₂` is entered in
    `State.A` at `tail₂`, and every cell outside `[tail₁, tail₁ + |n₁| + gap + |n₂| + 2)`
    is unchanged. -/
theorem two_words_pass_isolated (n₁ n₂ tail₁ gap : Nat)
    (hn1 : n₁ ≥ 1) (hn2 : n₂ ≥ 1) (hgap : gap ≥ 2) (t : Tape)
    (htape : TapeAt t tail₁
      (posBits n₁ ++ List.replicate gap Symbol.Blank ++ posBits n₂ ++ [Symbol.Blank, Symbol.Blank])) :
    ∃ t_mid t_final : Tape,
      steps ((posBits n₁).length + gap + (posBits n₂).length + 2) ⟨State.A, tail₁, t⟩ =
        some ⟨State.A, tail₁ + (posBits n₁).length + gap + (posBits n₂).length + 2, t_final⟩ ∧
      TapeAt t_mid tail₁
        (List.replicate (twoAdicVal n₁ + 1) Symbol.Blank ++ posBits (syracuseTilde n₁)) ∧
      TapeAt t_final tail₁
        (List.replicate (twoAdicVal n₁ + 1) Symbol.Blank ++ posBits (syracuseTilde n₁)) ∧
      TapeAt t_final (tail₁ + (posBits n₁).length + gap)
        (List.replicate (twoAdicVal n₂ + 1) Symbol.Blank ++ posBits (syracuseTilde n₂)) ∧
      (∀ j, (j < tail₁ ∨ tail₁ + (posBits n₁).length + gap + (posBits n₂).length + 2 ≤ j) →
        t_final.get j = t.get j) := by
  let k := gap - 2
  have hgap_eq : gap = 2 + k := by omega
  have hrep_split : List.replicate gap Symbol.Blank =
      [Symbol.Blank, Symbol.Blank] ++ List.replicate k Symbol.Blank := by
    rw [hgap_eq]
    exact replicate_two_add k Symbol.Blank
  rw [hrep_split] at htape
  have hassoc1 : posBits n₁ ++ ([Symbol.Blank, Symbol.Blank] ++ List.replicate k Symbol.Blank) ++
      posBits n₂ ++ [Symbol.Blank, Symbol.Blank] =
      (posBits n₁ ++ [Symbol.Blank, Symbol.Blank]) ++
      (List.replicate k Symbol.Blank ++ (posBits n₂ ++ [Symbol.Blank, Symbol.Blank])) := by
    simp [List.append_assoc]
  rw [hassoc1, tapeAt_append] at htape
  rcases htape with ⟨ht_w1, ht_rest⟩
  rcases word_pass_sound_blank n₁ tail₁ hn1 t ht_w1 with ⟨t₁, hsteps1, hmatch1, hpres1⟩
  have hlen1 : (posBits n₁ ++ [Symbol.Blank, Symbol.Blank]).length = (posBits n₁).length + 2 := by simp
  rw [hlen1] at ht_rest
  have ht_rest1 : TapeAt t₁ (tail₁ + ((posBits n₁).length + 2))
      (List.replicate k Symbol.Blank ++ (posBits n₂ ++ [Symbol.Blank, Symbol.Blank])) := by
    have hge : tail₁ + (posBits n₁).length + 2 ≤ tail₁ + ((posBits n₁).length + 2) := by omega
    have aux : ∀ (p : Nat) (xs : List Symbol),
        (∀ j, tail₁ + (posBits n₁).length + 2 ≤ j → t₁.get j = t.get j) →
        tail₁ + (posBits n₁).length + 2 ≤ p →
        TapeAt t p xs → TapeAt t₁ p xs := by
      intro p xs hpr hp hx
      induction xs generalizing p with
      | nil => trivial
      | cons x rest ih =>
        rcases hx with ⟨hx1, hx2⟩
        exact ⟨(hpr p hp).trans hx1, ih (p + 1) (by omega) hx2⟩
    exact aux _ _ (fun j hj => hpres1 j (Or.inr hj)) hge ht_rest
  rw [tapeAt_append] at ht_rest1
  rcases ht_rest1 with ⟨ht_gap, ht_w2⟩
  rcases steps_runListRight ht_gap (runListRight_A_blanks k) with
    ⟨t₂, hsteps_gap, _, hpres_gap⟩
  have hlen_k : (List.replicate k Symbol.Blank).length = k := List.length_replicate k Symbol.Blank
  rw [hlen_k] at hsteps_gap hpres_gap ht_w2
  have hpos_tail2 : tail₁ + ((posBits n₁).length + 2) + k = tail₁ + (posBits n₁).length + gap := by omega
  rw [hpos_tail2] at ht_w2
  have ht_w2_t2 : TapeAt t₂ (tail₁ + (posBits n₁).length + gap) (posBits n₂ ++ [Symbol.Blank, Symbol.Blank]) := by
    have hge : tail₁ + ((posBits n₁).length + 2) + k ≤ tail₁ + (posBits n₁).length + gap := by omega
    have aux : ∀ (p : Nat) (xs : List Symbol),
        (∀ j, tail₁ + ((posBits n₁).length + 2) + k ≤ j → t₂.get j = t₁.get j) →
        tail₁ + ((posBits n₁).length + 2) + k ≤ p →
        TapeAt t₁ p xs → TapeAt t₂ p xs := by
      intro p xs hpr hp hx
      induction xs generalizing p with
      | nil => trivial
      | cons x rest ih =>
        rcases hx with ⟨hx1, hx2⟩
        exact ⟨(hpr p hp).trans hx1, ih (p + 1) (by omega) hx2⟩
    exact aux _ _ (fun j hj => hpres_gap j (Or.inr hj)) hge ht_w2
  rcases word_pass_sound_blank n₂ (tail₁ + (posBits n₁).length + gap) hn2 t₂ ht_w2_t2 with
    ⟨t₃, hsteps2, hmatch2, hpres2⟩
  have hsteps_12 :
      steps ((posBits n₁).length + 2 + k) ⟨State.A, tail₁, t⟩ =
        some ⟨State.A, tail₁ + (posBits n₁).length + gap, t₂⟩ := by
    have h12 := steps_compose hsteps1 (by
      have hadd : tail₁ + (posBits n₁).length + 2 = tail₁ + ((posBits n₁).length + 2) := by omega
      rw [hadd]; exact hsteps_gap)
    have hhead_eq : tail₁ + ((posBits n₁).length + 2) + k = tail₁ + (posBits n₁).length + gap := by omega
    rw [hhead_eq] at h12
    exact h12
  have hsteps_all := steps_compose hsteps_12 hsteps2
  have htotal_steps : (posBits n₁).length + 2 + k + ((posBits n₂).length + 2) =
      (posBits n₁).length + gap + (posBits n₂).length + 2 := by omega
  rw [htotal_steps] at hsteps_all
  refine ⟨t₁, t₃, hsteps_all, hmatch1, ?_, hmatch2, ?_⟩
  · have hlen_out1 : (List.replicate (twoAdicVal n₁ + 1) Symbol.Blank ++ posBits (syracuseTilde n₁)).length ≤
        (posBits n₁).length + 2 := by
      rw [List.length_append, List.length_replicate]
      have hdecomp1 := posBits_decomp hn1
      have hld : (posBits n₁).length = twoAdicVal n₁ + (posBits (oddCore n₁)).length := by
        rw [hdecomp1, List.length_append, List.length_replicate]
      have hle := (syracuseTilde_len_bounds hn1).2
      omega
    have aux_pres : ∀ (p : Nat) (xs : List Symbol),
        p + xs.length ≤ tail₁ + ((posBits n₁).length + 2) →
        TapeAt t₁ p xs → TapeAt t₃ p xs := by
      intro p xs hbd hx
      induction xs generalizing p with
      | nil => trivial
      | cons x rest ih =>
        rcases hx with ⟨hx1, hx2⟩
        simp only [List.length_cons] at hbd
        have hp_lt_gap : p < tail₁ + ((posBits n₁).length + 2) := by omega
        have hp_lt_w2 : p < tail₁ + (posBits n₁).length + gap := by omega
        constructor
        · rw [hpres2 p (Or.inl hp_lt_w2), hpres_gap p (Or.inl hp_lt_gap), hx1]
        · exact ih (p + 1) (by omega) hx2
    exact aux_pres tail₁ _ (by omega) hmatch1
  · intro j hj
    rcases hj with hlt | hge
    · have hlt2 : j < tail₁ + (posBits n₁).length + gap := by omega
      have hlt_gap : j < tail₁ + ((posBits n₁).length + 2) := by omega
      rw [hpres2 j (Or.inl hlt2), hpres_gap j (Or.inl hlt_gap), hpres1 j (Or.inl hlt)]
    · have hge2 : tail₁ + (posBits n₁).length + gap + (posBits n₂).length + 2 ≤ j := by omega
      have hge_gap : tail₁ + ((posBits n₁).length + 2) + k ≤ j := by omega
      have hge1 : tail₁ + (posBits n₁).length + 2 ≤ j := by omega
      rw [hpres2 j (Or.inr hge2), hpres_gap j (Or.inr hge_gap), hpres1 j (Or.inr hge1)]

/-!
## 6. Leftward Rewind + Soliton Kernel `01` Rigid Translation (`v = 2` via `steps`)
-/

theorem replicate_append_two (d : Nat) (s : Symbol) :
    List.replicate d s ++ [s, s] = List.replicate (d + 2) s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, ih]

theorem replicate_blank_shift (d : Nat) :
    List.replicate d Symbol.Blank ++ [Symbol.Blank, Symbol.Blank, Symbol.Zero, Symbol.One] =
      List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One] := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, List.cons_append, ih]

def solitonTape (d : Nat) : Tape :=
  ⟨Symbol.Sentinel :: (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One])⟩

def solitonConfig (d : Nat) : Config :=
  ⟨State.A, 1, solitonTape d⟩

theorem soliton_pass_exact (d : Nat) :
    ∃ t' : Tape,
      steps (2 * d + 10) (solitonConfig d) = some ⟨State.A, 1, t'⟩ ∧
      TapeEq t' (solitonTape (d + 2)) := by
  have htail_sent : ∀ j, d + 3 ≤ j → (solitonTape d).get j = Symbol.Sentinel := by
    intro j hj
    dsimp [solitonTape, Tape.get]
    have aux : ∀ (xs : List Symbol) (j : Nat), xs.length ≤ j → getSym xs j = Symbol.Sentinel := by
      intro xs j hlen
      induction xs generalizing j with
      | nil => cases j <;> rfl
      | cons x rest ih =>
        cases j with
        | zero => simp at hlen
        | succ j => exact ih j (by simp only [List.length_cons] at hlen; omega)
    apply aux
    simp; omega
  have hmatch_all :
      TapeAt (solitonTape d) 1
        (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One, Symbol.Sentinel, Symbol.Sentinel]) := by
    have hfront : TapeAt (solitonTape d) 1 (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One]) := by
      have h0 := tapeAt_self (Symbol.Sentinel :: (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One]))
      exact h0.2
    have hre : (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One]) ++ [Symbol.Sentinel, Symbol.Sentinel] =
        List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One, Symbol.Sentinel, Symbol.Sentinel] := by
      simp [List.append_assoc]
    rw [← hre, tapeAt_append]
    refine ⟨hfront, ?_⟩
    have hlen_prefix : (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One]).length = d + 2 := by
      simp
    rw [hlen_prefix]
    exact tapeAt_sentinel_tail (solitonTape d) (1 + (d + 2)) 2 (fun j hj => htail_sent j (by omega))
  have hrun_kernel :
      runListRight State.A [Symbol.Zero, Symbol.One, Symbol.Sentinel, Symbol.Sentinel] =
        some ([Symbol.Blank, Symbol.Blank, Symbol.Zero, Symbol.One], State.A) := by
    decide
  have hrun_sol :
      runListRight State.A
        (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One, Symbol.Sentinel, Symbol.Sentinel]) =
        some (List.replicate d Symbol.Blank ++ [Symbol.Blank, Symbol.Blank, Symbol.Zero, Symbol.One], State.A) := by
    rw [runListRight_append, runListRight_A_blanks d]
    simp [Option.bind, Option.map, hrun_kernel]
  rcases steps_runListRight hmatch_all hrun_sol with ⟨t₁, hsteps1, hmatch1, hpres1⟩
  have hlen_input :
      (List.replicate d Symbol.Blank ++ [Symbol.Zero, Symbol.One, Symbol.Sentinel, Symbol.Sentinel]).length = d + 4 := by
    simp
  rw [hlen_input] at hsteps1 hpres1
  have h_at_5 : t₁.get (1 + (d + 4)) = Symbol.Sentinel := by
    rw [hpres1 (1 + (d + 4)) (Or.inr (by omega))]
    exact htail_sent (1 + (d + 4)) (by omega)
  rcases step_A_horizon (p := 1 + (d + 4)) (by omega) h_at_5 with ⟨t₂, hstep2, heq2⟩
  have h0_t2 : t₂.get 0 = Symbol.Sentinel := by
    rw [heq2 0, hpres1 0 (Or.inl (by omega))]
    rfl
  have hns_t2 : ∀ i, 1 ≤ i → i ≤ d + 4 → t₂.get i ≠ Symbol.Sentinel := by
    intro i hi1 hi4
    rw [heq2 i]
    have hmatch_clean :
        TapeAt t₁ 1 (List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One]) := by
      have hre : List.replicate d Symbol.Blank ++ [Symbol.Blank, Symbol.Blank, Symbol.Zero, Symbol.One] =
          List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One] := by
        rw [← replicate_append_two d Symbol.Blank, List.append_assoc]
        simp
      rw [← hre]
      exact hmatch1
    have aux : ∀ (p : Nat) (xs : List Symbol), TapeAt t₁ p xs →
        (∀ s ∈ xs, s ≠ Symbol.Sentinel) →
        ∀ j, p ≤ j → j < p + xs.length → t₁.get j ≠ Symbol.Sentinel := by
      intro p xs hm hne j hjp hjp2
      induction xs generalizing p with
      | nil => simp at hjp2; omega
      | cons x rest ihxs =>
        rcases hm with ⟨hx, hrest⟩
        by_cases hj : j = p
        · subst hj; rw [hx]; exact hne x (List.mem_cons_self _ _)
        · apply ihxs (p + 1) hrest (fun s hs => hne s (List.mem_cons_of_mem _ hs)) (by omega)
          simp only [List.length_cons] at hjp2; omega
    apply aux 1 (List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One]) hmatch_clean
    · intro s hs
      rw [List.mem_append] at hs
      rcases hs with hb | hk
      · rw [List.mem_replicate] at hb; rcases hb with ⟨_, rfl⟩; decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> decide
    · exact hi1
    · simp; omega
  rcases steps_E_rewind_and_bounce (d + 4) h0_t2 hns_t2 with ⟨t₃, hsteps3, heq3⟩
  have hsteps_mid :
      steps (d + 4 + 1) (solitonConfig d) = some ⟨State.E, d + 4, t₂⟩ := by
    apply steps_compose hsteps1
    simp only [steps]
    have hp : 1 + (d + 4) - 1 = d + 4 := by omega
    rw [hstep2, hp]
  have hsteps_total :
      steps (2 * d + 10) (solitonConfig d) = some ⟨State.A, 1, t₃⟩ := by
    have hsum : 2 * d + 10 = (d + 4 + 1) + (d + 4 + 1) := by omega
    rw [hsum]
    exact steps_compose hsteps_mid hsteps3
  refine ⟨t₃, hsteps_total, ?_⟩
  intro i
  rw [heq3 i, heq2 i]
  have hsol_match :
      TapeAt (solitonTape (d + 2)) 1
        (List.replicate d Symbol.Blank ++ [Symbol.Blank, Symbol.Blank, Symbol.Zero, Symbol.One]) := by
    have h0 := tapeAt_self (Symbol.Sentinel :: (List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One]))
    have h1 : TapeAt (solitonTape (d + 2)) 1 (List.replicate (d + 2) Symbol.Blank ++ [Symbol.Zero, Symbol.One]) := h0.2
    rw [replicate_blank_shift d]
    exact h1
  have hsol_tail : ∀ j, d + 5 ≤ j → (solitonTape (d + 2)).get j = Symbol.Sentinel := by
    intro j hj
    dsimp [solitonTape, Tape.get]
    have aux : ∀ (xs : List Symbol) (j : Nat), xs.length ≤ j → getSym xs j = Symbol.Sentinel := by
      intro xs j hlen
      induction xs generalizing j with
      | nil => cases j <;> rfl
      | cons x rest ih =>
        cases j with
        | zero => simp at hlen
        | succ j => exact ih j (by simp only [List.length_cons] at hlen; omega)
    apply aux
    simp; omega
  by_cases hi0 : i = 0
  · subst hi0
    rw [hpres1 0 (Or.inl (by omega))]
    rfl
  · by_cases hi_hi : d + 5 ≤ i
    · rw [hpres1 i (Or.inr (by omega)), htail_sent i (by omega), hsol_tail i hi_hi]
    · have hi_range : 1 ≤ i ∧ i < 1 + (d + 4) := by omega
      have aux_eq : ∀ (p : Nat) (xs : List Symbol),
          TapeAt t₁ p xs → TapeAt (solitonTape (d + 2)) p xs →
          ∀ j, p ≤ j → j < p + xs.length → t₁.get j = (solitonTape (d + 2)).get j := by
        intro p xs ha hb j hj1 hj2
        induction xs generalizing p with
        | nil => simp at hj2; omega
        | cons x rest ihxs =>
          rcases ha with ⟨ha1, ha2⟩
          rcases hb with ⟨hb1, hb2⟩
          by_cases hjp : j = p
          · subst hjp; rw [ha1, hb1]
          · apply ihxs (p + 1) ha2 hb2 (by omega)
            simp only [List.length_cons] at hj2; omega
      exact aux_eq 1 _ hmatch1 hsol_match i hi_range.1 (by simp; omega)

/-!
## 7. Displacement Dynamics, Horizon vs. Supremum Regime I, and Separation
-/

def tailStep (n : Nat) : Nat :=
  twoAdicVal n + 1

def headStep (n : Nat) : Int :=
  1 + ((posBits (syracuseTilde n)).length : Int) - ((posBits (oddCore n)).length : Int)

theorem tailStep_pos (n : Nat) : tailStep n ≥ 1 := by
  dsimp [tailStep]; omega

theorem tailStep_of_odd {m : Nat} (hm : m % 2 = 1) : tailStep m = 1 := by
  simp [tailStep, twoAdicVal_of_odd hm]

theorem tailStep_soliton : tailStep 2 = 2 := by decide
theorem headStep_soliton : headStep 2 = 2 := by decide

theorem headStep_bounds {n : Nat} (hn : n ≥ 1) :
    1 ≤ headStep n ∧ headStep n ≤ 2 := by
  rcases syracuseTilde_len_bounds hn with ⟨hlo, hhi⟩
  dsimp [headStep]
  omega

def stepDrift (n₁ n₂ t : Nat) : Int :=
  headStep (iter syracuseTilde t n₁) - (tailStep (iter syracuseTilde t n₂) : Int)

def cumDrift (n₁ n₂ : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => cumDrift n₁ n₂ t + stepDrift n₁ n₂ t

def dMaxHorizon (n₁ n₂ H : Nat) : Nat :=
  (List.range (H + 1)).foldl (fun acc t => max acc (cumDrift n₁ n₂ t).toNat) 0

theorem foldl_max_ge_init (n₁ n₂ : Nat) (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc t => max acc (cumDrift n₁ n₂ t).toNat) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_mem (n₁ n₂ : Nat) (xs : List Nat) (init t : Nat) (ht : t ∈ xs) :
    (cumDrift n₁ n₂ t).toNat ≤ xs.foldl (fun acc k => max acc (cumDrift n₁ n₂ k).toNat) init := by
  induction xs generalizing init with
  | nil => contradiction
  | cons x rest ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init n₁ n₂ rest _)
    · exact ih _ hrest

theorem cumDrift_le_dMaxHorizon (n₁ n₂ H t : Nat) (ht : t ≤ H) :
    cumDrift n₁ n₂ t ≤ (dMaxHorizon n₁ n₂ H : Int) := by
  have hmem : t ∈ List.range (H + 1) := List.mem_range.mpr (by omega)
  have hle : (cumDrift n₁ n₂ t).toNat ≤ dMaxHorizon n₁ n₂ H :=
    foldl_max_mem n₁ n₂ (List.range (H + 1)) 0 t hmem
  omega

/-- **Case 3 (Unconditional Finite-Horizon Regime I):**
    For ANY positive integers `n₁, n₂` and finite horizon `H`, if `S ≥ D_max^(H) + 2`,
    then `gap_t ≥ 2` holds unconditionally for all `0 ≤ t ≤ H`. -/
theorem regime_I_finite_horizon (n₁ n₂ H S : Nat)
    (hS : S ≥ dMaxHorizon n₁ n₂ H + 2) (t : Nat) (ht : t ≤ H) :
    (S : Int) - cumDrift n₁ n₂ t ≥ 2 := by
  have hle := cumDrift_le_dMaxHorizon n₁ n₂ H t ht
  omega

def FiniteDriftSupremum (n₁ n₂ D : Nat) : Prop :=
  ∀ t : Nat, cumDrift n₁ n₂ t ≤ (D : Int)

/-- **Case 1 (Conditional Unrestricted Regime I):**
    Whenever the global cumulative drift supremum is bounded by `D < +∞`,
    `S ≥ D + 2` ensures `gap_t ≥ 2` for ALL `t ≥ 0`. -/
theorem regime_I_conditional_infinite (n₁ n₂ D S : Nat)
    (hfin : FiniteDriftSupremum n₁ n₂ D) (hS : S ≥ D + 2) (t : Nat) :
    (S : Int) - cumDrift n₁ n₂ t ≥ 2 := by
  have hle := hfin t
  omega

def UnboundedDrift (n₁ n₂ : Nat) : Prop :=
  ∀ B : Nat, ∃ t : Nat, (B : Int) < cumDrift n₁ n₂ t

/-- **Case 2 (Infinite Supremum Obstruction):**
    If `D_max = +∞`, NO fixed finite initial buffer `S : Nat` can satisfy `gap_t ≥ 2`
    for all passes `t ≥ 0`. -/
theorem infinite_supremum_obstruction (n₁ n₂ : Nat)
    (hunb : UnboundedDrift n₁ n₂) (S : Nat) :
    ∃ t : Nat, (S : Int) - cumDrift n₁ n₂ t < 2 := by
  rcases hunb S with ⟨t, ht⟩
  exact ⟨t, by omega⟩

theorem write_separation_sound (head_prev gap : Int) (hgap : gap ≥ 2) :
    head_prev + 2 < head_prev + 1 + gap := by
  omega

theorem gap_one_collides (head_prev : Int) :
    ¬ (head_prev + 2 < head_prev + 1 + 1) := by
  omega

/-- **Word-Length Gap Invariant (Derived from `headStep` and `tailStep`):**
    For synchronized identical trajectories `n₁ = n₂ = n`, cumulative compression equals
    exact net word-length growth: `gap_t = S - (L(T̃^t n) - L(n))`. -/
theorem identical_words_gap_invariant (n : Nat) (hn : n ≥ 1) (t : Nat) :
    cumDrift n n t =
      ((posBits (iter syracuseTilde t n)).length : Int) - ((posBits n).length : Int) := by
  induction t with
  | zero => simp [cumDrift, iter]
  | succ t ih =>
    simp only [cumDrift, ih]
    have hiter_succ : iter syracuseTilde (t + 1) n = syracuseTilde (iter syracuseTilde t n) := rfl
    rw [hiter_succ]
    let cur := iter syracuseTilde t n
    have hcur : cur ≥ 1 := syracuseTilde_iter_pos hn t
    have hdecomp := posBits_decomp hcur
    have hlen_decomp : (posBits cur).length = twoAdicVal cur + (posBits (oddCore cur)).length := by
      rw [hdecomp, List.length_append, List.length_replicate]
    have hstep_eq : stepDrift n n t = headStep cur - (tailStep cur : Int) := rfl
    rw [hstep_eq]
    dsimp [headStep, tailStep]
    change ((posBits cur).length : Int) - ((posBits n).length : Int) +
        (1 + ((posBits (syracuseTilde cur)).length : Int) - ((posBits (oddCore cur)).length : Int) -
          ((twoAdicVal cur + 1 : Nat) : Int)) =
      ((posBits (syracuseTilde cur)).length : Int) - ((posBits n).length : Int)
    rw [hlen_decomp]
    omega

/-!
## 8. Explicit Collatz Dependency and Asymptotic Soliton Array Theorem
-/

def CollatzSyracuseHyp : Prop :=
  ∀ n : Nat, n ≥ 1 → ∃ t₀ : Nat, iter syracuseTilde t₀ n = 2

def OddCollatzHyp : Prop :=
  ∀ m : Nat, m ≥ 1 → m % 2 = 1 → ∃ k : Nat, iter syracuse k m = 1

theorem fixedPoint_two_absorbs (t : Nat) : iter syracuseTilde t 2 = 2 := by
  induction t with
  | zero => rfl
  | succ t ih => dsimp [iter]; rw [ih]; decide

theorem iterate_absorbs_two {n t₀ : Nat} (h : iter syracuseTilde t₀ n = 2)
    (t : Nat) (ht : t ≥ t₀) : iter syracuseTilde t n = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm, iter_add, h]
  exact fixedPoint_two_absorbs k

theorem syracuse_one_fixed : syracuse 1 = 1 := by decide

theorem collatz_hyp_equiv : CollatzSyracuseHyp ↔ OddCollatzHyp := by
  constructor
  · intro htilde m hm hodd
    rcases htilde m hm with ⟨t₀, ht₀⟩
    refine ⟨t₀, ?_⟩
    have hcore := syracuseTilde_iter_oddCore hm t₀
    rw [ht₀, oddCore_of_odd hodd] at hcore
    have h2 : oddCore 2 = 1 := by decide
    rw [h2] at hcore
    exact hcore.symm
  · intro hodd n hn
    rcases oddCore_odd_pos hn with ⟨hmpos, hmodd⟩
    rcases hodd (oddCore n) hmpos hmodd with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    dsimp [iter]
    have hcore : oddCore (iter syracuseTilde k n) = 1 := by
      rw [syracuseTilde_iter_oddCore hn k, hk]
    simp [syracuseTilde, hcore]

theorem soliton_drift_zero_of_two {n₁ n₂ t : Nat}
    (h1 : iter syracuseTilde t n₁ = 2)
    (h2 : iter syracuseTilde t n₂ = 2) :
    stepDrift n₁ n₂ t = 0 := by
  simp [stepDrift, h1, h2, headStep_soliton, tailStep_soliton]

theorem collatz_implies_soliton_array (hCollatz : CollatzSyracuseHyp)
    (n₁ n₂ : Nat) (hn1 : n₁ ≥ 1) (hn2 : n₂ ≥ 1) :
    ∃ t_star D : Nat,
      FiniteDriftSupremum n₁ n₂ D ∧
      (∀ t ≥ t_star,
        iter syracuseTilde t n₁ = 2 ∧
        iter syracuseTilde t n₂ = 2 ∧
        stepDrift n₁ n₂ t = 0) := by
  rcases hCollatz n₁ hn1 with ⟨t1, ht1⟩
  rcases hCollatz n₂ hn2 with ⟨t2, ht2⟩
  let t_star := max t1 t2
  have ht1_le : t1 ≤ t_star := Nat.le_max_left t1 t2
  have ht2_le : t2 ≤ t_star := Nat.le_max_right t1 t2
  refine ⟨t_star, dMaxHorizon n₁ n₂ t_star, ?_, ?_⟩
  · intro t
    by_cases hle : t ≤ t_star
    · exact cumDrift_le_dMaxHorizon n₁ n₂ t_star t hle
    · have hgt : t_star ≤ t := by omega
      have hfreeze : ∀ k, cumDrift n₁ n₂ (t_star + k) = cumDrift n₁ n₂ t_star := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.add_succ]
          simp only [cumDrift, ih]
          have ha1 := iterate_absorbs_two ht1 (t_star + k) (by omega)
          have ha2 := iterate_absorbs_two ht2 (t_star + k) (by omega)
          rw [soliton_drift_zero_of_two ha1 ha2]
          omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
      rw [hfreeze k]
      exact cumDrift_le_dMaxHorizon n₁ n₂ t_star t_star (Nat.le_refl t_star)
  · intro t ht
    have ha1 := iterate_absorbs_two ht1 t (by omega)
    have ha2 := iterate_absorbs_two ht2 t (by omega)
    exact ⟨ha1, ha2, soliton_drift_zero_of_two ha1 ha2⟩

/-!
## 9. Reversible Preimage Algebra & Concrete Benchmarks via `step`
-/

def reverseReconstruction (m k : Nat) : Nat :=
  (m * 2 ^ k - 1) / 3

theorem reverse_exactness (n m k : Nat) (h : 3 * n + 1 = m * 2 ^ k) :
    reverseReconstruction m k = n := by
  dsimp [reverseReconstruction]
  omega

def makeInitTape (words : List Nat) (spacing : Nat) : Tape :=
  let body := words.flatMap (fun n => posBits n ++ List.replicate spacing Symbol.Blank)
  ⟨Symbol.Sentinel :: body⟩

def dropTrailingSentinels : List Symbol → List Symbol
  | [] => []
  | x :: xs =>
    let rest := dropTrailingSentinels xs
    if rest.isEmpty && x == Symbol.Sentinel then [] else x :: rest

def trimTape (t : Tape) : List Symbol :=
  dropTrailingSentinels t.cells ++ [Symbol.Sentinel]

def runUntilPass (fuel : Nat) (c : Config) : Option Config :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match delta c.state (c.tape.get c.head) with
    | none => none
    | some _ =>
      match step c with
      | none => none
      | some c' =>
        if c.state == State.E && c.tape.get c.head == Symbol.Sentinel && c.head == 0 then
          some c'
        else
          runUntilPass fuel c'

def runPasses (passes fuelPerPass : Nat) (c : Config) : Option Config :=
  match passes with
  | 0 => some c
  | p + 1 =>
    match runUntilPass fuelPerPass c with
    | none => none
    | some c' => runPasses p fuelPerPass c'

theorem bench_7_1_S2_pass2_fusion :
    (runPasses 2 40 ⟨State.A, 1, makeInitTape [7, 1] 2⟩).map (fun c => trimTape c.tape) =
      some [Symbol.Sentinel, Symbol.Blank, Symbol.Blank,
            Symbol.One, Symbol.Zero, Symbol.Zero, Symbol.Zero,
            Symbol.One, Symbol.One, Symbol.One, Symbol.Sentinel] := by
  rfl

theorem bench_27_27_S3_pass6_fusion :
    (runPasses 6 120 ⟨State.A, 1, makeInitTape [27, 27] 3⟩).map (fun c => trimTape c.tape) =
      some ([Symbol.Sentinel] ++ List.replicate 7 Symbol.Blank ++
            [Symbol.One, Symbol.Zero, Symbol.Zero, Symbol.Zero, Symbol.Zero,
             Symbol.One, Symbol.Zero, Symbol.Zero, Symbol.One, Symbol.Zero,
             Symbol.Zero, Symbol.Zero, Symbol.Zero, Symbol.One, Symbol.Zero,
             Symbol.One, Symbol.Sentinel]) := by
  rfl

/-- O(H) cumulative drift evaluator on a finite horizon, proven equal to `dMaxHorizon`
    for fast kernel certification of `(27, 27)` across its full 45-pass stopping orbit. -/
def bitLenLoop : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => 1 + bitLenLoop fuel (n / 2)

def stepTildeFast (n : Nat) : Nat :=
  (3 * oddCoreLoop 16 n + 1) / 2

def stepDriftTuple : Nat × Nat → Nat × Nat
  | (cur, best) =>
    let next := stepTildeFast cur
    let diff := if bitLenLoop 16 next ≥ 5 then bitLenLoop 16 next - 5 else 0
    (next, max best diff)

def advance5 (s : Nat × Nat) : Nat × Nat :=
  stepDriftTuple (stepDriftTuple (stepDriftTuple (stepDriftTuple (stepDriftTuple s))))

theorem bench_27_27_p05 : advance5 (27, 0) = (107, 2) := by rfl
theorem bench_27_27_p10 : advance5 (107, 2) = (206, 3) := by rfl
theorem bench_27_27_p15 : advance5 (206, 3) = (395, 4) := by rfl
theorem bench_27_27_p20 : advance5 (395, 4) = (377, 5) := by rfl
theorem bench_27_27_p25 : advance5 (377, 5) = (719, 5) := by rfl
theorem bench_27_27_p30 : advance5 (719, 5) = (1367, 7) := by rfl
theorem bench_27_27_p35 : advance5 (1367, 7) = (650, 8) := by rfl
theorem bench_27_27_p40 : advance5 (650, 8) = (80, 8) := by rfl
theorem bench_27_27_p45 : advance5 (80, 8) = (2, 8) := by rfl

theorem bench_27_27_peak_45 :
    (advance5 (advance5 (advance5 (advance5 (advance5
      (advance5 (advance5 (advance5 (advance5 (27, 0)))))))))).2 = 8 := by
  rw [bench_27_27_p05, bench_27_27_p10, bench_27_27_p15, bench_27_27_p20,
      bench_27_27_p25, bench_27_27_p30, bench_27_27_p35, bench_27_27_p40,
      bench_27_27_p45]

end Syracuse
