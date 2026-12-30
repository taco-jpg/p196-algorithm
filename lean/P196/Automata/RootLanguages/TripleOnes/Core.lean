import P196.Automata.RootLanguages.RootRun.Cyclic

/-!
# Carry-labelled histories at the decimal canonical root

The guessed high carry is retained as part of a history. It is the `h` field
of the actual outgoing two-ended transducer state, so distinct carry choices
remain distinct even when they produce the same coefficient.
-/

namespace P196.PaperTripleOnes

open MultiCounterJunction PaperRootRun

def bit (c : Bool) : Nat := if c then 1 else 0

def next (g : Bool) (x : Nat) (c : Bool) : Nat :=
  x % 10 + if g then 1 else (x + bit c) % 10

def CarryStep (g : Bool) (x : Nat) (c : Bool) (y : Nat) : Prop :=
  x ≤ 18 ∧ y ≤ 18 ∧ ∃ u : TState,
    u.h = bit c ∧ TStep 10 (bit g) x y (rootState g) u

theorem carry_step_iff (g : Bool) (x : Nat) (c : Bool) (y : Nat) :
    CarryStep g x c y ↔
      x ≤ 18 ∧ y ≤ 18 ∧ (x + bit c) / 10 = bit g ∧ y = next g x c := by
  constructor
  · rintro ⟨hx,hy,u,hu,v,hv,hd,he,hou⟩
    have hvc : v = bit c := by rw [hou] at hu; exact hu
    subst v
    refine ⟨hx,hy,?_,?_⟩
    · cases g <;> simpa [rootState,bit] using hd
    · cases g <;> simpa [rootState,bit,next] using he
  · rintro ⟨hx,hy,hd,he⟩
    refine ⟨hx,hy,_,rfl,bit c,?_,?_,?_,rfl⟩
    · cases c <;> decide
    · cases g <;> simpa [rootState,bit] using hd
    · cases g <;> simpa [rootState,bit,next] using he

theorem carry_step_root {g : Bool} {x y : Nat} {c : Bool}
    (h : CarryStep g x c y) : RootStep 10 g x y := by
  obtain ⟨_,_,u,_,hu⟩ := h
  exact ⟨u,by simpa only [bit] using hu⟩

theorem root_step_has_carry {g : Bool} {x y : Nat}
    (hx : x ≤ 18) (hy : y ≤ 18) (h : RootStep 10 g x y) :
    ∃ c : Bool, CarryStep g x c y := by
  obtain ⟨c,hc,hd,he⟩ := (root_step_iff 10 g x y).mp h
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with hc | hc
  · subst c
    refine ⟨false,(carry_step_iff _ _ _ _).mpr ⟨hx,hy,?_,?_⟩⟩
    · simpa [bit] using hd
    · simpa [bit,next] using he
  · subst c
    refine ⟨true,(carry_step_iff _ _ _ _).mpr ⟨hx,hy,?_,?_⟩⟩
    · simpa [bit] using hd
    · simpa [bit,next] using he

def stepOK (g : Bool) (x : Nat) (c : Bool) : Bool :=
  decide (x ≤ 18 ∧ next g x c ≤ 18 ∧ (x + bit c) / 10 = bit g)

theorem carry_step_check (g : Bool) (x : Nat) (c : Bool) (y : Nat) :
    CarryStep g x c y ↔ stepOK g x c = true ∧ y = next g x c := by
  rw [carry_step_iff]
  simp only [stepOK, decide_eq_true_eq]
  constructor
  · rintro ⟨hx,hy,hd,he⟩
    exact ⟨⟨hx,by omega,hd⟩,he⟩
  · rintro ⟨⟨hx,hy,hd⟩,he⟩
    exact ⟨hx,by omega,hd,he⟩

def Run : List Bool → Nat → List Bool → Nat → Prop
  | [], x, [], y => x = y
  | g :: gs, x, c :: cs, y => ∃ z, CarryStep g x c z ∧ Run gs z cs y
  | _, _, _, _ => False

def eval : List Bool → Nat → List Bool → Option Nat
  | [], x, [] => some x
  | g :: gs, x, c :: cs =>
      if stepOK g x c then eval gs (next g x c) cs else none
  | _, _, _ => none

/-- The executable checker is equivalent to a sequence of actual carry-labelled transitions. -/
theorem run_iff_eval (gs : List Bool) (x : Nat) (cs : List Bool) (y : Nat) :
    Run gs x cs y ↔ eval gs x cs = some y := by
  induction gs generalizing x cs y with
  | nil => cases cs <;> simp [Run,eval]
  | cons g gs ih =>
    cases cs with
    | nil => simp [Run,eval]
    | cons c cs =>
      simp only [Run,eval]
      constructor
      · rintro ⟨z,hz,hr⟩
        obtain ⟨hok,he⟩ := (carry_step_check g x c z).mp hz
        rw [if_pos hok]
        subst z
        exact (ih _ _ _).mp hr
      · intro he
        by_cases hok : stepOK g x c = true
        · rw [if_pos hok] at he
          exact ⟨next g x c,(carry_step_check _ _ _ _).mpr ⟨hok,rfl⟩,(ih _ _ _).mpr he⟩
        · rw [if_neg hok] at he
          contradiction

instance (gs : List Bool) (x : Nat) (cs : List Bool) (y : Nat) :
    Decidable (Run gs x cs y) := decidable_of_iff _ (run_iff_eval gs x cs y).symm

theorem run_length {gs cs : List Bool} {x y : Nat} (h : Run gs x cs y) :
    cs.length = gs.length := by
  induction gs generalizing x cs with
  | nil => cases cs <;> simp_all [Run]
  | cons g gs ih =>
    cases cs with
    | nil => simp [Run] at h
    | cons c cs =>
      obtain ⟨z,_,hz⟩ := h
      simpa using ih hz

theorem run_deterministic {gs cs : List Bool} {x y z : Nat}
    (hy : Run gs x cs y) (hz : Run gs x cs z) : y = z := by
  have he := (run_iff_eval _ _ _ _).mp hy
  have hf := (run_iff_eval _ _ _ _).mp hz
  exact Option.some.inj (he.symm.trans hf)

theorem run_append {u v cs ds : List Bool} {x y z : Nat}
    (hu : Run u x cs y) (hv : Run v y ds z) : Run (u ++ v) x (cs ++ ds) z := by
  induction u generalizing x cs with
  | nil =>
    cases cs with
    | nil => change x = y at hu; subst x; exact hv
    | cons c cs => simp [Run] at hu
  | cons g u ih =>
    cases cs with
    | nil => simp [Run] at hu
    | cons c cs =>
      obtain ⟨w,hw,hr⟩ := hu
      exact ⟨w,hw,ih hr⟩

theorem run_split (u v : List Bool) {x y : Nat} {cs : List Bool}
    (h : Run (u ++ v) x cs y) :
    ∃ m a b, cs = a ++ b ∧ Run u x a m ∧ Run v m b y := by
  induction u generalizing x cs with
  | nil => exact ⟨x,[],cs,rfl,rfl,h⟩
  | cons g u ih =>
    cases cs with
    | nil => simp [Run] at h
    | cons c cs =>
      obtain ⟨w,hw,hr⟩ := h
      obtain ⟨m,a,b,he,ha,hb⟩ := ih hr
      exact ⟨m,c :: a,b,by simp [he],⟨w,hw,ha⟩,hb⟩

end P196.PaperTripleOnes
