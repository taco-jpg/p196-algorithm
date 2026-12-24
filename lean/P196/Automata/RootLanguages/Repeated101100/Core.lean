import P196.Automata.RootLanguages.RootRun.Cyclic

/-! Carry-labelled canonical-root histories in every base.  The outgoing
high carry is retained, and every local edge is the existing exact TStep. -/

namespace P196.PaperRepeated101100

open MultiCounterJunction PaperRootRun

def bit (c : Bool) : Nat := if c then 1 else 0

theorem bit_le (c : Bool) : bit c ≤ 1 := by cases c <;> decide

def next (b : Nat) (g : Bool) (x : Nat) (c : Bool) : Nat :=
  x % b + if g then 1 else (x + bit c) % b

def CarryStep (b : Nat) (g : Bool) (x : Nat) (c : Bool) (y : Nat) : Prop :=
  x ≤ 2*b-2 ∧ y ≤ 2*b-2 ∧ ∃ u : TState,
    u.h = bit c ∧ TStep b (bit g) x y (rootState g) u

theorem carry_step_iff (b : Nat) (g : Bool) (x : Nat) (c : Bool) (y : Nat) :
    CarryStep b g x c y ↔ x ≤ 2*b-2 ∧ y ≤ 2*b-2 ∧
      (x+bit c)/b = bit g ∧ y = next b g x c := by
  constructor
  · rintro ⟨hx,hy,u,hu,v,hv,hd,he,hou⟩
    have hvc : v=bit c := by rw [hou] at hu; exact hu
    subst v
    refine ⟨hx,hy,?_,?_⟩
    · cases g <;> simpa [rootState,bit] using hd
    · cases g <;> simpa [rootState,bit,next] using he
  · rintro ⟨hx,hy,hd,he⟩
    refine ⟨hx,hy,_,rfl,bit c,bit_le c,?_,?_,rfl⟩
    · cases g <;> simpa [rootState,bit] using hd
    · cases g <;> simpa [rootState,bit,next] using he

instance (b : Nat) (g : Bool) (x : Nat) (c : Bool) (y : Nat) :
    Decidable (CarryStep b g x c y) := decidable_of_iff _ (carry_step_iff b g x c y).symm

theorem carry_step_root {b x y : Nat} {g c : Bool}
    (h : CarryStep b g x c y) : RootStep b g x y := by
  obtain ⟨_,_,u,_,hu⟩ := h
  exact ⟨u,by simpa only [bit] using hu⟩

theorem root_step_has_carry {b x y : Nat} {g : Bool}
    (hx : x ≤ 2*b-2) (hy : y ≤ 2*b-2) (h : RootStep b g x y) :
    ∃ c : Bool, CarryStep b g x c y := by
  obtain ⟨c,hc,hd,he⟩ := (root_step_iff b g x y).mp h
  have hc' : c=0 ∨ c=1 := by omega
  rcases hc' with hc' | hc' <;> subst c
  · exact ⟨false,(carry_step_iff _ _ _ _ _).mpr
      ⟨hx,hy,by simpa [bit] using hd,by simpa [bit,next] using he⟩⟩
  · exact ⟨true,(carry_step_iff _ _ _ _ _).mpr
      ⟨hx,hy,by simpa [bit] using hd,by simpa [bit,next] using he⟩⟩

theorem carry_step_positive {b x y : Nat} (hb : 2 ≤ b) {g c : Bool}
    (h : CarryStep b g x c y) (hx : 0 < x) : 0 < y := by
  cases g with
  | false =>
    obtain ⟨_,d,_,_,he⟩ := nongrowth_description hb (carry_step_root h)
    omega
  | true =>
    rcases overflow_description hb (carry_step_root h) with h | h <;> omega

/-- The coefficient sequence is deterministic once its initial coefficient
and the entire carry word are specified. No carries are existentially erased. -/
def Run (b : Nat) : List Bool → Nat → List Bool → Nat → Prop
  | [],x,[],y => x=y
  | g::gs,x,c::cs,y =>
      CarryStep b g x c (next b g x c) ∧ Run b gs (next b g x c) cs y
  | _,_,_,_ => False

def runDecidable (b : Nat) : (gs : List Bool) → (x : Nat) →
    (cs : List Bool) → (y : Nat) → Decidable (Run b gs x cs y)
  | [],x,[],y => inferInstanceAs (Decidable (x=y))
  | g::gs,x,c::cs,y =>
      @instDecidableAnd _ _ inferInstance (runDecidable b gs (next b g x c) cs y)
  | [],_,_::_,_ => inferInstanceAs (Decidable False)
  | _::_,_,[],_ => inferInstanceAs (Decidable False)

instance (b : Nat) (gs : List Bool) (x : Nat) (cs : List Bool) (y : Nat) :
    Decidable (Run b gs x cs y) := runDecidable b gs x cs y

theorem run_length {b : Nat} {gs cs : List Bool} {x y : Nat}
    (h : Run b gs x cs y) : cs.length=gs.length := by
  induction gs generalizing x cs with
  | nil => cases cs <;> simp_all [Run]
  | cons g gs ih => cases cs with
    | nil => exact False.elim h
    | cons c cs => simpa using ih h.2

theorem run_deterministic {b : Nat} {gs cs : List Bool} {x y z : Nat}
    (hy : Run b gs x cs y) (hz : Run b gs x cs z) : y=z := by
  induction gs generalizing x cs with
  | nil => cases cs with
    | nil => exact hy.symm.trans hz
    | cons c cs => exact False.elim hy
  | cons g gs ih => cases cs with
    | nil => exact False.elim hy
    | cons c cs => exact ih hy.2 hz.2

theorem run_append {b : Nat} {u v cs ds : List Bool} {x y z : Nat}
    (hu : Run b u x cs y) (hv : Run b v y ds z) : Run b (u++v) x (cs++ds) z := by
  induction u generalizing x cs with
  | nil => cases cs with
    | nil => change x=y at hu; subst x; exact hv
    | cons c cs => exact False.elim hu
  | cons g u ih => cases cs with
    | nil => exact False.elim hu
    | cons c cs => exact ⟨hu.1,ih hu.2⟩

theorem run_split (b : Nat) (u v : List Bool) {x y : Nat} {cs : List Bool}
    (h : Run b (u++v) x cs y) :
    ∃ m a d, cs=a++d ∧ Run b u x a m ∧ Run b v m d y := by
  induction u generalizing x cs with
  | nil => exact ⟨x,[],cs,rfl,rfl,h⟩
  | cons g u ih => cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      obtain ⟨m,a,d,he,ha,hd⟩ := ih h.2
      exact ⟨m,c::a,d,by simp [he],⟨h.1,ha⟩,hd⟩

def trajectory (b : Nat) : List Bool → Nat → List Bool → Nat → Nat
  | _,x,_,0 => x
  | g::gs,x,c::cs,t+1 => trajectory b gs (next b g x c) cs t
  | _,x,_,_+1 => x

theorem trajectory_zero (b : Nat) (gs : List Bool) (x : Nat) (cs : List Bool) :
    trajectory b gs x cs 0=x := by cases gs <;> cases cs <;> rfl

theorem trajectory_final {b : Nat} {gs cs : List Bool} {x y : Nat}
    (h : Run b gs x cs y) : trajectory b gs x cs gs.length=y := by
  induction gs generalizing x cs with
  | nil => cases cs with
    | nil => exact h
    | cons c cs => exact False.elim h
  | cons g gs ih => cases cs with
    | nil => exact False.elim h
    | cons c cs => exact ih h.2

theorem trajectory_steps {b : Nat} {gs cs : List Bool} {x y : Nat}
    (h : Run b gs x cs y) : ∀ t, t < gs.length →
      CarryStep b (gs.getD t false) (trajectory b gs x cs t)
        (cs.getD t false) (trajectory b gs x cs (t+1)) := by
  induction gs generalizing x cs with
  | nil => intro t ht; simp at ht
  | cons g gs ih => cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      intro t ht
      cases t with
      | zero => simpa [trajectory,trajectory_zero] using h.1
      | succ t => exact ih h.2 t (by simpa using ht)

theorem trajectory_positive {b : Nat} (hb : 2 ≤ b) {gs cs : List Bool} {x y : Nat}
    (h : Run b gs x cs y) (hx : 0 < x) (t : Nat) (ht : t ≤ gs.length) :
    0 < trajectory b gs x cs t := by
  induction t with
  | zero => simpa only [trajectory_zero] using hx
  | succ t ih =>
    exact carry_step_positive hb (trajectory_steps h t (by omega)) (ih (by omega))

theorem trajectory_append_left {b : Nat} {u v cs ds : List Bool} {x y : Nat}
    (hu : Run b u x cs y) (t : Nat) (ht : t ≤ u.length) :
    trajectory b (u++v) x (cs++ds) t = trajectory b u x cs t := by
  induction u generalizing x cs t with
  | nil =>
    have he : t=0 := by simpa using ht
    subst t
    simp [trajectory_zero]
  | cons g u ih => cases cs with
    | nil => exact False.elim hu
    | cons c cs => cases t with
      | zero => rfl
      | succ t => exact ih hu.2 t (by simpa using ht)

theorem trajectory_append_right {b : Nat} {u v cs ds : List Bool} {x y : Nat}
    (hu : Run b u x cs y) (t : Nat) :
    trajectory b (u++v) x (cs++ds) (u.length+t) = trajectory b v y ds t := by
  induction u generalizing x cs with
  | nil => cases cs with
    | nil => change x=y at hu; subst x; simp
    | cons c cs => exact False.elim hu
  | cons g u ih => cases cs with
    | nil => exact False.elim hu
    | cons c cs => simpa [trajectory,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih hu.2

def ClosedHistory (b : Nat) (gs : List Bool) (h : Nat × List Bool) : Prop :=
  0 < h.1 ∧ Run b gs h.1 h.2 h.1

end P196.PaperRepeated101100
