import P196.CarryPreimageTransducers.Repeated101100.Core

/-! The exact six-step block has a forced entrance in every base, even
without temporal closure. This is the unbounded-base part of the proof. -/

namespace P196.PaperRepeated101100

open PaperRootRun

def G : List Bool := [true,false,true,true,false,false]
def entry (b : Nat) : Nat := (3*b-3)/2
def Allowed (b : Nat) : Prop := b=4 ∨ b=5 ∨ b=6
instance (b : Nat) : Decidable (Allowed b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem entry_source_formula {b : Nat} (hb : 2 ≤ b) :
    entry b = b-1+(b-1)/2 := by unfold entry; omega

theorem zero_arithmetic {b x y : Nat} {c : Bool} (hb : 2 ≤ b)
    (h : CarryStep b false x c y) : x+bit c < b ∧ y=2*x+bit c := by
  obtain ⟨_,_,hd,he⟩ := (carry_step_iff _ _ _ _ _).mp h
  change (x+bit c)/b=0 at hd
  have hh := (Nat.div_eq_iff (show 0 < b by omega)).mp hd
  have hc := bit_le c
  have hlt : x+bit c < b := by omega
  have hx : x < b := by omega
  simp only [next,Bool.false_eq_true,if_false] at he
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hlt] at he
  exact ⟨hlt,by omega⟩

theorem six_carries (cs : List Bool) (h : cs.length=6) :
    ∃ a c d e f j : Bool, cs=[a,c,d,e,f,j] := by
  rcases cs with _ | ⟨a,cs⟩
  · simp at h
  rcases cs with _ | ⟨c,cs⟩
  · simp at h
  rcases cs with _ | ⟨d,cs⟩
  · simp at h
  rcases cs with _ | ⟨e,cs⟩
  · simp at h
  rcases cs with _ | ⟨f,cs⟩
  · simp at h
  rcases cs with _ | ⟨j,cs⟩
  · simp at h
  have he : cs=[] := List.length_eq_zero_iff.mp (by simpa using h)
  subst cs
  exact ⟨a,c,d,e,f,j,rfl⟩

/-- A legal block need not return to its own entrance. Its entrance and
exit bounds are nevertheless forced by the actual six carry equations. -/
theorem block_parameters {b x y : Nat} (hb : 2 ≤ b) {cs : List Bool}
    (h : Run b G x cs y) : x=entry b ∧ b ≤ x ∧ 4 ≤ y ∧ y ≤ 7 := by
  obtain ⟨c0,c1,c2,c3,c4,c5,rfl⟩ := six_carries cs (run_length h)
  obtain ⟨h0,h1,h2,h3,h4,h5,hend⟩ := h
  let x1 := next b true x c0
  let x2 := next b false x1 c1
  let x3 := next b true x2 c2
  let x4 := next b true x3 c3
  let x5 := next b false x4 c4
  change CarryStep b true x c0 x1 at h0
  change CarryStep b false x1 c1 x2 at h1
  change CarryStep b true x2 c2 x3 at h2
  change CarryStep b true x3 c3 x4 at h3
  change CarryStep b false x4 c4 x5 at h4
  change CarryStep b false x5 c5 (next b false x5 c5) at h5
  change next b false x5 c5=y at hend
  rw [hend] at h5
  have hm := two_overflows_then_zero hb h2.1
    (carry_step_root h2) (carry_step_root h3) (carry_step_root h4)
  have hz1 := zero_arithmetic hb h1
  have hz4 := zero_arithmetic hb h4
  have hz5 := zero_arithmetic hb h5
  have hfirst : b ≤ x ∧ x1=x-b+1 := by
    rcases overflow_description hb (carry_step_root h0) with he | he
    · omega
    · exact ⟨he.1,he.2.2⟩
  have hc1 := bit_le c1
  have hc4 := bit_le c4
  have hc5 := bit_le c5
  unfold entry
  omega

theorem allowed_of_entry_bounds {b : Nat} (hb : 2 ≤ b)
    (hlo : 4 ≤ entry b) (hhi : entry b ≤ 7) : Allowed b := by
  unfold entry Allowed at *
  omega

def loopCarry (b : Nat) (a d : Bool) : List Bool :=
  [a,decide (b%2=0),true,d,decide (5 ≤ b),decide (b=6)]

theorem loop_closed (b : Nat) (hb : Allowed b) (a d : Bool) :
    Run b G (entry b) (loopCarry b a d) (entry b) := by
  rcases hb with rfl | rfl | rfl <;> cases a <;> cases d <;> decide +kernel

theorem loop_check : ∀ b : Fin 7, Allowed b.val → ∀ c0 c1 c2 c3 c4 c5 : Bool,
    Run b.val G (entry b.val) [c0,c1,c2,c3,c4,c5] (entry b.val) ↔
      [c0,c1,c2,c3,c4,c5]=loopCarry b.val c0 c3 := by
  decide +kernel

/-- Complete carry multiplicity: exactly positions zero and three remain
free, and every such choice satisfies the original transducer relation. -/
theorem block_loop_iff (b : Nat) (hb : Allowed b) (cs : List Bool) :
    Run b G (entry b) cs (entry b) ↔ ∃ a d : Bool, cs=loopCarry b a d := by
  constructor
  · intro h
    obtain ⟨c0,c1,c2,c3,c4,c5,rfl⟩ := six_carries cs (run_length h)
    have hbound : b < 7 := by rcases hb with rfl | rfl | rfl <;> decide
    exact ⟨c0,c3,(loop_check ⟨b,hbound⟩ hb c0 c1 c2 c3 c4 c5).mp h⟩
  · rintro ⟨a,d,rfl⟩
    exact loop_closed b hb a d

def coefficients (b : Nat) : List Nat :=
  if b=4 then [4,1,3,4,1,2] else if b=5 then [6,2,4,5,1,3] else [7,2,5,6,1,3]

theorem loop_coefficients (b : Nat) (hb : Allowed b) : ∀ a d : Bool, ∀ t : Fin 6,
    trajectory b G (entry b) (loopCarry b a d) t.val = (coefficients b).getD t.val 0 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

theorem coefficients_positive (b : Nat) (hb : Allowed b) : ∀ t : Fin 6,
    0 < (coefficients b).getD t.val 0 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

end P196.PaperRepeated101100
