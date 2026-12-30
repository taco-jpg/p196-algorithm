import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! A precise obstruction to repairing the previous even edge by neutral
odd-window substitutions alone. The phase-four literal frame has both
external carry inlets zero, high-left border 1+high exit, and low-right
border 4+low exit. The original checker adapter is a separate obligation. -/
namespace N152CarrySeparation.NeutralEvenBarrier
open N152CarrySeparation NeutralRunInverse
set_option Elab.async false

structure Port where
  lo : Nat
  hi : Nat
  prev : Nat
  deriving DecidableEq, Repr

def next (s : Port) (x g : Nat) : Port :=
  ⟨(x+s.lo)/10,g,(x+g)%10⟩

def Step (s : Port) (y : Nat) (t : Port) : Prop :=
  ∃ x : Fin 19, ∃ g : Fin 2,
    (x.val+g.val)/10=s.hi ∧ (x.val+s.lo)%10+s.prev=y ∧
    t=next s x.val g.val

inductive Output : Port → List Nat → Prop where
  | final (s : Port) : Output s [4+s.lo+s.prev]
  | cons {s t : Port} {y : Nat} {Y : List Nat} (h : Step s y t)
      (r : Output t Y) : Output s (y::Y)

theorem window_cons (a : Nat) (A : List Nat) (l h L b : Nat) :
    window (a::A) l h [L] [b] [] =
    ((a+l)%10+b) :: window A ((a+l)/10) h [L]
      [(a+exitCarry A.reverse h)%10] [] := by
  simp [window, digits, List.reverse_cons, digits_append, List.reverse_append,
    List.append_assoc]

theorem actual_output (A : List Nat) (l h b : Nat)
    (hl : l≤1) (hh : h≤1) (hA : ∀ x ∈ A,x≤18) :
    Output ⟨l,exitCarry A.reverse h,b⟩
      (window A l h [4+exitCarry A l] [b] []) := by
  induction A generalizing l b with
  | nil => exact Output.final _
  | cons a A ih =>
    have ha := hA a (by simp)
    have hb : ∀ x ∈ A,x≤18 := fun x hx => hA x (by simp [hx])
    have hg := exit_bound A.reverse h hh (by simpa using hb)
    have hl' : (a+l)/10≤1 := by omega
    have he : exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
      rw [List.reverse_cons,exit_append]; rfl
    rw [window_cons,he]
    change Output ⟨l,(a+exitCarry A.reverse h)/10,b⟩
      (((a+l)%10+b)::window A ((a+l)/10) h
        [4+exitCarry A ((a+l)/10)] [(a+exitCarry A.reverse h)%10] [])
    apply Output.cons (t := next ⟨l,(a+exitCarry A.reverse h)/10,b⟩ a (exitCarry A.reverse h))
    · exact ⟨⟨a,by omega⟩,⟨exitCarry A.reverse h,by omega⟩,rfl,rfl,rfl⟩
    · exact ih _ _ hl' hb

theorem peel {s : Port} {y z : Nat} {Y : List Nat}
    (h : Output s (y::z::Y)) : ∃ t, Step s y t ∧ Output t (z::Y) := by
  cases h with
  | cons hs ht => exact ⟨_,hs,ht⟩

-- These finite port sets are exact small column projections, not an
-- enumeration of candidate seams or a rerun of a previous solver cell.
def Start : List Port := [⟨0,0,1⟩,⟨0,1,2⟩]
def B : List Port := [⟨0,0,2⟩,⟨0,1,3⟩,⟨1,0,1⟩,⟨1,1,2⟩]
def C : List Port := [⟨0,0,9⟩,⟨1,0,8⟩,⟨1,1,9⟩]
def D : List Port := [⟨0,0,0⟩,⟨0,1,1⟩,⟨1,1,0⟩]
def E : List Port := [⟨0,0,3⟩,⟨0,1,4⟩,⟨1,0,2⟩,⟨1,1,3⟩]
def F : List Port := [⟨0,0,7⟩,⟨0,1,8⟩,⟨1,0,6⟩,⟨1,1,7⟩]
def Safe : List Port := B++F

def Closed (S T : List Port) (y : Nat) : Prop :=
  ∀ s ∈ S, ∀ x : Fin 19, ∀ g : Fin 2,
    (x.val+g.val)/10=s.hi → (x.val+s.lo)%10+s.prev=y →
    next s x.val g.val ∈ T

instance (S T : List Port) (y : Nat) : Decidable (Closed S T y) := by
  unfold Closed; infer_instance

theorem closed_step {S T : List Port} {s t : Port} {y : Nat}
    (hc : Closed S T y) (hs : s ∈ S) (h : Step s y t) : t∈T := by
  obtain ⟨x,g,h1,h2,rfl⟩ := h
  exact hc s hs x g h1 h2

theorem prefix1 : Closed Start B 3 := by decide +kernel
theorem prefix2 : Closed B B 4 := by decide +kernel
theorem prefix3 : Closed B C 11 := by decide +kernel
theorem prefix4 : Closed C D 9 := by decide +kernel
theorem prefix5 : Closed D E 3 := by decide +kernel
theorem prefix6 : Closed E F 10 := by decide +kernel

theorem safe_four : Closed Safe Safe 4 := by decide +kernel
theorem safe_nine : Closed Safe Safe 9 := by decide +kernel
theorem safe_fourteen : Closed Safe Safe 14 := by decide +kernel
theorem safe_zero : Closed Safe [] 0 := by decide +kernel

theorem safe_of_alphabet {s t : Port} {y : Nat} (hs : s∈Safe)
    (hy : y=4 ∨ y=9 ∨ y=14) (h : Step s y t) : t∈Safe := by
  rcases hy with rfl|rfl|rfl
  · exact closed_step safe_four hs h
  · exact closed_step safe_nine hs h
  · exact closed_step safe_fourteen hs h

theorem no_zero_after_alphabet (U Y : List Nat) (s : Port) (hs : s∈Safe)
    (hU : ∀ x ∈ U, x=4 ∨ x=9 ∨ x=14) :
    ¬ Output s (U++(0::Y)) := by
  induction U generalizing s with
  | nil =>
    intro h
    cases Y with
    | nil =>
      have hz : ∀ L, Output s L → L=[0] → False := by
        intro L hL he
        cases hL with
        | final =>
          have hz := List.cons.inj he
          omega
        | cons hstep _ =>
          have hy := (List.cons.inj he).1
          subst_vars
          have bad := closed_step safe_zero hs hstep
          simp at bad
      exact hz _ h rfl
    | cons y Y =>
      obtain ⟨t,ht,_⟩ := peel h
      have he := closed_step safe_zero hs ht
      simp at he
  | cons u U ih =>
    intro h
    cases U with
    | nil =>
      obtain ⟨t,ht,hr⟩ := peel h
      exact ih t (safe_of_alphabet hs (hU u (by simp)) ht) (by simp) hr
    | cons v V =>
      obtain ⟨t,ht,hr⟩ := peel h
      exact ih t (safe_of_alphabet hs (hU u (by simp)) ht)
        (fun x hx => hU x (by simp [hx])) hr

theorem no_prefixed_alphabet_zero (U Y : List Nat) (s : Port) (hs : s∈Start)
    (hU : ∀ x ∈ U,x=4 ∨ x=9 ∨ x=14) :
    ¬ Output s ([3,4,11,9,3,10]++U++0::Y) := by
  intro h
  have h' : Output s (3::4::11::9::3::10::(U++0::Y)) := h
  obtain ⟨s1,h1,r1⟩ := peel h'
  obtain ⟨s2,h2,r2⟩ := peel r1
  obtain ⟨s3,h3,r3⟩ := peel r2
  obtain ⟨s4,h4,r4⟩ := peel r3
  obtain ⟨s5,h5,r5⟩ := peel r4
  have m1 := closed_step prefix1 hs h1
  have m2 := closed_step prefix2 m1 h2
  have m3 := closed_step prefix3 m2 h3
  have m4 := closed_step prefix4 m3 h4
  have m5 := closed_step prefix5 m4 h5
  cases U with
  | nil =>
    obtain ⟨s6,h6,r6⟩ := peel r5
    exact no_zero_after_alphabet [] Y s6 (List.mem_append_right _ (closed_step prefix6 m5 h6)) (by simp) r6
  | cons u U =>
    obtain ⟨s6,h6,r6⟩ := peel r5
    exact no_zero_after_alphabet (u::U) Y s6 (List.mem_append_right _ (closed_step prefix6 m5 h6)) hU r6

/-- Width-free local obstruction using actual full decimal normalizations. -/
theorem even_frame_no_neutral_ancestry (Q U Y : List Nat)
    (hQ : ∀ x ∈ Q,x≤18) (hU : ∀ x ∈ U,x=4 ∨ x=9 ∨ x=14) :
    window Q 0 0 [4+exitCarry Q 0] [1+exitCarry Q.reverse 0] [] ≠
      [3,4,11,9,3,10]++U++0::Y := by
  intro he
  have hhi := exit_bound Q.reverse 0 (by decide) (by simpa using hQ)
  have hs : (⟨0,exitCarry Q.reverse 0,1+exitCarry Q.reverse 0⟩ : Port) ∈ Start := by
    have h : exitCarry Q.reverse 0=0 ∨ exitCarry Q.reverse 0=1 := by omega
    rcases h with h|h <;> simp [Start,h]
  have ho := actual_output Q 0 0 (1+exitCarry Q.reverse 0) (by decide) (by decide) hQ
  rw [he] at ho
  exact no_prefixed_alphabet_zero U Y _ hs hU ho

theorem route_alphabet {s t : Nat} {U : List Nat} (r : Route s U t) :
    ∀ x ∈ U,x=4 ∨ x=9 ∨ x=14 := by
  induction r with
  | nil => simp
  | hold _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inr (Or.inl rfl)
    · exact ih x hx
  | @move s t U r ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · unfold tile; split <;> decide
    · exact ih x hx

/-- The entire odd-neutral inverse fibre, not just a particular four-cell
replacement, fails to enter through this exact preceding even window. -/
theorem even_frame_no_neutral_route (Q U Y : List Nat) {s t : Nat}
    (hQ : ∀ x ∈ Q,x≤18) (r : Route s U t) :
    window Q 0 0 [4+exitCarry Q 0] [1+exitCarry Q.reverse 0] [] ≠
      terminalPrefix++U++0::Y :=
  even_frame_no_neutral_ancestry Q U Y hQ (route_alphabet r)

#print axioms actual_output
#print axioms prefix1
#print axioms prefix2
#print axioms prefix3
#print axioms prefix4
#print axioms prefix5
#print axioms prefix6
#print axioms safe_four
#print axioms safe_nine
#print axioms safe_fourteen
#print axioms safe_zero
#print axioms no_zero_after_alphabet
#print axioms even_frame_no_neutral_ancestry
#print axioms route_alphabet
#print axioms even_frame_no_neutral_route
end N152CarrySeparation.NeutralEvenBarrier
