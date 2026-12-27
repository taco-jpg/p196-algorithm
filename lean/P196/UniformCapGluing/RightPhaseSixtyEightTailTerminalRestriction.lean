import P196.UniformCapGluing.RightPhaseSixtyTwoTailNineDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A complete shifted, aligned, shifted chain with its actual terminal
selectors restricts the earlier last coefficient to4,9,or13.
The intended application is the original68--70 residual continuation.
No periodic cap or actual196 impossibility is asserted.
Four routine list/window supports are copied without new mathematical credit.
-/
namespace N76RightPhaseSixtyEightTailTerminalRestriction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76RightPhaseSixtyTwoTailNineDescent
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem append_singleton_inj
    (A B : List Nat) (a b : Nat)
    (h : A++[a]=B++[b]) : A=B ∧ a=b := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil =>
      have last : a=b := by simpa using h
      exact ⟨rfl,last⟩
    | cons x B =>
      have len := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      omega
  | cons x A ih =>
    cases B with
    | nil =>
      have len := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      omega
    | cons y B =>
      have parts : x=y ∧ A++[a]=B++[b] := List.cons.inj h
      obtain ⟨tails,last⟩ := ih B parts.2
      exact ⟨by rw [parts.1,tails],last⟩

private theorem nonempty_snoc (A : List Nat) (nonempty : A≠[]) :
    ∃ P a,A=P++[a] := by
  induction A with
  | nil => exact False.elim (nonempty rfl)
  | cons x A ih =>
    by_cases empty : A=[]
    · rw [empty]
      exact ⟨[],x,rfl⟩
    · obtain ⟨P,a,eq⟩ := ih empty
      exact ⟨x::P,a,by rw [eq]; rfl⟩

private theorem shifted_window_snoc
    (P : List Nat) (a l h L b : Nat) :
    window (P++[a]) l h [L] [b] []=
      window P l ((a+h)/10) [(a+exitCarry P l)%10] [b] []++[L+(a+h)%10] := by
  induction P generalizing l b with
  | nil => rfl
  | cons x P ih =>
    have reverse :
        exitCarry (P++[a]).reverse h=exitCarry P.reverse ((a+h)/10) := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,exitCarry]
    rw [List.cons_append,N152CarrySeparation.NeutralEvenBarrier.window_cons,ih]
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    simp only [reverse,exitCarry,List.cons_append]

private theorem snoc_bounds
    (P : List Nat) (a l : Nat) (hl : l≤1)
    (bounded : BoundedWord (P++[a])) :
    a≤18 ∧ exitCarry P l≤1 := by
  constructor
  · exact bounded a (by simp)
  · apply exit_bound P l hl
    intro x hx
    apply bounded x
    simp only [List.mem_append]
    exact Or.inl hx

/-- The complete terminal conditions constrain both last coefficients together. -/
theorem shifted_aligned_terminal_five_last_pair
    (H Z V W : List Nat) (a b k : Nat)
    (nonemptyH : H≠[])
    (boundedH : BoundedWord H)
    (boundedU : BoundedWord (a::Z))
    (boundedV : BoundedWord V)
    (shift : window H 0 1 [if exitCarry H 0=0 then 0 else 1] [b] []=Z)
    (alignment : aligned (a::Z) 1 0=V)
    (forward : exitCarry (a::Z) 1=0)
    (terminal :
      window V 0 0 [if exitCarry V 0=0 then 4 else 5] [k] []=W++[5]) :
    ∃ P h Q d,
      H=P++[h] ∧ V=Q++[d] ∧
      ((h=9 ∧ d=1) ∨ (h=4 ∧ d=10) ∨ (h=13 ∧ d=10)) := by
  obtain ⟨P,h,eqH⟩ := nonempty_snoc H nonemptyH
  obtain ⟨hBound,carryH⟩ :=
    snoc_bounds P h 0 (by decide) (by rw [←eqH]; exact boundedH)
  let L := if exitCarry H 0=0 then 0 else 1
  let z := L+(h+1)%10
  let ZP := window P 0 ((h+1)/10) [(h+exitCarry P 0)%10] [b] []
  have full68 : window H 0 1 [L] [b] []=Z := shift
  have eqZ : Z=ZP++[z] := by
    rw [eqH,shifted_window_snoc] at full68
    exact full68.symm
  let UP := a::ZP
  have eqU : a::Z=UP++[z] := by
    rw [eqZ]
    rfl
  obtain ⟨_,carryU⟩ :=
    snoc_bounds UP z 1 (by decide) (by rw [←eqU]; exact boundedU)
  have lastExitU : (z+exitCarry UP 1)/10=0 := by
    rw [eqU,exit_append] at forward
    exact forward
  have zSmall : z<10 := by omega
  have sumSmall : z+exitCarry UP 1<10 := by omega
  let Q := aligned UP 1 (z/10)
  let d := (z+exitCarry UP 1)%10+z%10
  have eqV : V=Q++[d] := by
    rw [eqU,aligned_append] at alignment
    change aligned UP 1 (z/10)++
      [(z+exitCarry UP 1)%10+z%10]=V at alignment
    exact alignment.symm
  have dEq : d=2*z+exitCarry UP 1 := by
    dsimp [d]
    rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt zSmall]
    omega
  obtain ⟨dBound,carryV⟩ :=
    snoc_bounds Q d 0 (by decide) (by rw [←eqV]; exact boundedV)
  have exitV : exitCarry V 0=(d+exitCarry Q 0)/10 := by
    rw [eqV,exit_append]
    rfl
  let K := if exitCarry V 0=0 then 4 else 5
  have full70 : window V 0 0 [K] [k] []=W++[5] := terminal
  rw [eqV,shifted_window_snoc] at full70
  have terminal70 : K+d%10=5 :=
    (append_singleton_inj _ W _ 5 full70).2
  have lastV : d=1 ∨ d=10 := by
    by_cases zero : exitCarry V 0=0
    · have pad : K=4 := by simp only [K,if_pos zero]
      left
      omega
    · have pad : K=5 := by simp only [K,if_neg zero]
      right
      omega
  have exitH : exitCarry H 0=(h+exitCarry P 0)/10 := by
    rw [eqH,exit_append]
    rfl
  have zEq : z=(if exitCarry H 0=0 then 0 else 1)+(h+1)%10 := rfl
  have pairs : (h=9 ∧ d=1) ∨ (h=4 ∧ d=10) ∨ (h=13 ∧ d=10) := by
    by_cases zero : exitCarry H 0=0
    · simp only [if_pos zero] at zEq
      omega
    · simp only [if_neg zero] at zEq
      omega
  exact ⟨P,h,Q,d,eqH,eqV,pairs⟩

#print axioms shifted_aligned_terminal_five_last_pair
end N76RightPhaseSixtyEightTailTerminalRestriction
