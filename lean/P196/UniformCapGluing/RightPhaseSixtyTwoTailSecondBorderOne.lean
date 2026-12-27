import P196.UniformCapGluing.RightPhaseSixtyTwoTailNineDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The complete residual windows at original62--65, together with their
actual forward-exit selectors and the forward exit at original63,
force the second terminal border to be one. The proof uses last
coefficients of complete finite words, with all empty cases explicit.
It does not assert that the residual system is impossible.
The inherited TailChain system and two copied routine supports
receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyTwoTailSecondBorderOne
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

private theorem shifted_terminal_lower
    (P : List Nat) (l h L b : Nat) :
    ∃ W a,window P l h [L] [b] []=W++[a] ∧ L≤a := by
  induction P generalizing l b with
  | nil => exact ⟨[],L+b,rfl,by omega⟩
  | cons x P ih =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    obtain ⟨W,a,eq,lower⟩ :=
      ih ((x+l)/10) ((x+exitCarry P.reverse h)%10)
    refine ⟨((x+l)%10+b)::W,a,?_,lower⟩
    simpa only [List.cons_append] using
      congrArg (List.cons ((x+l)%10+b)) eq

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

private theorem shifted_word_nonempty
    (P Q : List Nat) (l h L b r : Nat)
    (bound : L+b<r)
    (eq : window P l h [L] [b] []=Q++[r]) : P≠[] := by
  intro empty
  rw [empty] at eq
  change [L+b]=Q++[r] at eq
  have last := (append_singleton_inj [] Q (L+b) r eq).2
  omega


/-- The actual forward selectors exclude the zero second border. -/
theorem tail_chain_second_border_one
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain B C D E F L M)
    (selectorB : L=(if exitCarry B 0=0 then 0 else 1))
    (selectorD : M=(if exitCarry D 0=0 then 0 else 1))
    (forwardC : exitCarry C 1=0) : M=1 := by
  apply Classical.byContradiction
  intro notOne
  have zeroM : M=0 := by
    have bound := h.borderM
    omega
  have nonemptyD : D≠[] :=
    shifted_word_nonempty D E 0 1 M 0 2
      (by have bound := h.borderM; omega) h.step64
  have nonemptyC : C≠[] := by
    intro empty
    have edge := h.step63
    rw [empty] at edge
    change []=D at edge
    exact nonemptyD edge.symm
  have nonemptyB : B≠[] :=
    shifted_word_nonempty B C 0 1 L 0 5
      (by have bound := h.borderL; omega) h.step62
  obtain ⟨BP,b,eqB⟩ := nonempty_snoc B nonemptyB
  obtain ⟨CP,c,eqC⟩ := nonempty_snoc C nonemptyC
  obtain ⟨DP,d,eqD⟩ := nonempty_snoc D nonemptyD
  obtain ⟨boundB,carryB⟩ :=
    snoc_bounds BP b 0 (by decide) (by simpa only [eqB] using h.boundedB)
  obtain ⟨boundC,carryC⟩ :=
    snoc_bounds CP c 1 (by decide) (by simpa only [eqC] using h.boundedC)
  obtain ⟨boundD,carryD⟩ :=
    snoc_bounds DP d 0 (by decide) (by simpa only [eqD] using h.boundedD)

  have forwardD : exitCarry D 0=0 := by
    by_cases zero : exitCarry D 0=0
    · exact zero
    · have pad : M=1 := by simpa only [if_neg zero] using selectorD
      omega
  have exitD : (d+exitCarry DP 0)/10=0 := by
    rw [eqD,exit_append] at forwardD
    exact forwardD
  have full64 := h.step64
  rw [eqD,shifted_window_snoc] at full64
  have terminal64 : M+(d+1)%10=2 :=
    (append_singleton_inj _ E _ 2 full64).2
  have lastD : d=1 := by omega

  have exitC : (c+exitCarry CP 1)/10=0 := by
    rw [eqC,exit_append] at forwardC
    exact forwardC
  have full63 := h.step63
  rw [eqC,eqD,aligned_append] at full63
  change aligned CP 1 (c/10)++
    [(c+exitCarry CP 1)%10+c%10]=DP++[d] at full63
  have terminal63 :
      (c+exitCarry CP 1)%10+c%10=d :=
    (append_singleton_inj _ DP _ d full63).2
  have smallC : c+exitCarry CP 1<10 := by omega
  have cSmall : c<10 := by omega
  have lastC : c=0 := by
    rw [Nat.mod_eq_of_lt smallC,Nat.mod_eq_of_lt cSmall,lastD] at terminal63
    omega

  have exitB : exitCarry B 0=(b+exitCarry BP 0)/10 := by
    rw [eqB,exit_append]
    rfl
  have full62 := h.step62
  rw [eqB,shifted_window_snoc] at full62
  have parts62 := append_singleton_inj _ C _ 5 full62
  have terminal62 : L+(b+1)%10=5 := parts62.2
  have lastB : b=4 ∨ b=13 := by
    by_cases zero : exitCarry B 0=0
    · have pad : L=0 := by simpa only [if_pos zero] using selectorB
      left
      omega
    · have pad : L=1 := by simpa only [if_neg zero] using selectorB
      right
      omega
  have lowerPad : 3≤(b+exitCarry BP 0)%10 := by
    rcases lastB with four | thirteen
    · rw [four]
      omega
    · rw [thirteen]
      omega
  obtain ⟨W,a,eqW,lower⟩ :=
    shifted_terminal_lower BP 0 ((b+1)/10)
      ((b+exitCarry BP 0)%10) 0
  have last : a=c :=
    (append_singleton_inj W CP a c
      (eqW.symm.trans (parts62.1.trans eqC))).2
  omega

#print axioms tail_chain_second_border_one
end N76RightPhaseSixtyTwoTailSecondBorderOne
