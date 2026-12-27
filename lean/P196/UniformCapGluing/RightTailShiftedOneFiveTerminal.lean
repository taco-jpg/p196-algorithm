import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
This generic finite-word terminal argument uses only accepted list/carry
dependencies. The public namespace and all declaration bodies/types
are preserved from the prior unsplit draft. No actual orbit, original
width, or physical-chain dependency is imported.
Four copied finite-list supports receive zero repeated credit.
-/
namespace N76RightPhaseSeventyFourTailTerminalTen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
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

private theorem shifted_five_last_at_least_three
    (A B : List Nat) (boundA : ∀ x∈A,x≤18)
    (whole : window A 1 1
      [if exitCarry A 1=0 then 0 else 1]
      [exitCarry A.reverse 1] []=B++[5]) :
    ∃ P b,B=P++[b] ∧ 3≤b := by
  have nonempty : A≠[] := by
    intro empty
    rw [empty] at whole
    change [2]=B++[5] at whole
    have last := (append_singleton_inj [] B 2 5 whole).2
    omega
  obtain ⟨P,a,eqA⟩ := nonempty_snoc A nonempty
  have bounda : a≤18 := boundA a (by rw [eqA]; simp)
  have boundP : ∀ x∈P,x≤18 := by
    intro x hx
    apply boundA x
    rw [eqA]
    simp only [List.mem_append]
    exact Or.inl hx
  have carryP : exitCarry P 1≤1 := exit_bound P 1 (by decide) boundP
  let L : Nat := if exitCarry A 1=0 then 0 else 1
  have full : window (P++[a]) 1 1 [L] [exitCarry A.reverse 1] []=B++[5] := by
    simpa only [L,←eqA] using whole
  rw [shifted_window_snoc] at full
  obtain ⟨wordPrefix,last⟩ := append_singleton_inj
    (window P 1 ((a+1)/10) [(a+exitCarry P 1)%10]
      [exitCarry A.reverse 1] [])
    B (L+(a+1)%10) 5 full
  have forward : exitCarry A 1=(a+exitCarry P 1)/10 := by
    rw [eqA,exit_append]
    rfl
  have choices : a=4 ∨ a=13 := by
    by_cases zero : exitCarry A 1=0
    · have pad : L=0 := by simp only [L,if_pos zero]
      rw [pad] at last
      left
      omega
    · have pad : L=1 := by simp only [L,if_neg zero]
      rw [pad] at last
      right
      omega
  have lower : 3≤(a+exitCarry P 1)%10 := by
    rcases choices with four | thirteen
    · rw [four]
      omega
    · rw [thirteen]
      omega
  obtain ⟨Q,b,word,lastLower⟩ :=
    shifted_terminal_lower P 1 ((a+1)/10) ((a+exitCarry P 1)%10)
      (exitCarry A.reverse 1)
  exact ⟨Q,b,wordPrefix.symm.trans word,Nat.le_trans lower lastLower⟩

private theorem aligned_zero_positive_last_not_one
    (B C P : List Nat) (b : Nat)
    (source : B=P++[b]) (lower : 3≤b)
    (word : aligned B 0 0=C) (zero : exitCarry B 0=0) :
    ∀ Q,C≠Q++[1] := by
  intro Q one
  have carry : (b+exitCarry P 0)/10=0 := by
    rw [source,exit_append] at zero
    exact zero
  have sumSmall : b+exitCarry P 0<10 := by omega
  have bSmall : b<10 := by omega
  have full : aligned (P++[b]) 0 0=Q++[1] := by
    rw [←source]
    exact word.trans one
  rw [aligned_append] at full
  change aligned P 0 (b/10)++
    [(b+exitCarry P 0)%10+b%10]=Q++[1] at full
  have last := (append_singleton_inj
    (aligned P 0 (b/10)) Q ((b+exitCarry P 0)%10+b%10) 1 full).2
  rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt bSmall] at last
  omega

/-- The actual shifted selector and the following zero-exit aligned word
remove the last-one alternative; this does not concern an earlier row. -/
theorem complete_tail_terminal_ten
    (A B C : List Nat) (boundA : ∀ x∈A,x≤18)
    (whole : window A 1 1
      [if exitCarry A 1=0 then 0 else 1]
      [exitCarry A.reverse 1] []=B++[5])
    (word : aligned B 0 0=C) (zero : exitCarry B 0=0)
    (last : ∃ P,C=P++[1] ∨ C=P++[10]) :
    ∃ P,C=P++[10] := by
  obtain ⟨Q,b,eqB,lower⟩ := shifted_five_last_at_least_three A B boundA whole
  rcases last with ⟨P,one|ten⟩
  · exact False.elim (aligned_zero_positive_last_not_one B C Q b eqB lower word zero P one)
  · exact ⟨P,ten⟩

#print axioms complete_tail_terminal_ten
end N76RightPhaseSeventyFourTailTerminalTen
