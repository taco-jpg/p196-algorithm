import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A complete five-row residual system from original phases62--66 has a
simultaneous inward recurrence at a leading9. The two shifted windows,
the two aligned windows, their actual reverse-exit pattern, and the
two fixed terminal borders all survive removal of that leading column.
Finite descent reaches a first source coefficient14,15,or16. This is
a necessary residual-word restriction, not a uniform impossibility.
The accepted window/aligned APIs and three copied routine supports
receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyTwoTailNineDescent
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem shifted_window_length (A : List Nat) (l h L b : Nat) :
    (window A l h [L] [b] []).length=A.length+1 := by
  induction A generalizing l b with
  | nil => rfl
  | cons a A ih =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    simp only [List.length_cons,ih]

private theorem aligned_length (A : List Nat) (l h : Nat) :
    (N152CarrySeparation.NeutralRunInverse.aligned A l h).length=A.length := by
  induction A generalizing l with
  | nil => rfl
  | cons a A ih =>
    rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
    simp only [List.length_cons,ih]

/-- The coefficient bound used by every row of the residual system. -/
def BoundedWord (A : List Nat) : Prop := ∀ x∈A,x≤18

/-- These are whole finite words and complete residual window equalities. -/
structure TailChain (B C D E F : List Nat) (L M : Nat) : Prop where
  boundedB : BoundedWord B
  boundedC : BoundedWord C
  boundedD : BoundedWord D
  boundedE : BoundedWord E
  boundedF : BoundedWord F
  borderL : L≤1
  borderM : M≤1
  step62 : window B 0 1 [L] [0] []=C++[5]
  step63 : aligned C 1 0=D
  step64 : window D 0 1 [M] [0] []=E++[2]
  step65 : aligned E 1 0=F
  exitB : exitCarry B.reverse 1=1
  exitC : exitCarry C.reverse 0=0
  exitD : exitCarry D.reverse 1=1
  exitE : exitCarry E.reverse 0=0
  exitF : exitCarry F.reverse 0=0

/-- A finite common prefix; its length is not fixed in advance. -/
def nines : Nat → List Nat
  | 0 => []
  | n+1 => 9::nines n

private theorem chain_lengths
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain B C D E F L M) :
    B.length=C.length ∧ C.length=D.length ∧
    D.length=E.length ∧ E.length=F.length := by
  have h62 := congrArg List.length h.step62
  have h63 := congrArg List.length h.step63
  have h64 := congrArg List.length h.step64
  have h65 := congrArg List.length h.step65
  simp only [shifted_window_length,List.length_append,
    List.length_cons,List.length_nil] at h62 h64
  simp only [aligned_length] at h63 h65
  exact ⟨by omega,h63,by omega,h65⟩

private theorem chain_nonempty
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain B C D E F L M) : B≠[] := by
  intro emptyB
  subst B
  have emptyC : C=[] := by
    have lengthC := (chain_lengths [] C D E F L M h).1
    cases C with
    | nil => rfl
    | cons c C =>
      simp only [List.length_nil,List.length_cons] at lengthC
      omega
  subst C
  have border : L=5 := by
    simpa [window,digits] using h.step62
  have boundL := h.borderL
  omega

private theorem cons_of_positive_length
    (A : List Nat) (h : 0<A.length) :
    ∃ a T,A=a::T := by
  cases A with
  | nil => simp at h
  | cons a T => exact ⟨a,T,rfl⟩

private theorem five_heads
    (b c d e f jB jC jD jE jF : Nat)
    (bb : b≤18) (jBb : jB≤1) (jCb : jC≤1)
    (jDb : jD≤1) (jEb : jE≤1) (jFb : jF≤1)
    (exitB : (b+jB)/10=1) (exitC : (c+jC)/10=0)
    (exitD : (d+jD)/10=1) (exitE : (e+jE)/10=0)
    (exitF : (f+jF)/10=0)
    (first : c=b%10)
    (second : d=(c+1)%10+(c+jC)%10)
    (third : e=d%10)
    (fourth : f=(e+1)%10+(e+jE)%10) :
    (b=9 ∧ c=9 ∧ d=9 ∧ e=9 ∧ f=9 ∧
      jB=1 ∧ jC=0 ∧ jD=1 ∧ jE=0 ∧ jF=0) ∨
      b=14 ∨ b=15 ∨ b=16 := by
  by_cases nine : b=9
  · have c9 : c=9 := by
      simpa only [nine,Nat.reduceMod] using first
    have jC0 : jC=0 := by
      rw [c9] at exitC
      omega
    have d9 : d=9 := by
      simpa only [c9,jC0,Nat.reduceAdd,Nat.reduceMod] using second
    have e9 : e=9 := by
      simpa only [d9,Nat.reduceMod] using third
    have jE0 : jE=0 := by
      rw [e9] at exitE
      omega
    have f9 : f=9 := by
      simpa only [e9,jE0,Nat.reduceAdd,Nat.reduceMod] using fourth
    exact Or.inl ⟨nine,c9,d9,e9,f9,
      by rw [nine] at exitB; omega,
      jC0,by rw [d9] at exitD; omega,
      jE0,by rw [f9] at exitF; omega⟩
  · have b10 : 10≤b := by omega
    have bDiv : b/10=1 := by omega
    have balance : c+10=b := by
      simpa only [←first,bDiv,Nat.mul_one] using Nat.mod_add_div b 10
    have c8 : c≤8 := by omega
    have cSmall : c+1<10 := by omega
    have cExitSmall : c+jC<10 := by omega
    have dValue : d=2*c+1+jC := by
      rw [Nat.mod_eq_of_lt cSmall,Nat.mod_eq_of_lt cExitSmall] at second
      omega
    have dLower : 9≤d := by omega
    have cLower : 4≤c := by omega
    have cUpper : c≤6 := by
      apply Classical.byContradiction
      intro notUpper
      have dLower15 : 15≤d := by omega
      have dUpper18 : d≤18 := by omega
      have eLower : 5≤e := by omega
      have eUpper : e≤8 := by omega
      have eSmall : e+1<10 := by omega
      have eExitSmall : e+jE<10 := by omega
      have fValue : f=2*e+1+jE := by
        rw [Nat.mod_eq_of_lt eSmall,Nat.mod_eq_of_lt eExitSmall] at fourth
        omega
      omega
    exact Or.inr (by omega)


private theorem tail_reverse_bound
    (a : Nat) (A : List Nat) (i : Nat) (hi : i≤1)
    (h : BoundedWord (a::A)) : exitCarry A.reverse i≤1 := by
  apply exit_bound A.reverse i hi
  intro x hx
  have memA := List.mem_reverse.mp hx
  exact h x (by simp [memA])

private theorem chain_cons_heads
    (b c d e f : Nat) (B C D E F : List Nat) (L M : Nat)
    (h : TailChain (b::B) (c::C) (d::D) (e::E) (f::F) L M) :
    (b=9 ∧ c=9 ∧ d=9 ∧ e=9 ∧ f=9 ∧
      exitCarry B.reverse 1=1 ∧ exitCarry C.reverse 0=0 ∧
      exitCarry D.reverse 1=1 ∧ exitCarry E.reverse 0=0 ∧
      exitCarry F.reverse 0=0) ∨ b=14 ∨ b=15 ∨ b=16 := by
  have jBb := tail_reverse_bound b B 1 (by decide) h.boundedB
  have jCb := tail_reverse_bound c C 0 (by decide) h.boundedC
  have jDb := tail_reverse_bound d D 1 (by decide) h.boundedD
  have jEb := tail_reverse_bound e E 0 (by decide) h.boundedE
  have jFb := tail_reverse_bound f F 0 (by decide) h.boundedF
  have exitB := h.exitB
  have exitC := h.exitC
  have exitD := h.exitD
  have exitE := h.exitE
  have exitF := h.exitF
  rw [reverse_exit] at exitB exitC exitD exitE exitF
  have first : c=b%10 := by
    have edge := h.step62
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at edge
    have head := congrArg (fun A : List Nat => A.headD 0) edge
    change (b+0)%10+0=c at head
    simpa only [Nat.add_zero] using head.symm
  have second : d=(c+1)%10+(c+exitCarry C.reverse 0)%10 := by
    have edge := h.step63
    rw [aligned_cons] at edge
    have head := congrArg (fun A : List Nat => A.headD 0) edge
    change (c+1)%10+(c+exitCarry C.reverse 0)%10=d at head
    exact head.symm
  have third : e=d%10 := by
    have edge := h.step64
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at edge
    have head := congrArg (fun A : List Nat => A.headD 0) edge
    change (d+0)%10+0=e at head
    simpa only [Nat.add_zero] using head.symm
  have fourth : f=(e+1)%10+(e+exitCarry E.reverse 0)%10 := by
    have edge := h.step65
    rw [aligned_cons] at edge
    have head := congrArg (fun A : List Nat => A.headD 0) edge
    change (e+1)%10+(e+exitCarry E.reverse 0)%10=f at head
    exact head.symm
  exact five_heads b c d e f
    (exitCarry B.reverse 1) (exitCarry C.reverse 0)
    (exitCarry D.reverse 1) (exitCarry E.reverse 0)
    (exitCarry F.reverse 0)
    (h.boundedB b (by simp)) jBb jCb jDb jEb jFb
    exitB exitC exitD exitE exitF first second third fourth

private theorem chain_peel_all_nines
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain (9::B) (9::C) (9::D) (9::E) (9::F) L M) :
    TailChain B C D E F L M := by
  have jBb := tail_reverse_bound 9 B 1 (by decide) h.boundedB
  have jCb := tail_reverse_bound 9 C 0 (by decide) h.boundedC
  have jDb := tail_reverse_bound 9 D 1 (by decide) h.boundedD
  have jEb := tail_reverse_bound 9 E 0 (by decide) h.boundedE
  have jFb := tail_reverse_bound 9 F 0 (by decide) h.boundedF
  have exitB := h.exitB
  have exitC := h.exitC
  have exitD := h.exitD
  have exitE := h.exitE
  have exitF := h.exitF
  rw [reverse_exit] at exitB exitC exitD exitE exitF
  have jB1 : exitCarry B.reverse 1=1 := by omega
  have jC0 : exitCarry C.reverse 0=0 := by omega
  have jD1 : exitCarry D.reverse 1=1 := by omega
  have jE0 : exitCarry E.reverse 0=0 := by omega
  have jF0 : exitCarry F.reverse 0=0 := by omega
  refine {
    boundedB := fun x hx => h.boundedB x (by simp [hx])
    boundedC := fun x hx => h.boundedC x (by simp [hx])
    boundedD := fun x hx => h.boundedD x (by simp [hx])
    boundedE := fun x hx => h.boundedE x (by simp [hx])
    boundedF := fun x hx => h.boundedF x (by simp [hx])
    borderL := h.borderL
    borderM := h.borderM
    step62 := ?_
    step63 := ?_
    step64 := ?_
    step65 := ?_
    exitB := jB1
    exitC := jC0
    exitD := jD1
    exitE := jE0
    exitF := jF0 }
  · have edge := h.step62
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at edge
    have peeled : 9::window B 0 1 [L] [0] []=9::(C++[5]) := by
      simpa only [jB1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        List.cons_append] using edge
    exact (List.cons.inj peeled).2
  · have edge := h.step63
    rw [aligned_cons] at edge
    have peeled : 9::aligned C 1 0=9::D := by
      simpa only [jC0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using edge
    exact (List.cons.inj peeled).2
  · have edge := h.step64
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at edge
    have peeled : 9::window D 0 1 [M] [0] []=9::(E++[2]) := by
      simpa only [jD1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        List.cons_append] using edge
    exact (List.cons.inj peeled).2
  · have edge := h.step65
    rw [aligned_cons] at edge
    have peeled : 9::aligned E 1 0=9::F := by
      simpa only [jE0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using edge
    exact (List.cons.inj peeled).2

private theorem chain_source_head_options
    (b : Nat) (B C D E F : List Nat) (L M : Nat)
    (h : TailChain (b::B) C D E F L M) :
    b=9 ∨ b=14 ∨ b=15 ∨ b=16 := by
  obtain ⟨hBC,hCD,hDE,hEF⟩ :=
    chain_lengths (b::B) C D E F L M h
  have cpos : 0<C.length := by
    simp only [List.length_cons] at hBC
    omega
  have dpos : 0<D.length := by omega
  have epos : 0<E.length := by omega
  have fpos : 0<F.length := by omega
  obtain ⟨c,C',rfl⟩ := cons_of_positive_length C cpos
  obtain ⟨d,D',rfl⟩ := cons_of_positive_length D dpos
  obtain ⟨e,E',rfl⟩ := cons_of_positive_length E epos
  obtain ⟨f,F',rfl⟩ := cons_of_positive_length F fpos
  rcases chain_cons_heads b c d e f B C' D' E' F' L M h with
    nine | fourteen | fifteen | sixteen
  · exact Or.inl nine.1
  · exact Or.inr (Or.inl fourteen)
  · exact Or.inr (Or.inr (Or.inl fifteen))
  · exact Or.inr (Or.inr (Or.inr sixteen))

/-- Exact simultaneous removal of a leading column, with unchanged ports. -/
theorem tail_chain_nine_step
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain (9::B) C D E F L M) :
    ∃ C' D' E' F',
      C=9::C' ∧ D=9::D' ∧ E=9::E' ∧ F=9::F' ∧
      TailChain B C' D' E' F' L M := by
  obtain ⟨hBC,hCD,hDE,hEF⟩ :=
    chain_lengths (9::B) C D E F L M h
  have cpos : 0<C.length := by
    simp only [List.length_cons] at hBC
    omega
  have dpos : 0<D.length := by omega
  have epos : 0<E.length := by omega
  have fpos : 0<F.length := by omega
  obtain ⟨c,C',rfl⟩ := cons_of_positive_length C cpos
  obtain ⟨d,D',rfl⟩ := cons_of_positive_length D dpos
  obtain ⟨e,E',rfl⟩ := cons_of_positive_length E epos
  obtain ⟨f,F',rfl⟩ := cons_of_positive_length F fpos
  rcases chain_cons_heads 9 c d e f B C' D' E' F' L M h with
    nine | fourteen | fifteen | sixteen
  · obtain ⟨_,c9,d9,e9,f9,_,_,_,_,_⟩ := nine
    subst c
    subst d
    subst e
    subst f
    exact ⟨C',D',E',F',rfl,rfl,rfl,rfl,
      chain_peel_all_nines B C' D' E' F' L M h⟩
  · omega
  · omega
  · omega

/-- Finite descent terminates at a constrained first non-nine coefficient. -/
theorem tail_chain_common_nine_descent
    (B C D E F : List Nat) (L M : Nat)
    (h : TailChain B C D E F L M) :
    ∃ n B' C' D' E' F',
      B=nines n++B' ∧ C=nines n++C' ∧ D=nines n++D' ∧
      E=nines n++E' ∧ F=nines n++F' ∧
      TailChain B' C' D' E' F' L M ∧
      (B'.headD 0=14 ∨ B'.headD 0=15 ∨ B'.headD 0=16) ∧ n<B.length := by
  induction B generalizing C D E F L M with
  | nil => exact False.elim (chain_nonempty [] C D E F L M h rfl)
  | cons b B ih =>
    by_cases nine : b=9
    · subst b
      obtain ⟨C',D',E',F',rfl,rfl,rfl,rfl,shorter⟩ :=
        tail_chain_nine_step B C D E F L M h
      obtain ⟨n,B0,C0,D0,E0,F0,eqB,eqC,eqD,eqE,eqF,chain0,head0,nBound⟩ :=
        ih C' D' E' F' L M shorter
      refine ⟨n+1,B0,C0,D0,E0,F0,?_,?_,?_,?_,?_,chain0,head0,?_⟩
      · simpa only [nines,List.cons_append] using congrArg (List.cons 9) eqB
      · simpa only [nines,List.cons_append] using congrArg (List.cons 9) eqC
      · simpa only [nines,List.cons_append] using congrArg (List.cons 9) eqD
      · simpa only [nines,List.cons_append] using congrArg (List.cons 9) eqE
      · simpa only [nines,List.cons_append] using congrArg (List.cons 9) eqF
      · simp only [List.length_cons]
        omega
    · have choices := chain_source_head_options b B C D E F L M h
      refine ⟨0,b::B,C,D,E,F,rfl,rfl,rfl,rfl,rfl,h,?_,?_⟩
      · change b=14 ∨ b=15 ∨ b=16
        omega
      · simp only [List.length_cons]
        omega

#print axioms tail_chain_nine_step
#print axioms tail_chain_common_nine_descent
end N76RightPhaseSixtyTwoTailNineDescent
