import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase50 following cut for actual third12 and fourth15..17.
The original Leading trace, canonical tails, independent following carries,
literal terminal16 border and all three fourth-cell cases remain.
The separate fourth18 theorem is unchanged. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenTwelveFifteenSeventeenFollowing

abbrev TwelveFifteenSeventeenTrace (Q : Nat → List Nat) : Prop :=
  ∃ (k b c d a : Nat) (S G A : List Nat),
    Q 49=[7,8,12,k]++S ∧
    Q 50=[15,17,5,b]++G ∧
    Q 51=[7,14,13]++A ∧
    k=((Q 49).drop 3).headD 0 ∧
    b=((Q 50).drop 3).headD 0 ∧
    a=((Q 51).drop 3).headD 0 ∧
    S=(Q 49).drop 4 ∧ G=(Q 50).drop 4 ∧ A=(Q 51).drop 3 ∧
    aligned (k::S) 1 0=b::G ∧ G=aligned S 1 0 ∧
    bounded S ∧ bounded G ∧ bounded A ∧ A≠[] ∧
    15≤k ∧ k≤17 ∧ c≤1 ∧ d≤1 ∧
    c=exitCarry S.reverse 0 ∧ d=exitCarry A.tail.reverse 1 ∧
    b+19=2*k+c ∧ A.headD 0=a ∧ a+23=2*k+c ∧
    exitCarry (k::S).reverse 0=1 ∧
    exitCarry (b::G).reverse 0=1 ∧
    (Q 50).tail.tail.headD 0=5 ∧
    (Q 51).tail.tail.headD 0=13 ∧
    paddedScan (b::G) 0 0 6 8=A++[16] ∧
    Terminal16State (A++[16,16]) 5 ∧
    exitCarry A.reverse 1=(a+d)/10 ∧
    (Q 53).tail.tail.headD 0=17+exitCarry A.reverse 1 ∧
    ((k=15 ∧ a=7+c ∧ exitCarry A.reverse 1=0 ∧
        (Q 53).tail.tail.headD 0=17) ∨
     (k=16 ∧ a=9+c ∧
        (exitCarry A.reverse 1=0 ↔ c=0 ∧ d=0) ∧
        (exitCarry A.reverse 1=1 ↔ c=1 ∨ d=1)) ∨
     (k=17 ∧ a=11+c ∧ exitCarry A.reverse 1=1 ∧
        (Q 53).tail.tail.headD 0=18))

theorem seven_eight_twelve_fifteen_seventeen_following
    (Q : Nat → List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hTwelve : (Q 49).tail.tail.headD 0=12)
    (hLower : 15≤(Q 49).tail.tail.tail.headD 0)
    (hUpper : (Q 49).tail.tail.tail.headD 0≤17) :
    SevenEightLeadingTrace Q ∧ TwelveFifteenSeventeenTrace Q := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hV,hTne,hBne,hUne,hFne,hVne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,hBT,hUB,hFU,hVF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hRows⟩ := hLeading
  have hr12 : r=12 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hTwelve
  obtain ⟨k,S,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hklo : 15≤k := by
    simpa only [h49,hTword,List.tail_cons,List.headD_cons] using hLower
  have hkhi : k≤17 := by
    simpa only [h49,hTword,List.tail_cons,List.headD_cons] using hUpper
  have hS : bounded S := fun a ha => hT a
    (by rw [hTword]; exact List.mem_cons_of_mem k ha)
  let c := exitCarry S.reverse 0
  have hc : c≤1 := exit_bound S.reverse 0 (by decide)
    (fun a ha => hS a (List.mem_reverse.mp ha))
  have hTr : exitCarry T.reverse 0=1 := by
    simp only [hTword,List.reverse_cons,exit_append,exitCarry]
    change (k+c)/10=1
    omega
  have hx5 : x=5 := by
    simpa only [hr12,hTr,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hx
  have hU13 : U.headD 0=13 := by
    simpa only [hx5,Nat.reduceAdd] using hUhead
  let b := (k+1)%10+(k+c)%10
  let G := aligned S 1 0
  have hKQuot : (k+1)/10=1 := by omega
  have hBeq : b+19=2*k+c := by
    dsimp only [b]
    omega
  have hBlo : 11≤b := by omega
  have hBhi : b≤16 := by omega
  have hBword : B=b::G := by
    have hh := hBdef.trans
      ((congrArg (fun L : List Nat => aligned L 1 0) hTword).trans
        (aligned_cons k S 1 0))
    simpa only [b,G,c,hKQuot] using hh
  have hG : bounded G := fun a ha => hB a
    (by rw [hBword]; exact List.mem_cons_of_mem b ha)
  have hGr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hBr : exitCarry B.reverse 0=1 := by
    simp only [hBword,List.reverse_cons,exit_append,exitCarry]
    omega
  obtain ⟨u,A,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu13 : u=13 := by
    simpa only [hUword,List.headD_cons] using hU13
  subst u
  have hEr5 : exitCarry (5::B).reverse 0=0 := by
    simpa only [hx5] using hEr
  have hInner :
      eightPhase50Inner (5::B)=13::paddedScan B 0 0 6 8 := by
    change paddedScan (5::B) 1 0
      (7+exitCarry (5::B).reverse 0) 8=13::paddedScan B 0 0 6 8
    rw [hEr5,padded_scan_cons]
    simp only [hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
  have hInnerMap :
      13::paddedScan B 0 0 6 8=13::(A++[16]) := by
    simpa only [hx5,hUword,hInner,List.cons_append] using hCut50
  have hCut : paddedScan B 0 0 6 8=A++[16] :=
    (List.cons.inj hInnerMap).2
  have hAne : A≠[] := by
    intro hn
    have hl := congrArg List.length hCut
    simp only [padded_scan_length,hBword,hn,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hA : bounded A := fun a ha => hU a
    (by rw [hUword]; exact List.mem_cons_of_mem 13 ha)
  obtain ⟨a,C,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hC : bounded C := fun e he => hA e
    (by rw [hAword]; exact List.mem_cons_of_mem a he)
  let d := exitCarry C.reverse 1
  have hd : d≤1 := exit_bound C.reverse 1 (by decide)
    (fun e he => hC e (List.mem_reverse.mp he))
  have hDCanonical : d=exitCarry A.tail.reverse 1 := by
    simp only [hAword,List.tail_cons,d]
  have hAhead : b%10+6=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [hBword,padded_scan_cons,Nat.add_zero,
      hAword,List.cons_append,List.headD_cons] using hh
  have hAeq : a+23=2*k+c := by omega
  have hAHead : A.headD 0=a := by
    simp only [hAword,List.headD_cons]
  have hAr : exitCarry A.reverse 1=(a+d)/10 := by
    simp only [hAword,List.reverse_cons,exit_append,exitCarry,d]
  have hEmbedded := padded_terminal16_state B (A++[16]) 0 0 6 8 5
    hB (by decide) (by decide) (by decide) (by omega) hCut.symm
  have hAState : Terminal16State (A++[16,16]) 5 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbedded
  have hVFollowing : V.headD 0=17+exitCarry U.tail.reverse 1 := by
    rcases hRows with h10 | h11a | h11b | h11c | h11d |
      h12a | h12b | h12c | h12d | h13
    all_goals omega
  have h53Formula : (Q 53).tail.tail.headD 0=17+exitCarry A.reverse 1 := by
    simpa only [h53,hUword,List.tail_cons] using hVFollowing
  have hCases :
      (k=15 ∧ a=7+c ∧ exitCarry A.reverse 1=0 ∧
        (Q 53).tail.tail.headD 0=17) ∨
      (k=16 ∧ a=9+c ∧
        (exitCarry A.reverse 1=0 ↔ c=0 ∧ d=0) ∧
        (exitCarry A.reverse 1=1 ↔ c=1 ∨ d=1)) ∨
      (k=17 ∧ a=11+c ∧ exitCarry A.reverse 1=1 ∧
        (Q 53).tail.tail.headD 0=18) := by
    have hkCases : k=15 ∨ k=16 ∨ k=17 := by omega
    rcases hkCases with hk15 | hk16 | hk17
    · have ha7 : a=7+c := by omega
      have hZero : exitCarry A.reverse 1=0 := by rw [hAr]; omega
      exact Or.inl ⟨hk15,ha7,hZero,by omega⟩
    · have ha9 : a=9+c := by omega
      have hZero : exitCarry A.reverse 1=0 ↔ c=0 ∧ d=0 := by
        rw [hAr]
        omega
      have hOne : exitCarry A.reverse 1=1 ↔ c=1 ∨ d=1 := by
        rw [hAr]
        omega
      exact Or.inr (Or.inl ⟨hk16,ha9,hZero,hOne⟩)
    · have ha11 : a=11+c := by omega
      have hOne : exitCarry A.reverse 1=1 := by rw [hAr]; omega
      exact Or.inr (Or.inr ⟨hk17,ha11,hOne,by omega⟩)
  have h49word : Q 49=[7,8,12,k]++S := by
    simpa only [hr12,hTword,List.cons_append,List.nil_append] using h49
  have h50word : Q 50=[15,17,5,b]++G := by
    simpa only [hx5,hBword,List.cons_append,List.nil_append] using h50
  have h51word : Q 51=[7,14,13]++A := by
    simpa only [hUword,List.cons_append,List.nil_append] using h51
  have hKCanonical : k=((Q 49).drop 3).headD 0 :=
    (congrArg (fun L : List Nat => (L.drop 3).headD 0) h49word).symm
  have hBCanonical : b=((Q 50).drop 3).headD 0 :=
    (congrArg (fun L : List Nat => (L.drop 3).headD 0) h50word).symm
  have hSCanonical : S=(Q 49).drop 4 :=
    (congrArg (fun L : List Nat => L.drop 4) h49word).symm
  have hGCanonical : G=(Q 50).drop 4 :=
    (congrArg (fun L : List Nat => L.drop 4) h50word).symm
  have hACanonical : A=(Q 51).drop 3 :=
    (congrArg (fun L : List Nat => L.drop 3) h51word).symm
  have hACellCanonical : a=((Q 51).drop 3).headD 0 :=
    hAHead.symm.trans (congrArg (fun L : List Nat => L.headD 0) hACanonical)
  have hAligned : aligned (k::S) 1 0=b::G := by
    simpa only [hTword,hBword] using hBdef.symm
  have hSourcePort : exitCarry (k::S).reverse 0=1 := by
    simpa only [hTword] using hTr
  have hImagePort : exitCarry (b::G).reverse 0=1 := by
    simpa only [hBword] using hBr
  have hQ50Third : (Q 50).tail.tail.headD 0=5 := by
    simpa only [h50,List.tail_cons,List.headD_cons] using hx5
  have hQ51Third : (Q 51).tail.tail.headD 0=13 := by
    simpa only [h51,List.tail_cons] using hU13
  have hCutB : paddedScan (b::G) 0 0 6 8=A++[16] := by
    simpa only [hBword] using hCut
  exact ⟨hKeep,k,b,c,d,a,S,G,A,h49word,h50word,h51word,
    hKCanonical,hBCanonical,hACellCanonical,hSCanonical,hGCanonical,hACanonical,
    hAligned,rfl,hS,hG,hA,hAne,hklo,hkhi,hc,hd,rfl,hDCanonical,
    hBeq,hAHead,hAeq,hSourcePort,hImagePort,hQ50Third,hQ51Third,
    hCutB,hAState,hAr,h53Formula,hCases⟩

#print axioms seven_eight_twelve_fifteen_seventeen_following
end B581U9SevenTwelveFifteenSeventeenFollowing
end UniformCapLeftTailDynamics
