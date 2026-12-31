import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenBPhaseThirtyPredecessor

/-! The complementary low-eleven zero-C port forces the exact low D head.
All three complete residual maps and actual terminal-state borders remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHeadTenBPhaseThirtyPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowElevenZeroPortFollowing

private theorem zero_head_forcing
    (u y c v p d : Nat) (hu : u≤1) (hc : c≤1) (hv : v≤1)
    (hy : y=3+u) (hP : (p+d)/10=0)
    (hHead : p=((y%10+(y+c)%10)+1)%10+
      (4+((y%10+(y+c)%10)+v)/10)) :
    u=1 ∧ y=4 ∧ c=1 ∧ p=4+v := by
  have hp9 : p≤9 := by clear hHead; omega
  by_cases huZero : u=0
  · have hyThree : y=3 := by omega
    have hSecond : (3+c)%10=3+c := by omega
    have hQuot : (3+(3+c)+v)/10=0 := by omega
    have hRem : (3+(3+c)+1)%10=3+(3+c)+1 := by omega
    have hh := hHead
    simp only [hyThree,Nat.reduceMod,hSecond] at hh
    rw [hQuot,hRem] at hh
    omega
  · have huOne : u=1 := by omega
    have hyFour : y=4 := by omega
    by_cases hcZero : c=0
    · have hQuot : (8+v)/10=0 := by omega
      have hp : p=13 := by
        simpa only [hyFour,hcZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,hQuot]
          using hHead
      omega
    · have hcOne : c=1 := by omega
      have hQuot : (9+v)/10=v := by omega
      have hp : p=4+v := by
        simpa only [hyFour,hcOne,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hQuot]
          using hHead
      exact ⟨huOne,hyFour,hcOne,hp⟩

/-- The same low-eleven row with C.reverse1=0 has a low D head and D.reverse0=0.
The existential v is the actual reflected carry of B's following aligned image. -/
theorem low_eleven_zero_port_following
    (A B C D : List Nat)
    (hA : bounded A) (hB : bounded B) (hC : bounded C) (hD : bounded D)
    (hImageA : bounded (aligned A 1 0))
    (hImageB : bounded (aligned B 0 1))
    (hImageC : bounded (aligned C 1 1))
    (hStateA : Terminal16State (A++[10]) 8)
    (hStateC : Terminal16State (C++[10,13]) 5)
    (hAR : exitCarry A.reverse 0=0)
    (hBR : exitCarry B.reverse 1=0)
    (hCR : exitCarry C.reverse 1=0)
    (hMap32 : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=B++[16])
    (hMap34 : paddedScan (aligned B 0 1) 1 1
      (4+exitCarry (aligned B 0 1).reverse 1) 4=C++[10])
    (hMap36 : paddedScan (aligned C 1 1) 0 0
      (3+exitCarry (aligned C 1 1).reverse 0) 2=D++[4]) :
    ∃ v, v=exitCarry (aligned B.tail 0 1).reverse 1 ∧ v≤1 ∧
      A=9::A.tail ∧ exitCarry A.tail.reverse 0=0 ∧
      exitCarry (aligned A.tail 1 0).reverse 0=1 ∧
      B=4::B.tail ∧ exitCarry B.tail.reverse 1=1 ∧
      C=(4+v)::C.tail ∧ (v=0 → exitCarry C.tail.reverse 1=1) ∧
      D=(3+2*v+exitCarry C.tail.reverse 1)::D.tail ∧
      exitCarry D.reverse 0=0 ∧ (4≤D.headD 0 ∧ D.headD 0≤6) := by
  obtain ⟨hANe,hBNe,hAShape,hATailReverse,hATailBounded,hATailState⟩ :=
    phase32_state_eight_zero_source_nine A B hA hB hImageA hStateA
      hAR hBR hMap32
  have hCNe : C≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hCR
    omega
  have hCDLength : C.length=D.length := by
    have hh := congrArg List.length hMap36
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hDNe : D≠[] := by
    intro hNil
    have hZero : C.length=0 := by
      simpa only [hNil,List.length_nil] using hCDLength
    exact hCNe (List.length_eq_zero_iff.mp hZero)
  let E := A.tail
  have hAWord : A=9::E := hAShape
  have hER : exitCarry E.reverse 0=0 := hATailReverse
  obtain ⟨y,F,hBWord⟩ := List.exists_cons_of_ne_nil hBNe
  obtain ⟨p,G,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  obtain ⟨z,H,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
  have hF : bounded F := fun n hn =>
    hB n (by rw [hBWord]; exact List.mem_cons_of_mem y hn)
  have hG : bounded G := fun n hn =>
    hC n (by rw [hCWord]; exact List.mem_cons_of_mem p hn)
  have hH : bounded H := fun n hn =>
    hD n (by rw [hDWord]; exact List.mem_cons_of_mem z hn)
  let c := exitCarry F.reverse 1
  let d := exitCarry G.reverse 1
  let e := exitCarry H.reverse 0
  have hc : c≤1 := exit_bound F.reverse 1 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hd : d≤1 := exit_bound G.reverse 1 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have he : e≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hP : (p+d)/10=0 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,d] using hCR
  let J := aligned E 1 0
  have hImageAWord : aligned A 1 0=9::J := by
    simpa only [hER,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,J] using
      (congrArg (fun X : List Nat => aligned X 1 0) hAWord).trans
        (aligned_cons 9 E 1 0)
  have hJ : bounded J := fun n hn =>
    hImageA n (by rw [hImageAWord]; exact List.mem_cons_of_mem 9 hn)
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hQuot9 : (9+u)/10=u := by omega
  have hImageAReverse : exitCarry (aligned A 1 0).reverse 0=u := by
    simpa only [hImageAWord,List.reverse_cons,exit_append,exitCarry,u]
      using hQuot9
  have hY : y=3+u := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap32
    rw [hImageAReverse,hImageAWord,padded_scan_cons,hBWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.zero_add] using hh.symm
  let g34 := y%10+(y+c)%10
  let K := aligned F (y/10) 1
  have hImageBWord : aligned B 0 1=g34::K := by
    simpa only [Nat.add_zero,g34,K,c] using
      (congrArg (fun X : List Nat => aligned X 0 1) hBWord).trans
        (aligned_cons y F 0 1)
  have hK : bounded K := fun n hn =>
    hImageB n (by rw [hImageBWord]; exact List.mem_cons_of_mem g34 hn)
  let v := exitCarry K.reverse 1
  have hv : v≤1 := exit_bound K.reverse 1 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hImageBReverse : exitCarry (aligned B 0 1).reverse 1=(g34+v)/10 := by
    rw [hImageBWord,List.reverse_cons,exit_append]
    simp only [exitCarry,v]
  have hHead34 : p=(g34+1)%10+(4+(g34+v)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap34
    rw [hImageBReverse,hImageBWord,padded_scan_cons,hCWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh.symm
  obtain ⟨huOne,hyFour,hcOne,hp⟩ :=
    zero_head_forcing u y c v p d hu hc hv hY hP hHead34
  have hIfZero : v=0 → d=1 := by
    intro hvZero
    have hpFour : p=4 := by omega
    by_cases hdZero : d=0
    · have hState : Terminal16State ((5-1)::(G++[10,13])) 5 := by
        simpa only [hCWord,hpFour,List.cons_append,Nat.reduceSub] using hStateC
      have hGZero : exitCarry G.reverse 1=0 := hdZero
      have hPadZero : exitCarry (G++[10,13]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv] using hGZero
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (G++[10,13]) 5 (by decide) hState hPadZero)
    · omega
  have hVD : 1≤2*v+d := by
    by_cases hvZero : v=0
    · have hh := hIfZero hvZero
      omega
    · omega
  have hpLower : 4≤p := by omega
  have hpUpper : p≤5 := by omega
  let g36 := (p+1)%10+(p+d)%10
  let M := aligned G ((p+1)/10) 1
  have hImageCWord : aligned C 1 1=g36::M :=
    (congrArg (fun X : List Nat => aligned X 1 1) hCWord).trans
      (aligned_cons p G 1 1)
  have hM : bounded M := fun n hn =>
    hImageC n (by rw [hImageCWord]; exact List.mem_cons_of_mem g36 hn)
  let w := exitCarry M.reverse 0
  have hw : w≤1 := exit_bound M.reverse 0 (by decide)
    (fun n hn => hM n (List.mem_reverse.mp hn))
  have hImageCReverse : exitCarry (aligned C 1 1).reverse 0=(g36+w)/10 := by
    rw [hImageCWord,List.reverse_cons,exit_append]
    simp only [exitCarry,w]
  have hHead36 : z=g36%10+(3+(g36+w)/10) := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap36
    rw [hImageCReverse,hImageCWord,padded_scan_cons,hDWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hh.symm
  have hg36 : g36=9+2*v+d := by
    have hFirst : (p+1)%10=p+1 := by omega
    have hSecond : (p+d)%10=p+d := by omega
    simp only [g36,hFirst,hSecond]
    omega
  have hgLower : 10≤g36 := by omega
  have hgUpper : g36≤12 := by omega
  have hQuot : (g36+w)/10=1 := by omega
  have hRem : g36%10=g36-10 := by omega
  have hz : z=3+2*v+d := by
    rw [hQuot,hRem] at hHead36
    omega
  have hzBounds : 4≤z ∧ z≤6 := by constructor <;> omega
  have hDPort : exitCarry D.reverse 0=0 := by
    have hh : (z+e)/10=0 := by omega
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,e] using hh
  refine ⟨v,?_,hv,hAShape,hATailReverse,?_,?_,?_,?_,?_,?_,hDPort,?_⟩
  · simp only [v,K,hBWord,List.tail_cons,hyFour,Nat.reduceDiv]
  · exact huOne
  · simpa only [hBWord,List.tail_cons,hyFour]
  · simpa only [hBWord,List.tail_cons,c] using hcOne
  · simpa only [hCWord,List.tail_cons,hp]
  · simpa only [hCWord,List.tail_cons,d] using hIfZero
  · simpa only [hDWord,hCWord,List.tail_cons,hz,d]
  · simpa only [hDWord,List.headD_cons] using hzBounds

end B581DLowElevenZeroPortFollowing
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DLowElevenZeroPortFollowing.low_eleven_zero_port_following
