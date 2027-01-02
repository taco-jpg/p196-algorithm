import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME phase46 inverse of the zero-following Q47 row.
The original phase44 terminal state removes the [11,0] candidate.
Every surviving case retains the whole phase46 residual and suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortySixFourThreePreimage

private theorem four_scalar (p r q : Nat)
    (hp : p≤18) (hr : r≤1) (hq : q≤1)
    (hPort : (p+r)/10=1)
    (hCell : ((p%10+(p+r)%10)+1)%10+1+
      (p%10+(p+r)%10+q)/10=4) :
    (p=11 ∧ r=0) ∨ (p=15 ∧ r=1) := by
  have hpc : p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨
      p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hpc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrc with rfl|rfl <;> rcases hqc with rfl|rfl <;>
    first | decide | omega

private theorem four_three_scalar (p r u s t : Nat)
    (hu : u≤18) (hs : s≤1) (ht : t≤1)
    (hFirst : (p=11 ∧ r=0) ∨ (p=15 ∧ r=1))
    (hPort : (u+s)/10=r)
    (hCell :
      (((u+1)%10+(u+s)%10)+(p%10+(p+r)%10+1)/10)%10+
      ((p%10+(p+r)%10)+((u+1)%10+(u+s)%10+t)/10)%10=3) :
    (p=11 ∧ r=0 ∧ u=0 ∧ s=0) ∨
    (p=11 ∧ r=0 ∧ u=4 ∧ s=1) ∨
    (p=15 ∧ r=1 ∧ u=10 ∧ s=0) ∨
    (p=15 ∧ r=1 ∧ u=14 ∧ s=1) := by
  have huc : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨
      u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨
      u=15 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have htc : t=0 ∨ t=1 := by omega
  rcases hFirst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases huc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases htc with rfl|rfl <;>
    first | decide | omega

/-- The fixed [16,16] suffix is the original phase44 terminal embedding. -/
theorem phase46_four_three_state_ten_preimage
    (P T : List Nat)
    (hP : bounded P)
    (hI : bounded (aligned P 0 1))
    (hPr : exitCarry P.reverse 1=1)
    (hState : Terminal16State (P++[16,16]) 10)
    (hMap : paddedScan (aligned P 0 1) 1 1
      (1+exitCarry (aligned P 0 1).reverse 1) 4=4::3::T) :
    ∃ V : List Nat, bounded V ∧
      ((P=11::4::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 3 ∧ bounded (aligned V 0 1) ∧
        paddedScan (aligned V 0 1) 1 1
          (exitCarry (aligned V 0 1).reverse 1) 4=T) ∨
       (P=15::10::V ∧ exitCarry V.reverse 1=0 ∧
        Terminal16State (V++[16,16]) 5 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 0 1
          (1+exitCarry (aligned V 1 1).reverse 1) 4=T) ∨
       (P=15::14::V ∧ exitCarry V.reverse 1=1 ∧
        Terminal16State (V++[16,16]) 9 ∧ bounded (aligned V 1 1) ∧
        paddedScan (aligned V 1 1) 1 1
          (exitCarry (aligned V 1 1).reverse 1) 4=T)) := by
  have hPne : P≠[] := by
    intro hn
    have hl := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hn,List.length_nil,List.length_cons] at hl
    omega
  obtain ⟨p,A,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p≤18 := hP p (by rw [hPshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx => hP x
    (by rw [hPshape]; exact List.mem_cons_of_mem p hx)
  let r := exitCarry A.reverse 1
  have hr : r≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hPort : (p+r)/10=1 := by
    simpa only [hPshape,List.reverse_cons,exit_append,exitCarry,r] using hPr
  let g := p%10+(p+r)%10
  let I := aligned A (p/10) 1
  have hImage : aligned P 0 1=g::I := by
    simp only [hPshape,aligned_cons,Nat.add_zero,g,I,r]
  have hIb : bounded I := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry I.reverse 1
  have hq : q≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hIb x (List.mem_reverse.mp hx))
  have hWhole : exitCarry (aligned P 0 1).reverse 1=(g+q)/10 := by
    simp only [hImage,List.reverse_cons,exit_append,exitCarry,q]
  have hCut := hMap
  rw [hWhole,hImage,padded_scan_cons] at hCut
  have hCell : (g+1)%10+1+(g+q)/10=4 := by
    simpa only [List.headD_cons,Nat.add_assoc] using
      congrArg (fun X : List Nat => X.headD 0) hCut
  have hRest : paddedScan I ((g+1)/10) 1 ((g+q)%10) 4=3::T := by
    simpa only [List.tail_cons,q] using congrArg List.tail hCut
  have hFirst := four_scalar p r q hp hr hq hPort
    (by simpa only [g] using hCell)
  have hpDiv : p/10=1 := by rcases hFirst with h|h <;> omega
  have hAne : A≠[] := by
    intro hn
    have hh := congrArg (fun X : List Nat => X.headD 0) hRest
    rcases hFirst with h11|h15
    · have hz : (7:Nat)=3 := by
        simpa [I,hn,q,g,h11.1,h11.2,paddedScan,N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using hh
      omega
    · have hz : (7:Nat)=3 := by
        simpa [I,hn,q,g,h15.1,h15.2,paddedScan,N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using hh
      omega
  obtain ⟨u,V,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hu : u≤18 := hA u (by rw [hAshape]; exact List.mem_cons_self)
  have hV : bounded V := fun x hx => hA x
    (by rw [hAshape]; exact List.mem_cons_of_mem u hx)
  let s := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hSecondPort : (u+s)/10=r := by
    simp only [r,hAshape,List.reverse_cons,exit_append,exitCarry,s]
  let j := (u+1)%10+(u+s)%10
  let J := aligned V ((u+1)/10) 1
  have hIword : I=j::J := by
    simp only [I,hAshape,hpDiv,aligned_cons,j,J,s]
  have hJ : bounded J := fun x hx => hIb x
    (by rw [hIword]; exact List.mem_cons_of_mem j hx)
  let t := exitCarry J.reverse 1
  have ht : t≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hqWord : q=(j+t)/10 := by
    simp only [q,hIword,List.reverse_cons,exit_append,exitCarry,t]
  have hSecond := hRest
  rw [hIword,padded_scan_cons] at hSecond
  have hSecondCell :
      (j+(g+1)/10)%10+(g+(j+t)/10)%10=3 := by
    simpa only [List.headD_cons,hqWord] using
      congrArg (fun X : List Nat => X.headD 0) hSecond
  have hRemaining :
      paddedScan J ((j+(g+1)/10)/10) 1 ((j+t)%10) 4=T := by
    simpa only [List.tail_cons,t] using congrArg List.tail hSecond
  have hRows := four_three_scalar p r u s t hu hs ht hFirst hSecondPort
    (by simpa only [g,j] using hSecondCell)
  rcases hRows with ⟨hp11,hr0,hu0,hs0⟩|⟨hp11,hr0,hu4,hs1⟩|
    ⟨hp15,hr1,hu10,hs0⟩|⟨hp15,hr1,hu14,hs1⟩
  · have hPword : P=11::0::V := by
      simpa only [hp11,hu0,hAshape] using hPshape
    have hOne : Terminal16State (0::(V++[16,16])) 1 :=
      terminal16_normal_step (0::(V++[16,16])) 10 11
        (by simpa only [hPword,List.cons_append] using hState)
        (by decide) (by decide)
    have hVr : exitCarry V.reverse 1=0 := hs0
    have hTailReverse : exitCarry (V++[16,16]).reverse 1=0 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hVr
    exact False.elim (terminal16_deficit_reverse_zero_impossible
      (V++[16,16]) 1 (by decide) hOne hTailReverse)
  · have hPword : P=11::4::V := by
      simpa only [hp11,hu4,hAshape] using hPshape
    have hOne : Terminal16State (4::(V++[16,16])) 1 :=
      terminal16_normal_step (4::(V++[16,16])) 10 11
        (by simpa only [hPword,List.cons_append] using hState)
        (by decide) (by decide)
    have hThree : Terminal16State (V++[16,16]) 3 :=
      terminal16_normal_step (V++[16,16]) 1 4 hOne (by decide) (by decide)
    have hJword : J=aligned V 0 1 := by
      simp only [J,hu4,Nat.reduceAdd,Nat.reduceDiv]
    have hMod : (10+t)%10=t := by omega
    have hMapJ : paddedScan J 1 1 t 4=T := by
      simpa only [g,j,hp11,hr0,hu4,hs1,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,hMod] using hRemaining
    exact ⟨V,hV,Or.inl ⟨hPword,hs1,hThree,
      by simpa only [hJword] using hJ,
      by simpa only [t,hJword] using hMapJ⟩⟩
  · have hPword : P=15::10::V := by
      simpa only [hp15,hu10,hAshape] using hPshape
    have hFive : Terminal16State (10::(V++[16,16])) 5 :=
      terminal16_normal_step (10::(V++[16,16])) 10 15
        (by simpa only [hPword,List.cons_append] using hState)
        (by decide) (by decide)
    have hFiveV : Terminal16State (V++[16,16]) 5 :=
      terminal16_normal_step (V++[16,16]) 5 10 hFive (by decide) (by decide)
    have hJword : J=aligned V 1 1 := by
      simp only [J,hu10,Nat.reduceAdd,Nat.reduceDiv]
    have hMod : (1+t)%10=1+t := by omega
    have hMapJ : paddedScan J 0 1 (1+t) 4=T := by
      simpa only [g,j,hp15,hr1,hu10,hs0,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,hMod] using hRemaining
    exact ⟨V,hV,Or.inr (Or.inl ⟨hPword,hs0,hFiveV,
      by simpa only [hJword] using hJ,
      by simpa only [t,hJword] using hMapJ⟩)⟩
  · have hPword : P=15::14::V := by
      simpa only [hp15,hu14,hAshape] using hPshape
    have hFive : Terminal16State (14::(V++[16,16])) 5 :=
      terminal16_normal_step (14::(V++[16,16])) 10 15
        (by simpa only [hPword,List.cons_append] using hState)
        (by decide) (by decide)
    have hNine : Terminal16State (V++[16,16]) 9 :=
      terminal16_normal_step (V++[16,16]) 5 14 hFive (by decide) (by decide)
    have hJword : J=aligned V 1 1 := by
      simp only [J,hu14,Nat.reduceAdd,Nat.reduceDiv]
    have hMod : (10+t)%10=t := by omega
    have hMapJ : paddedScan J 1 1 t 4=T := by
      simpa only [g,j,hp15,hr1,hu14,hs1,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,hMod] using hRemaining
    exact ⟨V,hV,Or.inr (Or.inr ⟨hPword,hs1,hNine,
      by simpa only [hJword] using hJ,
      by simpa only [t,hJword] using hMapJ⟩)⟩

#print axioms phase46_four_three_state_ten_preimage
end PhaseFortySixFourThreePreimage
end UniformCapLeftTailDynamics
