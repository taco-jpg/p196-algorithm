import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The P13/zero-Q9-port continuation has two correlated head
patterns. The phase8 aligned10 arm is retained separately from its
aligned1 arm; all source reverse carries remain independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirteenZeroNineHeads

def ThirteenZeroNineHeadCases (S R W Y : List Nat) : Prop :=
  ∃ R0 W0 Y0,
    ((R=11::R0 ∧ W=5::W0 ∧ Y=10::Y0 ∧
      exitCarry S.reverse 0=0 ∧ exitCarry R0.reverse 1=0 ∧
      exitCarry W0.reverse 1=1 ∧ exitCarry Y0.reverse 0=0) ∨
     (R=12::R0 ∧ W=7::W0 ∧ Y=14::Y0 ∧
      exitCarry S.reverse 0=1 ∧ exitCarry R0.reverse 1=0 ∧
      exitCarry W0.reverse 1=1 ∧ exitCarry Y0.reverse 0=1))

theorem phase2_thirteen_phase4_six_eight_zero_nine_heads
    (S R W Y U : List Nat)
    (hS : bounded S)
    (hPImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0))
    (hPMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0).reverse 0) 8=
          R++[16])
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1))
    (hRMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 1 1
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        W++[10])
    (hW : bounded W)
    (hWImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1))
    (hWr : exitCarry W.reverse 1=0)
    (hWMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 0) 2=Y)
    (hY : bounded Y)
    (hYImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0))
    (hYr : exitCarry Y.reverse 0=1)
    (hYMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0) 0 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0).reverse 0) 8=
        9::(U++[16])) :
    ThirteenZeroNineHeadCases S R W Y := by
  have hRne : R≠[] := by
    intro hn
    have hh := congrArg List.length hPMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨r,R0,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hR0 : bounded R0 := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem r hz)
  have hWne : W≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hWr
  obtain ⟨w,W0,hWWord⟩ := List.exists_cons_of_ne_nil hWne
  have hW0 : bounded W0 := fun z hz => hW z
    (by rw [hWWord]; exact List.mem_cons_of_mem w hz)
  have hYStart : AlignedPaddedState Y (9::(U++[16])) 1 0 0 8 8 1 :=
    { source_bounded := hY
      image_bounded := hYImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hYr
      source_reverse_bit := by decide
      scan := ⟨0,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0).reverse 0,
        by decide,by omega,hYMap⟩ }
  obtain ⟨y,Y0,v,k,hYWord,hy,hv,hk,hYCell,hYAfter⟩ :=
    aligned_padded_normal_step Y (U++[16]) 1 0 0 8 8 1 1
      hYStart (by simp) (by decide) (by decide)
  let a := exitCarry S.reverse 0
  let b := exitCarry R0.reverse 1
  let c := exitCarry W0.reverse 1
  have ha : a≤1 := exit_bound S.reverse 0 (by decide)
    (fun z hz => hS z (List.mem_reverse.mp hz))
  have hb : b≤1 := exit_bound R0.reverse 1 (by decide)
    (fun z hz => hR0 z (List.mem_reverse.mp hz))
  have hc : c≤1 := exit_bound W0.reverse 1 (by decide)
    (fun z hz => hW0 z (List.mem_reverse.mp hz))
  let g := (13+1)%10+(13+a)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned S 1 0
  have hPAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0=g::G := by
    simp only [aligned_cons,g,G,a,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun z hz => hPImage z
    (by rw [hPAlign]; exact List.mem_cons_of_mem g hz)
  let p := exitCarry G.reverse 0
  have hp : p≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hPhase2Head : g%10+(4+(g+p)/10)=r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hPMap
    rw [hPAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hRWord,List.cons_append,List.headD_cons,p] using hh
  have hRValue : r=11+a := by
    dsimp only [g] at hPhase2Head
    omega
  let q := r%10+(r+b)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned R0 (r/10) 1
  have hRAlign : N152CarrySeparation.NeutralRunInverse.aligned R 0 1=q::H := by
    simp only [hRWord,aligned_cons,Nat.add_zero,q,H,b]
  have hH : bounded H := fun z hz => hRImage z
    (by rw [hRAlign]; exact List.mem_cons_of_mem q hz)
  let m := exitCarry H.reverse 1
  have hm : m≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hPhase4Head : (q+1)%10+(2+(q+m)/10)=w := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hRMap
    rw [hRAlign,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,
      hWWord,List.cons_append,List.headD_cons,m] using hh
  have hWValue : w+17=2*r+b := by
    dsimp only [q] at hPhase4Head
    omega
  have hWBounds : 5≤w ∧ w≤8 := by omega
  let z := w%10+(w+c)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned W0 (w/10) 1
  have hWAlign : N152CarrySeparation.NeutralRunInverse.aligned W 0 1=z::I := by
    simp only [hWWord,aligned_cons,Nat.add_zero,z,I,c]
  have hI : bounded I := fun d hd => hWImage d
    (by rw [hWAlign]; exact List.mem_cons_of_mem z hd)
  let n := exitCarry I.reverse 0
  have hn : n≤1 := exit_bound I.reverse 0 (by decide)
    (fun d hd => hI d (List.mem_reverse.mp hd))
  have hPhase6Head : z%10+(8+(z+n)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hWMap
    rw [hWAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hYWord,List.headD_cons,n] using hh
  have hYValue : y+1=2*w+c := by
    dsimp only [z] at hPhase6Head
    omega
  have hYCases : (y=10 ∧ v=0) ∨ (y=14 ∧ v=1) := by omega
  refine ⟨R0,W0,Y0,?_⟩
  rcases hYCases with ⟨hyTen,hvZero⟩ | ⟨hyFourteen,hvOne⟩
  · have hValues : a=0 ∧ r=11 ∧ b=0 ∧ w=5 ∧ c=1 := by omega
    have hS0 : exitCarry S.reverse 0=0 := hValues.1
    have hR0r : exitCarry R0.reverse 1=0 := hValues.2.2.1
    have hW0r : exitCarry W0.reverse 1=1 := hValues.2.2.2.2
    have hY0r : exitCarry Y0.reverse 0=0 := hYAfter.source_reverse.trans hvZero
    exact Or.inl
      ⟨by rw [hRWord,hValues.2.1],
        by rw [hWWord,hValues.2.2.2.1],
        by rw [hYWord,hyTen],hS0,hR0r,hW0r,hY0r⟩
  · have hValues : a=1 ∧ r=12 ∧ b=0 ∧ w=7 ∧ c=1 := by omega
    have hS1 : exitCarry S.reverse 0=1 := hValues.1
    have hR0r : exitCarry R0.reverse 1=0 := hValues.2.2.1
    have hW0r : exitCarry W0.reverse 1=1 := hValues.2.2.2.2
    have hY0r : exitCarry Y0.reverse 0=1 := hYAfter.source_reverse.trans hvOne
    exact Or.inr
      ⟨by rw [hRWord,hValues.2.1],
        by rw [hWWord,hValues.2.2.2.1],
        by rw [hYWord,hyFourteen],hS1,hR0r,hW0r,hY0r⟩

#print axioms phase2_thirteen_phase4_six_eight_zero_nine_heads
end B537ThirteenZeroNineHeads
end UniformCapLeftTailDynamics
