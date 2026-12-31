import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyHighSecondCut

/-! SAME earlier phase32/34/36 coupling for the residual phase37 head9.
The complete earlier record, canonical tails and literal terminal borders
are retained. No later-word or original-orbit premise is silently added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyTwoThirtySixHeadCut B581DPhaseThirtyHighSecondCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadNineEarlierCoupling

private theorem zero_pair (t r : Nat) (h : 9+2*t+r=9) :
    t=0 ∧ r=0 := by omega

private theorem reverse_zero_nonempty (L : List Nat)
    (h : exitCarry L.reverse 1=0) : L≠[] := by
  intro hNil
  have hBad : (1 : Nat)=0 := by
    simpa only [hNil,List.reverse_nil,exitCarry] using h
  exact (by decide : (1 : Nat)≠0) hBad

private theorem zero_source_decimal (j u : Nat) (hu : u≤1)
    (hZero : (j+u)/10=0) :
    j≤9 ∧ j/10=0 ∧ j%10=j ∧ (j+u)%10=j+u ∧
      j+(j+u)=2*j+u := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem middle_zero_cell
    (j u w b d : Nat)
    (hjLow : 5≤j) (hjHigh : j≤10)
    (hu : u≤1) (hw : w≤1) (hd : d≤1)
    (hSource : (j+u)/10=0)
    (hHead : (2*j+u+1)%10+(5+(2*j+u+w)/10)=b)
    (hTarget : (b+d)/10=0) :
    j≤6 ∧ b+3=2*j+u := by
  have hj : j≤9 := by omega
  have hgLow : 10≤2*j+u := by omega
  have hgHigh : 2*j+u≤18 := by omega
  have hReverse : (2*j+u+w)/10=1 := by omega
  have hMod : (2*j+u+1)%10=2*j+u-9 := by omega
  rw [hReverse,hMod] at hHead
  constructor <;> omega

private theorem high_cell_selected
    (x a v j g : Nat)
    (hxLow : 15≤x) (hxHigh : x≤17) (ha : a≤1) (hv : v≤1)
    (hg : g=(x+1)%10+(x+a)%10)
    (hHead : g%10+(3+(g+v)/10)=j) (hj : j≤6) :
    x=15 ∧ j=5+a := by
  have hFirst : (x+1)%10=x-9 := by omega
  have hSecond : (x+a)%10=x+a-10 := by omega
  have hgLow : 11≤g := by omega
  have hgHigh : g≤16 := by omega
  have hReverse : (g+v)/10=1 := by omega
  have hMod : g%10=g-10 := by omega
  rw [hReverse,hMod] at hHead
  constructor <;> omega

private theorem selected_correlation
    (j b a u d : Nat) (hJ : j=5+a) (hB : b+3=2*j+u)
    (hTarget : (b+d)/10=0) :
    2*a+u≤2 ∧ b=7+2*a+u := by
  constructor <;> omega

private theorem fifteen_image (a : Nat) (ha : a≤1) :
    (15+1)%10+(15+a)%10=11+a := by omega

private theorem selected_cells
    (a u v w : Nat) (ha : a≤1) (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (hSmall : 2*a+u≤2) :
    (11+a+v)/10=1 ∧ (11+a)/10=1 ∧
    (11+a)%10+4=5+a ∧ (11+a+v)%10=1+a+v ∧
    (10+2*a+u+w)/10=1 ∧ (10+2*a+u+1)/10=1 ∧
    (10+2*a+u+1)%10+6=7+2*a+u ∧
    (10+2*a+u+w)%10=2*a+u+w ∧
    3≤5+a ∧ 5+a≤3+9 ∧ (5+a)-3=2+a ∧
    6≤7+2*a+u ∧ 7+2*a+u≤6+9 ∧ (7+2*a+u)-6=1+2*a+u := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

structure HeadNineEarlierData (W V P Z : List Nat) : Prop where
  earlier : DPhaseThirtySixHeadData W V P Z
  head37_nine : Z.headD 0=9
  tail31_head : W.tail.headD 0=15
  tail33_reverse : exitCarry V.tail.reverse 1=0
  tail35_reverse : exitCarry P.tail.reverse 1=0
  carry31_bit : exitCarry W.tail.tail.reverse 0≤1
  carry33_bit : exitCarry V.tail.tail.reverse 1≤1
  carry_correlation :
    2*exitCarry W.tail.tail.reverse 0+exitCarry V.tail.tail.reverse 1≤2
  word31 : W=11::15::W.tail.tail
  word33 : V=7::(5+exitCarry W.tail.tail.reverse 0)::V.tail.tail
  word35 : P=11::(7+2*exitCarry W.tail.tail.reverse 0+
    exitCarry V.tail.tail.reverse 1)::P.tail.tail
  following31_bounded : bounded W.tail.tail
  following33_bounded : bounded V.tail.tail
  following35_bounded : bounded P.tail.tail
  image32_following_bounded : bounded (aligned W.tail.tail 1 0)
  image34_following_bounded : bounded (aligned V.tail.tail 0 1)
  image32_following_bit : exitCarry (aligned W.tail.tail 1 0).reverse 0≤1
  image34_following_bit : exitCarry (aligned V.tail.tail 0 1).reverse 1≤1
  map32_following : paddedScan (aligned W.tail.tail 1 0) 1 0
    (1+exitCarry W.tail.tail.reverse 0+
      exitCarry (aligned W.tail.tail 1 0).reverse 0) 8=V.tail.tail++[16]
  map34_following : paddedScan (aligned V.tail.tail 0 1) 1 1
    (2*exitCarry W.tail.tail.reverse 0+exitCarry V.tail.tail.reverse 1+
      exitCarry (aligned V.tail.tail 0 1).reverse 1) 4=P.tail.tail++[10]
  map36 : paddedScan (aligned P.tail 1 1) 0 0
    (3+exitCarry (aligned P.tail 1 1).reverse 0) 2=Z.tail++[4]
  state31_following : Terminal16State (W.tail.tail++[10]) 7
  state33_following : Terminal16State (V.tail.tail++[16,16])
    (2+exitCarry W.tail.tail.reverse 0)
  state35_following : Terminal16State (P.tail.tail++[10,13])
    (1+2*exitCarry W.tail.tail.reverse 0+exitCarry V.tail.tail.reverse 1)
  state37_tail : Terminal16State (Z.tail++[4,10]) 3
  same_length32 : W.tail.tail.length=V.tail.tail.length
  same_length34 : V.tail.tail.length=P.tail.tail.length
  nonempty31_following : W.tail.tail≠[]
  nonempty33_following : V.tail.tail≠[]
  nonempty35_following : P.tail.tail≠[]

theorem phase37_nine_requires_phase31_second_fifteen
    (W V P Z : List Nat)
    (hData : DPhaseThirtySixHeadData W V P Z)
    (hLow : 15≤W.tail.headD 0) (hHigh : W.tail.headD 0≤17)
    (hNine : Z.headD 0=9) :
    HeadNineEarlierData W V P Z := by
  let J := V.tail
  let B := P.tail
  have hZeroEquation :
      9+2*exitCarry J.reverse 1+exitCarry B.reverse 1=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hData.word37
    simpa only [List.headD_cons,hNine,J,B] using hh.symm
  obtain ⟨hJZero,hBZero⟩ :=
    zero_pair (exitCarry J.reverse 1) (exitCarry B.reverse 1) hZeroEquation
  have hJNe : J≠[] := reverse_zero_nonempty J hJZero
  have hBNe : B≠[] := reverse_zero_nonempty B hBZero
  have hJBound : bounded J := hData.tail33_bounded
  have hBBound : bounded B := hData.tail35_bounded
  have hJRange := phase32_high_tail_heads W.tail J
    hData.tail31_bounded hData.image32_tail_bounded hJNe hLow hHigh
    hData.phase32_tail_map
  obtain ⟨j,C,hJWord⟩ := List.exists_cons_of_ne_nil hJNe
  obtain ⟨b,D,hBWord⟩ := List.exists_cons_of_ne_nil hBNe
  have hjLow : 5≤j := by simpa only [hJWord,List.headD_cons] using hJRange.1
  have hjHigh : j≤10 := by simpa only [hJWord,List.headD_cons] using hJRange.2
  have hC : bounded C := fun x hx => hJBound x
    (by rw [hJWord]; exact List.mem_cons_of_mem j hx)
  have hD : bounded D := fun x hx => hBBound x
    (by rw [hBWord]; exact List.mem_cons_of_mem b hx)
  let u := exitCarry C.reverse 1
  let d := exitCarry D.reverse 1
  have hu : u≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hJQuot : (j+u)/10=0 := by
    simpa only [hJWord,List.reverse_cons,exit_append,exitCarry,u] using hJZero
  have hBQuot : (b+d)/10=0 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry,d] using hBZero
  obtain ⟨hj9,hjDiv,hjMod,hjuMod,hjSum⟩ := zero_source_decimal j u hu hJQuot
  let K := aligned C 0 1
  have hImage34 : aligned J 0 1=(2*j+u)::K := by
    rw [hJWord,aligned_cons]
    change (j%10+(j+u)%10)::aligned C (j/10) 1=(2*j+u)::K
    simpa only [hjDiv,hjMod,hjuMod,hjSum,K]
  have hK : bounded K := fun x hx => hData.image34_tail_bounded x
    (by change x∈aligned J 0 1; rw [hImage34]; exact List.mem_cons_of_mem (2*j+u) hx)
  let w := exitCarry K.reverse 1
  have hw : w≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hImage34Reverse :
      exitCarry (aligned J 0 1).reverse 1=(2*j+u+w)/10 := by
    simp only [hImage34,List.reverse_cons,exit_append,exitCarry,w]
  have hMap34 : paddedScan (aligned J 0 1) 1 1
      (5+exitCarry (aligned J 0 1).reverse 1) 4=B++[10] := by
    simpa only [hJZero,Nat.add_zero] using hData.phase34_tail_map
  have hHead34 : (2*j+u+1)%10+(5+(2*j+u+w)/10)=b := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap34
    rw [hImage34Reverse,hImage34,padded_scan_cons,hBWord] at hh
    simpa only [List.cons_append,List.headD_cons] using hh
  obtain ⟨hjSix,hbEquation⟩ :=
    middle_zero_cell j u w b d hjLow hjHigh hu hw hd hJQuot hHead34 hBQuot

  have hWNe : W.tail≠[] := by
    intro hNil
    have hBad : (15 : Nat)≤0 := by simpa only [hNil,List.headD_nil] using hLow
    exact (by decide : ¬((15 : Nat)≤0)) hBad
  obtain ⟨x,A,hAWord⟩ := List.exists_cons_of_ne_nil hWNe
  have hxLow : 15≤x := by simpa only [hAWord,List.headD_cons] using hLow
  have hxHigh : x≤17 := by simpa only [hAWord,List.headD_cons] using hHigh
  have hA : bounded A := fun y hy => hData.tail31_bounded y
    (by rw [hAWord]; exact List.mem_cons_of_mem x hy)
  let a := exitCarry A.reverse 0
  have ha : a≤1 := exit_bound A.reverse 0 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  let g := (x+1)%10+(x+a)%10
  let G := aligned A ((x+1)/10) 0
  have hImage32 : aligned W.tail 1 0=g::G := by
    simp only [hAWord,aligned_cons,g,G,a]
  have hG : bounded G := fun y hy => hData.image32_tail_bounded y
    (by rw [hImage32]; exact List.mem_cons_of_mem g hy)
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hImage32Reverse :
      exitCarry (aligned W.tail 1 0).reverse 0=(g+v)/10 := by
    simp only [hImage32,List.reverse_cons,exit_append,exitCarry,v]
  have hHead32 : g%10+(3+(g+v)/10)=j := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hData.phase32_tail_map
    rw [hImage32Reverse,hImage32,padded_scan_cons,hJWord] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero] using hh
  obtain ⟨hxFifteen,hjValue⟩ :=
    high_cell_selected x a v j g hxLow hxHigh ha hv rfl hHead32 hjSix
  subst x
  obtain ⟨hSmall,hbValue⟩ :=
    selected_correlation j b a u d hjValue hbEquation hBQuot
  have hGExact : G=aligned A 1 0 := by rfl
  have hgValue : g=11+a := fifteen_image a ha
  have hJSelected : J=(5+a)::C := by simpa only [hjValue] using hJWord
  have hBSelected : B=(7+2*a+u)::D := by simpa only [hbValue] using hBWord
  have hImage32Selected : aligned W.tail 1 0=(11+a)::G := by
    simpa only [hgValue] using hImage32
  have hImage34Selected : aligned J 0 1=(10+2*a+u)::K := by
    simpa only [hjValue,Nat.mul_add,Nat.reduceMul] using hImage34
  obtain ⟨h32R,h32F,h32H,h32P,h34R,h34F,h34H,h34P,
    hClo,hChi,hCsub,hDlo,hDhi,hDsub⟩ := selected_cells a u v w ha hu hv hw hSmall
  have hMap32Following : paddedScan G 1 0 (1+a+v) 8=C++[16] := by
    have hh := congrArg List.tail hData.phase32_tail_map
    rw [hImage32Selected,padded_scan_cons,hJSelected] at hh
    change paddedScan G ((11+a)/10) 0 ((11+a+v)%10) 8=C++[16] at hh
    simpa only [h32F,h32P] using hh
  have hMap34Following : paddedScan K 1 1 (2*a+u+w) 4=D++[10] := by
    have hh := congrArg List.tail hMap34
    rw [hImage34Selected,padded_scan_cons,hBSelected] at hh
    change paddedScan K ((10+2*a+u+1)/10) 1 ((10+2*a+u+w)%10) 4=D++[10] at hh
    simpa only [h34F,h34P] using hh
  have hAState : Terminal16State (A++[10]) 7 := by
    have hh : Terminal16State (15::(A++[10])) 8 := by
      simpa only [hAWord,List.cons_append] using hData.tail31_state
    exact terminal16_normal_step (A++[10]) 8 15 hh (by decide) (by decide)
  have hCState : Terminal16State (C++[16,16]) (2+a) := by
    have hh : Terminal16State ((5+a)::(C++[16,16])) 3 := by
      simpa only [hJSelected,List.cons_append] using hData.tail33_state
    have hn := terminal16_normal_step (C++[16,16]) 3 (5+a) hh hClo hChi
    simpa only [hCsub] using hn
  have hDState : Terminal16State (D++[10,13]) (1+2*a+u) := by
    have hh : Terminal16State ((7+2*a+u)::(D++[10,13])) 6 := by
      simpa only [hBSelected,hJZero,Nat.add_zero,List.cons_append]
        using hData.tail35_state
    have hn := terminal16_normal_step (D++[10,13]) 6 (7+2*a+u) hh hDlo hDhi
    simpa only [hDsub] using hn

  have hLength32 : A.length=C.length := by
    have hh := congrArg List.length hMap32Following
    rw [padded_scan_length,hGExact,aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    exact Nat.add_right_cancel hh
  have hLength34 : C.length=D.length := by
    have hh := congrArg List.length hMap34Following
    rw [padded_scan_length] at hh
    change (aligned C 0 1).length+1=(D++[10]).length at hh
    rw [aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    exact Nat.add_right_cancel hh
  have hANe : A≠[] := by
    intro hNil
    have hh : Terminal16State [10] 7 := by simpa only [hNil,List.nil_append] using hAState
    have hn : Terminal16State [] 3 :=
      terminal16_normal_step [] 7 10 hh (by decide) (by decide)
    have hBad : (16 : Nat)≤13 := (terminal16_head_bounds [] 3 hn).2
    exact (by decide : ¬((16 : Nat)≤13)) hBad
  have hCNe : C≠[] := by
    intro hNil
    have hZero : A.length=0 := by simpa only [hNil,List.length_nil] using hLength32
    exact hANe (List.length_eq_zero.mp hZero)
  have hDNe : D≠[] := by
    intro hNil
    have hZero : C.length=0 := by simpa only [hNil,List.length_nil] using hLength34
    exact hCNe (List.length_eq_zero.mp hZero)
  have hACanonical : A=W.tail.tail := (congrArg List.tail hAWord).symm
  have hCCanonical : C=V.tail.tail := (congrArg List.tail hJWord).symm
  have hDCanonical : D=P.tail.tail := (congrArg List.tail hBWord).symm
  have hWord31 : W=11::15::A := hData.word31.trans (congrArg (fun L : List Nat => 11::L) hAWord)
  have hWord33 : V=7::(5+a)::C := hData.word33.trans (congrArg (fun L : List Nat => 7::L) hJSelected)
  have hPFirst : P=11::B := by
    simpa only [hJZero,Nat.add_zero] using hData.word35
  have hWord35 : P=11::(7+2*a+u)::D := hPFirst.trans (congrArg (fun L : List Nat => 11::L) hBSelected)
  exact
    { earlier := hData
      head37_nine := hNine
      tail31_head := by simpa only [hAWord,List.headD_cons]
      tail33_reverse := hJZero
      tail35_reverse := hBZero
      carry31_bit := by simpa only [a,hACanonical] using ha
      carry33_bit := by simpa only [u,hCCanonical] using hu
      carry_correlation := by simpa only [a,u,hACanonical,hCCanonical] using hSmall
      word31 := by simpa only [hACanonical] using hWord31
      word33 := by simpa only [a,hACanonical,hCCanonical] using hWord33
      word35 := by simpa only [a,u,hACanonical,hCCanonical,hDCanonical] using hWord35
      following31_bounded := by simpa only [hACanonical] using hA
      following33_bounded := by simpa only [hCCanonical] using hC
      following35_bounded := by simpa only [hDCanonical] using hD
      image32_following_bounded := by simpa only [hGExact,hACanonical] using hG
      image34_following_bounded := by simpa only [K,hCCanonical] using hK
      image32_following_bit := by simpa only [v,hGExact,hACanonical] using hv
      image34_following_bit := by simpa only [w,K,hCCanonical] using hw
      map32_following := by simpa only [a,v,hGExact,hACanonical,hCCanonical] using hMap32Following
      map34_following := by simpa only [a,u,w,K,hACanonical,hCCanonical,hDCanonical] using hMap34Following
      map36 := by simpa only [hJZero,hBZero,Nat.mul_zero,Nat.add_zero] using hData.phase36_tail_map
      state31_following := by simpa only [hACanonical] using hAState
      state33_following := by simpa only [a,hACanonical,hCCanonical] using hCState
      state35_following := by simpa only [a,u,hACanonical,hCCanonical,hDCanonical] using hDState
      state37_tail := by simpa only [hJZero,hBZero,Nat.mul_zero,Nat.add_zero] using hData.tail37_state
      same_length32 := by simpa only [hACanonical,hCCanonical] using hLength32
      same_length34 := by simpa only [hCCanonical,hDCanonical] using hLength34
      nonempty31_following := by simpa only [hACanonical] using hANe
      nonempty33_following := by simpa only [hCCanonical] using hCNe
      nonempty35_following := by simpa only [hDCanonical] using hDNe }

end B581DHeadNineEarlierCoupling
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadNineEarlierCoupling.phase37_nine_requires_phase31_second_fifteen
