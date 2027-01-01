import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction

/-! The SAME head17 record with C53 head11 determines its actual
phase51 source head6 and the complete phase49 fourth-cell alternatives.
The full phase50/52 residual maps, original states and both actual
image carries remain attached to the same words. No K3 premise is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyThreeSeventeenPhase49Twelve PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenMiddlePortObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenElevenEarlierResiduals

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil =>
    have hz : (0:Nat)=n := hh
    omega
  | cons w T =>
    have hw : w=n := hh
    simpa only [List.tail_cons] using congrArg (fun a : Nat => a::T) hw

private theorem eleven_scalar (x u q : Nat)
    (hx4 : 4≤x) (hx9 : x≤9) (hu : u≤1) (hq : q≤1)
    (hPort : (x+u)/10=0)
    (hHead : ((x+1)%10+(x+u)%10)%10+7+
      ((x+1)%10+(x+u)%10+q)/10=11) :
    x=6 ∧ u=0 := by
  have hxCases : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases huCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead
  all_goals (first | decide | omega)

private theorem six_scalar (s u q : Nat)
    (hs9 : 9≤s) (hs18 : s≤18) (hu : u≤1) (hq : q≤1)
    (hPort : (s+u)/10=1)
    (hHead : ((s+1)%10+(s+u)%10)%10+5+
      ((s+1)%10+(s+u)%10+q)/10=6) :
    (s=10 ∧ u=0) ∨ (s=14 ∧ u=1) := by
  have hsCases : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨
      s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hsCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases huCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead
  all_goals (first | decide | omega)

private theorem phase52_eleven_peel
    (Q : Nat → List Nat) (C X : List Nat)
    (h : SeventeenPhase51PrefixData Q C X)
    (hEleven : C.headD 0=11) :
    X=6::X.tail ∧ bounded X.tail ∧ bounded (aligned X.tail 0 1) ∧
    exitCarry X.tail.reverse 1=0 ∧ exitCarry X.tail 0=1 ∧
    Terminal16State (X.tail++[16,16]) 1 ∧
    paddedScan (aligned X.tail 0 1) 1 1
      (3+exitCarry (aligned X.tail 0 1).reverse 1) 4=C.tail++[10] := by
  obtain ⟨x,V,hX⟩ := List.exists_cons_of_ne_nil h.nonempty51
  have hV : bounded V := fun y hy =>
    h.bounded51 y (by rw [hX]; exact List.mem_cons_of_mem x hy)
  let u := exitCarry V.reverse 1
  have hu : u≤1 := reverse_bit V 1 hV (by decide)
  have hPort : (x+u)/10=0 := by
    simpa only [hX,List.reverse_cons,exit_append,exitCarry,u] using h.reverse51
  have hx4 : 4≤x := by
    have hh := (terminal16_head_bounds (X++[16,16]) 5 h.state51).1
    simp only [hX,List.cons_append,List.headD_cons,Nat.reduceSub] at hh
    omega
  have hx9 : x≤9 := by omega
  let g := (x+1)%10+(x+u)%10
  let I := aligned V ((x+1)/10) 1
  have hImage : aligned X 1 1=g::I := by
    rw [hX]
    exact aligned_cons x V 1 1
  have hI : bounded I := fun y hy =>
    h.image52_bounded y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 1
  have hq : q≤1 := reverse_bit I 1 hI (by decide)
  have hWhole : exitCarry (aligned X 1 1).reverse 1=(g+q)/10 := by
    rw [hImage,List.reverse_cons,exit_append]
    rfl
  have hC := positive_head_word C 11 (by decide) hEleven
  have hHead : g%10+7+(g+q)/10=11 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h.residual52
    rw [hWhole,hImage,padded_scan_cons,hC] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hScalar : x=6 ∧ u=0 := eleven_scalar x u q hx4 hx9 hu hq hPort hHead
  have hX6 : X=6::V := by simpa only [hScalar.1] using hX
  have hXV : X.tail=V := by rw [hX6]; rfl
  have hVReverse : exitCarry V.reverse 1=0 := hScalar.2
  have hImage13 : aligned X 1 1=13::aligned V 0 1 := by
    rw [hX6]
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      aligned_cons 6 V 1 1
  have hVI : bounded (aligned V 0 1) := fun y hy =>
    h.image52_bounded y (by rw [hImage13]; exact List.mem_cons_of_mem 13 hy)
  have hVIbit := reverse_bit (aligned V 0 1) 1 hVI (by decide)
  have hWholeOne : exitCarry (aligned X 1 1).reverse 1=1 := by
    rw [hImage13,List.reverse_cons,exit_append]
    change (13+exitCarry (aligned V 0 1).reverse 1)/10=1
    omega
  have hMod : (13+exitCarry (aligned V 0 1).reverse 1)%10=
      3+exitCarry (aligned V 0 1).reverse 1 := by
    have hb : exitCarry (aligned V 0 1).reverse 1=0 ∨
        exitCarry (aligned V 0 1).reverse 1=1 := by omega
    rcases hb with hz|ho
    · simp only [hz,Nat.reduceAdd,Nat.reduceMod]
    · simp only [ho,Nat.reduceAdd,Nat.reduceMod]
  have hRest : paddedScan (aligned V 0 1) 1 1
      (3+exitCarry (aligned V 0 1).reverse 1) 4=C.tail++[10] := by
    have hh := h.residual52
    rw [hWholeOne,hImage13,padded_scan_cons,hC,List.cons_append] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,hMod] using (List.cons.inj hh).2
  have hStateV : Terminal16State (V++[16,16]) 1 := by
    have hs : Terminal16State (6::(V++[16,16])) 5 := by
      simpa only [hX6,List.cons_append] using h.state51
    exact terminal16_normal_step (V++[16,16]) 5 6 hs (by decide) (by decide)
  have hForwardV : exitCarry V 0=1 := by
    simpa only [hX6,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h.forward51
  simpa only [hXV] using
    And.intro hX6 (And.intro hV (And.intro hVI
      (And.intro hVReverse (And.intro hForwardV (And.intro hStateV hRest)))))

private theorem phase49_twelve_complete
    (Q : Nat → List Nat) (C X : List Nat)
    (h : SeventeenPhase49EightData Q C X) :
    ∃ S : List Nat, Q 49=7::8::12::S ∧ S=(Q 49).drop 3 ∧
      bounded S ∧ bounded (aligned S 1 0) ∧
      exitCarry S.reverse 0=1 ∧ Terminal16State (S++[4,10]) 9 ∧
      paddedScan (aligned S 1 0) 0 0
        (5+exitCarry (aligned S 1 0).reverse 0) 8=X++[16] := by
  obtain ⟨S,h49⟩ := phase49_twelve_from_complete_prefix Q C X h
  have hS : bounded S := fun y hy => h.phase48.bounded49 y
    (by rw [h49]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 8 (List.mem_cons_of_mem 12 hy)))
  let s := exitCarry S.reverse 0
  have hs : s≤1 := reverse_bit S 0 hS (by decide)
  have hTwelve : exitCarry (12::S).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+s)/10=1
    omega
  have hEight : exitCarry (8::12::S).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hTwelve,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImage12 : aligned (12::S) 0 0=(4+s)::aligned S 1 0 := by
    have hh := aligned_cons 12 S 0 0
    change aligned (12::S) 0 0=(12%10+(12+s)%10)::aligned S (12/10) 0 at hh
    have hCoeff : 12%10+(12+s)%10=4+s := by
      have hb : s=0 ∨ s=1 := by omega
      rcases hb with hz|ho
      · simp only [hz,Nat.reduceAdd,Nat.reduceMod]
      · simp only [ho,Nat.reduceAdd,Nat.reduceMod]
    simpa only [hCoeff,Nat.reduceDiv] using hh
  have hImage8 : aligned (8::12::S) 0 0=17::(4+s)::aligned S 1 0 := by
    simpa only [hTwelve,hImage12,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using aligned_cons 8 (12::S) 0 0
  have he49 := h.earlier.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at he49
  have hAligned := (phase49_four_aligned (Q 49) (Q 50) he49).2.2
  have h50 : Q 50=15::17::(4+s)::aligned S 1 0 := by
    rw [h49] at hAligned
    exact hAligned.trans (by
      simpa only [hEight,hImage8,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 7 (8::12::S) 1 0)
  have he50 := h.earlier.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at he50
  have hI : bounded (aligned S 1 0) := fun y hy => he50.1 y
    (List.mem_append_left _ (by rw [h50]; exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 17 (List.mem_cons_of_mem (4+s) hy))))
  have hq := reverse_bit (aligned S 1 0) 0 hI (by decide)
  have hSmall : exitCarry ((4+s)::aligned S 1 0).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (4+s+exitCarry (aligned S 1 0).reverse 0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hLarge : exitCarry (17::(4+s)::aligned S 1 0).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hSmall,
      Nat.reduceAdd,Nat.reduceDiv]
  have hWhole : paddedScan (17::(4+s)::aligned S 1 0) 1 0 6 8=
      (14::13::X)++[16] := by
    have hh := h.earlier.residual50
    change paddedScan (Q 50).tail 1 0
      ((15+exitCarry (Q 50).tail.reverse 0)%10) 8=(14::13::X)++[16] at hh
    simpa only [h50,List.tail_cons,hLarge,Nat.reduceAdd,Nat.reduceMod] using hh
  have hMiddle : paddedScan ((4+s)::aligned S 1 0) 1 0 7 8=
      (13::X)++[16] := by
    have hh := hWhole
    rw [padded_scan_cons,hSmall] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using (List.cons.inj hh).2
  have hLowMod : (4+s+1)%10=5+s := by
    rw [Nat.mod_eq_of_lt (show 4+s+1<10 by omega)]
    omega
  have hSOne : s=1 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMiddle
    rw [padded_scan_cons] at hh
    simp only [List.cons_append,List.headD_cons,hLowMod] at hh
    omega
  have hMod : (5+exitCarry (aligned S 1 0).reverse 0)%10=
      5+exitCarry (aligned S 1 0).reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hRest : paddedScan (aligned S 1 0) 0 0
      (5+exitCarry (aligned S 1 0).reverse 0) 8=X++[16] := by
    have hh := hMiddle
    rw [hSOne] at hh
    simp only [Nat.reduceAdd] at hh
    rw [padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using (List.cons.inj hh).2
  have hState2 : Terminal16State (7::(8::12::S)++[4,10]) 2 := by
    simpa only [h49,List.cons_append] using h.phase48.state49
  have hState5 : Terminal16State ((8::12::S)++[4,10]) 5 :=
    terminal16_normal_step ((8::12::S)++[4,10]) 2 7 hState2 (by decide) (by decide)
  have hState3 : Terminal16State ((12::S)++[4,10]) 3 :=
    terminal16_normal_step ((12::S)++[4,10]) 5 8
      (by simpa only [List.cons_append] using hState5) (by decide) (by decide)
  have hState9 : Terminal16State (S++[4,10]) 9 :=
    terminal16_normal_step (S++[4,10]) 3 12
      (by simpa only [List.cons_append] using hState3) (by decide) (by decide)
  have hCanonical : S=(Q 49).drop 3 := by
    simp only [h49,List.drop_succ_cons,List.drop_zero]
  exact ⟨S,h49,hCanonical,hS,hI,hSOne,hState9,hRest⟩

private theorem phase50_six_peel
    (S X : List Nat)
    (hS : bounded S) (hI : bounded (aligned S 1 0))
    (hReverse : exitCarry S.reverse 0=1)
    (hState : Terminal16State (S++[4,10]) 9)
    (hX : X=6::X.tail)
    (hMap : paddedScan (aligned S 1 0) 0 0
      (5+exitCarry (aligned S 1 0).reverse 0) 8=X++[16]) :
    bounded S.tail ∧ bounded (aligned S.tail 1 0) ∧
      ((S=10::S.tail ∧ exitCarry S.tail.reverse 0=0 ∧
        Terminal16State (S.tail++[4,10]) 1 ∧
        paddedScan (aligned S.tail 1 0) 0 0
          (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16]) ∨
       (S=14::S.tail ∧ exitCarry S.tail.reverse 0=1 ∧
        Terminal16State (S.tail++[4,10]) 5 ∧
        paddedScan (aligned S.tail 1 0) 1 0
          (exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16])) := by
  have hSne : S≠[] := by
    intro hz
    have hh : (0:Nat)=1 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨s,T,hSWord⟩ := List.exists_cons_of_ne_nil hSne
  have hT : bounded T := fun y hy =>
    hS y (by rw [hSWord]; exact List.mem_cons_of_mem s hy)
  have hs18 : s≤18 := hS s (by rw [hSWord]; exact List.mem_cons_self)
  let u := exitCarry T.reverse 0
  have hu : u≤1 := reverse_bit T 0 hT (by decide)
  have hPort : (s+u)/10=1 := by
    simpa only [hSWord,List.reverse_cons,exit_append,exitCarry,u] using hReverse
  have hs9 : 9≤s := by omega
  let g := (s+1)%10+(s+u)%10
  let I := aligned T ((s+1)/10) 0
  have hImage : aligned S 1 0=g::I := by
    rw [hSWord]
    exact aligned_cons s T 1 0
  have hIB : bounded I := fun y hy =>
    hI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry I.reverse 0
  have hq : q≤1 := reverse_bit I 0 hIB (by decide)
  have hWhole : exitCarry (aligned S 1 0).reverse 0=(g+q)/10 := by
    rw [hImage,List.reverse_cons,exit_append]
    rfl
  have hHead : g%10+5+(g+q)/10=6 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hWhole,hImage,padded_scan_cons,hX] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hRows := six_scalar s u q hs9 hs18 hu hq hPort hHead
  have hST : S.tail=T := by rw [hSWord]; rfl
  rcases hRows with ⟨hs,hu0⟩|⟨hs,hu1⟩
  · have hWord : S=10::T := by simpa only [hs] using hSWord
    have hR : exitCarry T.reverse 0=0 := hu0
    have hImageOne : aligned S 1 0=1::aligned T 1 0 := by
      rw [hWord]
      simpa only [hR,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 10 T 1 0
    have hTI0 : bounded (aligned T 1 0) := fun y hy =>
      hI y (by rw [hImageOne]; exact List.mem_cons_of_mem 1 hy)
    have hTIbit := reverse_bit (aligned T 1 0) 0 hTI0 (by decide)
    have hWholeZero : exitCarry (aligned S 1 0).reverse 0=0 := by
      rw [hImageOne,List.reverse_cons,exit_append]
      change (1+exitCarry (aligned T 1 0).reverse 0)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hMod : (1+exitCarry (aligned T 1 0).reverse 0)%10=
        1+exitCarry (aligned T 1 0).reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    have hRest0 : paddedScan (aligned T 1 0) 0 0
        (1+exitCarry (aligned T 1 0).reverse 0) 8=X.tail++[16] := by
      have hh := hMap
      rw [hWholeZero,hImageOne,padded_scan_cons,hX,List.cons_append] at hh
      simpa only [Nat.add_zero,Nat.reduceDiv,hMod] using (List.cons.inj hh).2
    have hStateT : Terminal16State (T++[4,10]) 1 :=
      terminal16_normal_step (T++[4,10]) 9 10
        (by simpa only [hWord,List.cons_append] using hState) (by decide) (by decide)
    have hRow : S=10::S.tail ∧ exitCarry S.tail.reverse 0=0 ∧
        Terminal16State (S.tail++[4,10]) 1 ∧
        paddedScan (aligned S.tail 1 0) 0 0
          (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16] := by
      simpa only [hST] using And.intro hWord (And.intro hR (And.intro hStateT hRest0))
    exact ⟨by simpa only [hST] using hT,
      by simpa only [hST] using hTI0,Or.inl hRow⟩
  · have hWord : S=14::T := by simpa only [hs] using hSWord
    have hR : exitCarry T.reverse 0=1 := hu1
    have hImageTen : aligned S 1 0=10::aligned T 1 0 := by
      rw [hWord]
      simpa only [hR,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 14 T 1 0
    have hTI0 : bounded (aligned T 1 0) := fun y hy =>
      hI y (by rw [hImageTen]; exact List.mem_cons_of_mem 10 hy)
    have hTIbit := reverse_bit (aligned T 1 0) 0 hTI0 (by decide)
    have hWholeOne : exitCarry (aligned S 1 0).reverse 0=1 := by
      rw [hImageTen,List.reverse_cons,exit_append]
      change (10+exitCarry (aligned T 1 0).reverse 0)/10=1
      omega
    have hMod : (10+exitCarry (aligned T 1 0).reverse 0)%10=
        exitCarry (aligned T 1 0).reverse 0 := by
      have hb : exitCarry (aligned T 1 0).reverse 0=0 ∨
          exitCarry (aligned T 1 0).reverse 0=1 := by omega
      rcases hb with hz|ho
      · simp only [hz,Nat.reduceAdd,Nat.reduceMod]
      · simp only [ho,Nat.reduceAdd,Nat.reduceMod]
    have hRest1 : paddedScan (aligned T 1 0) 1 0
        (exitCarry (aligned T 1 0).reverse 0) 8=X.tail++[16] := by
      have hh := hMap
      rw [hWholeOne,hImageTen,padded_scan_cons,hX,List.cons_append] at hh
      simpa only [Nat.add_zero,Nat.reduceDiv,hMod] using (List.cons.inj hh).2
    have hStateT : Terminal16State (T++[4,10]) 5 :=
      terminal16_normal_step (T++[4,10]) 9 14
        (by simpa only [hWord,List.cons_append] using hState) (by decide) (by decide)
    have hRow : S=14::S.tail ∧ exitCarry S.tail.reverse 0=1 ∧
        Terminal16State (S.tail++[4,10]) 5 ∧
        paddedScan (aligned S.tail 1 0) 1 0
          (exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16] := by
      simpa only [hST] using And.intro hWord (And.intro hR (And.intro hStateT hRest1))
    exact ⟨by simpa only [hST] using hT,
      by simpa only [hST] using hTI0,Or.inr hRow⟩

structure SeventeenElevenEarlierData
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat) : Prop where
  earlier : SeventeenMiddlePortData Q C D E F K R A B
  phase49 : SeventeenPhase49EightData Q C X
  word53_tail : C=11::C.tail
  reverse53_following : exitCarry C.tail.reverse 1=1
  word51_tail : X=6::X.tail
  bounded51_following : bounded X.tail
  image52_following_bounded : bounded (aligned X.tail 0 1)
  reverse51_following : exitCarry X.tail.reverse 1=0
  forward51_following : exitCarry X.tail 0=1
  nonempty51_following : X.tail≠[]
  state51_following : Terminal16State (X.tail++[16,16]) 1
  residual52 : paddedScan (aligned X.tail 0 1) 1 1
    (3+exitCarry (aligned X.tail 0 1).reverse 1) 4=C.tail++[10]
  word49 : Q 49=7::8::12::S
  canonical49 : S=(Q 49).drop 3
  bounded49 : bounded S
  image50_bounded : bounded (aligned S 1 0)
  reverse49 : exitCarry S.reverse 0=1
  state49 : Terminal16State (S++[4,10]) 9
  residual50 : paddedScan (aligned S 1 0) 0 0
    (5+exitCarry (aligned S 1 0).reverse 0) 8=X++[16]
  bounded49_following : bounded S.tail
  image50_following_bounded : bounded (aligned S.tail 1 0)
  rows50 :
    (S=10::S.tail ∧ exitCarry S.tail.reverse 0=0 ∧
      Terminal16State (S.tail++[4,10]) 1 ∧
      paddedScan (aligned S.tail 1 0) 0 0
        (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16]) ∨
    (S=14::S.tail ∧ exitCarry S.tail.reverse 0=1 ∧
      Terminal16State (S.tail++[4,10]) 5 ∧
      paddedScan (aligned S.tail 1 0) 1 0
        (exitCarry (aligned S.tail 1 0).reverse 0) 8=X.tail++[16])

theorem phase53_head17_eleven_complete_earlier_residuals
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEleven : C.headD 0=11) :
    ∃ X S : List Nat, SeventeenElevenEarlierData Q C D E F K R A B X S := by
  have hMiddle := phase53_head17_middle_extreme_rows_excluded Q C D E F K R A B h
  obtain ⟨X,hPrefix⟩ := phase53_seventeen_phase51_complete_prefix Q C
    h.earlier.earlier.returning h.earlier.earlier.sixty h.earlier.earlier.word53
  have hLeft := phase51_prefix_forces_phase49_eight Q C X hPrefix
  obtain ⟨hX,hV,hVI,hVr,hVf,hVs,h52⟩ := phase52_eleven_peel Q C X hPrefix hEleven
  obtain ⟨S,h49,hCanonical,hS,hI,hSr,hState,h50⟩ := phase49_twelve_complete Q C X hLeft
  obtain ⟨hT,hTI,hRows⟩ := phase50_six_peel S X hS hI hSr hState hX h50
  have hVne : X.tail≠[] := by
    intro hz
    have hh : (0:Nat)=1 := by simpa only [hz,exitCarry] using hVf
    omega
  exact ⟨X,S,
    { earlier := hMiddle
      phase49 := hLeft
      word53_tail := positive_head_word C 11 (by decide) hEleven
      reverse53_following := hMiddle.source53_eleven_tail_one hEleven
      word51_tail := hX
      bounded51_following := hV
      image52_following_bounded := hVI
      reverse51_following := hVr
      forward51_following := hVf
      nonempty51_following := hVne
      state51_following := hVs
      residual52 := h52
      word49 := h49
      canonical49 := hCanonical
      bounded49 := hS
      image50_bounded := hI
      reverse49 := hSr
      state49 := hState
      residual50 := h50
      bounded49_following := hT
      image50_following_bounded := hTI
      rows50 := hRows }⟩

#print axioms phase53_head17_eleven_complete_earlier_residuals
end PhaseFiftyThreeSeventeenElevenEarlierResiduals
end UniformCapLeftTailDynamics
