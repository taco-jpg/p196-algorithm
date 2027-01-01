import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix

/-! The SAME head17 trace constrains its earlier phase51 source.
The actual reverse outlet of D55, together with the complete54 map,
forces C53 to start at least11. The retained state5 and complete52 map
then exclude phase51 tail heads4 and5. Both complete input records,
their canonical words, literal terminal suffixes and all maps remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseFiftyThreeSeventeenEarlierPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenEarlierHeadBounds

private theorem phase54_lower_scalar (c u v : Nat)
    (hu : u≤1) (hv : v≤1) (hPort : (c+u)/10=1)
    (hHead : 9≤(((c+1)%10+(c+u)%10)+1)%10+5+
      (((c+1)%10+(c+u)%10)+v)/10) : 11≤c := by
  have hcNine : 9≤c := by omega
  by_cases hGood : 11≤c
  · exact hGood
  · have hCases : c=9 ∨ c=10 := by omega
    rcases hCases with rfl | rfl
    · have huOne : u=1 := by omega
      have hvQuot : v/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [huOne,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hvQuot] at hHead
      omega
    · have hMod : (10+u)%10=u := by
        rw [Nat.mod_eq_sub_mod (show 10≤10+u by omega),
          Nat.mod_eq_of_lt (show 10+u-10<10 by omega)]
        omega
      have hg : (10+1)%10+(10+u)%10=1+u := by
        simp only [Nat.reduceAdd,Nat.reduceMod,hMod]
      have hRem : (1+u+1)%10=1+u+1 := Nat.mod_eq_of_lt (by omega)
      have hQuot : (1+u+v)/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [hg,hRem,hQuot] at hHead
      omega

theorem phase53_head17_source_lower
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    11≤C.headD 0 := by
  have hCne : C≠[] := by
    intro hz
    have hEmpty : aligned C 1 1=[] := by
      simpa only [hz] using (rfl : aligned ([] : List Nat) 1 1=[])
    have hm := h.earlier.residual54
    rw [hEmpty] at hm
    change [8]=D at hm
    have hd : exitCarry D.reverse 0=1 := h.earlier.first_port.symm
    rw [← hm] at hd
    change (0 : Nat)=1 at hd
    omega
  have hDne : D≠[] := by
    intro hz
    have hd : exitCarry D.reverse 0=1 := h.earlier.first_port.symm
    simp only [hz,List.reverse_nil,exitCarry] at hd
    omega
  obtain ⟨c,T,hCW⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨d,V,hDW⟩ := List.exists_cons_of_ne_nil hDne
  have hT : bounded T := fun x hx => h.earlier.earlier.bounded_tail x
    (by rw [hCW]; exact List.mem_cons_of_mem c hx)
  have hV : bounded V := fun x hx => h.earlier.first_bounded x
    (by rw [hDW]; exact List.mem_cons_of_mem d hx)
  let u := exitCarry T.reverse 1
  let w := exitCarry V.reverse 0
  have hu : u≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hw : w≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hCPort : (c+u)/10=1 := by
    simpa only [hCW,List.reverse_cons,exit_append,exitCarry,u] using
      h.earlier.earlier.reverse_tail
  have hDPort : (d+w)/10=1 := by
    simpa only [hDW,List.reverse_cons,exit_append,exitCarry,w] using
      h.earlier.first_port.symm
  have hdLower : 9≤d := by omega
  let g := (c+1)%10+(c+u)%10
  let I := aligned T ((c+1)/10) 1
  have hImage : aligned C 1 1=g::I := by
    simpa only [hCW,g,I,u] using aligned_cons c T 1 1
  have hI : bounded I := fun x hx => h.earlier.image54_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hImageExit : exitCarry (aligned C 1 1).reverse 0=(g+v)/10 := by
    simp only [hImage,List.reverse_cons,exit_append,exitCarry,v]
  have hHead : d=(g+1)%10+5+(g+v)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.earlier.residual54
    rw [hImageExit,hImage,padded_scan_cons] at hh
    simp only [hDW,List.headD_cons] at hh
    omega
  have hScalar : 11≤c := phase54_lower_scalar c u v hu hv hCPort
    (by change 9≤(g+1)%10+5+(g+v)/10; omega)
  simpa only [hCW,List.headD_cons] using hScalar

private theorem phase52_small_scalar (x u v : Nat)
    (hu : u≤1) (hv : v≤1) (hSmall : x=4 ∨ x=5)
    (hDeficit : x=4 → u=1) :
    ((x+1)%10+(x+u)%10)%10+7+
      (((x+1)%10+(x+u)%10)+v)/10≤10 := by
  rcases hSmall with rfl | rfl
  · have huOne : u=1 := hDeficit rfl
    have hQuot : (10+v)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simpa only [huOne,Nat.reduceAdd,Nat.reduceMod,hQuot] using (by decide : 8≤10)
  · have hMod : (5+u)%10=5+u := Nat.mod_eq_of_lt (by omega)
    have hg : (5+1)%10+(5+u)%10=11+u := by
      simp only [Nat.reduceAdd,Nat.reduceMod,hMod]
      omega
    have hRem : (11+u)%10=1+u := by
      rw [Nat.mod_eq_sub_mod (show 10≤11+u by omega),
        Nat.mod_eq_of_lt (show 11+u-10<10 by omega)]
      omega
    have hQuot : (11+u+v)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hg,hRem,hQuot]
    omega

structure SeventeenEarlierHeadBoundsData
    (Q : Nat → List Nat) (C D E F K R A B X : List Nat) : Prop where
  later : SeventeenHeadSeventeenData Q C D E F K R A B
  earlier : SeventeenPhase51PrefixData Q C X
  source53_nonempty : C≠[]
  source53_lower : 11≤C.headD 0
  source51_lower : 6≤X.headD 0
  source51_upper : X.headD 0≤9

theorem phase53_head17_earlier_prefix_bounds
    (Q : Nat → List Nat) (C D E F K R A B X : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEarlier : SeventeenPhase51PrefixData Q C X) :
    SeventeenEarlierHeadBoundsData Q C D E F K R A B X := by
  have hCHead := phase53_head17_source_lower Q C D E F K R A B h
  have hCne : C≠[] := by
    intro hz
    simp only [hz,List.headD_nil] at hCHead
    omega
  obtain ⟨c,U,hCW⟩ := List.exists_cons_of_ne_nil hCne
  obtain ⟨x,T,hXW⟩ := List.exists_cons_of_ne_nil hEarlier.nonempty51
  have hT : bounded T := fun y hy => hEarlier.bounded51 y
    (by rw [hXW]; exact List.mem_cons_of_mem x hy)
  let u := exitCarry T.reverse 1
  have hu : u≤1 := exit_bound T.reverse 1 (by decide)
    (fun y hy => hT y (List.mem_reverse.mp hy))
  have hXPort : (x+u)/10=0 := by
    simpa only [hXW,List.reverse_cons,exit_append,exitCarry,u] using hEarlier.reverse51
  have hxUpper : x≤9 := by omega
  have hxLower : 4≤x := by
    have hh := (terminal16_head_bounds (X++[16,16]) 5 hEarlier.state51).1
    simp only [hXW,List.cons_append,List.headD_cons] at hh
    omega
  have hDeficit : x=4 → u=1 := by
    intro hx
    by_cases huZero : u=0
    · have hState : Terminal16State ((5-1)::(T++[16,16])) 5 := by
        simpa only [hXW,hx,List.cons_append,Nat.reduceSub] using hEarlier.state51
      have hMarker : exitCarry ([16,16] : List Nat).reverse 1=1 := rfl
      have hZero : exitCarry (T++[16,16]).reverse 1=0 := by
        simpa only [List.reverse_append,exit_append,hMarker,u] using huZero
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible (T++[16,16]) 5
          (by decide) hState hZero)
    · omega
  let g := (x+1)%10+(x+u)%10
  let I := aligned T ((x+1)/10) 1
  have hImage : aligned X 1 1=g::I := by
    simpa only [hXW,g,I,u] using aligned_cons x T 1 1
  have hI : bounded I := fun y hy => hEarlier.image52_bounded y
    (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  let v := exitCarry I.reverse 1
  have hv : v≤1 := exit_bound I.reverse 1 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  have hImageExit : exitCarry (aligned X 1 1).reverse 1=(g+v)/10 := by
    simp only [hImage,List.reverse_cons,exit_append,exitCarry,v]
  have hHead : c=g%10+7+(g+v)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hEarlier.residual52
    rw [hImageExit,hImage,padded_scan_cons] at hh
    simp only [hCW,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    omega
  have hxSix : 6≤x := by
    by_cases hSix : 6≤x
    · exact hSix
    · have hSmall : x=4 ∨ x=5 := by omega
      have hBound := phase52_small_scalar x u v hu hv hSmall hDeficit
      change g%10+7+(g+v)/10≤10 at hBound
      have hcLower : 11≤c := by simpa only [hCW,List.headD_cons] using hCHead
      omega
  exact
    { later := h
      earlier := hEarlier
      source53_nonempty := hCne
      source53_lower := hCHead
      source51_lower := by simpa only [hXW,List.headD_cons] using hxSix
      source51_upper := by simpa only [hXW,List.headD_cons] using hxUpper }

theorem phase53_head17_earlier_prefix
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    ∃ X, SeventeenEarlierHeadBoundsData Q C D E F K R A B X := by
  obtain ⟨X,hX⟩ := phase53_seventeen_phase51_complete_prefix Q C
    h.earlier.earlier.returning h.earlier.earlier.sixty h.earlier.earlier.word53
  exact ⟨X,phase53_head17_earlier_prefix_bounds Q C D E F K R A B X h hX⟩

#print axioms phase53_head17_source_lower
#print axioms phase53_head17_earlier_prefix_bounds
#print axioms phase53_head17_earlier_prefix
end PhaseFiftyThreeSeventeenEarlierHeadBounds
end UniformCapLeftTailDynamics
