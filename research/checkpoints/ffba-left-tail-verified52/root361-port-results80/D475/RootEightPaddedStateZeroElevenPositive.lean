import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A complete zero-padding scan cannot carry a state-zero source with
reflected inlet1/output1 to a target with the same positive reflected
outlet. The suffix is literal and arbitrary; both empty words are handled.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedStateZeroElevenPositive

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem cancel_length (a b : Nat) (h : a+1=b+1) : a=b := by omega

private theorem positive_length (n : Nat) (h : n+1=0) : False := by omega

private theorem state_zero_cell (x s : Nat)
    (hx : x≤10) (hs : s≤1) (hr : (x+s)/10=1) :
    (x+1)%10+(x+s)%10≤2 := by
  have hxc : x=9 ∨ x=10 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  rcases hxc with rfl|rfl <;> rcases hsc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr ⊢ <;> omega

private theorem small_cell (g u : Nat) (hg : g≤2) (hu : u≤1) :
    (g+u)/10=0 ∧ g%10=g := by omega

private theorem small_reverse (x s : Nat) (hx : x≤2) (hs : s≤1) :
    (x+s)/10=0 := by omega

theorem state_zero_eleven_zero_padding_positive_impossible
    (X Y suffix : List Nat)
    (hX : bounded X) (hY : bounded Y)
    (hI : bounded (aligned X 1 1))
    (hState : Terminal16State (X++suffix) 0)
    (hXr : exitCarry X.reverse 1=1)
    (hYr : exitCarry Y.reverse 1=1)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (exitCarry (aligned X 1 1).reverse 1) 4=Y++[10]) : False := by
  have hLen : X.length=Y.length := by
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact cancel_length X.length Y.length hh
  cases X with
  | nil =>
    have hYnil : Y=[] := List.eq_nil_of_length_eq_zero
      (by simpa only [List.length_nil] using hLen.symm)
    change [5]=Y++[10] at hMap
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    have hBad : (5:Nat)=10 := by
      simpa only [hYnil,List.nil_append,List.headD_cons] using hh
    exact (by decide : ¬((5:Nat)=10)) hBad
  | cons x T =>
    have hT : bounded T := fun z hz => hX z (List.mem_cons_of_mem x hz)
    have hs := reverse_bit T 1 hT (by decide)
    have hx10 : x≤10 := by
      simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using
        (terminal16_head_bounds ((x::T)++suffix) 0 hState).2
    have hSource : (x+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hXr
    let g := (x+1)%10+(x+exitCarry T.reverse 1)%10
    let G := aligned T ((x+1)/10) 1
    have hImage : aligned (x::T) 1 1=g::G := by
      simp only [aligned_cons,g,G]
    have hg : g≤2 := state_zero_cell x (exitCarry T.reverse 1) hx10 hs hSource
    have hG : bounded G := fun z hz => hI z
      (by rw [hImage]; exact List.mem_cons_of_mem g hz)
    have hu := reverse_bit G 1 hG (by decide)
    obtain ⟨hQuot,hMod⟩ := small_cell g (exitCarry G.reverse 1) hg hu
    have hImageZero : exitCarry (aligned (x::T) 1 1).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append] <;>
        simpa only [exitCarry] using hQuot
    have hYne : Y≠[] := by
      intro hn
      have hh : T.length+1=0 := by
        simpa only [hn,List.length_cons,List.length_nil] using hLen
      exact positive_length T.length hh
    obtain ⟨y,V,hYword⟩ := List.exists_cons_of_ne_nil hYne
    have hV : bounded V := fun z hz => hY z
      (by rw [hYword]; exact List.mem_cons_of_mem y hz)
    have hv := reverse_bit V 1 hV (by decide)
    have hHead : g=y := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      rw [hImageZero,hImage,padded_scan_cons,hYword,List.cons_append] at hh
      simpa only [List.headD_cons,Nat.add_zero,hMod] using hh
    have hy2 : y≤2 := by simpa only [hHead] using hg
    have hTargetZero : exitCarry Y.reverse 1=0 := by
      rw [hYword,List.reverse_cons,exit_append] <;>
        simpa only [exitCarry] using small_reverse y (exitCarry V.reverse 1) hy2 hv
    have hBad : (0:Nat)=1 := hTargetZero.symm.trans hYr
    exact (by decide : ¬((0:Nat)=1)) hBad

#print axioms state_zero_eleven_zero_padding_positive_impossible

end PaddedStateZeroElevenPositive
end UniformCapLeftTailDynamics
