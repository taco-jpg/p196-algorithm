import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! SAME full52 map and literal terminal state5: a target beginning9
has following digit at most11. This excludes the C-prefix9,12
remaining in the actual head13 R15,next9 positive branch.
SOURCE_ONLY_NOT_COMPILED. No complete head13 exclusion is claimed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyTwoNineFollowingBound

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem lower_four (x : Nat) (h : 5≤x+1) : 4≤x := by omega

private theorem nine_from_five (x s u : Nat)
    (hx : 4≤x) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=0)
    (he : ((x+1)%10+(x+s)%10)%10+7+
      (((x+1)%10+(x+s)%10+u)/10)=9) :
    x=5 ∧ s=0 := by
  have hxC : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem eleven_mod (u : Nat) (hu : u≤1) :
    (11+u)/10=1 ∧ (11+u)%10=1+u := by omega

theorem phase52_nine_following_le_eleven
    (X U : List Nat) (a : Nat)
    (hX : bounded X) (hI : bounded (aligned X 1 1))
    (hXr : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[16,16]) 5)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=9::a::(U++[10])) :
    a≤11 := by
  obtain ⟨x,T,hXword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty X hXr)
  have hT : bounded T := fun a ha => hX a
    (by rw [hXword]; exact List.mem_cons_of_mem x ha)
  have hs := reverse_bit T 1 hT (by decide)
  have hx4 : 4≤x := lower_four x
    (by simpa only [hXword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (X++[16,16]) 5 hState).1)
  have hXq : (x+exitCarry T.reverse 1)/10=0 := by
    simpa only [hXword,List.reverse_cons,exit_append,exitCarry] using hXr
  let g := (x+1)%10+(x+exitCarry T.reverse 1)%10
  let G := aligned T ((x+1)/10) 1
  have hIword : aligned X 1 1=g::G := by
    simp only [hXword,aligned_cons,g,G]
  have hG : bounded G := fun a ha => hI a
    (by rw [hIword]; exact List.mem_cons_of_mem g ha)
  have hu := reverse_bit G 1 hG (by decide)
  have hIport : exitCarry (aligned X 1 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : g%10+7+(g+exitCarry G.reverse 1)/10=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hIport,hIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hx5,hTr⟩ := nine_from_five x (exitCarry T.reverse 1)
    (exitCarry G.reverse 1) hx4 hs hu hXq (by simpa only [g] using hFirst)
  have hXfive : X=5::T := by simpa only [hx5] using hXword
  have hGword : G=aligned T 0 1 := by simp only [G,hx5,Nat.reduceAdd,Nat.reduceDiv]
  have hJ : bounded (aligned T 0 1) := by simpa only [hGword] using hG
  have hIeleven : aligned X 1 1=11::aligned T 0 1 := by
    rw [hXfive,aligned_cons,hTr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJbit := reverse_bit (aligned T 0 1) 1 hJ (by decide)
  have hIone : exitCarry (aligned X 1 1).reverse 1=1 := by
    rw [hIeleven,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        (eleven_mod (exitCarry (aligned T 0 1).reverse 1) hJbit).1
  have hCut : paddedScan (aligned T 0 1) 1 1
      (1+exitCarry (aligned T 0 1).reverse 1) 4=a::(U++[10]) := by
    have hh := hMap
    rw [hIone,hIeleven,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.add_zero,Nat.reduceDiv,
      (eleven_mod (exitCarry (aligned T 0 1).reverse 1) hJbit).2] using ht
  obtain ⟨y,Y,hTword⟩ :=
    List.exists_cons_of_ne_nil (reverse_zero_nonempty T hTr)
  have hJshape : aligned T 0 1=
      (y%10+(y+exitCarry Y.reverse 1)%10)::aligned Y (y/10) 1 := by
    simp only [hTword,aligned_cons,Nat.add_zero]
  have hSecond : ((y%10+(y+exitCarry Y.reverse 1)%10)+1)%10+
      1+exitCarry (aligned T 0 1).reverse 1=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    rw [hJshape,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc,hJshape] using hh
  have hRem : ((y%10+(y+exitCarry Y.reverse 1)%10)+1)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

theorem phase52_nine_twelve_impossible
    (X U : List Nat)
    (hX : bounded X) (hI : bounded (aligned X 1 1))
    (hXr : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[16,16]) 5)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=9::12::(U++[10])) :
    False := by
  have hh := phase52_nine_following_le_eleven X U 12 hX hI hXr hState hMap
  omega

#print axioms phase52_nine_following_le_eleven
#print axioms phase52_nine_twelve_impossible
end PhaseFiftyTwoNineFollowingBound
end UniformCapLeftTailDynamics
