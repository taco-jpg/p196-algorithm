import Lean
import P196.Direct196Overflow.BFiveOneFifteenFourteenReturn

/-! SOURCE_ONLY_UNCOMPILED.
The complete three-row51514 history is retained. Its coupled fifth
columns force the current fifth to9 or14..17. No occurrence claim
or full51514 exclusion is asserted. The selected parent is the
namespace-only successor79fb0975, with its original packet preserved.
-/
namespace Direct196Overflow.BFiveOneFifteenFourteenFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted51514FifthTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem oldest_fifth_choices
    (E c f g V : Nat)
    (boundE : E≤18) (cbit : c<2) (fbit : f<2)
    (coupled : c=0 → f=0)
    (reverse : f=(E+g)/10)
    (emission : V=(E+c)%10+(9+9*c+f)%10)
    (boundV : V≤9) :
    (V=9 ∧ E=9*f) ∨ (c=1 ∧ f=0 ∧ E=9 ∧ g=0 ∧ V=8) := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · have fzero := coupled rfl
    subst f
    have small : E<10 := by omega
    have balance : V=E+9 := by
      simpa only [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt small] using emission
    exact Or.inl ⟨by omega,by omega⟩
  · rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · have atMostNine : E≤9 := by omega
      by_cases nine : E=9
      · subst E
        exact Or.inr ⟨rfl,rfl,rfl,by omega,by simpa using emission⟩
      · have small : E+1<10 := by omega
        have balance : V=(E+1)+8 := by
          simpa only [Nat.mul_one,Nat.add_zero,Nat.mod_eq_of_lt small] using emission
        exact Or.inl ⟨by omega,by omega⟩
    · have balance : V=(E+1)%10+9 := by
        simpa only [Nat.mul_one] using emission
      have remainder : (E+1)%10=0 := by omega
      have division := Nat.mod_add_div (E+1) 10
      have nine : E=9 := by omega
      exact Or.inl ⟨by omega,by omega⟩

private theorem coupled_fifth_gap
    (E c f g V h U k X : Nat)
    (boundE : E≤18) (cbit : c<2) (fbit : f<2)
    (hbit : h<2) (kbit : k<2)
    (coupled : c=0 → f=0)
    (reverseW : f=(E+g)/10)
    (emissionW : V=(E+c)%10+(9+9*c+f)%10)
    (reverseV : 0=(V+h)/10)
    (emissionV : U=(V+1)%10+(V+h)%10)
    (reverseU : 1=(U+k)/10)
    (emissionU : X=U%10+(U+k)%10) :
    X=9 ∨ (14≤X ∧ X≤17) := by
  have boundV : V≤9 := by omega
  rcases oldest_fifth_choices E c f g V boundE cbit fbit
      coupled reverseW emissionW boundV with ⟨nine,_source⟩ | ⟨_c,_f,_E,_g,eight⟩
  · have hzero : h=0 := by omega
    have sourceU : U=9 := by
      simpa only [nine,hzero] using emissionV
    have kone : k=1 := by omega
    exact Or.inl (by simpa only [sourceU,kone] using emissionU)
  · right
    rcases (show h=0 ∨ h=1 by omega) with rfl | rfl
    · have sourceU : U=17 := by simpa only [eight] using emissionV
      rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
      · have current : X=14 := by simpa only [sourceU] using emissionU
        exact ⟨by omega,by omega⟩
      · have current : X=15 := by simpa only [sourceU] using emissionU
        exact ⟨by omega,by omega⟩
    · have sourceU : U=18 := by simpa only [eight] using emissionV
      rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
      · have current : X=16 := by simpa only [sourceU] using emissionU
        exact ⟨by omega,by omega⟩
      · have current : X=17 := by simpa only [sourceU] using emissionU
        exact ⟨by omega,by omega⟩

theorem previous_five_one_fifteen_fourteen_fifth
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) :
    _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt t n d ∧
    (columnSum d n 4=9 ∨ (14≤columnSum d n 4 ∧ columnSum d n 4≤17)) := by
  have history := _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.previous_five_one_fifteen_fourteen
    t n d can head
  have retained := history
  rcases history with ⟨_can,_head,room,_clock,u,v,w,W,a,b,c,f,
    _canU,adU,_canVFixed,adV,_canWFixed,adW,
    roomW11,_clockW,_widthW,_nextU,mapU,zeroU,
    _noU,_sourceU,_low1U,_far1U,_low2U,_far2U,
    _low3U,_far3U,low4U,far4U,_cut1U,_cut2U,
    _cut3U,_cut4U,_nextV,mapV,zeroV,_noV,
    _sourceV,_low1V,_far1V,_low2V,_far2V,_low3V,
    _far3V,low4V,far4V,_cut1V,_cut2V,_cut3V,
    _cut4V,_nextW,mapW,oneW,_tail,_abit,
    _bbit,cbit,fbit,coupled,sourceW,_low1W,
    _far1W,_low2W,_far2W,_low3W,_far3W,low4W,
    far4W,_backW,_cut1W,_cut2W,_cut3W,_cut4W⟩
  have source3W : columnSum w W 3=9+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) sourceW
  have reverseW := (folded_carry_transition (columnSum w W) W 4
    (by omega) adW.2.2.2.1).2
  rw [show W-1-4=W-5 by omega,far4W] at reverseW
  have reverseV := (folded_carry_transition (columnSum v n) n 4
    (by omega) adV.2.2.2.1).2
  rw [show n-1-4=n-5 by omega,far4V] at reverseV
  have reverseU := (folded_carry_transition (columnSum u n) n 4
    (by omega) adU.2.2.2.1).2
  rw [show n-1-4=n-5 by omega,far4U] at reverseU
  have emissionW := accepted51514FifthTen[growing_emission]
    (columnSum w W) W 4 adW (by omega) (by omega) oneW
  change nextColumns (columnSum w W) W 4 =
    (columnSum w W 4+carry (columnSum w W) 4)%10+
    (columnSum w W 3+carry (columnSum w W) (W-4))%10 at emissionW
  rw [mapW 4 (by omega),low4W,far4W,source3W] at emissionW
  have emissionV : columnSum u n 4 =
      (columnSum v n 4+1)%10+
      (columnSum v n 4+carry (columnSum v n) (n-5))%10 := by
    simpa only [mapV 4 (by omega),low4V,show n-1-4=n-5 by omega] using
      (folded_emission_no_overflow (columnSum v n) n 4
        (by omega) adV.2.2.2.1 zeroV)
  have emissionU : columnSum d n 4 =
      columnSum u n 4%10+
      (columnSum u n 4+carry (columnSum u n) (n-5))%10 := by
    simpa only [mapU 4 (by omega),low4U,show n-1-4=n-5 by omega,Nat.add_zero] using
      (folded_emission_no_overflow (columnSum u n) n 4
        (by omega) adU.2.2.2.1 zeroU)
  have hbit := carry_bounded (columnSum v n) n adV.2.2.1 (n-5) (by omega)
  have kbit := carry_bounded (columnSum u n) n adU.2.2.1 (n-5) (by omega)
  have gap := coupled_fifth_gap
    (columnSum w W 4) c f (carry (columnSum w W) (W-5))
    (columnSum v n 4) (carry (columnSum v n) (n-5))
    (columnSum u n 4) (carry (columnSum u n) (n-5)) (columnSum d n 4)
    (adW.2.2.1 4 (by omega)) cbit fbit (by omega) (by omega)
    (fun zero => (coupled zero).2) reverseW emissionW reverseV emissionV reverseU emissionU
  exact ⟨retained,gap⟩

end Direct196Overflow.BFiveOneFifteenFourteenFifth

#print axioms Direct196Overflow.BFiveOneFifteenFourteenFifth.previous_five_one_fifteen_fourteen_fifth
