import P196.Direct196Overflow.BFiveTwelveTenTwelveNineSelected
import P196.DigitCarry.TerminalGrowingSixthExclusion

/-! SOURCE_ONLY_UNCOMPILED. The actual selected-S far fifth carry forces
its SAME growing predecessor's sixth column into the eleven-layer
impossible set. No occurrence, forward filter or extra caller premise. -/
namespace Direct196Overflow.BFiveTwelveTenTwelveNineExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
open DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry
open DecimalTerminalGrowingSixthExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

private theorem sixth_ge_nine_of_far_five
    (v K : Nat) (d : Nat → Nat) (hc : Canonical v d K)
    (hK : 6≤K) (hfar : carry (columnSum d K) (K-5)=1) :
    9≤columnSum d K 5 := by
  have ht := terminalBit_actual d K 6 hc.2.1 (by decide) hK
  have hidx : K+1-6=K-5 := by omega
  change terminalBit (columnSum d K 5)
    (carry (columnSum d K) (K+1-6))=true at ht
  rw [hidx,hfar] at ht
  unfold terminalBit at ht
  obtain ⟨z,hz,heq⟩ := List.any_eq_true.mp ht
  have hz' : z<2 := List.mem_range.mp hz
  simp only [decide_eq_true_eq] at heq
  omega

private theorem growing_sixth_mem (s : Nat) (hlo : 9≤s) (hhi : s≤18) :
    [14,16,12,18,9,s] ∈ growingSixthPrefixes := by
  have h : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨
      s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem actual_five_twelve_ten_twelve_nine_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : False := by
  have history :=
    _root_.Direct196Overflow.BFiveTwelveTenTwelveNineSelected.actual_five_twelve_ten_twelve_nine_selected_history
      t L d room late can head
  unfold _root_.Direct196Overflow.BFiveTwelveTenTwelveNineSelected.FiveTwelveTenTwelveNineSelectedAt at history
  rcases history with ⟨sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,
    canZ,ad,wideR,width,oldClock,next,maps,one,
    abit,bbit,cbit,rbit,kbit,bc,rc,rk,source5,raw,
    low1,low2,low3,low4,low5,far1,far2,far3,far4,far5,
    actualTerminal,terminal,cut1,cut2,cut3,cut4,cut5,sixth,corner,
    aOne,bOne,cOne,rOne,kOne,selectedHead⟩
  have hfar : carry (columnSum z R) (R-5)=1 := far5.trans kOne
  have hlo : 9≤columnSum z R 5 :=
    sixth_ge_nine_of_far_five (orbit 196 (t-1)) R z canZ (by omega) hfar
  have hhi : columnSum z R 5≤18 := ad.2.2.1 5 (by omega)
  have head6 : cols (columnSum z R) 0 6=
      [14,16,12,18,9,columnSum z R 5] := by
    have h := congrArg (fun xs : List Nat => xs ++ [columnSum z R 5]) selectedHead
    exact h
  have hm : cols (columnSum z R) 0 6 ∈ growingSixthPrefixes := by
    rw [head6]
    exact growing_sixth_mem _ hlo hhi
  exact actual196_no_growing_sixth_late (t-1) R z (by omega) canZ hm

end Direct196Overflow.BFiveTwelveTenTwelveNineExcluded
#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineExcluded.actual_five_twelve_ten_twelve_nine_impossible
