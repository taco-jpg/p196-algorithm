import P196.Direct196Overflow.AZeroMixedFiniteTerminalProjection

/-!
SOURCE_ONLY_UNCOMPILED.
The saved A24 suffix has an overapproximated SixLow/H7 root with H.low=0.
The supplied original A22 history forces H.low=1 at that SAME start.
This rejects only the saved root attachment, not either original center.
Both HighTail start carries, every p9 alias and the whole supplied case remain.
No reachability search, alternate witness, arbitrary row or native execution.
-/
namespace Direct196Overflow.AZeroMixedFiniteStartAlignment

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroMixedReturnAlias
open Direct196Overflow.AZeroMixedReturnTerminalScope
open Direct196Overflow.AZeroMixedFiniteTerminalProjection
open Direct196Overflow.AZeroMixedCenterActualClockObstruction

set_option autoImplicit false
set_option Elab.async false

/-- Whole original case and its actual product path come first.
The selected start is still v+1 in the Fourteen arm and v+2 in the
Seventeen arm. No new start, center bit or carry selector is assumed. -/
def OriginalH7StartAlignedAt
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let H := columnSum h W
  ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p ∧
  OriginalH7ProductPathAt tailMode centerMode t L m k r j i v d e f g h p ∧
  (tailMode=0 →
    carry H (v+1)=carry H (W-v) ∧ H v=7+9*carry H (v+1) ∧
    ((carry H (v+1)=0 ∧ H v=7 ∧
        (actualState W H (v+1)).delay.toNat=7+carry H (W-(v+1))) ∨
      (carry H (v+1)=1 ∧ H v=16 ∧
        (actualState W H (v+1)).delay.toNat=6+carry H (W-(v+1))))) ∧
  (tailMode=1 →
    H (v+1)=16 ∧ carry H (v+2)=1 ∧
      (actualState W H (v+2)).delay.toNat=6+carry H (W-(v+2)))

theorem actual_original_h7_start_aligned
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat)
    (given : ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p) :
    OriginalH7StartAlignedAt tailMode centerMode t L m k r j i v d e f g h p := by
  let N := L-1
  let W := N-1
  let H := columnSum h W
  have original : OriginalMixedCenterAt t L m k d e f g h p := given.1.1.1
  have rows : PhysicalSuffix N H (columnSum g N) (columnSum f N)
      (columnSum e L) (columnSum d L) := original.post.1
  have width : N=2*(k+1) := original.center.1
  have path := actual_original_h7_product_path
    tailMode centerMode t L m k r j i v d e f g h p given
  change ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p ∧
    OriginalH7ProductPathAt tailMode centerMode t L m k r j i v d e f g h p ∧
    (tailMode=0 →
      carry H (v+1)=carry H (W-v) ∧ H v=7+9*carry H (v+1) ∧
      ((carry H (v+1)=0 ∧ H v=7 ∧
          (actualState W H (v+1)).delay.toNat=7+carry H (W-(v+1))) ∨
        (carry H (v+1)=1 ∧ H v=16 ∧
          (actualState W H (v+1)).delay.toNat=6+carry H (W-(v+1))))) ∧
    (tailMode=1 →
      H (v+1)=16 ∧ carry H (v+2)=1 ∧
        (actualState W H (v+2)).delay.toNat=6+carry H (W-(v+2)))
  refine ⟨given,path,?_,?_⟩
  · intro selected
    rcases given.2.1 with high | six
    · obtain ⟨_gFourteen,before,equation,_tail,balance,_cells⟩ := high.2.1
      have room : v<W := by dsimp only [W]; omega
      have nextRoom : v+1<W := by dsimp only [W]; omega
      have incoming := carry_bounded H W rows.hAd.2.2.1 v (by omega)
      have reflected := carry_bounded H W rows.hAd.2.2.1 (W-v) (by omega)
      have transition := actual_transition_full W H rows.hAd v room
      have nextLow := congrArg State.low transition.2.2.2.2
      change carry H (v+1)=(H v+carry H v)/10 at nextLow
      have balanceEquation := balance.2.2.2
      change (actualState W H (v+1)).delay.toNat+carry H (v+1)=
        7+carry H (W-(v+1)) at balanceEquation
      have alternatives : carry H (W-v)=0 ∨ carry H (W-v)=1 := by omega
      rcases alternatives with zero | one
      · have coefficient : H v=7 := by omega
        have nextZero : carry H (v+1)=0 := by omega
        refine ⟨by omega,by omega,Or.inl ⟨nextZero,coefficient,?_⟩⟩
        omega
      · have coefficient : H v=16 := by omega
        have nextOne : carry H (v+1)=1 := by omega
        refine ⟨by omega,by omega,Or.inr ⟨nextOne,coefficient,?_⟩⟩
        omega
    · have wrong := six.1
      omega
  · intro selected
    rcases given.2.1 with high | six
    · have wrong := high.1
      omega
    · obtain ⟨_gSeventeen,_before,before,_exception,advance,_rest⟩ := six.2.1
      obtain ⟨_upper,_negative,_afterBefore,_gSix,_fFourteen,_eTen,_dZero,
        coefficient,_fRef,_tail,balance,_cells⟩ := advance
      have room : v+1<W := by dsimp only [W]; omega
      have nextRoom : v+2<W := by dsimp only [W]; omega
      have incoming := carry_bounded H W rows.hAd.2.2.1 (v+1) (by omega)
      have transition := actual_transition_full W H rows.hAd (v+1) room
      have nextLow := congrArg State.low transition.2.2.2.2
      change carry H ((v+1)+1)=(H (v+1)+carry H (v+1))/10 at nextLow
      have nextIndex : (v+1)+1=v+2 := by omega
      rw [nextIndex] at nextLow
      have nextOne : carry H (v+2)=1 := by omega
      have suppliedBalance : Balance (actualState W H (v+2)) 7 := by
        simpa only [nextIndex] using balance
      have balanceEquation := suppliedBalance.2.2.2
      change (actualState W H (v+2)).delay.toNat+carry H (v+2)=
        7+carry H (W-(v+2)) at balanceEquation
      exact ⟨coefficient,nextOne,by omega⟩

/-- Exact root4738 of the one saved A24 diagnostic, in its recorded
[p,H,G,F,E] coordinate order. It is not asserted to be a physical row. -/
def SavedSixLowRoot : ProductNode :=
  ⟨⟨0,0,0,-1,true⟩,⟨1,0,0,7,true⟩,⟨0,0,1,-1,true⟩,
    ⟨1,1,0,4,true⟩,⟨0,1,0,-1,true⟩⟩

/-- Reject the exact saved start while retaining the whole original supplied
case, all actual path data and both possible original p-center modes. -/
theorem actual_six_low_start_ne_saved_root
    (centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat)
    (given : ActualH7CenterCaseAt 1 centerMode t L m k r j i v d e f g h p) :
    OriginalH7StartAlignedAt 1 centerMode t L m k r j i v d e f g h p ∧
    actualNode (L-1) (v+2)
      (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
      (columnSum g (L-1)) (columnSum f (L-1)) (columnSum e L) ≠
        SavedSixLowRoot := by
  have supplied := actual_original_h7_start_aligned
    1 centerMode t L m k r j i v d e f g h p given
  have selected := supplied.2.2.2 (by rfl)
  have forced := selected.2.1
  refine ⟨supplied,?_⟩
  intro equal
  have incompatible := congrArg (fun node : ProductNode => node.h.low) equal
  change carry (columnSum h ((L-1)-1)) (v+2)=0 at incompatible
  omega

end Direct196Overflow.AZeroMixedFiniteStartAlignment
