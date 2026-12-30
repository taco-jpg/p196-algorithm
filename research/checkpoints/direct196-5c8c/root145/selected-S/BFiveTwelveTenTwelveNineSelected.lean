import P196.Direct196Overflow.BFiveTwelveTenTwelveNineReturn
import P196.DigitCarry.TerminalNineGrowingCylinders

/-! SOURCE_ONLY_UNCOMPILED. This thin consumer retains the complete SAME
51210129 predecessor history. The new finite-cylinder supplier remains
pending; its inverse layers are consumed only through its public theorem.
The OWN clock of the selected growing row is t-1, so the entrance guard is
24<=t. No orbit occurrence, unconditional exclusion, or Fwd claim is made.
-/
namespace Direct196Overflow.BFiveTwelveTenTwelveNineSelected

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 300000

private theorem retained_growing_prefix_mem
    (a b c r : Nat) (abit : a<2) (bbit : b<2) (cbit : c<2) (rbit : r<2)
    (bc : b≤c) (rc : r≤c) :
    [14,7+9*a,3+9*b,9+9*c,9*r] ∈
      _root_.DecimalTerminalNineGrowingCylinders.tenGrowingPrefixes := by
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have rr : r=0 ∨ r=1 := by omega
  rcases aa with rfl | rfl <;>
    rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases rr with rfl | rfl <;>
    first | omega | decide

def FiveTwelveTenTwelveNineSelectedAt
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[5,12,10,12,9] ∧
  10≤L ∧ 4≤t ∧
  ∃ (z : Nat → Nat) (R a b c r k : Nat),
    Canonical (orbit 196 (t-1)) z R ∧
    Admissible R (columnSum z R) ∧
    9≤R ∧
    R+1=L ∧
    3≤t-1 ∧
    nextWidth (columnSum z R) R=L ∧
    (∀ i,i<L → nextColumns (columnSum z R) R i=columnSum d L i) ∧
    carry (columnSum z R) R=1 ∧
    a<2 ∧
    b<2 ∧
    c<2 ∧
    r<2 ∧
    k<2 ∧
    b≤c ∧
    r≤c ∧
    r≤k ∧
    wordPrefix (columnSum z R) 5=[14,7+9*a,3+9*b,9+9*c,9*r] ∧
    OverflowTail [12,10,12,9] (segment (columnSum z R) 1 4) 14 1 1 ∧
    carry (columnSum z R) 1=1 ∧
    carry (columnSum z R) 2=a ∧
    carry (columnSum z R) 3=b ∧
    carry (columnSum z R) 4=c ∧
    carry (columnSum z R) 5=r ∧
    carry (columnSum z R) (R-1)=a ∧
    carry (columnSum z R) (R-2)=b ∧
    carry (columnSum z R) (R-3)=c ∧
    carry (columnSum z R) (R-4)=r ∧
    carry (columnSum z R) (R-5)=k ∧
    SevenColumn.carry (columnSum z R 4) (carry (columnSum z R) (R-5))=carry (columnSum z R) (R-4) ∧
    SevenColumn.carry (9*r) k=r ∧
    actualState R (columnSum z R) 1=⟨1,1,a,Int.ofNat ((14+a)%10),true⟩ ∧
    actualState R (columnSum z R) 2=⟨1,a,b,Int.ofNat ((7+9*a+b)%10),true⟩ ∧
    actualState R (columnSum z R) 3=⟨1,b,c,Int.ofNat ((3+9*b+c)%10),true⟩ ∧
    actualState R (columnSum z R) 4=⟨1,c,r,Int.ofNat ((9+9*c+r)%10),true⟩ ∧
    actualState R (columnSum z R) 5=⟨1,r,k,Int.ofNat ((9*r+k)%10),true⟩ ∧
    columnSum d L 5=(columnSum z R 5+r)%10+(9*r+k)%10 ∧
    (R=9 → r=0 ∧ k=c) ∧
    a=1 ∧ b=1 ∧ c=1 ∧ r=1 ∧ k=1 ∧
    wordPrefix (columnSum z R) 5=[14,16,12,18,9]

theorem actual_five_twelve_ten_twelve_nine_selected_history
    (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) :
    FiveTwelveTenTwelveNineSelectedAt t L d := by
  have history :=
    _root_.Direct196Overflow.BFiveTwelveTenTwelveNineReturn.actual_five_twelve_ten_twelve_nine_growing_history
      t L d room can head
  unfold _root_.Direct196Overflow.BFiveTwelveTenTwelveNineReturn.FiveTwelveTenTwelveNineEarlierAt at history
  rcases history with ⟨sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,
    canZ,ad,wideR,width,oldClock,next,maps,one,
    abit,bbit,cbit,rbit,kbit,bc,rc,rk,source5,raw,
    low1,low2,low3,low4,low5,far1,far2,far3,far4,far5,
    actualTerminal,terminal,cut1,cut2,cut3,cut4,cut5,sixth,corner⟩
  have selectedHead :
      wordPrefix (columnSum z R) 5=[14,16,12,18,9] := by
    have selected :=
      _root_.DecimalTerminalNineGrowingCylinders.actual196_late_growing_prefix_unique
        (t-1) R z (by omega) canZ (by
          -- Fixed-five cols and wordPrefix reduce to the identical list.
          change wordPrefix (columnSum z R) 5 ∈
            _root_.DecimalTerminalNineGrowingCylinders.tenGrowingPrefixes
          rw [source5]
          exact retained_growing_prefix_mem a b c r abit bbit cbit rbit bc rc)
    change wordPrefix (columnSum z R) 5=[14,16,12,18,9] at selected
    exact selected
  have headsEqual :
      [14,7+9*a,3+9*b,9+9*c,9*r]=[14,16,12,18,9] :=
    source5.symm.trans selectedHead
  have firstBit : 7+9*a=16 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) headsEqual
  have secondBit : 3+9*b=12 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) headsEqual
  have thirdBit : 9+9*c=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) headsEqual
  have fourthBit : 9*r=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) headsEqual
  have aOne : a=1 := by omega
  have bOne : b=1 := by omega
  have cOne : c=1 := by omega
  have rOne : r=1 := by omega
  have kOne : k=1 := by omega
  exact ⟨sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,
    canZ,ad,wideR,width,oldClock,next,maps,one,
    abit,bbit,cbit,rbit,kbit,bc,rc,rk,source5,raw,
    low1,low2,low3,low4,low5,far1,far2,far3,far4,far5,
    actualTerminal,terminal,cut1,cut2,cut3,cut4,cut5,sixth,corner,
    aOne,bOne,cOne,rOne,kOne,selectedHead⟩

end Direct196Overflow.BFiveTwelveTenTwelveNineSelected
#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineSelected.actual_five_twelve_ten_twelve_nine_selected_history
#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineSelected.FiveTwelveTenTwelveNineSelectedAt
