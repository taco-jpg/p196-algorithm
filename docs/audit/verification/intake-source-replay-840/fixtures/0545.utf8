import P196.Actual196TenThreeFourZeroFifthRestriction
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Accepted-import extraction of the generic actual [1,4,7,4,5+u,V]
growing-predecessor interface from the historical terminal module.
The two private utilities, the full predecessor record, and the complete
public theorem are copied exactly; all guards, maps, widths and independent
ports remain. These four declarations receive zero new mathematical credit.

The historical terminal module and its later execution custody are retained
as attribution only. Its sixth-history dependencies are not imports here.
This module does not identify any new original FirstHit entrance.
-/
namespace Actual196C2BOneTerminalIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem incoming_reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem incoming_growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

def OneFourSevenFourGrowingHistory
    (t L u V : Nat) (d : Nat → Nat) : Prop :=
  ∃ p H a b c n k m,
    Canonical (orbit 196 (t-1)) p H ∧ 6≤H ∧ t-1<t ∧ H+1=L ∧
    nextWidth (columnSum p H) H=L ∧
    (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum p H) H=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ k<2 ∧ m<2 ∧
    wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+u+9*n,V-(5+u)+9*k] ∧
    DecimalDigits.carry (columnSum p H) 1=1 ∧
    DecimalDigits.carry (columnSum p H) 2=a ∧
    DecimalDigits.carry (columnSum p H) 3=b ∧
    DecimalDigits.carry (columnSum p H) 4=c ∧
    DecimalDigits.carry (columnSum p H) 5=n ∧
    DecimalDigits.carry (columnSum p H) 6=k ∧
    DecimalDigits.carry (columnSum p H) (H-1)=a ∧
    DecimalDigits.carry (columnSum p H) (H-2)=b ∧
    DecimalDigits.carry (columnSum p H) (H-3)=c ∧
    DecimalDigits.carry (columnSum p H) (H-4)=n ∧
    DecimalDigits.carry (columnSum p H) (H-5)=k ∧
    DecimalDigits.carry (columnSum p H) (H-6)=m ∧
    SevenColumn.carry (columnSum p H 5) m=k ∧
    c≤b ∧ c≤n ∧ (a=0 → b=0 → c=0 → n=0)

theorem actual_one_four_seven_four_growing_history
    (t L u V : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hu : u<2) (hV : 7≤V ∧ V≤13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5+u,V]) :
    OneFourSevenFourGrowingHistory t L u V d := by
  have ht :=
    Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      t L d (by omega) hd
  have hd0 : columnSum d L 0=1 :=
    congrArg (fun s : List Nat => s.getD 0 0) hp
  have hd1 : columnSum d L 1=4 :=
    congrArg (fun s : List Nat => s.getD 1 0) hp
  have hd2 : columnSum d L 2=7 :=
    congrArg (fun s : List Nat => s.getD 2 0) hp
  have hd3 : columnSum d L 3=4 :=
    congrArg (fun s : List Nat => s.getD 3 0) hp
  have hd4 : columnSum d L 4=5+u :=
    congrArg (fun s : List Nat => s.getD 4 0) hp
  have hd5 : columnSum d L 5=V :=
    congrArg (fun s : List Nat => s.getD 5 0) hp
  obtain ⟨p,H,hpactual,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hd0
  have hHL : H+1=L := by simpa [nextWidth,hg] using hwidth
  have hH : 6≤H := by omega
  let q := columnSum p H
  have ha : Admissible H q := canonical_admissible _ _ _ hpactual
  change nextWidth q H=L at hwidth
  change ∀ i, i<L → nextColumns q H i=columnSum d L i at hcols
  change DecimalDigits.carry q H=1 at hg
  have hip : wordPrefix (nextColumns q H) 6=[1,4,7,4,5+u,V] := by
    calc
      wordPrefix (nextColumns q H) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q H 0,nextColumns q H 1,nextColumns q H 2,
          nextColumns q H 3,nextColumns q H 4,nextColumns q H 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [1,4,7,4,5+u,V] := hp
  have hprefixframe :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      1 [4,7,4,5+u,V] q H ha (by change 6≤H; exact hH) hg hip
  have hq0 : q 0=10 := hprefixframe.1
  have hl1 : DecimalDigits.carry q 1=1 := by
    change SevenColumn.carry (q 0) 0=1
    rw [hq0]
    rfl
  let a := DecimalDigits.carry q (H-1)
  let b := DecimalDigits.carry q (H-2)
  let c := DecimalDigits.carry q (H-3)
  let n := DecimalDigits.carry q (H-4)
  let k := DecimalDigits.carry q (H-5)
  let m := DecimalDigits.carry q (H-6)
  have hab : a<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-1) (by omega)
    dsimp [a]
    omega
  have hbb : b<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-2) (by omega)
    dsimp [b]
    omega
  have hcb : c<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-3) (by omega)
    dsimp [c]
    omega
  have hnb : n<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-4) (by omega)
    dsimp [n]
    omega
  have hkb : k<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-5) (by omega)
    dsimp [k]
    omega
  have hmb : m<2 := by
    have h := DecimalDigits.carry_bounded q H ha.2.2.1 (H-6) (by omega)
    dsimp [m]
    omega
  have hr0 := incoming_reverse_frame q H 0 ha (by omega)
  change SevenColumn.carry (q 0) a=DecimalDigits.carry q H at hr0
  rw [hq0,hg] at hr0
  have hr1 := incoming_reverse_frame q H 1 ha (by omega)
  change SevenColumn.carry (q 1) b=a at hr1
  have hr2 := incoming_reverse_frame q H 2 ha (by omega)
  change SevenColumn.carry (q 2) c=b at hr2
  have hr3 := incoming_reverse_frame q H 3 ha (by omega)
  change SevenColumn.carry (q 3) n=c at hr3
  have hr4 := incoming_reverse_frame q H 4 ha (by omega)
  change SevenColumn.carry (q 4) k=n at hr4
  have hr5 := incoming_reverse_frame q H 5 ha (by omega)
  change SevenColumn.carry (q 5) m=k at hr5
  have hem1 := incoming_growing_emission q H 1 ha (by omega) (by decide) hg
  change nextColumns q H 1=lowDigit (q 1) (DecimalDigits.carry q 1)+
    lowDigit (q 0) a at hem1
  rw [hcols 1 (by omega),hd1,hl1,hq0] at hem1
  obtain ⟨hq1,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 3 1 (q 1) a b (by decide) (by decide) (by decide)
      (by have h := ha.2.2.1 1 (by omega); omega) hab hbb hr0 hem1 hr1
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hl1]
    exact hcarry2
  have hem2 := incoming_growing_emission q H 2 ha (by omega) (by decide) hg
  change nextColumns q H 2=lowDigit (q 2) (DecimalDigits.carry q 2)+
    lowDigit (q 1) b at hem2
  rw [hcols 2 (by omega),hd2,hl2,hq1] at hem2
  have hr1' : SevenColumn.carry (3+9*a) b=a := by rw [←hq1]; exact hr1
  obtain ⟨hq2,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 4 a (q 2) b c (by decide) (by decide) hab
      (by have h := ha.2.2.1 2 (by omega); omega) hbb hcb hr1' hem2 hr2
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hl2]
    exact hcarry3
  have hem3 := incoming_growing_emission q H 3 ha (by omega) (by decide) hg
  change nextColumns q H 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 2) c at hem3
  rw [hcols 3 (by omega),hd3,hl3,hq2] at hem3
  have hr2' : SevenColumn.carry (4+9*b) c=b := by rw [←hq2]; exact hr2
  obtain ⟨hq3,hcarry4,hcbound⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      4 b (q 3) c n hbb
      (by have h := ha.2.2.1 3 (by omega); omega) hcb hnb hr2' hem3 hr3
  have hl4 : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [hl3]
    exact hcarry4
  have hcn : c≤n := by
    have hrev : SevenColumn.carry (9*c) n=c := by rw [←hq3]; exact hr3
    simp only [SevenColumn.carry] at hrev
    omega
  have hem4 := incoming_growing_emission q H 4 ha (by omega) (by decide) hg
  change nextColumns q H 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 3) n at hem4
  rw [hcols 4 (by omega),hd4,hl4,hq3] at hem4
  have hr3' : SevenColumn.carry (0+9*c) n=c := by
    simpa only [Nat.zero_add,hq3] using hr3
  have hem4' : 0+(5+u)=lowDigit (q 4) c+lowDigit (0+9*c) n := by
    simpa only [Nat.zero_add] using hem4
  obtain ⟨hq4,hcarry5⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 (5+u) c (q 4) n k (by omega) (by omega) hcb
      (by have h := ha.2.2.1 4 (by omega); omega) hnb hkb hr3' hem4' hr4
  have hl5 : DecimalDigits.carry q 5=n := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=n
    rw [hl4]
    exact hcarry5
  have hem5 := incoming_growing_emission q H 5 ha (by omega) (by decide) hg
  change nextColumns q H 5=lowDigit (q 5) (DecimalDigits.carry q 5)+
    lowDigit (q 4) k at hem5
  rw [hcols 5 (by omega),hd5,hl5,hq4] at hem5
  have hr4' : SevenColumn.carry (5+u+9*n) k=n := by rw [←hq4]; exact hr4
  have hVsum : (5+u)+(V-(5+u))=V := by omega
  have hem5' : (5+u)+(V-(5+u))=
      lowDigit (q 5) n+lowDigit (5+u+9*n) k := by
    rw [hVsum]
    exact hem5
  obtain ⟨hq5,hcarry6⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      (5+u) (V-(5+u)) n (q 5) k m (by omega) (by omega) hnb
      (by have h := ha.2.2.1 5 (by omega); omega) hkb hmb hr4' hem5' hr5
  have hl6 : DecimalDigits.carry q 6=k := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=k
    rw [hl5]
    exact hcarry6
  have hsource : wordPrefix q 6=
      [10,3+9*a,4+9*b,9*c,5+u+9*n,V-(5+u)+9*k] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3,hq4,hq5]
  have hnzero : a=0 → b=0 → c=0 → n=0 := by
    intro ha0 hb0 hc0
    have hp5 : wordPrefix q 5=[10,3,4,0,5+u+9*n] := by
      change [q 0,q 1,q 2,q 3,q 4]=_
      rw [hq0,hq1,hq2,hq3,hq4,ha0,hb0,hc0]
      rfl
    have hf := actual_ten_three_four_zero_fifth_bound
      (t-1) H (5+u+9*n) p hH hpactual hp5
    omega
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,by omega,hHL,hwidth,hcols,hg,
    hab,hbb,hcb,hnb,hkb,hmb,hsource,hl1,hl2,hl3,hl4,hl5,hl6,
    rfl,rfl,rfl,rfl,rfl,rfl,hr5,hcbound,hcn,hnzero⟩

#print axioms actual_one_four_seven_four_growing_history

end Actual196C2BOneTerminalIncomingCore
