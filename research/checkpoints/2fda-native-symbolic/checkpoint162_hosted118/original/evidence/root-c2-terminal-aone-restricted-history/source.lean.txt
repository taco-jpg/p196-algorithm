import P196.Actual196C2BOneTerminalIncomingCore
import P196.Actual196C2BOneTerminalAOneObstruction
import P196.Actual196C2BOneTerminalAOneHighTailObstruction

/-!
Append the two certified terminal a=1 restrictions to the SAME original
incoming tuple. Every prior witness, full map, bit and carry field is retained.
This is a composition interface, with no independent exclusion credit.
-/
namespace Actual196C2BOneTerminalAOneRestrictedHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalAOneObstruction
open Actual196C2BOneTerminalAOneHighTailObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def AOneRestrictedIncomingHistory (t L v : Nat) (d : Nat → Nat) : Prop :=
  ∃ p H a b c n k m,
    Canonical (orbit 196 (t-1)) p H ∧ 6≤H ∧ t-1<t ∧ H+1=L ∧
    nextWidth (columnSum p H) H=L ∧
    (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum p H) H=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ k<2 ∧ m<2 ∧
    wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+0+9*n,(7+v)-(5+0)+9*k] ∧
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
    c≤b ∧ c≤n ∧ (a=0 → b=0 → c=0 → n=0) ∧
    (a=1 → b≤n ∧ c+k≤1)

theorem refine_aone_restricted_incoming
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourGrowingHistory t L 0 (7+v) d) :
    AOneRestrictedIncomingHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hp,hH,ht,hstep,hnext,hcols,hmode,ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hzero⟩ := old
  have hbound (ha1 : a=1) : b≤n ∧ c+k≤1 := by
    have hsub : 7+v-5=2+v := by omega
    have hroot : wordPrefix (columnSum p H) 6=
        [10,12,4+9*b,9*c,5+9*n,2+v+9*k] := by
      simpa only [ha1,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,hsub] using hprefix
    exact ⟨actual_terminal_aone_second_bit_le_fifth
      (t-1) H b c n k v p hH hb hc hn hk hv hcn hp hroot,
      actual_terminal_aone_inner_and_tail_bound
      (t-1) H b c n k v p hH hb hc hn hk hv hcb hcn hp hroot⟩
  exact ⟨p,H,a,b,c,n,k,m,hp,hH,ht,hstep,hnext,hcols,hmode,ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hzero,hbound⟩

theorem aone_restricted_incoming_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : AOneRestrictedIncomingHistory t L v d) :
    OneFourSevenFourGrowingHistory t L 0 (7+v) d := by
  obtain ⟨p,H,a,b,c,n,k,m,hp,hH,ht,hstep,hnext,hcols,hmode,ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hzero,_bound⟩ := h
  exact ⟨p,H,a,b,c,n,k,m,hp,hH,ht,hstep,hnext,hcols,hmode,ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hzero⟩

theorem actual_aone_restricted_incoming
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    AOneRestrictedIncomingHistory t L v d := by
  apply refine_aone_restricted_incoming t L v d hv
  exact actual_one_four_seven_four_growing_history t L 0 (7+v) d
    hL (by decide) (by omega) hd hp

#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.refine_aone_restricted_incoming
#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.aone_restricted_incoming_preserves
#print axioms Actual196C2BOneTerminalAOneRestrictedHistory.actual_aone_restricted_incoming

end Actual196C2BOneTerminalAOneRestrictedHistory
