import P196.Actual196C2BOneJZeroFirstZeroRestriction
import P196.Actual196C2BOneGrowingTerminalIncoming

/-!
The first-zero restriction is attached to the SAME earlier canonical row.
Both incoming records below retain every field of their supplied old record.
The general terminal record keeps both original j values; only j=0 gains
the new first-zero alternative restriction. Its first-one source stays open.
The two record layouts are attributed structural extensions of source3f1ba.
-/
namespace Actual196C2BOneJZeroFirstZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneGrowingEarlier Actual196C2BOneGrowingSixths
open Actual196C2BOneFifthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroFirstZeroRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneFourSevenFourJZeroFirstZeroHistory
    (t L u v : Nat) (d : Nat → Nat) : Prop :=
  ∃ p H a b c n k m,
    Canonical (orbit 196 (t-1)) p H ∧ 6≤H ∧ t-1<t ∧ H+1=L ∧
    nextWidth (columnSum p H) H=L ∧
    (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum p H) H=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ k<2 ∧ m<2 ∧
    wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+u+9*n,(7+3*u+v)-(5+u)+9*k] ∧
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
    ∧ (a=0 → FirstZeroRemainingBits u v b c n k)

theorem refine_one_four_seven_four_jzero_first_zero
    (t L u v : Nat) (d : Nat → Nat) (hu : u<2) (hv : v<2)
    (old : OneFourSevenFourGrowingHistory t L u (7+3*u+v) d) :
    OneFourSevenFourJZeroFirstZeroHistory t L u v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hw,hmap,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,htail,hcb,hcn,hzero⟩ := old
  have hnew : a=0 → FirstZeroRemainingBits u v b c n k := by
    intro ha0
    have hsub : (7+3*u+v)-(5+u)=2+2*u+v := by omega
    have hp0 : wordPrefix (columnSum p H) 6=
        [10,3,4+9*b,9*c,5+u+9*n,2+2*u+v+9*k] := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero,hsub] using hp
    exact actual_first_zero_terminal_bits (t-1) H u v b c n k p
      hH hu hv hb hc hn hk hcb hcn hpactual hp0
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hw,hmap,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,htail,hcb,hcn,hzero,hnew⟩

theorem one_four_seven_four_jzero_first_zero_preserves_history
    (t L u v : Nat) (d : Nat → Nat)
    (history : OneFourSevenFourJZeroFirstZeroHistory t L u v d) :
    OneFourSevenFourGrowingHistory t L u (7+3*u+v) d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hw,hmap,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,htail,hcb,hcn,hzero,_hnew⟩ := history
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hw,hmap,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,htail,hcb,hcn,hzero⟩

def BOneGrowingTerminalFirstZeroHistory
    (t L j u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ u<2 ∧
  wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u] ∧ 3≤t ∧
  ∃ e f a,
    SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
    SameNongrowingFourStep (t-1) L e f L [4,17,8,18] [2,8,14,8] ∧
    SameNongrowingFourStep (t-2) L f a L [2,8,14,8] [1,4,7,4] ∧
    wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
    wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
    wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
    DecimalDigits.carry (columnSum e L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) 5=1 ∧
    DecimalDigits.carry (columnSum a L) 5=0 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
    DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
    DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u ∧
    11≤L ∧ ∃ v, v<2 ∧
      DecimalDigits.carry (columnSum d L) (L-5)=v ∧
      DecimalDigits.carry (columnSum d L) 6=v ∧
      columnSum a L 5+j*u=7+3*j+3*u+v ∧
      DecimalDigits.carry (columnSum a L) (L-6)+j+u=1+2*j*u ∧
      DecimalDigits.carry (columnSum a L) 6+j*u=j+u ∧
      OneFourSevenFourGrowingHistory (t-3) L u (columnSum a L 5) a
      ∧ (j=0 → OneFourSevenFourJZeroFirstZeroHistory (t-3) L u v a)

theorem refine_bone_growing_terminal_first_zero
    (t L j u : Nat) (d : Nat → Nat)
    (old : BOneGrowingTerminalHistory t L j u d) :
    BOneGrowingTerminalFirstZeroHistory t L j u d := by
  obtain ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming⟩ := old
  have hnew : j=0 →
      OneFourSevenFourJZeroFirstZeroHistory (t-3) L u v a := by
    intro hj0
    have hV : columnSum a L 5=7+3*u+v := by
      simpa only [hj0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
        Nat.zero_add] using hVeq
    have hincoming : OneFourSevenFourGrowingHistory
        (t-3) L u (7+3*u+v) a := by
      simpa only [hV] using incoming
    exact refine_one_four_seven_four_jzero_first_zero
      (t-3) L u v a hu hv hincoming
  exact ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming,hnew⟩

theorem bone_growing_terminal_first_zero_preserves_history
    (t L j u : Nat) (d : Nat → Nat)
    (history : BOneGrowingTerminalFirstZeroHistory t L j u d) :
    BOneGrowingTerminalHistory t L j u d := by
  obtain ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming,_hnew⟩ :=
      history
  exact ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming⟩

#print axioms refine_one_four_seven_four_jzero_first_zero
#print axioms one_four_seven_four_jzero_first_zero_preserves_history
#print axioms refine_bone_growing_terminal_first_zero
#print axioms bone_growing_terminal_first_zero_preserves_history

end Actual196C2BOneJZeroFirstZeroHistory
