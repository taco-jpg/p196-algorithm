import P196.Actual196C2BOneJZeroCaseThreeObstruction
import P196.Actual196C2BOneGrowingTerminalIncoming

/-!
The new third-form guarded exclusion is attached to the SAME terminal retained
by the complete original BOneGrowingTerminalHistory. The old existential
layout, incoming record, witnesses, all maps and every original bit remain
literal fields. Only original j=0,u=1 gains the derived absence of the
[10,3,13,0,15,13+v] growing predecessor for either fresh bit v.
The original v witness is retained separately and is not identified with this
universally quantified predecessor parameter. No FirstHitSegment entrance is
asserted. The original-history import remains an explicit pending dependency;
the standalone actual obstruction does not depend on it.
-/
namespace Actual196C2BOneJZeroCaseThreeHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneGrowingEarlier Actual196C2BOneGrowingSixths
open Actual196C2BOneFifthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroCaseThreeObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SameTerminalCaseThreeFree (t L : Nat) (d : Nat → Nat) : Prop :=
  ∀ (p : Nat → Nat) (H v : Nat),
    Canonical (orbit 196 (t-1)) p H →
    H+1=L →
    (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) →
    DecimalDigits.carry (columnSum p H) H=1 →
    v<2 →
    wordPrefix (columnSum p H) 6≠[10,3,13,0,15,13+v]

theorem actual_terminal_case_three_free
    (t L : Nat) (d : Nat → Nat)
    (hL : 11≤L) (ht : 0<t) (hd : Canonical (orbit 196 t) d L)
    (hr : DecimalDigits.carry (columnSum d L) (L-6)=0) :
    SameTerminalCaseThreeFree t L d := by
  intro p H v hp hHL hmap hmode hv hprefix
  have htime : (t-1)+1=t := by omega
  have hcurrent : Canonical (orbit 196 ((t-1)+1)) d L := by
    rw [htime]
    exact hd
  exact actual_ten_three_thirteen_zero_fifteen_high_sixth_guarded_impossible
    (t-1) H L v p d (by omega) hv hp hcurrent hHL hmap hmode hprefix hr

def BOneGrowingTerminalCaseThreeHistory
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
      ∧ (j=0 → u=1 → SameTerminalCaseThreeFree (t-3) L a)

theorem refine_bone_growing_terminal_case_three
    (t L j u : Nat) (d : Nat → Nat)
    (old : BOneGrowingTerminalHistory t L j u d) :
    BOneGrowingTerminalCaseThreeHistory t L j u d := by
  obtain ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming⟩ := old
  have hacurrent : Canonical (orbit 196 (t-3)) a L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using ha.1
  have htime : 0<t-3 := by
    obtain ⟨_p,_H,_a,_b,_c,_n,_k,_m,_hp,_hH,hstrict,_rest⟩ := incoming
    omega
  have hnew : j=0 → u=1 → SameTerminalCaseThreeFree (t-3) L a := by
    intro hj0 hu1
    have hreverse : DecimalDigits.carry (columnSum a L) (L-6)=0 := by
      have h := ha6
      simp only [hj0,hu1,Nat.zero_mul,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at h
      omega
    exact actual_terminal_case_three_free (t-3) L a hL11 htime hacurrent hreverse
  exact ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming,hnew⟩

theorem bone_growing_terminal_case_three_preserves_history
    (t L j u : Nat) (d : Nat → Nat)
    (history : BOneGrowingTerminalCaseThreeHistory t L j u d) :
    BOneGrowingTerminalHistory t L j u d := by
  obtain ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming,_hnew⟩ :=
      history
  exact ⟨hd,hL7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hL11,v,hv,hr5,hl6,hVeq,ha6,hal6,incoming⟩

#print axioms actual_terminal_case_three_free
#print axioms refine_bone_growing_terminal_case_three
#print axioms bone_growing_terminal_case_three_preserves_history

end Actual196C2BOneJZeroCaseThreeHistory
