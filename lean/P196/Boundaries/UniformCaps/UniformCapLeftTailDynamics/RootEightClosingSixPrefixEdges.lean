import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete prefixes across the genuine closing/opening boundary for
root suffix [12,6,0,8,6,2]. Every displayed prefix is part of the SAME
full accepted word. The high inlet into the opening prefix is one. -/
namespace UniformCapLeftTailDynamics.ClosingSixCoupling
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def openingPrefix (P : List Nat) : List Nat :=
  List.zipWith (·+·) (digits P 1++[2+exitCarry P 1])
    ((3+exitCarry P.reverse 1)::(digits P.reverse 1).reverse)

/-- The complete opening target, including its inward prefix. The selected
physical pad3/4 and the actual high inlet1 are retained in openingPrefix. -/
theorem phase0_six_twelve_successor (P W : List Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[12,6,0,8,6,2,2,2]) (W++[4,4])) :
    W=openingPrefix P++[9,6,8,14,8] := by
  have hp : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hb : exitCarry P.reverse 1≤1 :=
    exit_bound P.reverse 1 (by decide) (by simpa [bounded] using hp)
  have haq : (12+exitCarry P 1)/10=1 := by omega
  have ham : (12+exitCarry P 1)%10=2+exitCarry P 1 := by omega
  have hlo : digits (P++[12,6,0,8,6,2,2,2]) 1 =
      digits P 1++[2+exitCarry P 1,7,0,8,6,2,2,2] := by
    simp [digits_append,digits,haq,ham]
  have hhi : (digits (P++[12,6,0,8,6,2,2,2]).reverse 0).reverse =
      (digits P.reverse 1).reverse++[2,6,0,8,6,2,2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (P++[12,6,0,8,6,2,2,2]).reverse 0 =
      exitCarry P.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (P++[12,6,0,8,6,2,2,2]).reverse 0=0 then
        (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1) =
      [3+exitCarry P.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry P.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry P.reverse 1=1 := by omega
      simp [he,hH1]
  have hw : window (P++[12,6,0,8,6,2,2,2]) 1 0 [2]
      [3+exitCarry P.reverse 1] []=W++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits P 1++[2+exitCarry P 1]).length =
      ((3+exitCarry P.reverse 1)::(digits P.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [7,0,8,6,2,2,2,2]) (l₂' := [2,6,0,8,6,2,2,2]) hlen
  have hraw : window (P++[12,6,0,8,6,2,2,2]) 1 0 [2]
      [3+exitCarry P.reverse 1] [] =
      openingPrefix P++[9,6,8,14,8,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [openingPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (openingPrefix P++[9,6,8,14,8])++[4,4,4]=W++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

/-- A complete closing-prefix equation before the final scalar inverse.
The physical target head13 remains on the right side. -/
theorem phase227_twelve_prefix (P R : List Nat) (s j : Nat)
    (hin : (s+exitCarry P 1)/10=1)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[s,12,9,13,12,10,10]) (R++[j,6,0,8,6,2,2,2])) :
    List.zipWith (·+·) (digits P 1)
        (digits P.reverse ((s+1)/10)).reverse ++
        [(s+exitCarry P 1)%10+(s+1)%10] = [13]++R++[j] ∧
      exitCarry P.reverse ((s+1)/10)=0 := by
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTL : (tableFrame 75).targetLeft=[13] := rfl
  have hTR : (tableFrame 75).targetRight.length=0 := rfl
  have hp0 : (tableFrame 75).prefix0=true := rfl
  have hp1 : (tableFrame 75).prefix1=false := rfl
  have hlo : digits (P++[s,12,9,13,12,10,10]) 1 =
      digits P 1++[(s+exitCarry P 1)%10,3,0,4,3,1,1] := by
    simp [digits_append,digits,hin]
  have hhi : (digits (P++[s,12,9,13,12,10,10]).reverse 1).reverse =
      (digits P.reverse ((s+1)/10)).reverse++[(s+1)%10,3,0,4,3,1,1] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (P++[s,12,9,13,12,10,10]).reverse 1 =
      exitCarry P.reverse ((s+1)/10) := by
    simp [List.reverse_append,exitCarry]
  have hw : window (P++[s,12,9,13,12,10,10]) 1 1 [1] [] [1] =
      [13]++R++[j,6,0,8,6,2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.append_assoc,
      List.cons_append,List.nil_append,List.append_nil] using h.2.2.1
  let B := List.zipWith (·+·) (digits P 1)
    (digits P.reverse ((s+1)/10)).reverse
  have hlen : (digits P 1).length =
      (digits P.reverse ((s+1)/10)).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [(s+exitCarry P 1)%10,3,0,4,3,1,1,1])
    (l₂' := [(s+1)%10,3,0,4,3,1,1,1]) hlen
  have hraw : window (P++[s,12,9,13,12,10,10]) 1 1 [1] [] [1] =
      B++[(s+exitCarry P 1)%10+(s+1)%10,6,0,8,6,2,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [B,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.reduceAdd] using hj
  have he :
      (B++[(s+exitCarry P 1)%10+(s+1)%10])++[6,0,8,6,2,2,2] =
      (([13]++R)++[j])++[6,0,8,6,2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hprefix : exitCarry P.reverse ((s+1)/10)=0 := by
    have hg : (if exitCarry P.reverse ((s+1)/10)=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry P.reverse ((s+1)/10)=0
    · exact hz
    · simp [hz] at hg
  exact ⟨List.append_cancel_right he,hprefix⟩

#print axioms phase0_six_twelve_successor
#print axioms phase227_twelve_prefix
end UniformCapLeftTailDynamics.ClosingSixCoupling
