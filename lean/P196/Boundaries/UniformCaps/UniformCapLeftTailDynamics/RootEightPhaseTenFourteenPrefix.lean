import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete physical maps for the two surviving phase-ten terminal cells
and the following phase-eleven reverse-prefix guard. All carry inlets are
computed from the SAME source word; no independently selected bit occurs. -/
namespace UniformCapLeftTailDynamics.PhaseTenFourteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase10Prefix (R : List Nat) (z : Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[(z+exitCarry R 0)%10])
    ((6+exitCarry R.reverse ((z+1)/10))::
      (digits R.reverse ((z+1)/10)).reverse)

theorem phase10_five_or_fourteen_prefix
    (R Z : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (h : Accept (leftFrame (tableFrame 10) 1 5 10)
      (R++[z,14,14,14]) (Z++[10,10])) :
    Z=phase10Prefix R z++[10] := by
  have hR : bounded R := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry R 0≤1 := exit_bound R 0 (by decide) hR
  have hq : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  have hr : exitCarry R.reverse ((z+1)/10)≤1 :=
    exit_bound R.reverse ((z+1)/10) hq (by simpa [bounded] using hR)
  have hzq : (z+exitCarry R 0)/10=(z+1)/10 := by
    rcases hz with rfl|rfl <;> omega
  have h14q : (14+(z+1)/10)/10=1 := by
    rcases hz with rfl|rfl <;> decide
  have hsum : (14+(z+1)/10)%10+(z+1)%10=10 := by
    rcases hz with rfl|rfl <;> decide
  have hlo : digits (R++[z,14,14,14]) 0 =
      digits R 0++[(z+exitCarry R 0)%10,(14+(z+1)/10)%10,5,5] := by
    simp [digits_append,digits,hzq,h14q]
  have hhi : (digits (R++[z,14,14,14]).reverse 1).reverse =
      (digits R.reverse ((z+1)/10)).reverse++[(z+1)%10,5,5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (R++[z,14,14,14]).reverse 1 =
      exitCarry R.reverse ((z+1)/10) := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 10).lowIn=0 := rfl
  have hH0 : (tableFrame 10).highLeft0=[6] := rfl
  have hH1 : (tableFrame 10).highLeft1=[7] := rfl
  have hRight : (tableFrame 10).highRight0=[] := rfl
  have hTL : (tableFrame 10).targetLeft=[] := rfl
  have hTR : (tableFrame 10).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (R++[z,14,14,14]).reverse 1=0 then
        (tableFrame 10).highLeft0 else (tableFrame 10).highLeft1) =
      [6+exitCarry R.reverse ((z+1)/10)] := by
    rw [hex]
    by_cases hzero : exitCarry R.reverse ((z+1)/10)=0
    · simp [hzero,hH0]
    · have hone : exitCarry R.reverse ((z+1)/10)=1 := by omega
      simp [hone,hH1]
  have hwnd : window (R++[z,14,14,14]) 0 1 [5]
      [6+exitCarry R.reverse ((z+1)/10)] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hRight,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits R 0++[(z+exitCarry R 0)%10]).length =
      ((6+exitCarry R.reverse ((z+1)/10))::
        (digits R.reverse ((z+1)/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [(14+(z+1)/10)%10,5,5,5])
    (l₂' := [(z+1)%10,5,5,5]) hlen
  have hraw : window (R++[z,14,14,14]) 0 1 [5]
      [6+exitCarry R.reverse ((z+1)/10)] [] =
      phase10Prefix R z++[10,10,10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase10Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd,hsum] using hj
  have he : (phase10Prefix R z++[10])++[10,10,10]=Z++[10,10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact (List.append_cancel_right he).symm

theorem phase11_ten_prefix
    (S Z : List Nat)
    (h : Accept (leftFrame (tableFrame 11) 1 1 2)
      (S++[10,10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned S 1 1++
      [1+exitCarry S 1] ∧ exitCarry S.reverse 1=1 := by
  have hS : bounded S := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry S 1≤1 := exit_bound S 1 (by decide) hS
  have hr : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (by simpa [bounded] using hS)
  have hcq : (10+exitCarry S 1)/10=1 := by omega
  have hcm : (10+exitCarry S 1)%10=exitCarry S 1 := by omega
  have hmod : exitCarry S 1%10=exitCarry S 1 := Nat.mod_eq_of_lt (by omega)
  have hdiv : exitCarry S 1/10=0 := Nat.div_eq_of_lt (by omega)
  have hl : (tableFrame 11).lowIn=1 := rfl
  have hH0 : (tableFrame 11).highLeft0=[] := rfl
  have hH1 : (tableFrame 11).highLeft1=[] := rfl
  have hRight : (tableFrame 11).highRight0.length=1 := rfl
  have hTL : (tableFrame 11).targetLeft=[] := rfl
  have hTR : (tableFrame 11).targetRight.length=1 := rfl
  have hp0 : (tableFrame 11).prefix0=false := rfl
  have hp1 : (tableFrame 11).prefix1=true := rfl
  have hex : exitCarry (S++[10,10,10]).reverse 1 =
      exitCarry S.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (S++[10,10,10]) 1 1 [1] [] [1]=
      Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hRight,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (S++[10,10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned S 1 1++
      [1+exitCarry S 1,2,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,hmod,hdiv,List.append_assoc,Nat.add_comm]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 1++
        [1+exitCarry S 1])++[2,2,2]=Z++[2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hguard : exitCarry S.reverse 1=1 := by
    have hg : (if exitCarry S.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry S.reverse 1≠0 := by
      intro hzero
      simp [hzero] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

#print axioms phase10_five_or_fourteen_prefix
#print axioms phase11_ten_prefix
end UniformCapLeftTailDynamics.PhaseTenFourteenPrefix
