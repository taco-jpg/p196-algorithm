import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse

/-! Complete physical opening maps for the sixth-eighteen branch.
Every raw law retains the actual full source, both collars, selected pad,
target border and reverse prefix guard. -/
namespace UniformCapLeftTailDynamics.ClosingSixEighteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def openingPrefix (P : List Nat) : List Nat :=
  List.zipWith (·+·) (digits P 1++[8+exitCarry P 1])
    ((3+exitCarry P.reverse 1)::(digits P.reverse 1).reverse)

/-- The complete opening target, including its inward prefix. The selected
physical pad3/4 and the actual high inlet1 are retained in openingPrefix. -/
theorem phase0_six_eighteen_successor (P W : List Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,6,0,8,6,2,2,2]) (W++[4,4])) :
    W=openingPrefix P++[15,6,8,14,8] := by
  have hp : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hb : exitCarry P.reverse 1≤1 :=
    exit_bound P.reverse 1 (by decide) (by simpa [bounded] using hp)
  have haq : (18+exitCarry P 1)/10=1 := by omega
  have ham : (18+exitCarry P 1)%10=8+exitCarry P 1 := by omega
  have hlo : digits (P++[18,6,0,8,6,2,2,2]) 1 =
      digits P 1++[8+exitCarry P 1,7,0,8,6,2,2,2] := by
    simp [digits_append,digits,haq,ham]
  have hhi : (digits (P++[18,6,0,8,6,2,2,2]).reverse 0).reverse =
      (digits P.reverse 1).reverse++[8,6,0,8,6,2,2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (P++[18,6,0,8,6,2,2,2]).reverse 0 =
      exitCarry P.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (P++[18,6,0,8,6,2,2,2]).reverse 0=0 then
        (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1) =
      [3+exitCarry P.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry P.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry P.reverse 1=1 := by omega
      simp [he,hH1]
  have hw : window (P++[18,6,0,8,6,2,2,2]) 1 0 [2]
      [3+exitCarry P.reverse 1] []=W++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits P 1++[8+exitCarry P 1]).length =
      ((3+exitCarry P.reverse 1)::(digits P.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [7,0,8,6,2,2,2,2]) (l₂' := [8,6,0,8,6,2,2,2]) hlen
  have hraw : window (P++[18,6,0,8,6,2,2,2]) 1 0 [2]
      [3+exitCarry P.reverse 1] [] =
      openingPrefix P++[15,6,8,14,8,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [openingPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (openingPrefix P++[15,6,8,14,8])++[4,4,4]=W++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

def phase2Prefix (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[1+exitCarry B 0])
    ((4+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

theorem phase1_fifteen_six_high_prefix (R W : List Nat)
    (hin : exitCarry R 1=1)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (R++[15,6,8,14,8,4,4]) (W++[8,8])) :
    W=N152CarrySeparation.NeutralRunInverse.aligned R 1 1++
      [11,13,17,8,17] ∧ exitCarry R.reverse 1=1 := by
  have hR : bounded R := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hb : exitCarry R.reverse 1≤1 :=
    exit_bound R.reverse 1 (by decide) (by simpa [bounded] using hR)
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hRight : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hp0 : (tableFrame 1).prefix0=false := rfl
  have hp1 : (tableFrame 1).prefix1=true := rfl
  have hex : exitCarry (R++[15,6,8,14,8,4,4]).reverse 0 =
      exitCarry R.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hw : window (R++[15,6,8,14,8,4,4]) 1 0 [4] [] [4] =
      W++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hRight,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (R++[15,6,8,14,8,4,4]) 1 0 [4] [] [4] =
      N152CarrySeparation.NeutralRunInverse.aligned R 1 1++
        [11,13,17,8,17,8,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hin]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1++
        [11,13,17,8,17])++[8,8,8]=W++[8,8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry R.reverse 1=1 := by
    have hg : (if exitCarry R.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry R.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

theorem phase2_eleven_thirteen_prefix (B W : List Nat)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (B++[11,13,17,8,17,8,8]) (W++[16,16])) :
    W=phase2Prefix B++[6,12,16,16] := by
  have hB : bounded B := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have ha : exitCarry B 0≤1 := exit_bound B 0 (by decide) hB
  have hq : (11+exitCarry B 0)/10=1 := by omega
  have hm : (11+exitCarry B 0)%10=1+exitCarry B 0 := by omega
  have hc : exitCarry B.reverse 1≤1 :=
    exit_bound B.reverse 1 (by decide) (by simpa [bounded] using hB)
  have hlo : digits (B++[11,13,17,8,17,8,8]) 0 =
      digits B 0++[1+exitCarry B 0,4,8,9,7,9,8] := by
    simp [digits_append,digits,hq,hm]
  have hhi : (digits (B++[11,13,17,8,17,8,8]).reverse 0).reverse =
      (digits B.reverse 1).reverse++[2,4,7,9,7,8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (B++[11,13,17,8,17,8,8]).reverse 0 =
      exitCarry B.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (B++[11,13,17,8,17,8,8]).reverse 0=0 then
        (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1) =
      [4+exitCarry B.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry B.reverse 1=0
    · simp [hz,hH0]
    · have h1 : exitCarry B.reverse 1=1 := by omega
      simp [h1,hH1]
  have hw : window (B++[11,13,17,8,17,8,8]) 0 0 [8]
      [4+exitCarry B.reverse 1] []=W++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits B 0++[1+exitCarry B 0]).length =
      ((4+exitCarry B.reverse 1)::(digits B.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4,8,9,7,9,8,8]) (l₂' := [2,4,7,9,7,8,8]) hlen
  have hraw : window (B++[11,13,17,8,17,8,8]) 0 0 [8]
      [4+exitCarry B.reverse 1] [] =
      phase2Prefix B++[6,12,16,16,16,16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase2Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (phase2Prefix B++[6,12,16,16])++[16,16,16] =
      W++[16,16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

theorem phase3_six_twelve_low_prefix (C W : List Nat)
    (hin : exitCarry C 1=0)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (C++[6,12,16,16,16,16]) (W++[14,14])) :
    W=N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
      [13,5,14,14] ∧ exitCarry C.reverse 0=1 := by
  have hC : bounded C := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hk : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  have hc : exitCarry C.reverse 0≤1 :=
    exit_bound C.reverse 0 (by decide) (by simpa [bounded] using hC)
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hp0 : (tableFrame 3).prefix0=false := rfl
  have hp1 : (tableFrame 3).prefix1=true := rfl
  have hex : exitCarry (C++[6,12,16,16,16,16]).reverse 1 =
      exitCarry C.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hw : window (C++[6,12,16,16,16,16]) 1 1 [7] [] [7] =
      W++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (C++[6,12,16,16,16,16]) 1 1 [7] [] [7] =
      N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
        [13,5,14,14,14,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hin]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
        [13,5,14,14])++[14,14,14]=W++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry C.reverse 0=1 := by
    have hg : (if exitCarry C.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry C.reverse 0≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

#print axioms phase0_six_eighteen_successor
#print axioms phase1_fifteen_six_high_prefix
#print axioms phase2_eleven_thirteen_prefix
#print axioms phase3_six_twelve_low_prefix
end UniformCapLeftTailDynamics.ClosingSixEighteenPrefix
