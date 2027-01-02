import BinaryTernaryRelay
namespace Fusion196.MovingRankRepick
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.BoundaryContactArithmetic Fusion196.DerivativeAmplitudeReset
open Fusion196.BinaryTernaryRelay
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def H (r s : Nat) := pow (2*r+s+23)
def Y (r s : Nat) := pow (r+6)*(pow (s+8)-1)

def w3 (r s : Nat) := wrap 4 1089 1089 (r+2) (r+3) 6 219989 (s+8)
theorem w3_bound (r s : Nat) : Bounded (w3 r s) := by
  unfold w3
  apply wrap_bound <;> decide
theorem w3_full (r s : Nat) : Full (w3 r s) := by
  unfold w3
  apply wrap_full <;> decide
theorem w3_width (r s : Nat) : width (w3 r s)=2*r+s+27 := by
  unfold w3
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem w3_num (r s : Nat) : num (w3 r s)=1089*H r s+1089+219989*Y r s := by
  unfold w3
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 4+(r+2)=r+6 by omega,show r+6+(s+8)+6+(r+3)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
private theorem w3_ph : phi 6 219989=110088 := by decide +kernel
private theorem w3_rt : paddedReverse 4 1089=9801 := by decide +kernel
private theorem w3_rl : paddedReverse 4 1089=9801 := by decide +kernel
theorem w3_back (r s : Nat) : backwards (w3 r s)=9801*H r s+9801+1100880*Y r s := by
  unfold w3
  rw [wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 4+(r+3)=r+7 by omega, show 4+(r+2)+(s+8)+6+(r+3)=2*r+s+23 by omega,w3_ph]
  simp only [w3_rt, w3_rl]
  rw [show r+7=(r+6)+1 by omega,pow_add]
  change 9801+pow (r+6)*10*110088*(pow (s+8)-1)+pow (2*r+s+23)*9801 = _
  rw [show (1100880:Nat)=10*110088 by decide]
  unfold H Y
  ac_rfl
theorem w3_safe (r s : Nat) : ¬Palindrome (num (w3 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (w3_bound r s) (w3_full r s) <;> decide +kernel

def w4 (r s : Nat) := wrap 5 10890 10890 (r+1) (r+2) 7 1320869 (s+8)
theorem w4_bound (r s : Nat) : Bounded (w4 r s) := by
  unfold w4
  apply wrap_bound <;> decide
theorem w4_full (r s : Nat) : Full (w4 r s) := by
  unfold w4
  apply wrap_full <;> decide
theorem w4_width (r s : Nat) : width (w4 r s)=2*r+s+28 := by
  unfold w4
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem w4_num (r s : Nat) : num (w4 r s)=10890*H r s+10890+1320869*Y r s := by
  unfold w4
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega,show r+6+(s+8)+7+(r+2)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
private theorem w4_ph : phi 7 1320869=1319769 := by decide +kernel
private theorem w4_rt : paddedReverse 5 10890=9801 := by decide +kernel
private theorem w4_rl : paddedReverse 5 10890=9801 := by decide +kernel
theorem w4_back (r s : Nat) : backwards (w4 r s)=9801*H r s+9801+13197690*Y r s := by
  unfold w4
  rw [wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+2)=r+7 by omega, show 5+(r+1)+(s+8)+7+(r+2)=2*r+s+23 by omega,w4_ph]
  simp only [w4_rt, w4_rl]
  rw [show r+7=(r+6)+1 by omega,pow_add]
  change 9801+pow (r+6)*10*1319769*(pow (s+8)-1)+pow (2*r+s+23)*9801 = _
  rw [show (13197690:Nat)=10*1319769 by decide]
  unfold H Y
  ac_rfl
theorem w4_safe (r s : Nat) : ¬Palindrome (num (w4 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (w4_bound r s) (w4_full r s) <;> decide +kernel

def q4 (r s : Nat) := wrap 5 19890 10800 (r+1) (r+1) 8 11320870 (s+8)
theorem q4_bound (r s : Nat) : Bounded (q4 r s) := by
  unfold q4
  apply wrap_bound <;> decide
theorem q4_full (r s : Nat) : Full (q4 r s) := by
  unfold q4
  apply wrap_full <;> decide
theorem q4_width (r s : Nat) : width (q4 r s)=2*r+s+28 := by
  unfold q4
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem q4_num (r s : Nat) : num (q4 r s)=10800*H r s+19890+11320870*Y r s := by
  unfold q4
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega,show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
private theorem q4_ph : phi 8 11320870=3197689 := by decide +kernel
private theorem q4_rt : paddedReverse 5 10800=801 := by decide +kernel
private theorem q4_rl : paddedReverse 5 19890=9891 := by decide +kernel
theorem q4_back (r s : Nat) : backwards (q4 r s)=9891*H r s+801+3197689*Y r s := by
  unfold q4
  rw [wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega, show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega,q4_ph]
  simp only [q4_rt, q4_rl]
  unfold H Y
  ac_rfl
theorem q4_safe (r s : Nat) : ¬Palindrome (num (q4 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (q4_bound r s) (q4_full r s) <;> decide +kernel

def w5 (r s : Nat) := wrap 5 20691 20691 (r+1) (r+1) 8 14518559 (s+8)
theorem w5_bound (r s : Nat) : Bounded (w5 r s) := by
  unfold w5
  apply wrap_bound <;> decide
theorem w5_full (r s : Nat) : Full (w5 r s) := by
  unfold w5
  apply wrap_full <;> decide
theorem w5_width (r s : Nat) : width (w5 r s)=2*r+s+28 := by
  unfold w5
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem w5_num (r s : Nat) : num (w5 r s)=20691*H r s+20691+14518559*Y r s := by
  unfold w5
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega,show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
private theorem w5_ph : phi 8 14518559=14418459 := by decide +kernel
private theorem w5_rt : paddedReverse 5 20691=19602 := by decide +kernel
private theorem w5_rl : paddedReverse 5 20691=19602 := by decide +kernel
theorem w5_back (r s : Nat) : backwards (w5 r s)=19602*H r s+19602+14418459*Y r s := by
  unfold w5
  rw [wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega, show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega,w5_ph]
  simp only [w5_rt, w5_rl]
  unfold H Y
  ac_rfl
theorem w5_safe (r s : Nat) : ¬Palindrome (num (w5 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (w5_bound r s) (w5_full r s) <;> decide +kernel

def q5 (r s : Nat) := wrap 5 39691 20600 (r+1) (r+1) 8 24518560 (s+8)
theorem q5_bound (r s : Nat) : Bounded (q5 r s) := by
  unfold q5
  apply wrap_bound <;> decide
theorem q5_full (r s : Nat) : Full (q5 r s) := by
  unfold q5
  apply wrap_full <;> decide
theorem q5_width (r s : Nat) : width (q5 r s)=2*r+s+28 := by
  unfold q5
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem q5_num (r s : Nat) : num (q5 r s)=20600*H r s+39691+24518560*Y r s := by
  unfold q5
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega,show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
private theorem q5_ph : phi 8 24518560=4418458 := by decide +kernel
private theorem q5_rt : paddedReverse 5 20600=602 := by decide +kernel
private theorem q5_rl : paddedReverse 5 39691=19693 := by decide +kernel
theorem q5_back (r s : Nat) : backwards (q5 r s)=19693*H r s+602+4418458*Y r s := by
  unfold q5
  rw [wrap_rev _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega, show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega,q5_ph]
  simp only [q5_rt, q5_rl]
  unfold H Y
  ac_rfl
theorem q5_safe (r s : Nat) : ¬Palindrome (num (q5 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (q5_bound r s) (q5_full r s) <;> decide +kernel

def w6 (r s : Nat) := wrap 5 40293 40293 (r+1) (r+1) 8 28937018 (s+8)
theorem w6_bound (r s : Nat) : Bounded (w6 r s) := by
  unfold w6
  apply wrap_bound <;> decide
theorem w6_full (r s : Nat) : Full (w6 r s) := by
  unfold w6
  apply wrap_full <;> decide
theorem w6_width (r s : Nat) : width (w6 r s)=2*r+s+28 := by
  unfold w6
  rw [wrap_width _ _ _ _ _ _ _ _ (by omega)]
  omega
theorem w6_num (r s : Nat) : num (w6 r s)=40293*H r s+40293+28937018*Y r s := by
  unfold w6
  rw [wrap_num _ _ _ _ _ _ _ _ (by decide) (by decide) (by omega)]
  rw [show 5+(r+1)=r+6 by omega,show r+6+(s+8)+8+(r+1)=2*r+s+23 by omega]
  unfold H Y
  ac_rfl
theorem w6_safe (r s : Nat) : ¬Palindrome (num (w6 r s)) := by
  apply wrap_safe _ _ _ _ _ _ _ _ (w6_bound r s) (w6_full r s) <;> decide +kernel

theorem source_eq (r s : Nat) : w3 r s = Fusion196.BinaryTernaryRelay.w3 (r+2) (s+2) := by
  unfold w3 Fusion196.BinaryTernaryRelay.w3
  congr 1 <;> omega
theorem relay (r s : Nat) : step (num (w3 r s))=num (w4 r s) ∧ step (num (w4 r s))=num (w5 r s) ∧ step (num (q4 r s))=num (w5 r s) ∧ step (num (w5 r s))=num (w6 r s) ∧ step (num (q5 r s))=num (w6 r s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [step,actual_reverse _ (w3_bound r s) (w3_full r s),w3_num,w3_back,w4_num]
    omega
  · rw [step,actual_reverse _ (w4_bound r s) (w4_full r s),w4_num,w4_back,w5_num]
    omega
  · rw [step,actual_reverse _ (q4_bound r s) (q4_full r s),q4_num,q4_back,w5_num]
    omega
  · rw [step,actual_reverse _ (w5_bound r s) (w5_full r s),w5_num,w5_back,w6_num]
    omega
  · rw [step,actual_reverse _ (q5_bound r s) (q5_full r s),q5_num,q5_back,w6_num]
    omega

private theorem Hshift (r s : Nat) : H (r+1) s=100*H r s := by
  unfold H
  rw [show 2*(r+1)+s+23=(2*r+s+23)+2 by omega,pow_add]
  change pow (2*r+s+23)*100=_
  ac_rfl
private theorem Yshift (r s : Nat) : Y (r+1) s=10*Y r s := by
  unfold Y
  rw [show r+1+6=(r+6)+1 by omega,pow_succ]
  ac_rfl
theorem q4_repack (r s : Nat) : num (q4 r s)=108*H (r+1) s+19890+1132087*Y (r+1) s := by
  rw [q4_num,Hshift,Yshift]
  omega
theorem q5_repack (r s : Nat) : num (q5 r s)=206*H (r+1) s+39691+2451856*Y (r+1) s := by
  rw [q5_num,Hshift,Yshift]
  omega
/-- All involved words are full, and the actual common-next targets are nonpalindromic. -/
theorem safe_widths (r s : Nat) :
    ¬Palindrome (num (w3 r s)) ∧ ¬Palindrome (num (w4 r s)) ∧
    ¬Palindrome (num (q4 r s)) ∧ ¬Palindrome (num (w5 r s)) ∧
    ¬Palindrome (num (q5 r s)) ∧ ¬Palindrome (num (w6 r s)) ∧
    width (q4 r s)=width (Fusion196.BinaryTernaryRelay.w0 (r+2) (s+2))+3 ∧
    width (q5 r s)=width (q4 r s) := by
  refine ⟨w3_safe r s,w4_safe r s,q4_safe r s,w5_safe r s,q5_safe r s,w6_safe r s,?_,?_⟩
  · obtain ⟨h,_,_,_,_⟩:=Fusion196.BinaryTernaryRelay.actual_widths (r+2) (s+2)
    rw [q4_width,h]
    omega
  · rw [q5_width,q4_width]
#print axioms q4_repack
#print axioms q5_repack
#print axioms relay
#print axioms source_eq
#print axioms w3_safe
#print axioms w4_safe
#print axioms w5_safe
#print axioms q4_width
#print axioms q5_width
#print axioms q4_safe
#print axioms q5_safe
#print axioms w6_safe
end Fusion196.MovingRankRepick
