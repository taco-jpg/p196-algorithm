import OneColumnRankBirth
/-! Exact special lambda=2t-1, t=r+3, same Fword as OneColumnRankBirth.
Nword=9·binary E, Uword=9·pal ternary (E+reverse_m E).
Both actual reverse-add clocks and scale11 common endpoint verified; finite component only. -/
namespace Fusion196.RankBirthScaleEleven
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Fusion196.OneColumnRankBirth
def Nword (r:Nat):List Block := [(2*r+6,0),(r+3,10^(r+3)-1),(4*r+11,0),(3*r+8,10^(3*r+8)-1)]
def Uword (r:Nat):List Block := [(2*r+6,10^(2*r+6)-1),(1,8),(r+1,10^(r+1)-1),(2,10),(4*r+9,0),(2,89),(r+1,10^(r+1)-1),(2*r+6,0),(1,1)]
theorem Nbound (r:Nat):Bounded (Nword r):=by
  simp only [Nword,Bounded]
  refine ⟨?_,?_,?_,?_,trivial⟩
  all_goals first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
theorem Nfull (r:Nat):Full (Nword r):=by
  unfold Nword
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_single _ _
  · omega
  · have hpow:(10:Nat)^(3*r+8)=10*10^(3*r+7) := by rw [show 3*r+8=(3*r+7)+1 by omega,Nat.pow_succ]; ac_rfl
    rw [show 3*r+8-1=3*r+7 by omega,hpow]
    have h:0<(10:Nat)^(3*r+7):=Nat.pow_pos (by decide)
    omega
  · exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1)
theorem Ubound (r:Nat):Bounded (Uword r):=by
  simp only [Uword,Bounded]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
theorem Ufull (r:Nat):Full (Uword r):=by
  unfold Uword
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide :0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  exact full_single _ _ (by decide) (by decide) (by decide)
theorem Nnum (r:Nat) : num (Nword r)+(1000000*10^(2*r)+100000000000000000000*10^(7*r))=1000000000*10^(3*r)+10000000000000000000000000000*10^(10*r) := by
  have h0:10^(2*r+6)≤(10:Nat)^(3*r+9) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+20)≤(10:Nat)^(10*r+28) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nword,num,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add]
  try rw [show ((2*r+6)+((r+3)+((4*r+11)+(3*r+8))))=10*r+28 by omega]
  try rw [show ((2*r+6)+((r+3)+(4*r+11)))=7*r+20 by omega]
  try rw [show ((2*r+6)+(r+3))=3*r+9 by omega]
  simp only [show (10:Nat)^(2*r+6)=1000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+9)=1000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+20)=100000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega
theorem Nback (r:Nat) : backwards (Nword r)+(1+10000000000000000000*10^(7*r))=100000000*10^(3*r)+10000000000000000000000*10^(8*r) := by
  have h0:10^(0)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+19)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nword,backwards,scale_eq,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,reverse_nines,reverse_zero]
  try simp only [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add]
  try rw [show (((r+3)+((4*r+11)+(3*r+8)))+(2*r+6))=10*r+28 by omega]
  try rw [show (((4*r+11)+(3*r+8))+(r+3))=8*r+22 by omega]
  try rw [show ((r+3)+((4*r+11)+(3*r+8)))=8*r+22 by omega]
  try rw [show ((3*r+8)+(4*r+11))=7*r+19 by omega]
  try rw [show ((4*r+11)+(3*r+8))=7*r+19 by omega]
  simp only [Nat.zero_add] at *
  simp only [show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega
theorem Unum (r:Nat) : num (Uword r)+(1+1000000*10^(2*r)+110000000000000000000*10^(7*r))=1100000000*10^(3*r)+10000000000000000000000*10^(8*r)+10000000000000000000000000000*10^(10*r) := by
  have h0:10^(0)≤(10:Nat)^(2*r+6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(2*r+7)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(7*r+21)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Uword,num,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add]
  try rw [show ((2*r+6)+((1)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1)))))))))=10*r+29 by omega]
  try rw [show ((2*r+6)+((1)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+(2*r+6))))))))=10*r+28 by omega]
  try rw [show ((2*r+6)+((1)+((r+1)+((2)+((4*r+9)+((2)+(r+1)))))))=8*r+22 by omega]
  try rw [show ((2*r+6)+((1)+((r+1)+((2)+((4*r+9)+(2))))))=7*r+21 by omega]
  try rw [show ((2*r+6)+((1)+((r+1)+((2)+(4*r+9)))))=7*r+19 by omega]
  try rw [show ((2*r+6)+((1)+((r+1)+(2))))=3*r+10 by omega]
  try rw [show ((2*r+6)+((1)+(r+1)))=3*r+8 by omega]
  try rw [show ((2*r+6)+(1))=2*r+7 by omega]
  simp only [show (10:Nat)^(2*r+6)=1000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+7)=10000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+10)=10000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+21)=1000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+29)=100000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega
theorem Uback (r:Nat) : backwards (Uword r)+(10000000*10^(2*r)+990000000000000000000*10^(7*r)+10000000000000000000000*10^(8*r))=1+9900000000*10^(3*r)+100000000000000000000000000000*10^(10*r) := by
  have h0:10^(2*r+7)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+21)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(8*r+23)≤(10:Nat)^(10*r+29) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Uword,backwards,scale_eq,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,reverse_nines,reverse_zero,show paddedReverse 1 8=8 by decide +kernel,show paddedReverse 2 10=1 by decide +kernel,show paddedReverse 2 89=98 by decide +kernel,show paddedReverse 1 1=1 by decide +kernel]
  try simp only [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add]
  try rw [show (((1)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1))))))))+(2*r+6))=10*r+29 by omega]
  try rw [show (((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1)))))))+(1))=8*r+23 by omega]
  try rw [show ((1)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1))))))))=8*r+23 by omega]
  try rw [show (((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1))))))+(r+1))=8*r+22 by omega]
  try rw [show ((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1)))))))=8*r+22 by omega]
  try rw [show (((4*r+9)+((2)+((r+1)+((2*r+6)+(1)))))+(2))=7*r+21 by omega]
  try rw [show ((2)+((4*r+9)+((2)+((r+1)+((2*r+6)+(1))))))=7*r+21 by omega]
  try rw [show (((2)+((r+1)+((2*r+6)+(1))))+(4*r+9))=7*r+19 by omega]
  try rw [show ((4*r+9)+((2)+((r+1)+((2*r+6)+(1)))))=7*r+19 by omega]
  try rw [show (((r+1)+((2*r+6)+(1)))+(2))=3*r+10 by omega]
  try rw [show ((2)+((r+1)+((2*r+6)+(1))))=3*r+10 by omega]
  try rw [show (((2*r+6)+(1))+(r+1))=3*r+8 by omega]
  try rw [show ((r+1)+((2*r+6)+(1)))=3*r+8 by omega]
  try rw [show ((1)+(2*r+6))=2*r+7 by omega]
  try rw [show ((2*r+6)+(1))=2*r+7 by omega]
  simp only [show (10:Nat)^(2*r+7)=10000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+10)=10000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+21)=1000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+23)=100000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+29)=100000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega
theorem actual_scale_relay (r:Nat):step (num (Nword r))=num (Uword r) ∧ step (num (Uword r))=num (Fword r) := by
  refine ⟨?_,?_⟩
  · rw [step,actual_reverse _ (Nbound r) (Nfull r)]
    have h1:=Nnum r
    have h2:=Nback r
    have h3:=Unum r
    omega
  · rw [step,actual_reverse _ (Ubound r) (Ufull r)]
    have h1:=Unum r
    have h2:=Uback r
    have h3:=Fnum r
    omega
theorem same_scale (r:Nat):num (Fword r)=11*num (Nword r):=by
  have h1:=Nnum r
  have h2:=Fnum r
  omega
theorem safeN (r:Nat):¬Palindrome (num (Nword r)):=by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (Nbound r) (Nfull r)] at hp
  have hn:=Nnum r
  have hb:=Nback r
  omega
theorem safeU (r:Nat):¬Palindrome (num (Uword r)):=by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (Ubound r) (Ufull r)] at hp
  have hn:=Unum r
  have hb:=Uback r
  omega
theorem widths (r:Nat):width (Nword r)=10*r+28 ∧ width (Uword r)=10*r+29:=by
  simp only [Nword,Uword,width]
  omega
#print axioms Nfull
#print axioms Ufull
#print axioms actual_scale_relay
#print axioms same_scale
#print axioms safeN
#print axioms safeU
#print axioms widths
end Fusion196.RankBirthScaleEleven
