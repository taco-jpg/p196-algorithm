import KTimesElevenRelay
/-! Special lambda=2t-1, t=r+3. Original decimal block semantics.
Dword: 1 0^(2t-2) 10 9^(t-2) 89 0^(4t-3) 10 9^(t-2) 88 9^(2t-1).
Proof of actual two-step safe rank birth only; no recurrence or K-component link.
-/
namespace Fusion196.OneColumnRankBirth
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Dword (r:Nat):List Block :=
 [(2*r+5,10^(2*r+5)-1),(2,88),(r+1,10^(r+1)-1),(2,10),(4*r+9,0),
  (2,89),(r+1,10^(r+1)-1),(2,10),(2*r+4,0),(1,1)]
def Fword (r:Nat):List Block :=
 [(2*r+6,0),(2,89),(r+1,10^(r+1)-1),(2,10),(4*r+9,0),
  (2,89),(3*r+6,10^(3*r+6)-1),(2,10)]
def Tword (r:Nat):List Block :=
 [(2,1),(2*r+4,10^(2*r+4)-1),(2,88),(r,10^r-1),(3,208),(4*r+8,0),
  (3,791),(r,10^r-1),(2,98),(2*r+4,0),(2,11)]

theorem Dbound (r:Nat):Bounded (Dword r) := by
  simp only [Dword,Bounded]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide : 0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
theorem Fbound (r:Nat):Bounded (Fword r) := by
  simp only [Fword,Bounded]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide : 0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
theorem Tbound (r:Nat):Bounded (Tword r) := by
  simp only [Tword,Bounded]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide : 0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
theorem Dfull (r:Nat):Full (Dword r) := by
  unfold Dword
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  exact full_single _ _ (by decide) (by decide) (by decide)
theorem Ffull (r:Nat):Full (Fword r) := by
  unfold Fword
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  exact full_single _ _ (by decide) (by decide) (by decide)
theorem Tfull (r:Nat):Full (Tword r) := by
  unfold Tword
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  apply full_cons
  · first | decide | exact Nat.sub_lt (Nat.pow_pos (by decide : 0<(10:Nat))) (by decide :0<1) | exact Nat.pow_pos (by decide :0<(10:Nat))
  exact full_single _ _ (by decide) (by decide) (by decide)
theorem width_D (r:Nat):width (Dword r)=10*r+29 := by simp only [Dword,width];omega
theorem width_F (r:Nat):width (Fword r)=10*r+30 := by simp only [Fword,width];omega
theorem width_T (r:Nat):width (Tword r)=10*r+30 := by simp only [Tword,width];omega

theorem Dnum (r:Nat) : num (Dword r) + (1+1100000*10^(2*r)+110000000000000000000*10^(7*r)) = 1100000000*10^(3*r)+110000000000000000000000*10^(8*r)+10000000000000000000000000000*10^(10*r) := by
  have h0:10^(0)≤(10:Nat)^(2*r+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(2*r+7)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(7*r+21)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Dword,num,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add]
  simp only [show (2*r+5)+(2)=2*r+7 by omega,show (2*r+5)+((2)+(r+1))=3*r+8 by omega,show (2*r+5)+((2)+((r+1)+(2)))=3*r+10 by omega,show (2*r+5)+((2)+((r+1)+((2)+(4*r+9))))=7*r+19 by omega,show (2*r+5)+((2)+((r+1)+((2)+((4*r+9)+(2)))))=7*r+21 by omega,show (2*r+5)+((2)+((r+1)+((2)+((4*r+9)+((2)+(r+1))))))=8*r+22 by omega,show (2*r+5)+((2)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+(2)))))))=8*r+24 by omega,show (2*r+5)+((2)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2)+(2*r+4))))))))=10*r+28 by omega,show (2*r+5)+((2)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2)+((2*r+4)+(1)))))))))=10*r+29 by omega,Nat.add_zero]
  simp only [show (10:Nat)^(2*r+5)=100000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+7)=10000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+10)=10000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+21)=1000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+24)=1000000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+29)=100000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega

theorem Dback (r:Nat) : backwards (Dword r) + (9900000*10^(2*r)+990000000000000000000*10^(7*r)+110000000000000000000000*10^(8*r)) = 1+9900000000*10^(3*r)+100000000000000000000000000000*10^(10*r) := by
  have h0:10^(2*r+7)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+21)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(8*r+24)≤(10:Nat)^(10*r+29) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Dword,backwards,scale_eq,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,reverse_nines,reverse_zero,show paddedReverse 2 88=88 by decide +kernel,show paddedReverse 2 10=1 by decide +kernel,show paddedReverse 2 89=98 by decide +kernel,show paddedReverse 1 1=1 by decide +kernel]
  simp only [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add]
  try simp only [show (1)+(2*r+4)=2*r+5 by omega,show (1)+((2*r+4)+(2))=2*r+7 by omega,show (1)+((2*r+4)+((2)+(r+1)))=3*r+8 by omega,show (1)+((2*r+4)+((2)+((r+1)+(2))))=3*r+10 by omega,show (1)+((2*r+4)+((2)+((r+1)+((2)+(4*r+9)))))=7*r+19 by omega,show (1)+((2*r+4)+((2)+((r+1)+((2)+((4*r+9)+(2))))))=7*r+21 by omega,show (1)+((2*r+4)+((2)+((r+1)+((2)+((4*r+9)+((2)+(r+1)))))))=8*r+22 by omega,show (1)+((2*r+4)+((2)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+(2))))))))=8*r+24 by omega,show (1)+((2*r+4)+((2)+((r+1)+((2)+((4*r+9)+((2)+((r+1)+((2)+(2*r+5)))))))))=10*r+29 by omega,Nat.add_zero]
  try simp only [show r+1+(2+(2*r+4+1))=3*r+8 by omega,show 4*r+9+(2+(r+1+(2+(2*r+4+1))))=7*r+19 by omega,show r+1+(2+(4*r+9+(2+(r+1+(2+(2*r+4+1))))))=8*r+22 by omega,show 2+(2*r+4+1)+(r+1)=3*r+8 by omega,show 2+(2*r+4+1)=2*r+7 by omega,show 2+(4*r+9+(2+(r+1+(2+(2*r+4+1)))))+(r+1)=8*r+22 by omega,show 2+(4*r+9+(2+(r+1+(2+(2*r+4+1)))))=7*r+21 by omega,show 2+(r+1+(2+(4*r+9+(2+(r+1+(2+(2*r+4+1)))))))+(2*r+5)=10*r+29 by omega,show 2+(r+1+(2+(4*r+9+(2+(r+1+(2+(2*r+4+1)))))))=8*r+24 by omega]
  try rw [show (2+(r+1+(2+(4*r+9+(2+(r+1+(2*r+7))))))+(2*r+5))=10*r+29 by omega]
  try rw [show (2+(r+1+(2+(4*r+9+(2+(r+1+(2*r+7)))))))=8*r+24 by omega]
  try rw [show (r+1+(2+(4*r+9+(2+(r+1+(2*r+7))))))=8*r+22 by omega]
  try rw [show (2+(4*r+9+(2+(r+1+(2*r+7))))+(r+1))=8*r+22 by omega]
  try rw [show (2+(4*r+9+(2+(r+1+(2*r+7)))))=7*r+21 by omega]
  try rw [show (4*r+9+(2+(r+1+(2*r+7))))=7*r+19 by omega]
  try rw [show (r+1+(2*r+7))=3*r+8 by omega]
  try rw [show (2*r+7+(r+1))=3*r+8 by omega]
  simp only [show (10:Nat)^(2*r+5)=100000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+7)=10000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+10)=10000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+21)=1000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+24)=1000000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+29)=100000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega

theorem Fnum (r:Nat) : num (Fword r) + (11000000*10^(2*r)+1100000000000000000000*10^(7*r)) = 11000000000*10^(3*r)+110000000000000000000000000000*10^(10*r) := by
  have h0:10^(2*r+8)≤(10:Nat)^(3*r+9) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+22)≤(10:Nat)^(10*r+28) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Fword,num,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add]
  simp only [show (2*r+6)+(2)=2*r+8 by omega,show (2*r+6)+((2)+(r+1))=3*r+9 by omega,show (2*r+6)+((2)+((r+1)+(2)))=3*r+11 by omega,show (2*r+6)+((2)+((r+1)+((2)+(4*r+9))))=7*r+20 by omega,show (2*r+6)+((2)+((r+1)+((2)+((4*r+9)+(2)))))=7*r+22 by omega,show (2*r+6)+((2)+((r+1)+((2)+((4*r+9)+((2)+(3*r+6))))))=10*r+28 by omega,show (2*r+6)+((2)+((r+1)+((2)+((4*r+9)+((2)+((3*r+6)+(2)))))))=10*r+30 by omega,Nat.add_zero]
  simp only [show (10:Nat)^(2*r+6)=1000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+8)=100000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+9)=1000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+11)=100000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+20)=100000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+22)=10000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+30)=1000000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega

theorem Fback (r:Nat) : backwards (Fword r) + (99+990000000000000000000*10^(7*r)) = 9900000000*10^(3*r)+990000000000000000000000*10^(8*r) := by
  have h0:10^(2)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+21)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Fword,backwards,scale_eq,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,reverse_nines,reverse_zero,show paddedReverse 2 89=98 by decide +kernel,show paddedReverse 2 10=1 by decide +kernel]
  simp only [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add]
  try simp only [show (2)+(3*r+6)=3*r+8 by omega,show (2)+((3*r+6)+(2))=3*r+10 by omega,show (2)+((3*r+6)+((2)+(4*r+9)))=7*r+19 by omega,show (2)+((3*r+6)+((2)+((4*r+9)+(2))))=7*r+21 by omega,show (2)+((3*r+6)+((2)+((4*r+9)+((2)+(r+1)))))=8*r+22 by omega,show (2)+((3*r+6)+((2)+((4*r+9)+((2)+((r+1)+(2))))))=8*r+24 by omega,show (2)+((3*r+6)+((2)+((4*r+9)+((2)+((r+1)+((2)+(2*r+6)))))))=10*r+30 by omega,Nat.add_zero]
  try simp only [show 4*r+9+(3*r+10)=7*r+19 by omega,show r+1+(2+(4*r+9+(3*r+10)))=8*r+22 by omega,show 2+(4*r+9+(3*r+10))+(r+1)=8*r+22 by omega,show 2+(4*r+9+(3*r+10))=7*r+21 by omega]
  try rw [show (r+1+(2+(7*r+19)))=8*r+22 by omega]
  try rw [show (2+(7*r+19)+(r+1))=8*r+22 by omega]
  try rw [show (2+(7*r+19))=7*r+21 by omega]
  simp only [show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+10)=10000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+21)=1000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+24)=1000000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+30)=1000000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega

theorem Tnum (r:Nat) : num (Tword r) + (99+11000000*10^(2*r)+2090000000000000000000*10^(7*r)) = 20900000000*10^(3*r)+990000000000000000000000*10^(8*r)+110000000000000000000000000000*10^(10*r) := by
  have h0:10^(2)≤(10:Nat)^(2*r+6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(2*r+8)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(7*r+22)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Tword,num,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add]
  try simp only [show (2)+(2*r+4)=2*r+6 by omega,show (2)+((2*r+4)+(2))=2*r+8 by omega,show (2)+((2*r+4)+((2)+(r)))=3*r+8 by omega,show (2)+((2*r+4)+((2)+((r)+(3))))=3*r+11 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+(4*r+8)))))=7*r+19 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+(3))))))=7*r+22 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+(r)))))))=8*r+22 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+(2))))))))=8*r+24 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+((2)+(2*r+4)))))))))=10*r+28 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+((2)+((2*r+4)+(2))))))))))=10*r+30 by omega,Nat.add_zero]
  try simp only [show 2+(2*r+4+(2+(r+(3+(4*r+8+(3+(r+(2*r+6))))))))=10*r+28 by omega]
  simp only [show (10:Nat)^(2*r+6)=1000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+8)=100000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+11)=100000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+22)=10000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+24)=1000000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+30)=1000000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega

theorem Tback (r:Nat) : backwards (Tword r) + (11000000*10^(2*r)+1980000000000000000000*10^(7*r)+110000000000000000000000*10^(8*r)) = 11+19800000000*10^(3*r)+110000000000000000000000000000*10^(10*r) := by
  have h0:10^(2*r+8)≤(10:Nat)^(3*r+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1:10^(7*r+22)≤(10:Nat)^(8*r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2:10^(8*r+24)≤(10:Nat)^(10*r+28) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Tword,backwards,scale_eq,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,reverse_nines,reverse_zero,show paddedReverse 2 1=10 by decide +kernel,show paddedReverse 2 88=88 by decide +kernel,show paddedReverse 3 208=802 by decide +kernel,show paddedReverse 3 791=197 by decide +kernel,show paddedReverse 2 98=89 by decide +kernel,show paddedReverse 2 11=11 by decide +kernel]
  simp only [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.pow_add]
  try simp only [show (2)+(2*r+4)=2*r+6 by omega,show (2)+((2*r+4)+(2))=2*r+8 by omega,show (2)+((2*r+4)+((2)+(r)))=3*r+8 by omega,show (2)+((2*r+4)+((2)+((r)+(3))))=3*r+11 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+(4*r+8)))))=7*r+19 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+(3))))))=7*r+22 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+(r)))))))=8*r+22 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+(2))))))))=8*r+24 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+((2)+(2*r+4)))))))))=10*r+28 by omega,show (2)+((2*r+4)+((2)+((r)+((3)+((4*r+8)+((3)+((r)+((2)+((2*r+4)+(2))))))))))=10*r+30 by omega,Nat.add_zero]
  try simp only [show r+(2*r+8)=3*r+8 by omega,show 4*r+8+(3+(r+(2*r+8)))=7*r+19 by omega,show r+(3+(4*r+8+(3+(r+(2*r+8)))))=8*r+22 by omega,show 2*r+4+(2+(r+(3+(4*r+8+(3+(r+(2*r+8)))))))=10*r+28 by omega,show 3+(4*r+8+(3+(r+(2*r+8))))+r=8*r+22 by omega,show 3+(4*r+8+(3+(r+(2*r+8))))=7*r+22 by omega,show 2+(r+(3+(4*r+8+(3+(r+(2*r+8))))))+(2*r+4)=10*r+28 by omega,show 2+(r+(3+(4*r+8+(3+(r+(2*r+8))))))=8*r+24 by omega,show 2*r+8+r=3*r+8 by omega]
  try rw [show (2*r+4+(2+(r+(3+(4*r+8+(3+(3*r+8)))))))=10*r+28 by omega]
  try rw [show (2+(r+(3+(4*r+8+(3+(3*r+8)))))+(2*r+4))=10*r+28 by omega]
  try rw [show (2+(r+(3+(4*r+8+(3+(3*r+8))))))=8*r+24 by omega]
  try rw [show (r+(3+(4*r+8+(3+(3*r+8)))))=8*r+22 by omega]
  try rw [show (3+(4*r+8+(3+(3*r+8)))+r)=8*r+22 by omega]
  try rw [show (3+(4*r+8+(3+(3*r+8))))=7*r+22 by omega]
  try rw [show (4*r+8+(3+(3*r+8)))=7*r+19 by omega]
  simp only [show (10:Nat)^(2*r+6)=1000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(2*r+8)=100000000*10^(2*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+8)=100000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(3*r+11)=100000000000*10^(3*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+19)=10000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(7*r+22)=10000000000000000000000*10^(7*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+22)=10000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(8*r+24)=1000000000000000000000000*10^(8*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+28)=10000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl,show (10:Nat)^(10*r+30)=1000000000000000000000000000000*10^(10*r) by rw [Nat.pow_add]; ac_rfl] at *
  omega


theorem actual_relay (r:Nat) :
    step (num (Dword r))=num (Fword r) ∧ step (num (Fword r))=num (Tword r) := by
  refine ⟨?_,?_⟩
  · rw [step,actual_reverse _ (Dbound r) (Dfull r)]
    have hd:=Dnum r
    have hb:=Dback r
    have hf:=Fnum r
    omega
  · rw [step,actual_reverse _ (Fbound r) (Ffull r)]
    have hf:=Fnum r
    have hb:=Fback r
    have ht:=Tnum r
    omega

theorem safeD (r:Nat):¬Palindrome (num (Dword r)):=by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (Dbound r) (Dfull r)] at hp
  have hn:=Dnum r
  have hb:=Dback r
  omega

theorem safeF (r:Nat):¬Palindrome (num (Fword r)):=by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (Fbound r) (Ffull r)] at hp
  have hn:=Fnum r
  have hb:=Fback r
  omega

theorem safeT (r:Nat):¬Palindrome (num (Tword r)):=by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (Tbound r) (Tfull r)] at hp
  have hn:=Tnum r
  have hb:=Tback r
  omega
#print axioms Dfull
#print axioms Ffull
#print axioms Tfull
#print axioms width_D
#print axioms width_F
#print axioms width_T
#print axioms actual_relay
#print axioms safeD
#print axioms safeF
#print axioms safeT

def A (r:Nat):Nat := 10^(4*r+11)
def M (r:Nat):Nat := A r-1
def VV (r:Nat):Nat := 100000*10^(2*r)
def KP (r:Nat):Nat := 100000000000000000*10^(6*r)+1100000000000*10^(4*r)+1000000*10^(2*r)+11
def KN (r:Nat):Nat := 1100000000*10^(3*r)
def KK (r:Nat):Nat := KP r-KN r

private theorem Ap (r:Nat):0<A r := Nat.pow_pos (by decide : 0<(10:Nat))
private theorem Mp (r:Nat):0<M r := by
  have h:100000000000≤A r:=Nat.pow_le_pow_right (by decide :0<(10:Nat)) (show 11≤4*r+11 by omega)
  unfold M
  omega
private theorem mplus (r:Nat):M r+1=A r := by
  unfold M
  have h:=Ap r
  omega
private theorem Kbound (r:Nat):KN r≤KP r := by
  have h:10^(3*r)≤(10:Nat)^(4*r):=Nat.pow_le_pow_right (by decide) (by omega)
  unfold KN KP
  omega
private theorem kplus (r:Nat):KK r+KN r=KP r := Nat.sub_add_cancel (Kbound r)
private theorem monmul (r k c:Nat) : A r*(c*10^(k*r))=(100000000000*c)*10^((4+k)*r) := by
  unfold A
  rw [Nat.pow_add,Nat.add_mul,Nat.pow_add]
  change 10^(4*r)*100000000000*(c*10^(k*r))=100000000000*c*(10^(4*r)*10^(k*r))
  ac_rfl
private theorem A_KP (r:Nat): A r*KP r =
    10000000000000000000000000000*10^(10*r)+110000000000000000000000*10^(8*r)+100000000000000000*10^(6*r)+1100000000000*10^(4*r) := by
  unfold KP
  rw [show (11:Nat)=11*10^(0*r) by simp]
  simp only [Nat.mul_add,monmul]
private theorem A_KN (r:Nat):A r*KN r=110000000000000000000*10^(7*r) := by
  unfold KN
  rw [monmul]

theorem source_remainder_balance (r:Nat):num (Dword r)+VV r=M r*KK r+10 := by
  have hp:=A_KP r
  have hn:=A_KN r
  have he:A r*KK r+A r*KN r=A r*KP r := by rw [←Nat.mul_add,kplus]
  have hM:A r*KK r=M r*KK r+KK r := by
    calc
      A r*KK r=(M r+1)*KK r := by rw [mplus]
      _=M r*KK r+KK r := by rw [Nat.add_mul,Nat.one_mul]
  have hk:=kplus r
  have hd:=Dnum r
  unfold KP KN at hk
  unfold VV
  omega

theorem source_not_factor (r:Nat):¬ M r ∣ num (Dword r) := by
  intro h
  obtain ⟨j,hj⟩:=h
  have hb:=source_remainder_balance r
  rw [hj] at hb
  have hlow:10<VV r:=by
    have h:0<(10:Nat)^(2*r):=Nat.pow_pos (by decide)
    unfold VV;omega
  have hhigh:VV r<M r+10:=by
    have hm: 10^(2*r)≤(10:Nat)^(4*r):=Nat.pow_le_pow_right (by decide) (by omega)
    unfold VV M A
    rw [Nat.pow_add]
    change 100000*10^(2*r)<10^(4*r)*100000000000-1+10
    omega
  by_cases hjk:KK r≤j
  · have hh:=Nat.mul_le_mul_left (M r) hjk
    omega
  · have hj1:j+1≤KK r:=by omega
    have hh:=Nat.mul_le_mul_left (M r) hj1
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
#print axioms source_remainder_balance
#print axioms source_not_factor

def FP (r:Nat):Nat := 1100000000000000000*10^(6*r)+11000000*10^(2*r)
def FN (r:Nat):Nat := 11000000000*10^(3*r)
def FK (r:Nat):Nat := FP r-FN r
private theorem Fkbound (r:Nat):FN r≤FP r:=by
  have h:10^(3*r)≤(10:Nat)^(6*r):=Nat.pow_le_pow_right (by decide) (by omega)
  unfold FP FN
  omega
private theorem Fkplus (r:Nat):FK r+FN r=FP r:=Nat.sub_add_cancel (Fkbound r)
private theorem A_FP (r:Nat):A r*FP r=
    110000000000000000000000000000*10^(10*r)+1100000000000000000*10^(6*r) := by
  unfold FP
  simp only [Nat.mul_add,monmul]
private theorem A_FN (r:Nat):A r*FN r=1100000000000000000000*10^(7*r) := by
  unfold FN
  rw [monmul]
theorem target_factor_eq (r:Nat):num (Fword r)=M r*FK r := by
  have hp:=A_FP r
  have hn:=A_FN r
  have he:A r*FK r+A r*FN r=A r*FP r := by rw [←Nat.mul_add,Fkplus]
  have hM:A r*FK r=M r*FK r+FK r := by
    calc
      A r*FK r=(M r+1)*FK r := by rw [mplus]
      _=M r*FK r+FK r := by rw [Nat.add_mul,Nat.one_mul]
  have hk:=Fkplus r
  have hf:=Fnum r
  unfold FP FN at hk
  omega
theorem target_factor (r:Nat):M r ∣ num (Fword r) := ⟨FK r,target_factor_eq r⟩

def TP (r:Nat):Nat := 1100000000000000000*10^(6*r)+9900000000000*10^(4*r)+11000000*10^(2*r)+99
def TN (r:Nat):Nat := 20900000000*10^(3*r)
def TK (r:Nat):Nat := TP r-TN r
private theorem Tkbound (r:Nat):TN r≤TP r:=by
  have h:10^(3*r)≤(10:Nat)^(6*r):=Nat.pow_le_pow_right (by decide) (by omega)
  unfold TP TN
  omega
private theorem Tkplus (r:Nat):TK r+TN r=TP r:=Nat.sub_add_cancel (Tkbound r)
private theorem A_TP (r:Nat):A r*TP r=
    110000000000000000000000000000*10^(10*r)+990000000000000000000000*10^(8*r)+1100000000000000000*10^(6*r)+9900000000000*10^(4*r) := by
  unfold TP
  rw [show (99:Nat)=99*10^(0*r) by simp]
  simp only [Nat.mul_add,monmul]
private theorem A_TN (r:Nat):A r*TN r=2090000000000000000000*10^(7*r) := by
  unfold TN
  rw [monmul]
theorem next_factor_eq (r:Nat):num (Tword r)=M r*TK r := by
  have hp:=A_TP r
  have hn:=A_TN r
  have he:A r*TK r+A r*TN r=A r*TP r := by rw [←Nat.mul_add,Tkplus]
  have hM:A r*TK r=M r*TK r+TK r := by
    calc
      A r*TK r=(M r+1)*TK r := by rw [mplus]
      _=M r*TK r+TK r := by rw [Nat.add_mul,Nat.one_mul]
  have hk:=Tkplus r
  have hf:=Tnum r
  unfold TP TN at hk
  omega
theorem next_factor (r:Nat):M r ∣ num (Tword r) := ⟨TK r,next_factor_eq r⟩
theorem rank_birth (r:Nat):
    ¬M r∣num (Dword r) ∧ M r∣num (Fword r) ∧ M r∣num (Tword r) :=
  ⟨source_not_factor r,target_factor r,next_factor r⟩
#print axioms target_factor_eq
#print axioms next_factor_eq
#print axioms rank_birth
end Fusion196.OneColumnRankBirth
