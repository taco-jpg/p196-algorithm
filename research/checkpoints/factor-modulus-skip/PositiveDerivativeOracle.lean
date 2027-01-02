import NegativeDerivativeRegulator

namespace Fusion196.PositiveDerivativeOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter (rank bits9 pal_mask_reflect)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

def posWhole (a A B C j h g : Nat) (rs : List Run) : List Block :=
  (j,B)::payload a A C ((h,g)::rs)

def PP (a A B C j h g : Nat) (rs : List Run) : Nat :=
  num (posWhole a A B C j h g rs)

theorem pos_good (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hB:B<10^b) (hbj:b≤j) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c ((h,g)::rs)) :
    Bounded (posWhole a A B C j h g rs) ∧ Full (posWhole a A B C j h g rs) := by
  have hJ:10^b≤10^j:=Nat.pow_le_pow_right (by decide :0<10) hbj
  obtain ⟨hb,hf⟩:=payload_good a A c C ha hlo hA hc hC _ hr
  have hj:B<10^j:=by omega
  exact ⟨⟨hj,hb⟩,full_cons j B _ hj hf⟩

theorem pos_num (a A B c C j h g : Nat) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c ((h,g)::rs)) :
    PP a A B C j h g rs=A*10^(rank j h g rs)+B+C*bits9 j h g rs := by
  have hn:=payload_num a A c C hc hC _ hr
  change B+10^j*num (payload a A C ((h,g)::rs))=
    A*10^(j+length ((h,g)::rs))+B+C*(10^j*mask ((h,g)::rs))
  rw [hn,Nat.mul_add,Nat.pow_add]
  ac_rfl

/-- Positive cap and positive interior, physically separated. The
actual original step has no upper stock debt or low borrow. -/
theorem pos_step_pal (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hB:B<10^b) (hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (hca:c≤a+1)
    (rs : List Run) (hr:Good c ((h,g)::rs))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    step (PP a A B C j h g rs)=
      (A+10^(a-b)*paddedReverse b B)*10^(rank j h g rs)+
        (B+paddedReverse a A)+(C+10^(a+1-c)*Phi c C)*bits9 j h g rs := by
  let L:=length ((h,g)::rs)
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let n:=PP a A B C j h g rs
  have hn:=pos_num a A B c C j h g hc hC rs hr
  change n=A*10^M+B+C*Z at hn
  have hP:=payload_reverse a A c C hc hC _ hr
  have h1:=reverse_high_zeros b (j-b) B hB
  rw [show b+(j-b)=j by omega] at h1
  have hmask_lt:mask ((h,g)::rs)<10^L:=by unfold mask L;rw [←mask_width];exact num_lt _ (mask_bound _)
  have hmask:=reverse_low_zeros j L (mask ((h,g)::rs)) hmask_lt
  rw [mask_rev] at hmask
  change paddedReverse M Z=backwards (maskWord ((h,g)::rs)) at hmask
  have hcp:0<c:=by
    by_cases he:c=0
    · rw [he,Nat.pow_zero] at hC;omega
    · omega
  have hMp:0<M:=by have hh:=hr.1;unfold M rank length;omega
  rw [pal_mask_reflect M Z hMp hZ hpal] at hmask
  rw [←hmask] at hP
  have hword:backwards (posWhole a A B C j h g rs)=backwards (payload a A C ((h,g)::rs))+
      10^(a+L)*paddedReverse j B:=by simp only [posWhole,backwards,payload_scale,L]
  obtain ⟨hbnd,hfull⟩:=pos_good a A b B c C j h g ha hlo hA hB hbj hc hC rs hr
  have hrn:reverse10 n=backwards (payload a A C ((h,g)::rs))+
    10^(a+L)*paddedReverse j B:=by unfold n PP;rw [actual_reverse _ hbnd hfull,hword]
  rw [h1] at hrn
  have hpow:10^(a+L)*10^(j-b)=10^(M+a-b):=by
    unfold M rank L;rw [←Nat.pow_add];congr 1;omega
  rw [←Nat.mul_assoc,hpow] at hrn
  have hpow2:10^(M+a-b)=10^M*10^(a-b):=by rw [←Nat.pow_add];congr 1;omega
  rw [hpow2,show 10^M*10^(a-b)*paddedReverse b B=10^(a-b)*paddedReverse b B*10^M by ac_rfl] at hrn
  have hprod:10^a*Phi c C*(10*Z)=10^c*(10^(a+1-c)*Phi c C*Z):=by
    rw [show 10^a*Phi c C*(10*Z)=10^(a+1)*(Phi c C*Z) by rw [Nat.pow_succ];ac_rfl,
      show 10^c*(10^(a+1-c)*Phi c C*Z)=(10^c*10^(a+1-c))*(Phi c C*Z) by ac_rfl,
      ←Nat.pow_add,show c+(a+1-c)=a+1 by omega]
  rw [hprod,←Nat.mul_add] at hP
  have he:=Nat.eq_of_mul_eq_mul_left (pow_pos c) hP
  change n+reverse10 n=(A+10^(a-b)*paddedReverse b B)*10^M+
    (B+paddedReverse a A)+(C+10^(a+1-c)*Phi c C)*Z
  rw [Nat.add_mul,Nat.add_mul]
  omega

#print axioms pos_num
#print axioms pos_step_pal
end Fusion196.PositiveDerivativeOracle
