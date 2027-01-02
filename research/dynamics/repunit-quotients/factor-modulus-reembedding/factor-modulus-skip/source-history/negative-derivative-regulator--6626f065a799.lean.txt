import NegativeDerivativeOracle

namespace Fusion196.NegativeDerivativeRegulator
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Run Good length Phi)
open Fusion196.DerivativeNumericAdapter (rank bits9 pal_mask_reflect)
open Fusion196.NegativeDerivativeOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

theorem step_balance (a A b B c C j h g W : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A-1) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs))
    (hW:10^a*paddedReverse (rank j h g rs) (bits9 j h g rs)=10^c*W) :
    step (NN a A B C j h g rs)+(B+Phi a A)+
      C*bits9 j h g rs+Phi c C*W=
      (A+10^(a-b)*Phi b B)*10^(rank j h g rs) := by
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let n:=NN a A B C j h g rs
  have hn:=whole_num a A b B c C j h g (by have hp:=pow_pos (a-1);omega) hb hB hbj hc hC rs hr
  change n+B+C*Z=A*10^M at hn
  have hre:=whole_reverse_balance a A b B c C j h g ha hlo hA hb hB hba hbj hc hC rs hr
  change 10^c*(reverse10 n+Phi a A)+10^a*Phi c C*paddedReverse M Z=
    10^c*(10^(M+a-b)*Phi b B) at hre
  have hprod:10^a*Phi c C*paddedReverse M Z=10^c*(Phi c C*W):=by
    rw [show 10^a*Phi c C*paddedReverse M Z=(10^a*paddedReverse M Z)*Phi c C by ac_rfl,hW]
    ac_rfl
  rw [hprod,←Nat.mul_add] at hre
  have hrev:=Nat.eq_of_mul_eq_mul_left (pow_pos c) hre
  have hp:10^(M+a-b)=10^M*10^(a-b):=by rw [←Nat.pow_add,show M+(a-b)=M+a-b by omega]
  rw [hp,show 10^M*10^(a-b)*Phi b B=10^(a-b)*Phi b B*10^M by ac_rfl] at hrev
  change n+reverse10 n+(B+Phi a A)+C*Z+Phi c C*W=
    (A+10^(a-b)*Phi b B)*10^M
  rw [Nat.add_mul]
  omega

/-- Actual negative derivative next value. This is a balanced
identity and so does not conceal an invalid natural subtraction. -/
theorem step_pal_mask (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A-1) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (hca:c≤a+1)
    (rs : List Run) (hr:Good c ((h,g)::rs))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    step (NN a A B C j h g rs)+(B+Phi a A)+
      (C+10^(a+1-c)*Phi c C)*bits9 j h g rs=
      (A+10^(a-b)*Phi b B)*10^(rank j h g rs) := by
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  have hcp:0<c:=by
    by_cases hc0:c=0
    · rw [hc0,Nat.pow_zero] at hC;omega
    · omega
  have hMp:0<M:=by
    have hh:=hr.1
    unfold M rank length
    omega
  have hW:10^a*paddedReverse M Z=10^c*(10^(a+1-c)*Z):=by
    rw [pal_mask_reflect M Z hMp hZ hpal,
      ←Nat.mul_assoc,←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_add,
      show c+(a+1-c)=a+1 by omega]
  have he:=step_balance a A b B c C j h g (10^(a+1-c)*Z)
    ha hlo hA hb hB hba hbj hc hC rs hr hW
  change step (NN a A B C j h g rs)+(B+Phi a A)+C*Z+Phi c C*(10^(a+1-c)*Z)=
    (A+10^(a-b)*Phi b B)*10^M at he
  rw [show Phi c C*(10^(a+1-c)*Z)=10^(a+1-c)*Phi c C*Z by ac_rfl] at he
  change step (NN a A B C j h g rs)+(B+Phi a A)+
    (C+10^(a+1-c)*Phi c C)*Z=(A+10^(a-b)*Phi b B)*10^M
  rw [Nat.add_mul]
  omega

/-- Appending actual decimal zeros leaves the complement reversal
coefficient invariant, even when the old coefficient ends in zero. -/
theorem Phi_append (b s B : Nat) (hb:0<B) (hB:B<10^b) :
    Phi (b+s) (B*10^s)=Phi b B := by
  have hs:0<10^s:=pow_pos _
  have hR:=reverse_blocks s b (10^s-1) (B-1) (by omega) (by omega)
  rw [reverse_nines] at hR
  have he:10^s-1+10^s*(B-1)=B*10^s-1:=by
    have hm:=congrArg (fun t=>10^s*t) (Nat.sub_add_cancel (show 1≤B by omega))
    simp only [Nat.mul_add,Nat.mul_one] at hm
    rw [Nat.mul_comm B (10^s)]
    omega
  rw [he,show s+b=b+s by omega] at hR
  unfold Phi
  rw [hR,Nat.pow_add]
  have h1:=congrArg (fun t=>10^b*t) (Nat.sub_add_cancel (show 1≤10^s by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=paddedReverse_lt b (B-1)
  omega

/-- The exact one-parameter regulator. The gap is a real finite
resource: this theorem proves only the physical separated step,
not eternal separation. -/
theorem regulator_step (b t B j h g : Nat) (rs : List Run)
    (hb:0<b) (ht:1≤t) (hBlo:10^(b-1)<B) (hBhi:B<10^b)
    (hj:b≤j)
    (hr:Good (b+t) ((h,g)::rs))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    let a:=b+2*t-1
    let X:=10^(rank j h g rs+2*t-1)-1-10^t*bits9 j h g rs
    let n:=NN a (B*10^(2*t-1)) B (B*10^t) j h g rs
    0<X ∧ n=B*X ∧ step n=(B+Phi b B)*X ∧
      (¬Palindrome n ↔ Phi b B≠B) := by
  let a:=b+2*t-1
  let c:=b+t
  let s:=2*t-1
  let A:=B*10^s
  let C:=B*10^t
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let n:=NN a A B C j h g rs
  let X:=10^(M+s)-1-10^t*Z
  have hBpos:0<B:=by have hp:=pow_pos (b-1);omega
  have hA:0<A:=Nat.mul_pos hBpos (pow_pos _)
  have hC:0<C:=Nat.mul_pos hBpos (pow_pos _)
  have hAhi:A<10^a:=by
    unfold A a
    rw [show b+2*t-1=b+s by unfold s;omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hBhi (pow_pos _)
  have hChi:C<10^c:=by unfold C c;rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right hBhi (pow_pos _)
  have hAlo:10^(a-1)≤A-1:=by
    have hp:10^(a-1)=10^(b-1)*10^s:=by unfold a s;rw [←Nat.pow_add];congr 1;omega
    rw [hp]
    have hh:=Nat.mul_lt_mul_of_pos_right hBlo (pow_pos s)
    unfold A
    omega
  have hPhiA:Phi a A=Phi b B:=by unfold a A;rw [show b+2*t-1=b+s by unfold s;omega,Phi_append b s B hBpos hBhi]
  have hPhiC:Phi c C=Phi b B:=Phi_append b t B hBpos hBhi
  have he:=step_pal_mask a A b B c C j h g (by unfold a;omega) hAlo hAhi hBpos hBhi
    (by unfold a;omega) hj hC hChi (by unfold c a;omega) rs hr hZ hpal
  change step n+(B+Phi a A)+(C+10^(a+1-c)*Phi c C)*Z=
    (A+10^(a-b)*Phi b B)*10^M at he
  rw [hPhiA,hPhiC,show a-b=s by unfold a s;omega,
    show a+1-c=t by unfold a c;omega] at he
  have hA1:A+10^s*Phi b B=(B+Phi b B)*10^s:=by unfold A;rw [Nat.add_mul];ac_rfl
  have hC1:C+10^t*Phi b B=(B+Phi b B)*10^t:=by unfold C;rw [Nat.add_mul];ac_rfl
  rw [hA1,hC1,show (B+Phi b B)*10^s*10^M=(B+Phi b B)*10^(M+s) by rw [Nat.pow_add];ac_rfl] at he
  have hn:=whole_num a A b B c C j h g hA hBpos hBhi hj hC hChi rs hr
  change n+B+C*Z=A*10^M at hn
  unfold A C at hn
  rw [show B*10^s*10^M=B*10^(M+s) by rw [Nat.pow_add];ac_rfl] at hn
  have hMpos:0<M:=by
    have hh:=hr.1
    unfold M rank length
    omega
  change Z<10^(M-1) at hZ
  have hbound:10^t*Z+1<10^(M+s):=by
    have h1:=Nat.mul_le_mul_left (10^t) (show Z+1≤10^(M-1) by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h1
    rw [←Nat.pow_add] at h1
    have h2:10^(t+(M-1))≤10^(M+s):=Nat.pow_le_pow_right (by decide :0<10) (by unfold s;omega)
    have ht10:10≤10^t:=by
      have ht' : (10:Nat)^1≤10^t := Nat.pow_le_pow_right (by decide :0<10) ht
      exact ht'
    omega
  have hX:0<X:=by unfold X;omega
  have hXb:X+1+10^t*Z=10^(M+s):=by unfold X;omega
  have hN:=congrArg (fun x=>B*x) hXb
  simp only [Nat.mul_add,Nat.mul_one] at hN
  have hN':n=B*X:=by rw [Nat.mul_assoc] at hn;omega
  have hS:=congrArg (fun x=>(B+Phi b B)*x) hXb
  simp only [Nat.mul_add,Nat.mul_one] at hS
  have hS':step n=(B+Phi b B)*X:=by rw [Nat.mul_assoc] at he;omega
  dsimp only
  rw [show rank j h g rs+2*t-1=M+s by unfold M s;omega]
  change 0<X ∧ n=B*X ∧ step n=(B+Phi b B)*X ∧ (¬Palindrome n ↔ Phi b B≠B)
  refine ⟨hX,hN',hS',?_⟩
  constructor
  · intro hs hP
    apply hs
    unfold Palindrome
    have he2:step n=n+n:=by rw [hS',hN',hP,Nat.add_mul]
    unfold step at he2
    omega
  · intro hP hp
    unfold Palindrome at hp
    have he2:step n=n+n:=by unfold step;rw [hp]
    rw [hS',hN',←Nat.add_mul] at he2
    have he3:=Nat.eq_of_mul_eq_mul_right hX he2
    omega

#print axioms step_pal_mask
#print axioms Phi_append
#print axioms regulator_step
end Fusion196.NegativeDerivativeRegulator
