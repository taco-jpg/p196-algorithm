import IndependentGapRankRelay
import P196.Foundations.SafeComponent

namespace Fusion196.ParityProductBridge
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rep (q : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => q+100*rep q k

theorem pow2_step (k : Nat) : 10^(2*(k+1))=100*10^(2*k) := by
  rw [show 2*(k+1)=2+2*k by omega,Nat.pow_add]

theorem rep_lt (q k : Nat) (hq:q<100) : rep q k<10^(2*k) := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep,pow2_step]
    omega

theorem rep_balance (q k : Nat) : 99*rep q k+q=q*10^(2*k) := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep,pow2_step]
    have h:=congrArg (fun x=>100*x) ih
    simp only [Nat.mul_add] at h
    rw [show q*(100*10^(2*k))=100*(q*10^(2*k)) by ac_rfl]
    omega

theorem rep_snoc (q k : Nat) : rep q (k+1)=rep q k+q*10^(2*k) := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    change q+100*rep q (k+1)=(q+100*rep q k)+q*10^(2*(k+1))
    rw [ih,pow2_step,Nat.mul_add]
    rw [show 100*(q*10^(2*k))=q*(100*10^(2*k)) by ac_rfl]
    omega

theorem rep_rev (q k : Nat) (hq:q<100) :
    paddedReverse (2*k) (rep q k)=rep (paddedReverse 2 q) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,rep]
    change paddedReverse (2+2*k) (q+10^2*rep q k)=rep (paddedReverse 2 q) (k+1)
    rw [reverse_blocks 2 (2*k) q (rep q k) hq (rep_lt q k hq),ih,rep_snoc]
    ac_rfl

private theorem r90 : paddedReverse 2 90=9 := by decide +kernel
private theorem r9 : paddedReverse 2 9=90 := by decide +kernel
private theorem r81 : paddedReverse 2 81=18 := by decide +kernel
private theorem r10 : paddedReverse 2 10=1 := by decide +kernel
private theorem r89 : paddedReverse 2 89=98 := by decide +kernel
private theorem r18 : paddedReverse 1 8=8 := by decide +kernel
private theorem r11 : paddedReverse 2 11=11 := by decide +kernel

def Z (k : Nat) := 10^(2*(k+1))
def W (j : Nat) := 10^(2*j)
def P (j : Nat) := 10^(2*j+1)
def H (k j : Nat) := P j*Z k
def Aword (k j : Nat) : List Block :=
  [(2*(k+1),rep 9 (k+1)),(2*j+1,8+10*rep 81 j),(2*(k+1),rep 90 (k+1))]
def A (k j : Nat) := num (Aword k j)
def N (k j : Nat) := 10*A k j+1
def Kbig (k j : Nat) := (10*H k j-1)*(10*Z k-1)
def Ksmall (k j : Nat) := (H k j-1)*(10*Z k-1)
def X (k j : Nat) := 11*H k j*Z k-H k j-Z k
def S (k j : Nat) := 11*Z k*(H k j-1)
def Y (k j : Nat) := (H k j-1)*(11*Z k+99)

theorem z_ge (k : Nat) : 100≤Z k := by
  unfold Z
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤2*(k+1) by omega)
theorem p_ge (j : Nat) : 10≤P j := by
  unfold P
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 1≤2*j+1 by omega)
theorem p_eq (j : Nat) : P j=10*W j := by simp [P,W,Nat.pow_succ,Nat.mul_comm]
theorem h_ge (k j : Nat) : 10*Z k≤H k j := by
  unfold H
  exact Nat.mul_le_mul_right (Z k) (p_ge j)
theorem h_pow (k j : Nat) : H k j=10^(2*(k+1)+1+2*j) := by
  unfold H P Z
  calc
    10^(2*j+1)*10^(2*(k+1))=10^((2*j+1)+2*(k+1)) := (Nat.pow_add _ _ _).symm
    _=10^(2*(k+1)+1+2*j) := by congr 1; omega

theorem mid_bound (j : Nat) : 8+10*rep 81 j<P j := by
  have h:=rep_lt 81 j (by decide)
  change rep 81 j<W j at h
  rw [p_eq]
  omega
theorem high_full (k : Nat) : Full [(2*(k+1),rep 90 (k+1))] := by
  have hh:=rep_lt 90 (k+1) (by decide)
  have hlo:10^(2*(k+1)-1)≤rep 90 (k+1) := by
    rw [show 2*(k+1)-1=2*k+1 by omega,Nat.pow_succ,rep_snoc]
    omega
  exact full_single _ _ (by omega) hlo hh

theorem aw_bound (k j : Nat) : Bounded (Aword k j) :=
  ⟨rep_lt 9 (k+1) (by decide),mid_bound j,rep_lt 90 (k+1) (by decide),True.intro⟩
theorem aw_full (k j : Nat) : Full (Aword k j) := by
  unfold Aword
  exact full_cons _ _ _ (rep_lt 9 (k+1) (by decide))
    (full_cons _ _ _ (mid_bound j) (high_full k))

theorem mid_rev (j : Nat) : paddedReverse (2*j+1) (8+10*rep 81 j)=8+10*rep 81 j := by
  rw [show 2*j+1=1+2*j by omega]
  change paddedReverse (1+2*j) (8+10^1*rep 81 j)=8+10*rep 81 j
  rw [reverse_blocks 1 (2*j) 8 (rep 81 j) (by decide) (rep_lt 81 j (by decide)),
    rep_rev 81 j (by decide),r81,r18]
  have h1:=rep_balance 18 j
  have h2:=rep_balance 81 j
  omega

theorem aw_num (k j : Nat) :
    A k j=rep 9 (k+1)+Z k*(8+10*rep 81 j)+H k j*rep 90 (k+1) := by
  unfold A Aword H P Z
  simp [num,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem aw_back (k j : Nat) : backwards (Aword k j)=A k j := by
  rw [aw_num]
  simp only [Aword,backwards,scale,rep_rev 90 (k+1) (by decide),
    rep_rev 9 (k+1) (by decide),r90,r9,mid_rev,Nat.zero_add,Nat.one_mul,Nat.mul_one]
  simp [H,P,Z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem aw_scale (k j : Nat) : scale (Aword k j)=H k j*Z k := by
  simp [Aword,scale,H,P,Z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem a_balance (k j : Nat) :
    11*A k j+H k j+Z k+1=10*(H k j*Z k) := by
  have h1:=rep_balance 9 (k+1)
  have h2:=rep_balance 90 (k+1)
  have h3:=rep_balance 81 j
  change 99*rep 9 (k+1)+9=9*Z k at h1
  change 99*rep 90 (k+1)+90=90*Z k at h2
  change 99*rep 81 j+81=81*W j at h3
  have h4:11*rep 9 (k+1)+1=Z k := by omega
  have h5:11*rep 90 (k+1)+10=10*Z k := by omega
  have h6:11*(8+10*rep 81 j)+2=90*W j := by omega
  have hH:H k j=10*(Z k*W j) := by rw [H,p_eq]; ac_rfl
  have hm:=congrArg (fun x=>Z k*x) h6
  change Z k*(11*(8+10*rep 81 j)+2)=Z k*(90*W j) at hm
  rw [Nat.mul_add] at hm
  have hm1:Z k*(90*W j)=9*H k j := by
    rw [hH,show Z k*(90*W j)=90*(Z k*W j) by ac_rfl]
    omega
  rw [hm1,show Z k*2=2*Z k by ac_rfl] at hm
  have hh:=congrArg (fun x=>H k j*x) h5
  simp only [Nat.mul_add] at hh
  rw [show H k j*10=10*H k j by ac_rfl,
    show H k j*(10*Z k)=10*(H k j*Z k) by ac_rfl] at hh
  have hm' : 11*(Z k*(8+10*rep 81 j))+2*Z k=9*H k j := by
    rw [show 11*(Z k*(8+10*rep 81 j))=Z k*(11*(8+10*rep 81 j)) by ac_rfl]
    exact hm
  have hh' : 11*(H k j*rep 90 (k+1))+10*H k j=10*(H k j*Z k) := by
    rw [show 11*(H k j*rep 90 (k+1))=H k j*(11*rep 90 (k+1)) by ac_rfl]
    exact hh
  rw [aw_num]
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem n_product (k j : Nat) : 11*N k j=Kbig k j := by
  have hA:=a_balance k j
  have hH:=h_ge k j
  have hZ:=z_ge k
  have h1:=congrArg (fun x=>x*(10*Z k-1)) (Nat.sub_add_cancel (show 1≤10*H k j by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h1
  have h2:=congrArg (fun x=>(10*H k j)*x) (Nat.sub_add_cancel (show 1≤10*Z k by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h2
  rw [show 10*H k j*(10*Z k)=100*(H k j*Z k) by ac_rfl] at h2
  unfold Kbig N
  omega

theorem n_div (k j : Nat) : N k j=Kbig k j/11 := by
  have h:=n_product k j
  omega

theorem n_reverse (k j : Nat) : reverse10 (N k j)=A k j+H k j*Z k := by
  let xs:List Block := (1,1)::Aword k j
  have hb:Bounded xs := ⟨by decide,aw_bound k j⟩
  have hf:Full xs := full_cons 1 1 _ (by decide) (aw_full k j)
  have hn:num xs=N k j := by simp [xs,num,Nat.add_comm,N,A]
  rw [←hn,actual_reverse _ hb hf]
  simp [xs,backwards,aw_back,aw_scale,reverse_one]

theorem step_n (k j : Nat) : step (N k j)=X k j := by
  rw [step,n_reverse]
  unfold N X
  have h:=a_balance k j
  rw [Nat.mul_assoc 11 (H k j) (Z k)]
  omega

def Q (k : Nat) := 10^(2*(k+1)-1)
theorem z_q (k : Nat) : Z k=10*Q k := by
  unfold Z Q
  calc
    10^(2*(k+1))=10^((2*(k+1)-1)+1) := by congr 1
    _=10*10^(2*(k+1)-1) := by rw [Nat.pow_succ,Nat.mul_comm]

def xword (k j : Nat) : List Block :=
  [(2*(k+1),0),(2*j+1,P j-1),(1,8),(2*(k+1)-1,Q k-1),(2,10)]
def hcap (k j : Nat) := 10^(2*(k+1)+2*j-1)
theorem h_hcap (k j : Nat) : H k j=100*hcap k j := by
  rw [h_pow]
  unfold hcap
  rw [show 2*(k+1)+1+2*j=(2*(k+1)+2*j-1)+2 by omega,Nat.pow_add]
  simp [Nat.mul_comm]
def sword (k j : Nat) : List Block :=
  [(2*(k+1),0),(2,89),(2*(k+1)+2*j-1,hcap k j-1),(2,10)]

theorem xword_bound (k j : Nat) : Bounded (xword k j) := by
  have hp:=p_ge j
  have hq:0<Q k := Nat.pow_pos (by decide)
  have hz:=z_ge k
  change 0<Z k ∧ P j-1<P j ∧ 8<10 ∧ Q k-1<Q k ∧ 10<100 ∧ True
  exact ⟨by omega,by omega,by decide,by omega,by decide,True.intro⟩
theorem xword_full (k j : Nat) : Full (xword k j) := by
  have hp:=p_ge j
  have hq:0<Q k := Nat.pow_pos (by decide)
  have hz:=z_ge k
  unfold xword
  exact full_cons _ _ _ (by change 0<Z k; omega)
    (full_cons _ _ _ (by change P j-1<P j; omega)
      (full_cons 1 8 _ (by decide)
        (full_cons _ _ _ (by change Q k-1<Q k; omega)
          (full_single 2 10 (by decide) (by decide) (by decide)))))
theorem sword_bound (k j : Nat) : Bounded (sword k j) := by
  have hh:0<hcap k j:=Nat.pow_pos (by decide)
  have hz:=z_ge k
  change 0<Z k ∧ 89<100 ∧ hcap k j-1<hcap k j ∧ 10<100 ∧ True
  exact ⟨by omega,by decide,by omega,by decide,True.intro⟩
theorem sword_full (k j : Nat) : Full (sword k j) := by
  have hh:0<hcap k j:=Nat.pow_pos (by decide)
  have hz:=z_ge k
  unfold sword
  exact full_cons _ _ _ (by change 0<Z k; omega)
    (full_cons 2 89 _ (by decide)
      (full_cons _ _ _ (by change hcap k j-1<hcap k j; omega)
        (full_single 2 10 (by decide) (by decide) (by decide))))

theorem x_num (k j : Nat) : num (xword k j)=X k j := by
  have hp:=p_ge j
  have hq:0<Q k := Nat.pow_pos (by decide)
  have hz:=z_ge k
  have he : num (xword k j)=Z k*(P j-1+P j*(8+10*(Q k-1+10*Q k))) := by
    simp [xword,num,Z,P,Q,Nat.mul_comm]
  have hi:8+10*(Q k-1+10*Q k)=11*Z k-2 := by
    have h:=z_q k
    omega
  rw [he,hi]
  have h1:=congrArg (fun t=>Z k*t) (Nat.sub_add_cancel (show 1≤P j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  rw [Nat.mul_comm (Z k) (P j),←H] at h1
  have h2:=congrArg (fun t=>H k j*t) (Nat.sub_add_cancel (show 2≤11*Z k by omega))
  simp only [Nat.mul_add] at h2
  have he2:Z k*(P j-1+P j*(11*Z k-2))=Z k*(P j-1)+H k j*(11*Z k-2) := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (Z k) (P j),←H]
  rw [he2]
  have h3:H k j*(11*Z k)=11*H k j*Z k := by ac_rfl
  rw [h3,show H k j*2=2*H k j by ac_rfl] at h2
  unfold X
  omega

theorem x_back (k j : Nat) : backwards (xword k j)=100*H k j-10*Z k-99 := by
  have hp:=p_ge j
  have hq:0<Q k := Nat.pow_pos (by decide)
  have hz:=z_ge k
  have hrQ:paddedReverse (2*(k+1)-1) (Q k-1)=Q k-1 := reverse_nines _
  have hrP:paddedReverse (2*j+1) (P j-1)=P j-1 := reverse_nines _
  have he:backwards (xword k j)=1+100*(Q k-1)+800*Q k+(1000*Q k)*(P j-1) := by
    simp only [xword,backwards,scale,r10,r18,hrQ,hrP,reverse_zero,
      Nat.zero_add,Nat.add_zero,Nat.one_mul,Nat.mul_one,Nat.mul_zero]
    simp [P,Q,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [show (800:Nat)=8*100 by decide,show (1000:Nat)=10*100 by decide]
    ac_rfl
  have h1:=congrArg (fun t=>100*t) (Nat.sub_add_cancel (show 1≤Q k by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun t=>(1000*Q k)*t) (Nat.sub_add_cancel (show 1≤P j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h2
  have h3:(1000*Q k)*P j=100*H k j := by rw [H,z_q]; ac_rfl
  rw [h3] at h2
  have h4:Z k=10*Q k:=z_q k
  rw [he]
  omega

theorem s_num (k j : Nat) : num (sword k j)=S k j := by
  have hh:0<hcap k j:=Nat.pow_pos (by decide)
  have h1:=h_hcap k j
  have he:num (sword k j)=Z k*(89+100*(hcap k j-1+10*hcap k j)) := by
    simp [sword,num,Z,hcap,Nat.mul_comm]
  have hi:89+100*(hcap k j-1+10*hcap k j)=11*(H k j-1) := by
    have h2:=congrArg (fun t=>100*t) (Nat.sub_add_cancel (show 1≤hcap k j by omega))
    simp only [Nat.mul_add,Nat.mul_one] at h2
    rw [Nat.mul_add,show 100*(10*hcap k j)=1000*hcap k j by
      rw [←Nat.mul_assoc]]
    omega
  rw [he,hi]
  unfold S
  ac_rfl
theorem s_back (k j : Nat) : backwards (sword k j)=99*(H k j-1) := by
  have hh:0<hcap k j:=Nat.pow_pos (by decide)
  have h1:=h_hcap k j
  have hrH:paddedReverse (2*(k+1)+2*j-1) (hcap k j-1)=hcap k j-1 := reverse_nines _
  have he:backwards (sword k j)=1+100*(hcap k j-1)+9800*hcap k j := by
    simp only [sword,backwards,scale,r10,r89,hrH,reverse_zero,
      Nat.zero_add,Nat.add_zero,Nat.one_mul,Nat.mul_one,Nat.mul_zero]
    simp [hcap,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have h2:=congrArg (fun t=>100*t) (Nat.sub_add_cancel (show 1≤hcap k j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h2
  rw [he]
  omega

theorem step_x (k j : Nat) : step (X k j)=Y k j := by
  rw [←x_num,step,actual_reverse _ (xword_bound k j) (xword_full k j),x_num,x_back]
  have hz:=z_ge k
  have hh:=h_ge k j
  have hp1:10*H k j≤H k j*Z k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (H k j) (show 10≤Z k by omega)
  have hp2:10*Z k≤H k j*Z k := Nat.mul_le_mul_right (Z k) (show 10≤H k j by omega)
  have h1:=congrArg (fun t=>t*(11*Z k+99)) (Nat.sub_add_cancel (show 1≤H k j by omega))
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add] at h1
  rw [show H k j*(11*Z k)=11*(H k j*Z k) by ac_rfl,
    show H k j*99=99*H k j by ac_rfl] at h1
  have he:Y k j=(H k j-1)*(11*Z k)+(H k j-1)*99 := by simp [Y,Nat.mul_add]
  have hb:Y k j+11*Z k+99=11*(H k j*Z k)+99*H k j := by rw [he]; omega
  unfold X
  rw [Nat.mul_assoc]
  omega
theorem step_s (k j : Nat) : step (S k j)=Y k j := by
  rw [←s_num,step,actual_reverse _ (sword_bound k j) (sword_full k j),s_num,s_back]
  unfold S Y
  rw [show 11*Z k*(H k j-1)=(H k j-1)*(11*Z k) by ac_rfl,
    show 99*(H k j-1)=(H k j-1)*99 by ac_rfl,←Nat.mul_add]

theorem small_params (k j : Nat) :
    Fusion196.IndependentGapRankRelay.T (2*(k+1)-1)=10*Z k ∧
    Fusion196.IndependentGapRankRelay.P (2*(k+1)-1)=Z k ∧
    Fusion196.IndependentGapRankRelay.H (2*(k+1)-1) (2*j)=H k j := by
  constructor
  · unfold Fusion196.IndependentGapRankRelay.T Z
    rw [show 2*(k+1)-1+2=2*(k+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  constructor
  · unfold Fusion196.IndependentGapRankRelay.P Z
    rw [show 2*(k+1)-1+1=2*(k+1) by omega]
  · unfold Fusion196.IndependentGapRankRelay.H
    rw [show 2*(k+1)-1+2+2*j=2*(k+1)+1+2*j by omega,h_pow]

theorem step_small (k j : Nat) : step (Ksmall k j)=S k j := by
  obtain ⟨hT,hP,hH⟩:=small_params k j
  have hs:=Fusion196.IndependentGapRankRelay.step_Kgap (2*(k+1)-1) (2*j)
  unfold Fusion196.IndependentGapRankRelay.Kgap Fusion196.IndependentGapRankRelay.Sgap at hs
  rw [hT,hP,hH] at hs
  simpa [Ksmall,S,Nat.mul_comm] using hs

theorem safe_small (k j : Nat) : ¬Palindrome (Ksmall k j) := by
  obtain ⟨hT,_,hH⟩:=small_params k j
  have hs:=Fusion196.IndependentGapRankRelay.safe_Kgap (2*(k+1)-1) (2*j)
  unfold Fusion196.IndependentGapRankRelay.Kgap at hs
  rwa [hT,hH] at hs

theorem safe_n (k j : Nat) : ¬Palindrome (N k j) := by
  intro h
  unfold Palindrome at h
  rw [n_reverse,N] at h
  have hA:=a_balance k j
  have hz:=z_ge k
  have hh:=h_ge k j
  have h1:=Nat.mul_le_mul_left (H k j) (show 10≤Z k by omega)
  have h2:=Nat.mul_le_mul_right (Z k) (show 10≤H k j by omega)
  omega

theorem safe_x (k j : Nat) : ¬Palindrome (X k j) := by
  have hz:=z_ge k
  have hh:=h_ge k j
  have hp:=Nat.mul_le_mul_left (H k j) (show 10≤Z k by omega)
  have hp2:=Nat.mul_le_mul_right (Z k) (show 10≤H k j by omega)
  apply Fusion196.IndependentGapRankRelay.safe_ten_mul
  · unfold X
    rw [Nat.mul_assoc]
    omega
  · rw [←x_num]
    let xs : List Block := [(2*j+1,P j-1),(1,8),(2*(k+1)-1,Q k-1),(2,10)]
    refine ⟨Q k*num xs,?_⟩
    change 0+Z k*num xs=10*(Q k*num xs)
    rw [Nat.zero_add,z_q,Nat.mul_assoc]

theorem safe_s (k j : Nat) : ¬Palindrome (S k j) := by
  have hz:=z_ge k
  have hh:=h_ge k j
  apply Fusion196.IndependentGapRankRelay.safe_ten_mul
  · unfold S
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  · refine ⟨11*Q k*(H k j-1),?_⟩
    unfold S
    rw [z_q]
    ac_rfl

theorem safe_y (k j : Nat) : ¬Palindrome (Y k j) := by
  let l:=2*(k+1)+1+2*j+2*(k+1)
  let V:=H k j*Z k
  have hV:10^l=V := by
    unfold l V
    rw [Nat.pow_add,←h_pow]
    rfl
  have hz:=z_ge k
  have hh:=h_ge k j
  have hp:=Nat.mul_le_mul_left (H k j) (show 99≤Z k by omega)
  have hYbal:=congrArg (fun t=>t*(11*Z k+99)) (Nat.sub_add_cancel (show 1≤H k j by omega))
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add] at hYbal
  rw [show H k j*(11*Z k)=11*V by unfold V; ac_rfl,
    show H k j*99=99*H k j by ac_rfl] at hYbal
  have hYeq:Y k j=(H k j-1)*(11*Z k)+(H k j-1)*99 := by simp [Y,Nat.mul_add]
  have hb:Y k j+11*Z k+99=11*V+99*H k j := by rw [hYeq]; omega
  have hYlo:11*V≤Y k j := by omega
  have hYhi:Y k j<100*V := by
    have hv:99*H k j≤V := by unfold V; simpa [Nat.mul_comm] using hp
    have hvpos:0<V := Nat.mul_pos (by omega) (by omega)
    omega
  have hZm:Z k%100=0 := by
    unfold Z
    rw [show 2*(k+1)=2+2*k by omega,Nat.pow_add,Nat.mul_mod]
    simp
  have hHm:H k j%100=0 := by
    unfold H
    rw [Nat.mul_mod,hZm,Nat.mul_zero]
  have hmod:Y k j%100=1 := by
    have h1:(H k j-1)%100=99 := by omega
    have h2:(11*Z k+99)%100=99 := by omega
    unfold Y
    rw [Nat.mul_mod,h1,h2]
  have hhilo:10^(l+2-1)≤Y k j := by
    rw [show l+2-1=l+1 by omega,Nat.pow_succ,hV]
    omega
  have hhihi:Y k j<10^(l+2) := by
    rw [Nat.pow_add,hV]
    simpa [Nat.mul_comm] using hYhi
  have hr:=reverse_canonical (l+2) (Y k j) (by omega) hhilo hhihi
  have hdiv:Y k j/10^2<10^l :=
    quotient_block_lt 2 l _ (by simpa [Nat.add_comm] using hhihi)
  have hpadd:=reverse_blocks 2 l (Y k j%10^2) (Y k j/10^2)
    (Nat.mod_lt _ (by decide)) hdiv
  rw [Nat.mod_add_div] at hpadd
  rw [show 2+l=l+2 by omega] at hpadd
  change paddedReverse (l+2) (Y k j)=paddedReverse l (Y k j/100)+10^l*paddedReverse 2 (Y k j%100) at hpadd
  rw [hmod,show paddedReverse 2 1=10 by decide +kernel,hV] at hpadd
  have hb:=paddedReverse_lt l (Y k j/100)
  rw [hV] at hb
  intro hbad
  unfold Palindrome at hbad
  rw [hr,hpadd] at hbad
  omega

/-- Original two-clock common future and safe source/intermediate paths. -/
theorem larger_even_bridge (k j : Nat) :
    N k j=Kbig k j/11 ∧
    step (N k j)=X k j ∧ step (X k j)=Y k j ∧
    step (Ksmall k j)=S k j ∧ step (S k j)=Y k j ∧
    ¬Palindrome (N k j) ∧ ¬Palindrome (X k j) ∧
    ¬Palindrome (Ksmall k j) ∧ ¬Palindrome (S k j) ∧ ¬Palindrome (Y k j) :=
  ⟨n_div k j,step_n k j,step_x k j,step_small k j,step_s k j,
    safe_n k j,safe_x k j,safe_small k j,safe_s k j,safe_y k j⟩

theorem larger_even_connected (k j : Nat) :
    SafeComponent.Connected step Palindrome (N k j) (Ksmall k j) := by
  have hX : SafeComponent.Connected step Palindrome (N k j) (X k j) := by
    rw [←step_n]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl (safe_n k j)
  have hY : SafeComponent.Connected step Palindrome (N k j) (Y k j) := by
    rw [←step_x]
    exact SafeComponent.Connected.forward hX (safe_x k j)
  have hS : SafeComponent.Connected step Palindrome (N k j) (S k j) := by
    apply SafeComponent.Connected.backward
    · rwa [step_s]
    · exact safe_s k j
  apply SafeComponent.Connected.backward
  · rwa [step_small]
  · exact safe_small k j

#print axioms larger_even_bridge
#print axioms larger_even_connected
end Fusion196.ParityProductBridge
