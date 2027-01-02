import DerivativeNumericAdapter

namespace Fusion196.NegativeDerivativeOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter (rank bits9 pal_mask_reflect)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h

/-- Actual negative signed run normalization, LSD-first. The low
subtraction borrow is already present and remains one through
each run/gap, finally paid by the true top cap A−1. -/
def negPayload (a A C : Nat) : List Run→List Block
  | []=>[(a,A-1)]
  | (h,g)::rs=>(h,C-1)::(g,10^g-C)::negPayload a A C rs
def negWhole (a A B C j h g : Nat) (rs : List Run) : List Block :=
  (j,10^j-B)::negPayload a A C ((h,g)::rs)

def NN (a A B C j h g : Nat) (rs : List Run) : Nat :=
  num (negWhole a A B C j h g rs)

theorem neg_width (a A C : Nat) (rs : List Run) :
    width (negPayload a A C rs)=a+length rs := by
  induction rs with
  | nil=>simp [negPayload,width,length]
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    simp [negPayload,width,length,ih]
    omega

theorem neg_scale (a A C : Nat) (rs : List Run) :
    scale (negPayload a A C rs)=10^(a+length rs) := by
  rw [scale_eq,neg_width]

theorem whole_width (a A B C j h g : Nat) (rs : List Run) :
    width (negWhole a A B C j h g rs)=a+j+length ((h,g)::rs) := by
  simp [negWhole,width,neg_width]
  omega

theorem neg_good (a A c C : Nat) (ha:0<a) (hlo:10^(a-1)≤A-1) (hA:A<10^a)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c rs) :
    Bounded (negPayload a A C rs) ∧ Full (negPayload a A C rs) := by
  induction rs with
  | nil=>exact ⟨⟨by omega,True.intro⟩,full_single a (A-1) ha hlo (by omega)⟩
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    obtain ⟨hb,hf⟩:=ih hr
    have h1:=pow_le c h hh
    have h2:=pow_le c g hg
    have h1':C-1<10^h:=by omega
    have h2':10^g-C<10^g:=by omega
    exact ⟨⟨h1',h2',hb⟩,full_cons h _ _ h1' (full_cons g _ _ h2' hf)⟩

theorem whole_good (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A-1) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    Bounded (negWhole a A B C j h g rs) ∧ Full (negWhole a A B C j h g rs) := by
  obtain ⟨h1,h2⟩:=neg_good a A c C ha hlo hA hc hC _ hr
  have hJ:=pow_le b j hbj
  have hj:10^j-B<10^j:=by omega
  exact ⟨⟨hj,h1⟩,full_cons j _ _ hj h2⟩

private theorem pair_value (h g C : Nat) (hc:0<C) (hC:C≤10^g) :
    (C-1)+10^h*(10^g-C)+C*(10^h-1)+1=10^(h+g) := by
  have hp:=pow_pos h
  have he:=congrArg (fun t=>10^h*t) (Nat.sub_add_cancel hC)
  simp only [Nat.mul_add] at he
  have he2:=congrArg (fun t=>t*C) (Nat.sub_add_cancel (show 1≤10^h by omega))
  simp only [Nat.add_mul,Nat.one_mul] at he2
  rw [Nat.mul_comm C (10^h-1)]
  rw [Nat.pow_add]
  omega

theorem neg_num (a A c C : Nat) (hA:0<A) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c rs) :
    num (negPayload a A C rs)+C*mask rs+1=A*10^(length rs) := by
  induction rs with
  | nil=>simp [negPayload,num,length,mask,maskWord];omega
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    have he:=ih hr
    have hG:=pow_le c g hg
    have hv:=pair_value h g C hc (by omega)
    have hN:num (negPayload a A C ((h,g)::rs))=
        (C-1)+10^h*(10^g-C)+10^(h+g)*num (negPayload a A C rs):=by
      simp only [negPayload,num,Nat.mul_add,Nat.pow_add]
      ac_rfl
    rw [hN,mask_cons,length,Nat.mul_add]
    have hP:=congrArg (fun t=>10^(h+g)*t) he
    simp only [Nat.mul_add,Nat.mul_one] at hP
    rw [show 10^(h+g)*(C*mask rs)=C*(10^(h+g)*mask rs) by ac_rfl,
      show 10^(h+g)*(A*10^(length rs))=A*10^(h+g+length rs) by simp only [Nat.pow_add];ac_rfl] at hP
    omega

theorem whole_num (a A b B c C j h g : Nat)
    (hA:0<A) (_hb:0<B) (hB:B<10^b) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    NN a A B C j h g rs+B+C*bits9 j h g rs=A*10^(rank j h g rs) := by
  have hJ:=pow_le b j hbj
  have he:=neg_num a A c C hA hc hC _ hr
  have hp:=congrArg (fun t=>10^j*t) he
  simp only [Nat.mul_add,Nat.mul_one] at hp
  change (10^j-B)+10^j*num (negPayload a A C ((h,g)::rs))+B+
    C*(10^j*mask ((h,g)::rs))=A*10^(j+length ((h,g)::rs))
  rw [show 10^j*(C*mask ((h,g)::rs))=C*(10^j*mask ((h,g)::rs)) by ac_rfl,
    show 10^j*(A*10^(length ((h,g)::rs)))=A*10^(j+length ((h,g)::rs)) by rw [Nat.pow_add];ac_rfl] at hp
  omega

/-- Actual negative run reversal, derived from the positive pair
oracle by exact digit complement on the two whole local widths. -/
theorem negative_pair_reverse (c C h g : Nat)
    (hc:0<C) (hC:C<10^c) (hh:c≤h) (hg:c≤g) :
    10^c*(paddedReverse g (10^g-C)+10^g*paddedReverse h (C-1))+
      10^g*(10^h-1)*Phi c C=10^c*(10^(h+g)-1) := by
  have hp:=pair_rev c C h g hc hC hh hg
  have hH:=pow_le c h hh
  have hG:=pow_le c g hg
  have h1:=reverse_complement h (C-1) (by omega)
  have h2:=reverse_complement g (C-1) (by omega)
  rw [show 10^h-1-(C-1)=10^h-C by omega] at h1
  rw [show 10^g-1-(C-1)=10^g-C by omega] at h2
  have h3:=congrArg (fun t=>10^g*t) h1
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have hs:paddedReverse g (10^g-C)+10^g*paddedReverse h (C-1)+
       (paddedReverse g (C-1)+10^g*paddedReverse h (10^h-C))+1=10^(h+g):=by
    rw [Nat.pow_add,Nat.mul_comm (10^h)]
    omega
  have h4:=congrArg (fun t=>10^c*t) hs
  simp only [Nat.mul_add,Nat.mul_one] at h4
  have hpow:0<10^(h+g):=pow_pos _
  have h5:=congrArg (fun t=>10^c*t) (Nat.sub_add_cancel (show 1≤10^(h+g) by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h5
  simp only [Nat.mul_add] at *
  omega

theorem neg_reverse (a A c C : Nat) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c rs) :
    10^c*(backwards (negPayload a A C rs)+10^a)+
      10^a*Phi c C*backwards (maskWord rs)=
      10^c*(paddedReverse a (A-1)+10^(a+length rs)) := by
  induction rs with
  | nil=>simp [negPayload,backwards,scale,maskWord,length]
  | cons z rs ih=>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    have hlocal:=negative_pair_reverse c C h g hc hC hh hg
    have htail:=ih hr
    let S:=10^(a+length rs)
    let V:=10^g*(10^h-1)
    let P:=paddedReverse g (10^g-C)+10^g*paddedReverse h (C-1)
    have hloc:=congrArg (fun t=>S*t) hlocal
    change S*(10^c*P+V*Phi c C)=S*(10^c*(10^(h+g)-1)) at hloc
    rw [Nat.mul_add] at hloc
    have hN:backwards (negPayload a A C ((h,g)::rs))=
        backwards (negPayload a A C rs)+S*P:=by
      unfold S P
      simp only [negPayload,backwards,scale,neg_scale,Nat.mul_add]
      ac_rfl
    have hM:backwards (maskWord ((h,g)::rs))=
        backwards (maskWord rs)+10^(length rs)*V:=by
      unfold V
      simp only [maskWord,backwards,scale,mask_scale,reverse_zero,reverse_nines,
        Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      ac_rfl
    have hp1:10^c*(S*P)=S*(10^c*P):=by ac_rfl
    have hp2:10^a*Phi c C*(10^(length rs)*V)=S*(V*Phi c C):=by
      unfold S;rw [Nat.pow_add];ac_rfl
    have hp3:10^(a+length ((h,g)::rs))=S*10^(h+g):=by
      unfold S;rw [←Nat.pow_add];congr 1;simp [length];omega
    have he:=congrArg (fun t=>S*(10^c*t))
      (Nat.sub_add_cancel (show 1≤10^(h+g) from pow_pos _))
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [hN,hM,hp3]
    simp only [Nat.mul_add] at *
    -- Keep each monomial in the same order.
    rw [hp1,hp2] 
    rw [show 10^c*(S*10^(h+g))=S*(10^c*10^(h+g)) by ac_rfl]
    have hS:10^c*S=S*10^c:=by ac_rfl
    change 10^c*backwards (negPayload a A C rs)+10^c*10^a+
      10^a*Phi c C*backwards (maskWord rs)=
      10^c*paddedReverse a (A-1)+10^c*S at htail
    omega

/-- Original actual reversal, with no false short-width branch.
The scaling accommodates a wider coefficient than the top cap. -/
theorem whole_reverse_balance (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A-1) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    10^c*(reverse10 (NN a A B C j h g rs)+Phi a A)+
      10^a*Phi c C*paddedReverse (rank j h g rs) (bits9 j h g rs)=
      10^c*(10^(rank j h g rs+a-b)*Phi b B) := by
  let L:=length ((h,g)::rs)
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let S:=10^(a+L)
  let n:=NN a A B C j h g rs
  have hrev:=neg_reverse a A c C hc hC _ hr
  have hJ:=pow_le b j hbj
  have h1:=reverse_high_zeros b (j-b) (B-1) (by omega)
  rw [show b+(j-b)=j by omega] at h1
  have h2:=reverse_complement j (B-1) (by omega)
  rw [show 10^j-1-(B-1)=10^j-B by omega,h1] at h2
  have h3:=congrArg (fun t=>S*t) h2
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have hp1:S*10^(j-b)=10^(M+a-b):=by
    unfold S M rank L;rw [←Nat.pow_add];congr 1;omega
  have hp2:S*10^j=10^(M+a-b)*10^b:=by
    unfold S M rank L;rw [←Nat.pow_add,←Nat.pow_add];congr 1;omega
  rw [←Nat.mul_assoc,hp1,hp2] at h3
  have hphi:paddedReverse b (B-1)+Phi b B=10^b:=by
    unfold Phi;have hp:=paddedReverse_lt b (B-1);omega
  have hphi2:=congrArg (fun t=>10^(M+a-b)*t) hphi
  simp only [Nat.mul_add] at hphi2
  have hlow:S*paddedReverse j (10^j-B)+S=10^(M+a-b)*Phi b B:=by omega
  have hlow':=congrArg (fun t=>10^c*t) hlow
  simp only [Nat.mul_add] at hlow'
  have hPhiA:paddedReverse a (A-1)+Phi a A=10^a:=by
    unfold Phi;have hp:=paddedReverse_lt a (A-1);omega
  have hpa:=congrArg (fun t=>10^c*t) hPhiA
  simp only [Nat.mul_add] at hpa
  have hmask_lt:mask ((h,g)::rs)<10^L:=by unfold mask L;rw [←mask_width];exact num_lt _ (mask_bound _)
  have hmask:=reverse_low_zeros j L (mask ((h,g)::rs)) hmask_lt
  rw [mask_rev] at hmask
  change paddedReverse M Z=backwards (maskWord ((h,g)::rs)) at hmask
  have hword:backwards (negWhole a A B C j h g rs)=backwards (negPayload a A C ((h,g)::rs))+
       S*paddedReverse j (10^j-B):=by simp only [negWhole,backwards,neg_scale,S,L]
  obtain ⟨hbnd,hfull⟩:=whole_good a A b B c C j h g ha hlo hA hb hB hbj hc hC rs hr
  change 10^c*(reverse10 (num (negWhole a A B C j h g rs))+Phi a A)+
    10^a*Phi c C*paddedReverse M Z=10^c*(10^(M+a-b)*Phi b B)
  rw [actual_reverse _ hbnd hfull,hword,hmask]
  simp only [Nat.mul_add] at *
  change 10^c*backwards (negPayload a A C ((h,g)::rs))+10^c*10^a+
    10^a*Phi c C*backwards (maskWord ((h,g)::rs))=
    10^c*paddedReverse a (A-1)+10^c*S at hrev
  omega

#print axioms whole_num
#print axioms negative_pair_reverse
#print axioms neg_reverse
#print axioms whole_reverse_balance
end Fusion196.NegativeDerivativeOracle
