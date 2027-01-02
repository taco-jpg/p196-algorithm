import MixedWidthSignedOracle

namespace Fusion196.RunDerivativeOracle
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Run := Nat × Nat
def length : List Run → Nat
  | [] => 0
  | (h,g)::rs => h+g+length rs
def Good (c : Nat) : List Run→Prop
  | [] => True
  | (h,g)::rs => c≤h ∧ c≤g ∧ Good c rs

def maskWord : List Run→List Block
  | [] => []
  | (h,g)::rs => (h,10^h-1)::(g,0)::maskWord rs
def mask (rs : List Run) := num (maskWord rs)

def payload (a A C : Nat) : List Run→List Block
  | [] => [(a,A)]
  | (h,g)::rs => (h,10^h-C)::(g,C-1)::payload a A C rs

def first (a A C : Nat) (h g : Nat) (rs : List Run) : List Block :=
  (h,10^h-C-1)::(g,C-1)::payload a A C rs

def whole (a A B C j h g : Nat) (rs : List Run) : List Block :=
  (j,10^j-B)::first a A C h g rs

def Phi (c C : Nat) := 10^c-paddedReverse c (C-1)

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h
private theorem scale_pad (a b : Nat) (h:a≤b) :
    10^a*10^(b-a)=10^b := by rw [←Nat.pow_add,show a+(b-a)=b by omega]

theorem mask_width (rs : List Run) : width (maskWord rs)=length rs := by
  induction rs with
  | nil => rfl
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    simp [maskWord,length,width,ih]
    omega
theorem mask_scale (rs : List Run) : scale (maskWord rs)=10^(length rs) := by
  rw [scale_eq,mask_width]
theorem mask_bound (rs : List Run) : Bounded (maskWord rs) := by
  induction rs with
  | nil => exact True.intro
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    have hp:=pow_pos h
    exact ⟨by omega,pow_pos g,ih⟩
theorem mask_rev (rs : List Run) :
    paddedReverse (length rs) (mask rs)=backwards (maskWord rs) := by
  rw [←mask_width]
  exact padded_num _ (mask_bound rs)

theorem payload_width (a A C : Nat) (rs : List Run) :
    width (payload a A C rs)=a+length rs := by
  induction rs with
  | nil => simp [payload,width,length]
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    simp [payload,width,length,ih]
    omega
theorem payload_scale (a A C : Nat) (rs : List Run) :
    scale (payload a A C rs)=10^(a+length rs) := by
  rw [scale_eq,payload_width]
theorem first_width (a A C h g : Nat) (rs : List Run) :
    width (first a A C h g rs)=a+length ((h,g)::rs) := by
  simp [first,width,payload_width,length]
  omega
theorem first_scale (a A C h g : Nat) (rs : List Run) :
    scale (first a A C h g rs)=10^(a+length ((h,g)::rs)) := by
  rw [scale_eq,first_width]
theorem whole_width (a A B C j h g : Nat) (rs : List Run) :
    width (whole a A B C j h g rs)=a+j+length ((h,g)::rs) := by
  simp [whole,width,first_width]
  omega

theorem payload_good (a A c C : Nat) (ha:0<a)
    (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c rs) :
    Bounded (payload a A C rs) ∧ Full (payload a A C rs) := by
  induction rs with
  | nil =>
    exact ⟨⟨hA,True.intro⟩,full_single a A ha hlo hA⟩
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    obtain ⟨hb,hf⟩:=ih hr
    have h1:=pow_le c h hh
    have h2:=pow_le c g hg
    have h1':10^h-C<10^h:=by omega
    have h2':C-1<10^g:=by omega
    exact ⟨⟨h1',h2',hb⟩,full_cons h _ _ h1' (full_cons g _ _ h2' hf)⟩

theorem first_good (a A c C h g : Nat) (ha:0<a)
    (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    Bounded (first a A C h g rs) ∧ Full (first a A C h g rs) := by
  obtain ⟨hh,hg,hr⟩:=hr
  obtain ⟨hb,hf⟩:=payload_good a A c C ha hlo hA hc hC rs hr
  have h1:=pow_le c h hh
  have h2:=pow_le c g hg
  have h1':10^h-C-1<10^h:=by omega
  have h2':C-1<10^g:=by omega
  exact ⟨⟨h1',h2',hb⟩,full_cons h _ _ h1' (full_cons g _ _ h2' hf)⟩

theorem whole_good (a A b B c C j h g : Nat) (ha:0<a)
    (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    Bounded (whole a A B C j h g rs) ∧ Full (whole a A B C j h g rs) := by
  obtain ⟨h1,h2⟩:=first_good a A c C h g ha hlo hA hc hC rs hr
  have hj:=pow_le b j hbj
  have hlow:10^j-B<10^j:=by omega
  exact ⟨⟨hlow,h1⟩,full_cons j _ _ hlow h2⟩

private theorem factor_block (P C : Nat) (hP:0<P) (hC:0<C) (hh:C≤P) :
    P-C+P*(C-1)=C*(P-1) := by
  have h1:=congrArg (fun t=>P*t) (Nat.sub_add_cancel (show 1≤C by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun t=>t*C) (Nat.sub_add_cancel (show 1≤P by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  rw [Nat.mul_comm C (P-1)]
  omega

theorem mask_cons (h g : Nat) (rs : List Run) :
    mask ((h,g)::rs)=10^h-1+10^(h+g)*mask rs := by
  simp only [mask,maskWord,num,Nat.zero_add,Nat.mul_assoc,Nat.pow_add]
theorem payload_num (a A c C : Nat) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c rs) :
    num (payload a A C rs)=A*10^(length rs)+C*mask rs := by
  induction rs with
  | nil => simp [payload,num,length,mask,maskWord]
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    have he:=ih hr
    have hH:=pow_le c h hh
    have hf:=factor_block (10^h) C (pow_pos h) hc (by omega)
    have hN:num (payload a A C ((h,g)::rs))=
        (10^h-C)+10^h*(C-1)+10^(h+g)*num (payload a A C rs):=by
      simp only [payload,num,Nat.mul_add,Nat.pow_add]
      ac_rfl
    rw [hN,hf,he,mask_cons,length,Nat.pow_add,Nat.mul_add]
    simp only [Nat.pow_add,Nat.mul_add]
    ac_rfl

theorem first_num (a A c C h g : Nat) (_hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c ((h,g)::rs)) :
    num (first a A C h g rs)+1=num (payload a A C ((h,g)::rs)) := by
  have hh:=hr.1
  have hP:=pow_le c h hh
  simp [first,payload,num]
  omega

/-- The exact signed input value in a balanced natural equality. -/
theorem whole_num (a A b B c C j h g : Nat)
    (_hb:0<B) (hB:B<10^b) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    num (whole a A B C j h g rs)+B=
      A*10^(j+length ((h,g)::rs))+C*(10^j*mask ((h,g)::rs)) := by
  have hJ:=pow_le b j hbj
  have h1:=first_num a A c C h g hc hC rs hr
  rw [payload_num a A c C hc hC _ hr] at h1
  have h2:=congrArg (fun t=>10^j*t) h1
  simp only [Nat.mul_add,Nat.mul_one] at h2
  have he:num (whole a A B C j h g rs)+B=
      (10^j-B)+10^j*num (first a A C h g rs)+B:=rfl
  rw [he,Nat.pow_add]
  have h3:10^j*(A*10^(length ((h,g)::rs)))=A*(10^j*10^(length ((h,g)::rs))):=by ac_rfl
  have h4:10^j*(C*mask ((h,g)::rs))=C*(10^j*mask ((h,g)::rs)):=by ac_rfl
  rw [h3,h4] at h2
  omega

/-- A complete regular run pair. Its physical complement reversal
is proved on the actual h and g widths, not a fictitious uniform block. -/
theorem pair_rev (c C h g : Nat)
    (hc:0<C) (hC:C<10^c) (hh:c≤h) (hg:c≤g) :
    10^c*(paddedReverse g (C-1)+10^g*paddedReverse h (10^h-C))=
      10^g*(10^h-1)*Phi c C := by
  have hH:=pow_le c h hh
  have hG:=pow_le c g hg
  have h0:paddedReverse c (C-1)<10^c:=paddedReverse_lt c _
  have h1:=reverse_high_zeros c (g-c) (C-1) (by omega)
  rw [show c+(g-c)=g by omega] at h1
  have h2:=reverse_high_zeros c (h-c) (C-1) (by omega)
  rw [show c+(h-c)=h by omega] at h2
  have h3:=reverse_complement h (C-1) (by omega)
  rw [show 10^h-1-(C-1)=10^h-C by omega,h2] at h3
  have h4:=congrArg (fun t=>10^c*t) h3
  simp only [Nat.mul_add,Nat.mul_one] at h4
  have h5:10^c*(10^(h-c)*paddedReverse c (C-1))=
      10^h*paddedReverse c (C-1):=by rw [←Nat.mul_assoc,scale_pad c h hh]
  rw [h5] at h4
  rw [h1]
  have ha:10^c*(10^(g-c)*paddedReverse c (C-1))=
      10^g*paddedReverse c (C-1):=by rw [←Nat.mul_assoc,scale_pad c g hg]
  have hb:10^c*(10^g*paddedReverse h (10^h-C))=
      10^g*(10^c*paddedReverse h (10^h-C)):=by ac_rfl
  rw [Nat.mul_add,ha,hb,←Nat.mul_add]
  unfold Phi
  have hsub:10^c-paddedReverse c (C-1)+paddedReverse c (C-1)=10^c:=Nat.sub_add_cancel (by omega)
  have he:=congrArg (fun t=>(10^h-1)*t) hsub
  simp only [Nat.mul_add] at he
  have hP:0<10^h:=pow_pos h
  have hbal:=congrArg (fun t=>t*paddedReverse c (C-1))
    (Nat.sub_add_cancel (show 1≤10^h by omega))
  simp only [Nat.add_mul,Nat.one_mul] at hbal
  have hbal2:=congrArg (fun t=>t*10^c)
    (Nat.sub_add_cancel (show 1≤10^h by omega))
  simp only [Nat.add_mul,Nat.one_mul] at hbal2
  have hc1:10^c*10^h=10^h*10^c:=by ac_rfl
  rw [hc1] at h4
  have hfinal : paddedReverse c (C-1)+10^c*paddedReverse h (10^h-C) =
    (10^h-1)*(10^c-paddedReverse c (C-1)) := by omega
  rw [hfinal, Nat.mul_assoc]

theorem payload_reverse (a A c C : Nat) (hc:0<C) (hC:C<10^c)
    (rs : List Run) (hr:Good c rs) :
    10^c*backwards (payload a A C rs)=10^c*paddedReverse a A+
      10^a*Phi c C*backwards (maskWord rs) := by
  induction rs with
  | nil => simp [payload,backwards,scale,maskWord]
  | cons z rs ih =>
    rcases z with ⟨h,g⟩
    obtain ⟨hh,hg,hr⟩:=hr
    have hlocal:=pair_rev c C h g hc hC hh hg
    have htail:=ih hr
    have hp:backwards (payload a A C ((h,g)::rs))=
        backwards (payload a A C rs)+10^(a+length rs)*
          (paddedReverse g (C-1)+10^g*paddedReverse h (10^h-C)):=by
      simp only [payload,backwards,scale,payload_scale,Nat.mul_add]
      ac_rfl
    have hm:backwards (maskWord ((h,g)::rs))=
        backwards (maskWord rs)+10^(length rs)*10^g*(10^h-1):=by
      simp only [maskWord,backwards,scale,mask_scale,reverse_zero,reverse_nines,
        Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      ac_rfl
    rw [hp,hm,Nat.mul_add,htail]
    have he:10^c*(10^(a+length rs)*(paddedReverse g (C-1)+
         10^g*paddedReverse h (10^h-C)))=
        10^a*Phi c C*(10^(length rs)*10^g*(10^h-1)):=by
      rw [show 10^c*(10^(a+length rs)*(paddedReverse g (C-1)+
         10^g*paddedReverse h (10^h-C)))=
         10^(a+length rs)*(10^c*(paddedReverse g (C-1)+10^g*paddedReverse h (10^h-C))) by ac_rfl,
         hlocal,Nat.pow_add]
      ac_rfl
    rw [he,Nat.mul_add]
    ac_rfl

theorem first_reverse (a A c C h g : Nat) (hc:0<C) (hC:C<10^c)
    (hcU:C%10≠0) (hpos:0<h) (rs : List Run) (hr:Good c ((h,g)::rs)) :
    backwards (first a A C h g rs)+10^(a+length ((h,g)::rs)-1)=
      backwards (payload a A C ((h,g)::rs)) := by
  have hh:=hr.1
  have hH:=pow_le c h hh
  have hp:=pow_pos h
  have h1:=reverse_complement h C (by omega)
  have h2:=reverse_complement h (C-1) (by omega)
  change paddedReverse h (10^h-1-C)+paddedReverse h C+1=10^h at h1
  change paddedReverse h (10^h-1-(C-1))+paddedReverse h (C-1)+1=10^h at h2
  rw [show 10^h-1-C=10^h-C-1 by omega] at h1
  rw [show 10^h-1-(C-1)=10^h-C by omega] at h2
  have hpred:=reverse_predecessor_unit (h-1) C hcU
  rw [show h-1+1=h by omega] at hpred
  have hdiff:paddedReverse h (10^h-C-1)+10^(h-1)=paddedReverse h (10^h-C):=by omega
  have he:=congrArg (fun t=>(10^g*10^(a+length rs))*t) hdiff
  simp only [Nat.mul_add] at he
  have hpw:(10^g*10^(a+length rs))*10^(h-1)=10^(a+length ((h,g)::rs)-1):=by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    simp [length]
    omega
  rw [hpw] at he
  simp only [first,payload,backwards,scale,payload_scale]
  omega

/-- Exact derivative-source reversal. The mask is represented by its
run list, so all powers and canonical widths are physical. The final
factor 10^c keeps the theorem valid even when c>a+1. -/
theorem derivative_balance (a A b B c C j h g : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (_hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (hcU:C%10≠0) (hpos:0<h)
    (rs : List Run) (hr:Good c ((h,g)::rs)) :
    10^c*(reverse10 (num (whole a A B C j h g rs))+
      11*10^(a+length ((h,g)::rs)-1)) =
      10^c*(paddedReverse a A+10^(j+length ((h,g)::rs)+a-b)*Phi b B)+
      10^a*Phi c C*paddedReverse (j+length ((h,g)::rs)) (10^j*mask ((h,g)::rs)) := by
  let T := length ((h,g)::rs)
  have hr0:=first_reverse a A c C h g hc hC hcU hpos rs hr
  change backwards (first a A C h g rs)+10^(a+T-1)=
    backwards (payload a A C ((h,g)::rs)) at hr0
  have hp:=payload_reverse a A c C hc hC _ hr
  have hp0:=congrArg (fun t=>10^c*t) hr0
  simp only [Nat.mul_add] at hp0
  have hJ:=pow_le b j hbj
  have h1:=reverse_high_zeros b (j-b) (B-1) (by omega)
  rw [show b+(j-b)=j by omega] at h1
  have h2:=reverse_complement j (B-1) (by omega)
  change paddedReverse j (10^j-1-(B-1))+paddedReverse j (B-1)+1=10^j at h2
  rw [show 10^j-1-(B-1)=10^j-B by omega,h1] at h2
  have h3:=congrArg (fun t=>10^(a+T)*t) h2
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have hp1:10^(a+T)*10^(j-b)=10^(j+T+a-b):=by
    rw [←Nat.pow_add]
    congr 1
    omega
  have hp2:10^(a+T)*10^j=10^(j+T+a-b)*10^b:=by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  have hp3:10^(a+T)*(10^(j-b)*paddedReverse b (B-1))=
      10^(j+T+a-b)*paddedReverse b (B-1):=by rw [←Nat.mul_assoc,hp1]
  rw [hp3,hp2] at h3
  have hphi:paddedReverse b (B-1)+Phi b B=10^b:=by
    unfold Phi
    have hh:=paddedReverse_lt b (B-1)
    omega
  have hphi2:=congrArg (fun t=>10^(j+T+a-b)*t) hphi
  simp only [Nat.mul_add] at hphi2
  have hlow:10^(a+T)*paddedReverse j (10^j-B)+10^(a+T)=
      10^(j+T+a-b)*Phi b B:=by omega
  have hlo' :=congrArg (fun t=>10^c*t) hlow
  simp only [Nat.mul_add] at hlo'
  have hmask_lt:mask ((h,g)::rs)<10^T:=by
    unfold mask T
    rw [←mask_width]
    exact num_lt _ (mask_bound _)
  have hmask:=reverse_low_zeros j T (mask ((h,g)::rs)) hmask_lt
  rw [mask_rev] at hmask
  have hword:backwards (whole a A B C j h g rs)=backwards (first a A C h g rs)+
       10^(a+T)*paddedReverse j (10^j-B):=by
    simp only [whole,backwards,first_scale,T]
  have hT:0<a+T:=by omega
  have hpow:10^(a+T)=10^(a+T-1)*10:=by
    calc
      _ = 10^(a+T-1+1):=by congr 1; omega
      _ = _ := by simp [Nat.pow_succ]
  have hcorr:10^c*(11*10^(a+T-1))=
      10^c*10^(a+T-1)+10^c*10^(a+T):=by
    rw [hpow,show 11*10^(a+T-1)=10^(a+T-1)+10^(a+T-1)*10 by omega,Nat.mul_add]
  obtain ⟨hbnd,hfull⟩:=whole_good a A b B c C j h g ha hlo hA hb hB hbj hc hC rs hr
  rw [actual_reverse _ hbnd hfull,hword,Nat.mul_add,Nat.mul_add,hmask]
  rw [hcorr,Nat.mul_add]
  change 10^c*backwards (first a A C h g rs)+
    10^c*(10^(a+T)*paddedReverse j (10^j-B))+
    (10^c*10^(a+T-1)+10^c*10^(a+T)) =
    10^c*paddedReverse a A+
    10^c*(10^(j+T+a-b)*Phi b B)+10^a*Phi c C*backwards (maskWord ((h,g)::rs))
  omega

#print axioms whole_num
#print axioms pair_rev
#print axioms first_reverse
#print axioms derivative_balance
end Fusion196.RunDerivativeOracle
