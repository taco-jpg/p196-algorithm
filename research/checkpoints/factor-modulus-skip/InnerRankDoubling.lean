import MixedWidthSignedOracle

namespace Fusion196.InnerRankDoubling
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rep (q : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => q+10*rep q n

theorem rep_lt (q n : Nat) (hq:q<10) : rep q n<10^n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,Nat.pow_succ]
    omega

theorem rep_snoc (q n : Nat) : rep q (n+1)=rep q n+q*10^n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    change q+10*rep q (n+1)=(q+10*rep q n)+q*10^(n+1)
    rw [ih,Nat.pow_succ,Nat.mul_add]
    rw [show 10*(q*10^n)=q*(10^n*10) by ac_rfl]
    omega

theorem rep_rev (q n : Nat) (hq:q<10) :
    paddedReverse n (rep q n)=rep q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = paddedReverse (1+n) (q+10^1*rep q n) := by rw [Nat.add_comm 1 n]; rfl
      _ = _ := by
        rw [reverse_blocks 1 n q (rep q n) hq (rep_lt q n hq),ih,reverse_one,
          Nat.mod_eq_of_lt hq,rep_snoc]
        ac_rfl

theorem rep_scale (q n : Nat) : rep q n=q*rep 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,rep,ih,Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem rep_lower (q n : Nat) : q*10^n≤rep q (n+1) := by rw [rep_snoc]; omega

def a (k : Nat) := 2*k+1
def r (k : Nat) := k+1
def m (k h : Nat) := 2*(r k+h)
def v (k h g : Nat) := 3*r k+h+g
def w (k g : Nat) := 3*r k+g
def z (k h g : Nat) := v k h g+h+1
def u (k h g : Nat) := w k g+m k h+z k h g
def v2 (k g : Nat) := 2*r k+g
def z2 (k g : Nat) := v2 k g+1
def m2 (k h : Nat) := 2*m k h

def A (k : Nat) := rep 5 (a k)
def B (k : Nat) := 2*A k
def D (k : Nat) := rep 1 (a k)

theorem a_pos (k : Nat) : 0<a k := by simp [a]
theorem a_eq (k : Nat) : a k+1=2*r k := by unfold a r; omega
theorem m_pos (k h : Nat) : 0<m k h := by unfold m r; omega
theorem aw (k g : Nat) : a k≤w k g := by unfold a w r; omega
theorem mz (k h g : Nat) : m k h≤z k h g := by unfold m z v r; omega
theorem az (k h g : Nat) : a k+z k h g-m k h=w k g := by unfold a z v m w r; omega
theorem v2a (k g : Nat) : a k+1≤v2 k g := by unfold a v2 r; omega
theorem z2r (k g : Nat) : r k≤z2 k g := by unfold z2 v2 r; omega
theorem u2 (k h g : Nat) : v2 k g+m2 k h+z2 k g=u k h g := by
  unfold u w z z2 v v2 m2 m r; omega
theorem w2 (k g : Nat) : w k g=v2 k g+r k := by unfold w v2 r; omega
theorem ugeom (k h g : Nat) : u k h g=2*v k h g+m k h+1 := by
  unfold u w z v m r; omega
theorem v_depletes (k h g : Nat) : v2 k g+m k h/2=v k h g := by
  unfold v2 m v r; omega

theorem A_lt (k : Nat) : A k<10^(a k) := rep_lt 5 _ (by decide)
theorem A_lo (k : Nat) : 5*10^(a k-1)≤A k := by
  have h:=rep_lower 5 (a k-1)
  rw [show a k-1+1=a k by have hp:=a_pos k; omega] at h
  exact h
theorem A_rev (k : Nat) : paddedReverse (a k) (A k)=A k :=
  rep_rev 5 _ (by decide)
theorem B_eq (k : Nat) : B k=10*D k := by
  unfold B A D
  rw [rep_scale 5,←Nat.mul_assoc]
theorem D_pos (k : Nat) : 0<D k := by
  have h:=rep_lower 1 (a k-1)
  rw [show a k-1+1=a k by have hp:=a_pos k; omega,Nat.one_mul] at h
  have hP:0<10^(a k-1):=Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le hP h
theorem B_lo (k : Nat) : 10^(a k+1-1)≤B k := by
  rw [show a k+1-1=a k by omega]
  have hl:=A_lo k
  have hp:10^(a k)=10^(a k-1)*10 := by
    calc
      10^(a k)=10^(a k-1+1) := by congr 1
      _ = _ := by simp [Nat.pow_succ]
  rw [hp]
  unfold B
  omega
theorem B_lt (k : Nat) : B k<10^(a k+1) := by
  have h:=A_lt k
  rw [Nat.pow_succ]
  unfold B
  omega
theorem B_rev (k : Nat) : paddedReverse (a k+1) (B k)=D k := by
  rw [B_eq,show a k+1=1+a k by omega]
  have he:=reverse_low_zeros 1 (a k) (D k) (rep_lt 1 _ (by decide))
  simpa [D,rep_rev 1 (a k) (by decide)] using he

def nw (k h g c : Nat) : List Block :=
  [(w k g,A k),(m k h,10^(m k h)-c),(z k h g,c-1),(a k,A k)]
def tw (k h g : Nat) : List Block :=
  [(v2 k g,B k),(m2 k h,10^(m2 k h)-10^(r k)),(z2 k g,10^(r k)-1),(a k+1,B k)]

def N (k h g c : Nat) :=
  A k*(10^(u k h g)+1)+c*10^(w k g)*(10^(m k h)-1)
def Y (k h g : Nat) :=
  B k*(10^(u k h g)+1)+10^(w k g)*(10^(m2 k h)-1)

private theorem p_le (n t : Nat) (h:n≤t) : 10^n≤10^t :=
  Nat.pow_le_pow_right (by decide :0<10) h
private theorem p_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

theorem nw_bound (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h)) : Bounded (nw k h g c) := by
  have ha:=Nat.lt_of_lt_of_le (A_lt k) (p_le _ _ (aw k g))
  have hz:=p_le _ _ (mz k h g)
  exact ⟨ha,by omega,by omega,A_lt k,True.intro⟩
theorem nw_full (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h)) : Full (nw k h g c) := by
  have ha:=Nat.lt_of_lt_of_le (A_lt k) (p_le _ _ (aw k g))
  have hz:=p_le _ _ (mz k h g)
  have hl:=A_lo k
  unfold nw
  exact full_cons _ _ _ ha (full_cons _ _ _ (by omega)
    (full_cons _ _ _ (by omega) (full_single _ _ (a_pos k) (by omega) (A_lt k))))

theorem tw_bound (k h g : Nat) : Bounded (tw k h g) := by
  have hB:=Nat.lt_of_lt_of_le (B_lt k) (p_le _ _ (v2a k g))
  have hp:=p_le (r k) (m2 k h) (by unfold m2 m r; omega)
  have hz:=p_le _ _ (z2r k g)
  have hr:=p_pos (r k)
  exact ⟨hB,by omega,by omega,B_lt k,True.intro⟩
theorem tw_full (k h g : Nat) : Full (tw k h g) := by
  have hB:=Nat.lt_of_lt_of_le (B_lt k) (p_le _ _ (v2a k g))
  have hp:=p_le (r k) (m2 k h) (by unfold m2 m r; omega)
  have hz:=p_le _ _ (z2r k g)
  have hr:=p_pos (r k)
  unfold tw
  exact full_cons _ _ _ hB (full_cons _ _ _ (by omega)
    (full_cons _ _ _ (by omega) (full_single _ _ (by omega) (B_lo k) (B_lt k))))

private theorem factor_blocks (P c : Nat) (hP:0<P) (hc:0<c) (hhi:c≤P) :
    P-c+P*(c-1)=(P-1)*c := by
  have h1:=congrArg (fun t=>P*t) (Nat.sub_add_cancel (show 1≤c by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun t=>t*c) (Nat.sub_add_cancel (show 1≤P by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  omega

theorem nw_num (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h)) :
    num (nw k h g c)=N k h g c := by
  have hf:=factor_blocks (10^(m k h)) c (p_pos _) hc (by omega)
  have hU:10^(w k g)*(10^(m k h)*10^(z k h g))=10^(u k h g):=by
    unfold u
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  have he:num (nw k h g c)=A k+10^(w k g)*((10^(m k h)-c)+10^(m k h)*(c-1))+
        10^(u k h g)*A k:=by
    simp only [nw,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [←hU]
    ac_rfl
  rw [he,hf]
  unfold N
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem nw_reverse (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h))
    (hpal:paddedReverse (m k h) (c-1)=c-1) :
    reverse10 (N k h g c)=A k*(10^(u k h g)+1)+
      (10^(m k h)-c+1)*10^(w k g)*(10^(m k h)-1) := by
  have hP:=p_pos (m k h)
  have hz:=p_le _ _ (mz k h g)
  have hA:=reverse_high_zeros (a k) (w k g-a k) (A k) (A_lt k)
  rw [show a k+(w k g-a k)=w k g by have ha:=aw k g; omega,A_rev k] at hA
  have hC:=reverse_high_zeros (m k h) (z k h g-m k h) (c-1) (by omega)
  rw [show m k h+(z k h g-m k h)=z k h g by have hm:=mz k h g; omega,hpal] at hC
  have hcomp:=reverse_complement (m k h) (c-1) (by omega)
  rw [hpal,show 10^(m k h)-1-(c-1)=10^(m k h)-c by omega] at hcomp
  have hR:paddedReverse (m k h) (10^(m k h)-c)=10^(m k h)-c:=by omega
  have hp1:10^(a k)*10^(z k h g-m k h)=10^(w k g):=by
    rw [←Nat.pow_add,show a k+(z k h g-m k h)=w k g by unfold a z m v w r; omega]
  have hp2:10^(a k)*10^(z k h g)=10^(w k g)*10^(m k h):=by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    unfold a z v m w r
    omega
  have hp3:10^(a k)*(10^(z k h g)*(10^(m k h)*10^(w k g-a k)))=10^(u k h g):=by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    congr 1
    unfold u a z m v w r
    omega
  have he:backwards (nw k h g c)=A k+10^(w k g)*((c-1)+10^(m k h)*(10^(m k h)-c))+
        10^(u k h g)*A k:=by
    have h1:10^(a k)*(10^(z k h g-m k h)*(c-1))=10^(w k g)*(c-1):=by
      rw [←hp1]; ac_rfl
    have h2:(10^(z k h g)*10^(a k))*(10^(m k h)-c)=
        10^(w k g)*(10^(m k h)*(10^(m k h)-c)):=by
      rw [←Nat.mul_assoc (10^(w k g)),←hp2]; ac_rfl
    have h3:(10^(m k h)*(10^(z k h g)*10^(a k)))*(10^(w k g-a k)*A k)=
        10^(u k h g)*A k:=by
      rw [←hp3]; ac_rfl
    simp only [nw,backwards,scale,A_rev,hA,hC,hR,Nat.mul_one,Nat.add_zero,Nat.zero_add]
    rw [h1,h2,h3,Nat.mul_add]
    simp only [Nat.one_mul]
    ac_rfl
  have hf:=factor_blocks (10^(m k h)) (10^(m k h)-c+1) hP (by omega) (by omega)
  rw [show 10^(m k h)-(10^(m k h)-c+1)=c-1 by omega,
      show 10^(m k h)-c+1-1=10^(m k h)-c by omega] at hf
  rw [←nw_num k h g c hc hhi,actual_reverse _ (nw_bound k h g c hc hhi)
    (nw_full k h g c hc hhi),he,hf]
  rw [show A k*(10^(u k h g)+1)=A k*10^(u k h g)+A k by simp [Nat.mul_add]]
  ac_rfl

private theorem square_factor (P : Nat) (_hP:0<P) :
    (P+1)*(P-1)=P*P-1 := by
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

theorem rank_double (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h))
    (hpal:paddedReverse (m k h) (c-1)=c-1) :
    step (N k h g c)=Y k h g := by
  rw [step,nw_reverse k h g c hc hhi hpal]
  unfold N Y B
  have hp:=p_pos (m k h)
  have he:c+(10^(m k h)-c+1)=10^(m k h)+1:=by omega
  have hpow:10^(m2 k h)=10^(m k h)*10^(m k h):=by
    unfold m2
    rw [show 2*m k h=m k h+m k h by omega,Nat.pow_add]
  have hmid:c*10^(w k g)*(10^(m k h)-1)+
      (10^(m k h)-c+1)*10^(w k g)*(10^(m k h)-1)=
      10^(w k g)*(10^(m2 k h)-1):=by
    rw [←Nat.add_mul,←Nat.add_mul,he,hpow]
    rw [show (10^(m k h)+1)*10^(w k g)*(10^(m k h)-1)=
      10^(w k g)*((10^(m k h)+1)*(10^(m k h)-1)) by ac_rfl,
      square_factor _ hp]
  have houter : (2*A k)*(10^(u k h g)+1)=A k*(10^(u k h g)+1)+A k*(10^(u k h g)+1):=by rw [Nat.two_mul,Nat.add_mul]
  rw [houter]
  omega

theorem tw_num (k h g : Nat) : num (tw k h g)=Y k h g := by
  have hr:=p_pos (r k)
  have hm:=p_le (r k+1) (m2 k h) (by unfold m2 m r; omega)
  have hp:10^(r k)<10^(m2 k h):=by
    rw [Nat.pow_succ] at hm
    omega
  have hf:=factor_blocks (10^(m2 k h)) (10^(r k)) (p_pos _) hr (by omega)
  have hU:10^(v2 k g)*(10^(m2 k h)*10^(z2 k g))=10^(u k h g):=by
    rw [←Nat.pow_add,←Nat.pow_add,show v2 k g+(m2 k h+z2 k g)=v2 k g+m2 k h+z2 k g by omega,u2]
  have hW:10^(v2 k g)*10^(r k)=10^(w k g):=by rw [←Nat.pow_add,←w2]
  have he:num (tw k h g)=B k+10^(v2 k g)*((10^(m2 k h)-10^(r k))+
       10^(m2 k h)*(10^(r k)-1))+10^(u k h g)*B k:=by
    simp only [tw,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [←hU]
    ac_rfl
  rw [he,hf]
  have hmid:10^(v2 k g)*((10^(m2 k h)-1)*10^(r k))=
      10^(w k g)*(10^(m2 k h)-1):=by
    rw [←hW]
    ac_rfl
  rw [hmid]
  unfold Y
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem tw_reverse (k h g : Nat) :
    reverse10 (Y k h g)=D k*(10^(u k h g)+1)+10^(w k g+1)*(10^(m2 k h)-1) := by
  have hB:=reverse_high_zeros (a k+1) (v2 k g-(a k+1)) (B k) (B_lt k)
  rw [show a k+1+(v2 k g-(a k+1))=v2 k g by have h:=v2a k g; omega,B_rev k] at hB
  have hC:=reverse_high_zeros (r k) (z2 k g-r k) (10^(r k)-1) (by have h:=p_pos (r k); omega)
  rw [show r k+(z2 k g-r k)=z2 k g by have hr:=z2r k g; omega,reverse_nines] at hC
  have hp:10^(r k)*10^(m2 k h-r k)=10^(m2 k h):=by
    rw [←Nat.pow_add,show r k+(m2 k h-r k)=m2 k h by unfold m2 m r; omega]
  have hN:10^(r k)*(10^(m2 k h-r k)-1)=10^(m2 k h)-10^(r k):=by
    rw [Nat.mul_sub_left_distrib,hp,Nat.mul_one]
  have hR:=reverse_low_zeros (r k) (m2 k h-r k) (10^(m2 k h-r k)-1) (by have hh:=p_pos (m2 k h-r k); omega)
  rw [show r k+(m2 k h-r k)=m2 k h by unfold m2 m r; omega,hN,reverse_nines] at hR
  have hp1:10^(a k+1)*10^(z2 k g-r k)=10^(w k g+1):=by
    rw [←Nat.pow_add]
    congr 1
    unfold a z2 v2 w r
    omega
  have hp2:10^(a k+1)*10^(z2 k g)=10^(w k g+1)*10^(r k):=by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    unfold a z2 v2 w r
    omega
  have hp3:10^(a k+1)*(10^(z2 k g)*(10^(m2 k h)*10^(v2 k g-(a k+1))))=10^(u k h g):=by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    congr 1
    unfold u a w z z2 v v2 m2 m r
    omega
  have he:backwards (tw k h g)=D k+10^(w k g+1)*((10^(r k)-1)+
       10^(r k)*(10^(m2 k h-r k)-1))+10^(u k h g)*D k:=by
    have h1:10^(a k+1)*(10^(z2 k g-r k)*(10^(r k)-1))=
        10^(w k g+1)*(10^(r k)-1):=by rw [←hp1]; ac_rfl
    have h2:(10^(z2 k g)*10^(a k+1))*(10^(m2 k h-r k)-1)=
        10^(w k g+1)*(10^(r k)*(10^(m2 k h-r k)-1)):=by
      rw [←Nat.mul_assoc (10^(w k g+1)),←hp2]; ac_rfl
    have h3:(10^(m2 k h)*(10^(z2 k g)*10^(a k+1)))*(10^(v2 k g-(a k+1))*D k)=
        10^(u k h g)*D k:=by rw [←hp3]; ac_rfl
    simp only [tw,backwards,scale,B_rev,hB,hC,hR,Nat.mul_one,Nat.add_zero,Nat.zero_add]
    rw [h1,h2,h3,Nat.mul_add]
    simp only [Nat.one_mul]
    ac_rfl
  have hmid:10^(r k)-1+10^(r k)*(10^(m2 k h-r k)-1)=10^(m2 k h)-1:=by
    rw [hN]
    have hh:=p_pos (r k)
    have hh2:=p_le (r k) (m2 k h) (by unfold m2 m r; omega)
    omega
  rw [←tw_num k h g,actual_reverse _ (tw_bound k h g) (tw_full k h g),he,hmid]
  simp only [Nat.mul_add,Nat.mul_one]
  ac_rfl

theorem source_width (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h)) :
    10^(u k h g+a k-1)≤N k h g c ∧ N k h g c<10^(u k h g+a k) := by
  have hw:width (nw k h g c)=u k h g+a k:=by simp [nw,width,u]; omega
  have hf:=(nw_full k h g c hc hhi).2
  rw [nw_num k h g c hc hhi,hw] at hf
  exact hf
theorem target_width (k h g : Nat) :
    10^(u k h g+a k)≤Y k h g ∧ Y k h g<10^(u k h g+a k+1) := by
  have hw:width (tw k h g)=u k h g+a k+1:=by
    simp only [tw,width,Nat.add_zero]
    rw [←u2]
    omega
  have hf:=(tw_full k h g).2
  rw [tw_num k h g,hw,show u k h g+a k+1-1=u k h g+a k by omega] at hf
  exact hf

theorem source_nonpal (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h))
    (hpal:paddedReverse (m k h) (c-1)=c-1) : ¬Palindrome (N k h g c) := by
  unfold Palindrome
  rw [nw_reverse k h g c hc hhi hpal]
  unfold N
  intro he
  let L:=10^(w k g)*(10^(m k h)-1)
  have hL:0<L:=Nat.mul_pos (p_pos _) (by have hp:=p_le 1 (m k h) (m_pos k h); omega)
  have he':L*(10^(m k h)-c+1)=L*c:=by
    have h1:(10^(m k h)-c+1)*10^(w k g)*(10^(m k h)-1)=L*(10^(m k h)-c+1):=by unfold L; ac_rfl
    have h2:c*10^(w k g)*(10^(m k h)-1)=L*c:=by unfold L; ac_rfl
    rw [h1,h2] at he
    omega
  have hc':10^(m k h)-c+1=c:=Nat.eq_of_mul_eq_mul_left hL he'
  have hpow:10^(m k h)=10^(m k h-1)*10:=by
    calc
      10^(m k h)=10^(m k h-1+1) := by congr 1; have h:=m_pos k h; omega
      _ = _ := by simp [Nat.pow_succ]
  omega

theorem target_nonpal (k h g : Nat) : ¬Palindrome (Y k h g) := by
  unfold Palindrome
  rw [tw_reverse]
  unfold Y
  rw [B_eq]
  intro he
  let J:=10^(w k g)*(10^(m2 k h)-1)
  let U:=10^(u k h g)
  have hJ:J<U:=by
    have hle:10^(w k g+m2 k h)≤10^(u k h g) :=
      p_le _ _ (by unfold u w z v m2 m r; omega)
    have hL:10^(w k g)*(10^(m2 k h)-1)<10^(w k g)*10^(m2 k h):=
      Nat.mul_lt_mul_of_pos_left (by have hh:=p_pos (m2 k h); omega) (p_pos _)
    rw [←Nat.pow_add] at hL
    exact Nat.lt_of_lt_of_le hL hle
  have hD:=D_pos k
  have hDU:U+1≤D k*(U+1):=by
    simpa using Nat.mul_le_mul_right (U+1) (show 1≤D k by omega)
  have h1:10^(w k g+1)*(10^(m2 k h)-1)=10*J:=by
    unfold J
    rw [Nat.pow_succ]
    ac_rfl
  rw [h1] at he
  change D k*(U+1)+10*J=(10*D k)*(U+1)+J at he
  rw [Nat.mul_assoc 10 (D k) (U+1)] at he
  omega

theorem literal_rank_doubling (k h g c : Nat) (hc:0<c) (hhi:c<10^(m k h))
    (_htrue:10^(m k h-1)≤c-1) (hpal:paddedReverse (m k h) (c-1)=c-1) :
    step (N k h g c)=Y k h g ∧ ¬Palindrome (N k h g c) ∧ ¬Palindrome (Y k h g) :=
  ⟨rank_double k h g c hc hhi hpal,source_nonpal k h g c hc hhi hpal,target_nonpal k h g⟩

#print axioms rank_double
#print axioms source_width
#print axioms target_width
#print axioms literal_rank_doubling
#print axioms v_depletes
end Fusion196.InnerRankDoubling
