import IndependentGapRankRelay

namespace SignedPalRankRelease
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge
open Fusion196.IndependentGapRankRelay (reverse_factor Kgap Sgap step_Kgap safe_Kgap safe_Sgap safe_ten_mul)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def T (k : Nat) := 10^k
def D (k : Nat) := 10^(k+1)
def H (k z : Nat) := 10^(k+1+z)
def W (k z : Nat) := 10^(k+1+z+(k+1))
def R (k z t : Nat) := 10^(k+1+z+(k+1)+t)
def b (k a : Nat) := D k - paddedReverse (k+1) (a-1)
def U (k z a : Nat) := (H k z-1)*a
def V (k z a : Nat) := (H k z-1)*b k a
def N (k z t a : Nat) := (H k z-1)*(a*R k z t-b k a)
def target (k z t : Nat) := 11*(10^(k+1+z+k))*(R k z t-1)

theorem T_pos (k : Nat) : 0<T k := Nat.pow_pos (by decide)
theorem D_split (k : Nat) : D k=10*T k := by simp [D,T,Nat.pow_succ,Nat.mul_comm]
theorem H_split (k z : Nat) : H k z=D k*10^z := by simp [H,D,Nat.pow_add]
theorem W_split (k z : Nat) : W k z=H k z*D k := by simp [W,H,D,Nat.pow_add]
theorem R_split (k z t : Nat) : R k z t=W k z*10^t := by simp [R,W,Nat.pow_add]
theorem H_ge (k z : Nat) : D k≤H k z := by
  rw [H_split]; simpa using Nat.mul_le_mul_left (D k) (show 1≤10^z from Nat.pow_pos (by decide))
theorem W_ge (k z : Nat) : H k z≤W k z := by
  rw [W_split]; simpa using Nat.mul_le_mul_left (H k z) (show 1≤D k from Nat.pow_pos (by decide))
theorem R_ge (k z t : Nat) : W k z≤R k z t := by
  rw [R_split]; simpa using Nat.mul_le_mul_left (W k z) (show 1≤10^t from Nat.pow_pos (by decide))

theorem b_props (k a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    T k≤b k a-1 ∧ b k a<D k ∧ b k a%10≠0 ∧
    D k-paddedReverse (k+1) (b k a-1)=a := by
  have hT:=T_pos k
  have hD:=D_split k
  let r:=paddedReverse (k+1) (a-1)
  have hrD:r<D k:=paddedReverse_lt (k+1) (a-1)
  have hra:(a-1)<D k:=by omega
  have hrc:reverse10 (a-1)=r:=by
    apply reverse_canonical (k+1) (a-1) (by omega)
    · simpa [T] using ha
    · exact hra
  have hpos:0<a-1:=by omega
  obtain ⟨e,L,hce⟩:=canonical_exists (a-1) hpos
  have hL:=hce.1
  have hu0 := AstraModular.reverse10_mod10 (a-1) e L hce
  rw [hrc] at hu0
  have hlead:=hce.2.2.1
  have hlead9:=hce.2.1 (L-1) (by omega)
  have hru : 0<r%10 ∧ r%10≤9 := by omega
  have hrp:0<r:=by omega
  have hrs:r=paddedReverse k ((a-1)/10)+((a-1)%10)*T k:=reverse_succ k (a-1)
  have hlow:paddedReverse k ((a-1)/10)<T k:=paddedReverse_lt k ((a-1)/10)
  have hr9:r<9*T k:=by
    have hl:(a-1)%10≤8:=by omega
    have hm:=Nat.mul_le_mul_right (T k) hl
    omega
  have hbr:b k a+r=D k:=by unfold b; omega
  have hbmin:T k≤b k a-1:=by omega
  have hbD:b k a<D k:=by omega
  have hbu:b k a%10≠0:=by
    intro hz
    have h:=congrArg (fun n : Nat=>n%10) hbr
    change (b k a+r)%10=D k%10 at h
    rw [Nat.add_mod,hz,Nat.zero_add,Nat.mod_mod,hD] at h
    omega
  have hcomp:=reverse_complement (k+1) r hrD
  have hinv:=reverse_involution (k+1) (a-1) hra
  change paddedReverse (k+1) (D k-1-r)+paddedReverse (k+1) r+1=D k at hcomp
  rw [show D k-1-r=b k a-1 by unfold b;omega, show paddedReverse (k+1) r=a-1 from hinv] at hcomp
  exact ⟨hbmin,hbD,hbu,by omega⟩

/-- Ordinary reversal of the component factor, with the genuine
h+d digit width and the borrow at the cap. -/
theorem uv_reverse (k z a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    reverse10 (U k z a)=V k z a ∧ reverse10 (V k z a)=U k z a := by
  have hT:=T_pos k
  have hH:=H_ge k z
  obtain ⟨hb,hbD,hbu,hba⟩:=b_props k a ha haD hau
  have hr:=reverse_factor (k+1) z a (by omega) (by omega : 0<a)
    (by change a<H k z;omega) (by simpa [T] using ha)
    (by change a-1<D k;omega)
  have hs:=reverse_factor (k+1) z (b k a) (by omega) (by omega : 0<b k a)
    (by change b k a<H k z;omega) (by simpa [T] using hb)
    (by change b k a-1<D k;omega)
  change reverse10 (U k z a)=V k z a at hr
  change reverse10 (V k z a)=(H k z-1)*(D k-paddedReverse (k+1) (b k a-1)) at hs
  rw [hba] at hs
  exact ⟨hr,hs⟩

theorem product_bounds (k z a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    (H k z*T k≤U k z a-1 ∧ U k z a<W k z ∧ U k z a%10≠0) := by
  have hT:=T_pos k
  have hH:=H_ge k z
  have hD:=D_split k
  have hW:=W_split k z
  have hP:0<H k z:=Nat.pow_pos (by decide)
  have h1:=congrArg (fun x:Nat=>H k z*x) (Nat.sub_add_cancel (show 1≤a by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun x:Nat=>x*a) (Nat.sub_add_cancel (show 1≤H k z by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have h3:=Nat.mul_le_mul_left (H k z) ha
  have h4:=Nat.mul_lt_mul_of_pos_left haD hP
  change U k z a+a=H k z*a at h2
  have hmod:=congrArg (fun x:Nat=>x%10) h2
  have hHmod:H k z%10=0:=by simp [H,Nat.pow_add,Nat.pow_succ,Nat.mul_mod]
  change (U k z a+a)%10=(H k z*a)%10 at hmod
  rw [Nat.add_mod,Nat.mul_mod,hHmod,Nat.zero_mul,Nat.zero_mod] at hmod
  refine ⟨by omega,by omega,?_⟩
  intro hz
  rw [hz,Nat.zero_add,Nat.mod_mod] at hmod
  exact hau hmod

theorem uv_bounds (k z a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    (H k z*T k≤U k z a-1 ∧ U k z a<W k z ∧ U k z a%10≠0) ∧
    (H k z*T k≤V k z a-1 ∧ V k z a<W k z ∧ V k z a%10≠0) := by
  have h:=b_props k a ha haD hau
  exact ⟨product_bounds k z a ha haD hau,
    product_bounds k z (b k a) h.1 h.2.1 h.2.2.1⟩

def J (k z : Nat) := 10^(k+1+z+k)
theorem J_split (k z : Nat) : J k z=H k z*T k := by simp [J,H,T,Nat.pow_add]
theorem W_J (k z : Nat) : W k z=10*J k z := by
  rw [W_split,D_split,J_split]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem N_balance (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    N k z t a+V k z a=R k z t*U k z a := by
  obtain ⟨_,hbD,_,_⟩:=b_props k a ha haD hau
  have hP:=T_pos k
  have hH:=H_ge k z
  have hW:=W_ge k z
  have hR:=R_ge k z t
  have hmul:R k z t≤a*R k z t:=by
    simpa using Nat.mul_le_mul_right (R k z t) (show 1≤a by omega)
  have hsub:=congrArg (fun x:Nat=>(H k z-1)*x)
    (Nat.sub_add_cancel (show b k a≤a*R k z t by omega))
  simpa [N,U,V,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hsub

theorem main_step (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    step (N k z t a)=target k z t ∧
    10^(k+1+z+(k+1)+t+(k+1+z+(k+1))-1)≤N k z t a ∧
    N k z t a<10^(k+1+z+(k+1)+t+(k+1+z+(k+1))) := by
  let h:=k+1+z
  let m:=h+(k+1)
  let s:=m+t
  let U0:=U k z a
  let V0:=V k z a
  let R0:=R k z t
  let W0:=W k z
  let J0:=J k z
  have hr:R0=10^s:=rfl
  have hw:W0=10^m:=rfl
  have hj:J0=10^(m-1):=by
    change 10^(k+1+z+k)=10^(k+1+z+(k+1)-1)
    congr 1
  have hwm:W0=10*J0:=W_J k z
  have hwr:W0*10^t=R0:=(R_split k z t).symm
  have hR:W0≤R0:=R_ge k z t
  obtain ⟨⟨hu0lo,hu0hi,hu0u⟩,⟨hv0lo,hv0hi,hv0u⟩⟩:=uv_bounds k z a ha haD hau
  rw [←J_split] at hu0lo hv0lo
  change J0≤U0-1 at hu0lo
  change U0<W0 at hu0hi
  change U0%10≠0 at hu0u
  change J0≤V0-1 at hv0lo
  change V0<W0 at hv0hi
  change V0%10≠0 at hv0u
  have hJ:0<J0:=Nat.pow_pos (by decide)
  have hU:0<U0:=by omega
  have hV:0<V0:=by omega
  have hn:=N_balance k z t a ha haD hau
  change N k z t a+V0=R0*U0 at hn
  have hlow:R0-V0+V0=R0:=Nat.sub_add_cancel (by omega)
  have hmul:=congrArg (fun x:Nat=>R0*x) (Nat.sub_add_cancel (show 1≤U0 by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have hN:N k z t a=(R0-V0)+R0*(U0-1):=by omega
  let xs : List Block := [(s,R0-V0),(m,U0-1)]
  have hnum:num xs=N k z t a:=by simp [xs,num,←hr,hN]
  have hBound:Bounded xs:=by
    refine ⟨?_,?_,True.intro⟩
    · rw [←hr];omega
    · rw [←hw];omega
  have hFull:Full xs:=by
    apply full_cons s (R0-V0) [(m,U0-1)] (by rw [←hr];omega)
    apply full_single m (U0-1) (by dsimp [m,h];omega)
    · rw [←hj];exact hu0lo
    · rw [←hw];omega
  have hFullCopy:=hFull
  obtain ⟨hwidth,hNlo,hNhi⟩:=hFullCopy
  rw [hnum] at hNlo hNhi
  have hwidthEq:width xs=s+m:=by simp [xs,width]
  rw [hwidthEq] at hNlo hNhi
  have hRev:=actual_reverse xs hBound hFull
  rw [hnum] at hRev
  simp only [xs,backwards,scale,Nat.mul_one,Nat.zero_add] at hRev
  rw [←hw] at hRev
  obtain ⟨huv,hvu⟩:=uv_reverse k z a ha haD hau
  change reverse10 U0=V0 at huv
  change reverse10 V0=U0 at hvu
  have hm:0<m:=by dsimp [m,h];omega
  have hUcan:=reverse_canonical m U0 hm (by rw [←hj];omega) (by rw [←hw];omega)
  have hVcan:=reverse_canonical m V0 hm (by rw [←hj];omega) (by rw [←hw];omega)
  rw [huv] at hUcan
  rw [hvu] at hVcan
  have hUpred:=reverse_predecessor_unit (m-1) U0 hu0u
  have hVpred:=reverse_predecessor_unit (m-1) V0 hv0u
  rw [show m-1+1=m by omega,←hj,←hUcan] at hUpred
  rw [show m-1+1=m by omega,←hj,←hVcan] at hVpred
  have hComp:=reverse_complement s (V0-1) (by rw [←hr];omega)
  rw [←hr,show R0-1-(V0-1)=R0-V0 by omega] at hComp
  have hPad:=reverse_high_zeros m t (V0-1) (by rw [←hw];omega)
  change paddedReverse s (V0-1)=10^t*paddedReverse m (V0-1) at hPad
  rw [hPad] at hComp
  have hCompW:=congrArg (fun x:Nat=>W0*x) hComp
  simp only [Nat.mul_add,Nat.mul_one] at hCompW
  rw [←Nat.mul_assoc W0 (10^t),hwr] at hCompW
  have hVpredR:=congrArg (fun x:Nat=>R0*x) hVpred
  simp only [Nat.mul_add] at hVpredR
  have htar:target k z t=11*J0*(R0-1):=rfl
  have htarB:=congrArg (fun x:Nat=>(11*J0)*x)
    (Nat.sub_add_cancel (show 1≤R0 by omega))
  simp only [Nat.mul_add,Nat.mul_one] at htarB
  have hscale:(11*J0)*R0=W0*R0+J0*R0:=by
    rw [show 11*J0=W0+J0 by omega,Nat.add_mul]
  rw [hscale] at htarB
  have hcomm1:W0*R0=R0*W0:=Nat.mul_comm _ _
  have hcomm2:J0*R0=R0*J0:=Nat.mul_comm _ _
  have hf:step (N k z t a)=target k z t:=by
    unfold step
    rw [hRev,htar]
    omega
  exact ⟨hf,hNlo,hNhi⟩

theorem target_K (k z t : Nat) :
    target k z t=Sgap (k+z+k) t := by
  unfold target Sgap Fusion196.IndependentGapRankRelay.H Fusion196.IndependentGapRankRelay.P R
  have h1:k+1+z+(k+1)+t=k+z+k+2+t:=by omega
  have h2:k+1+z+k=k+z+k+1:=by omega
  rw [h1,h2]
  simp [Nat.mul_comm]

theorem shared_successor (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    step (N k z t a)=step (Kgap (k+z+k) t) := by
  rw [(main_step k z t a ha haD hau).1,target_K,step_Kgap]

theorem source_units (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    N k z t a%10=b k a%10 := by
  have he:=N_balance k z t a ha haD hau
  have hb:=b_props k a ha haD hau
  have hHp:0<H k z:=Nat.pow_pos (by decide)
  have hbV:=congrArg (fun x:Nat=>x*b k a) (Nat.sub_add_cancel (show 1≤H k z by omega))
  simp only [Nat.add_mul,Nat.one_mul] at hbV
  change V k z a+b k a=H k z*b k a at hbV
  have hHmod:H k z%10=0:=by simp [H,Nat.pow_add,Nat.pow_succ,Nat.mul_mod]
  have hRmod:R k z t%10=0:=by simp [R,Nat.pow_add,Nat.pow_succ,Nat.mul_mod]
  have hv:=congrArg (fun x:Nat=>x%10) hbV
  change (V k z a+b k a)%10=(H k z*b k a)%10 at hv
  rw [Nat.add_mod,Nat.mul_mod,hHmod,Nat.zero_mul,Nat.zero_mod] at hv
  have hn:=congrArg (fun x:Nat=>x%10) he
  change (N k z t a+V k z a)%10=(R k z t*U k z a)%10 at hn
  rw [Nat.add_mod,Nat.mul_mod,hRmod,Nat.zero_mul,Nat.zero_mod] at hn
  omega

theorem target_mod10 (k z t : Nat) : target k z t%10=0 := by
  unfold target
  simp [Nat.pow_add,Nat.pow_succ,Nat.mul_mod]

theorem source_safe (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    ¬Palindrome (N k z t a) := by
  intro hbad
  have hf:target k z t=N k z t a+N k z t a:=by
    rw [←(main_step k z t a ha haD hau).1,step]
    rw [hbad]
  have hu:=source_units k z t a ha haD hau
  have hb:=b_props k a ha haD hau
  by_cases hh:k+1+z≥2
  · have h100:target k z t%100=0:=by
      unfold target
      have hpow:10^(k+1+z+k)=100*10^(k+1+z+k-2):=by
        rw [←show 10^2=100 from rfl,←Nat.pow_add]
        congr 1;omega
      rw [hpow]
      simp [Nat.mul_mod]
    rw [hf] at h100
    have hn0:N k z t a%10=0:=by omega
    exact hb.2.2.1 (hu.symm.trans hn0)
  · have hk:k=0:=by omega
    have hz:z=0:=by omega
    subst k z
    have ha2:2≤a:=by change 1≤a-1 at ha;omega
    have ha9:a≤9:=by change a<10 at haD;omega
    have hbEq:b 0 a=11-a:=by
      unfold b
      rw [reverse_one]
      change 10-(a-1)%10=11-a
      omega
    have h10:=target_mod10 0 0 t
    rw [hf] at h10
    have hb5:b 0 a=5:=by
      have hbrange:2≤b 0 a ∧ b 0 a≤9:=by omega
      omega
    have ha6:a=6:=by omega
    subst a
    have hR:R 0 0 t≥100:=by
      exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤0+1+0+(0+1)+t by omega)
    change (11*10^(0+1+0+0))*(R 0 0 t-1)=
      (10^(0+1+0)-1)*(6*R 0 0 t-b 0 6)+
      (10^(0+1+0)-1)*(6*R 0 0 t-b 0 6) at hf
    rw [hb5] at hf
    omega

theorem safe_shared_edge (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    ¬Palindrome (N k z t a) ∧ ¬Palindrome (Kgap (k+z+k) t) ∧
      ¬Palindrome (step (N k z t a)) ∧
      step (N k z t a)=step (Kgap (k+z+k) t) := by
  refine ⟨source_safe k z t a ha haD hau,safe_Kgap _ _,?_,shared_successor k z t a ha haD hau⟩
  rw [(main_step k z t a ha haD hau).1,target_K]
  exact safe_Sgap _ _

theorem new_factor (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    R k z t-1 ∣ step (N k z t a) := by
  rw [(main_step k z t a ha haD hau).1]
  unfold target
  exact ⟨11*10^(k+1+z+k),Nat.mul_comm _ _⟩

theorem coefficient_palindrome (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0) :
    Palindrome (a*R k z t-b k a) := by
  let d:=k+1
  let q:=d+z+t
  let Q:=10^q
  let D0:=D k
  let R0:=R k z t
  let r:=paddedReverse d (a-1)
  have hR:R0=D0*Q:=by
    dsimp [R0,R,D0,D,Q,q,d]
    rw [←Nat.pow_add]
    congr 1
    omega
  have hD:0<D0:=Nat.pow_pos (by decide)
  have hT:=T_pos k
  have hQ:0<Q:=Nat.pow_pos (by decide)
  have hr:r<D0:=paddedReverse_lt d (a-1)
  have hb:=b_props k a ha haD hau
  have hbr:b k a+r=D0:=by
    change D0-r+r=D0
    omega
  have hAQ:=congrArg (fun x:Nat=>Q*x) (Nat.sub_add_cancel (show 1≤a by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hAQ
  have hQ1:=Nat.sub_add_cancel (show 1≤Q by omega)
  have hsum:(Q-1)+Q*(a-1)+1=Q*a:=by omega
  have hsumD:=congrArg (fun x:Nat=>D0*x) hsum
  simp only [Nat.mul_add,Nat.mul_one] at hsumD
  rw [←Nat.mul_assoc D0 Q (a-1),←Nat.mul_assoc D0 Q a,hR.symm,Nat.mul_comm R0 a] at hsumD
  have hP:a*R0-b k a=r+D0*((Q-1)+Q*(a-1)):=by
    rw [Nat.mul_add,←Nat.mul_assoc D0 Q (a-1),←hR]
    omega
  unfold Palindrome
  rw [show a*R k z t-b k a=a*R0-b k a from rfl,hP]
  have hrev:=ordinary_reverse_three_blocks d q d r (Q-1) (a-1)
    hr (by change Q-1<Q;omega) (by change a-1<D0;omega)
    (by dsimp [d];omega) (by simpa [d,T] using ha)
  rw [reverse_nines,reverse_involution d (a-1) (by change a-1<D0;omega)] at hrev
  exact hrev

def M (h : Nat) := 10^h-1

theorem cancel_ten (h x : Nat) (hh : 0<h) (hd : M h ∣ 10*x) : M h ∣ x := by
  have hpow:10^(h-1)*10=10^h:=by
    rw [←Nat.pow_succ]
    congr 1;omega
  have h1:=Nat.dvd_trans hd (Nat.dvd_mul_left (10*x) (10^(h-1)))
  rw [←Nat.mul_assoc,hpow] at h1
  have hM:M h+1=10^h:=by
    unfold M
    have hp:0<10^h:=Nat.pow_pos (by decide)
    omega
  rw [←hM,Nat.add_mul,Nat.one_mul] at h1
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right (M h) x)).mpr h1

theorem cancel_ten_pow (h j x : Nat) (hh : 0<h) (hd : M h ∣ 10^j*x) : M h ∣ x := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    apply ih
    apply cancel_ten h (10^j*x) hh
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hd

theorem pow_mod_repunit (h q : Nat) (hh : 0<h) : (10^h)^q%M h=1 := by
  have hp:10≤10^h:=by simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h by omega)
  have hm:1<M h:=by unfold M;omega
  have h1:10^h%M h=1:=by
    have he:10^h=M h+1:=by unfold M;omega
    rw [he,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt hm]
    exact Nat.mod_eq_of_lt hm
  induction q with
  | zero => simpa using Nat.mod_eq_of_lt hm
  | succ q ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,h1,Nat.one_mul]
    exact Nat.mod_eq_of_lt hm

theorem repunit_remainder (h s : Nat) (hh : 0<h) :
    (10^s-1)%M h=10^(s%h)-1 := by
  have hp:10≤10^h:=by simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤h by omega)
  have hr:s%h<h:=Nat.mod_lt s hh
  have hpow:10^(s%h+1)≤10^h:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hpow
  have hpos:0<10^(s%h):=Nat.pow_pos (by decide)
  have hsmall:10^(s%h)<M h:=by unfold M;omega
  have h0:10^s%M h=10^(s%h):=by
    have he:10^s=10^(s%h)*(10^h)^(s/h):=by
      rw [←Nat.pow_mul,←Nat.pow_add,Nat.mod_add_div]
    rw [he,Nat.mul_mod,pow_mod_repunit h (s/h) hh,Nat.mul_one]
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hsmall]
  have hbal:=Nat.mod_add_div (10^s) (M h)
  rw [h0] at hbal
  have he:10^s-1=(10^(s%h)-1)+M h*(10^s/M h):=by omega
  rw [he,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem old_rank_nondiv (h s : Nat) (hh : 3≤h) (hnd : s%h≠0) : ¬ M h ∣ 11*(10^s-1) := by
  intro hd
  have hpos:0<h:=by omega
  have hmod:=Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod,repunit_remainder h s hpos] at hmod
  have hsmall:10^(s%h)-1<M h:=by
    have hp:10^(s%h+1)≤10^h:=Nat.pow_le_pow_right (by decide) (by have h:=Nat.mod_lt s hpos;omega)
    rw [Nat.pow_succ] at hp
    have hp0:0<10^(s%h):=Nat.pow_pos (by decide)
    unfold M;omega
  have hnew:(11*(10^(s%h)-1))%M h=0:=by
    rw [Nat.mul_mod,Nat.mod_eq_of_lt hsmall]
    exact hmod
  have hd2:=Nat.dvd_of_mod_eq_zero hnew
  let r:=s%h
  have hr0:0<r:=Nat.pos_of_ne_zero hnd
  have hrh:r<h:=Nat.mod_lt s hpos
  have hr10:10≤10^r:=by simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤r by omega)
  have hpow:10^(r+1)≤10^h:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hpow
  have hYpos:0<11*(10^r-1):=by omega
  have hYmax:11*(10^r-1)<2*M h:=by unfold M;omega
  change M h ∣ 11*(10^r-1) at hd2
  obtain ⟨q,hq⟩:=hd2
  have hm:0<M h:=by unfold M;omega
  have hq0:0<q:=by
    by_cases he:q=0
    · rw [he,Nat.mul_zero] at hq;omega
    · omega
  have hq1:q=1:=by
    by_cases he:q≥2
    · have hle:=Nat.mul_le_mul_left (M h) he
      rw [Nat.mul_comm (M h) 2] at hle
      omega
    · omega
  rw [hq1,Nat.mul_one] at hq
  unfold M at hq
  by_cases he:r+1=h
  · rw [←he,Nat.pow_succ] at hq
    have hr2:2≤r:=by omega
    have hr100:100≤10^r:=by simpa using Nat.pow_le_pow_right (by decide : 0<10) hr2
    omega
  · have hp2:10^(r+2)≤10^h:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at hp2
    omega

theorem old_factor_release (k z t a : Nat) (ha : T k≤a-1) (haD : a<D k) (hau : a%10≠0)
    (hh:3≤k+1+z) (hnd:(k+1+z+(k+1)+t)%(k+1+z)≠0) :
    H k z-1 ∣ N k z t a ∧ ¬ H k z-1 ∣ step (N k z t a) := by
  constructor
  · exact Nat.dvd_mul_right _ _
  · intro hd
    rw [(main_step k z t a ha haD hau).1] at hd
    unfold target at hd
    have h1:M (k+1+z) ∣ 10^(k+1+z+k)*(11*(10^(k+1+z+(k+1)+t)-1)):=by
      simpa only [M,H,R,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hd
    have h2:=cancel_ten_pow (k+1+z) (k+1+z+k) _ (by omega) h1
    exact old_rank_nondiv _ _ hh hnd h2

#print axioms main_step
#print axioms safe_shared_edge
#print axioms new_factor
#print axioms coefficient_palindrome
#print axioms old_factor_release

end SignedPalRankRelease

