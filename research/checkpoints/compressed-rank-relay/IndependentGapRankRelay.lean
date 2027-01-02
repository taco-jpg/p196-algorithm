import CompressedRankBridge

namespace Fusion196.IndependentGapRankRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Literal disjoint anti-factor reversal, with the true width of U−1 explicit. -/
theorem reverse_factor (d e U : Nat) (hd : 0<d)
    (hu : 0<U) (hU : U<10^(d+e))
    (hlo : 10^(d-1)≤U-1) (hhi : U-1<10^d) :
    reverse10 ((10^(d+e)-1)*U) =
      (10^(d+e)-1)*(10^d-paddedReverse d (U-1)) := by
  let H := 10^(d+e)
  let Q := 10^d
  let W := paddedReverse d (U-1)
  let xs : List Block := [(d+e,H-U),(d,U-1)]
  have hH : 0<H := Nat.pow_pos (by decide)
  have hQ : 0<Q := Nat.pow_pos (by decide)
  have hW : W<Q := paddedReverse_lt d (U-1)
  have hUH : U<H := hU
  have hHmul : Q*10^e=H := by simp [Q,H,Nat.pow_add]
  have hlow : H-U < H := by omega
  have hB : Bounded xs := by
    exact ⟨hlow,hhi,True.intro⟩
  have hF : Full xs := by
    exact full_cons (d+e) (H-U) _ hlow (full_single d (U-1) hd hlo hhi)
  have hnum : num xs=H-U+H*(U-1) := by simp [xs,num,H]
  have h1 := congrArg (fun t=>H*t) (Nat.sub_add_cancel (show 1≤U by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2 := congrArg (fun t=>t*U) (Nat.sub_add_cancel (show 1≤H by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have h3 : H-U+U=H := Nat.sub_add_cancel (by omega)
  have hn : num xs=(H-1)*U := by rw [hnum]; omega
  have hr : backwards xs = W+Q*paddedReverse (d+e) (H-U) := by
    simp [xs,backwards,scale,Q,W]
  have hc:=reverse_complement (d+e) (U-1) (by omega)
  change paddedReverse (d+e) (H-1-(U-1))+paddedReverse (d+e) (U-1)+1=H at hc
  rw [show H-1-(U-1)=H-U by omega,reverse_high_zeros d e (U-1) hhi] at hc
  change paddedReverse (d+e) (H-U)+10^e*W+1=H at hc
  have hz := congrArg (fun t=>Q*t) hc
  simp only [Nat.mul_add,Nat.mul_one] at hz
  rw [←Nat.mul_assoc Q (10^e) W,hHmul] at hz
  have h4 := congrArg (fun t=>H*t) (Nat.sub_add_cancel (show W≤Q by omega))
  simp only [Nat.mul_add] at h4
  have h5 := congrArg (fun t=>t*(Q-W)) (Nat.sub_add_cancel (show 1≤H by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h5
  have h6 : Q-W+W=Q := Nat.sub_add_cancel (by omega)
  have hcomm : Q*H=H*Q := Nat.mul_comm _ _
  change reverse10 ((H-1)*U)=(H-1)*(Q-W)
  rw [←hn,actual_reverse xs hB hF,hr]
  omega

def T (j : Nat) := 10^(j+2)
def P (j : Nat) := 10^(j+1)
def H (j g : Nat) := 10^(j+2+g)
def Kgap (j g : Nat) := (H j g-1)*(T j-1)
def Sgap (j g : Nat) := (H j g-1)*(11*P j)

theorem T_ge (j : Nat) : 100≤T j := by
  unfold T
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤j+2 by omega)
theorem T_split (j : Nat) : T j=10*P j := by simp [T,P,Nat.pow_succ,Nat.mul_comm]
theorem P_ge (j : Nat) : 10≤P j := by
  unfold P
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 1≤j+1 by omega)
theorem H_split (j g : Nat) : H j g=T j*10^g := by simp [H,T,Nat.pow_add]
theorem H_ge (j g : Nat) : T j≤H j g := by
  rw [H_split]
  simpa using Nat.mul_le_mul_left (T j) (show 1≤10^g from Nat.pow_pos (by decide))

theorem reverse_Kgap (j g : Nat) : reverse10 (Kgap j g)=(H j g-1)*(P j+1) := by
  have hT:=T_ge j
  have hP:=P_ge j
  have he:=T_split j
  have hH:=H_ge j g
  have hlo : 10^((j+2)-1)≤(T j-1)-1 := by
    rw [show j+2-1=j+1 by omega]
    change P j≤T j-1-1
    omega
  have hhi : (T j-1)-1<10^(j+2) := by change T j-1-1<T j; omega
  have hr:=reverse_factor (j+2) g (T j-1) (by omega) (by omega : 0<T j-1)
    (by change T j-1<H j g; omega) hlo hhi
  change reverse10 (Kgap j g)=(H j g-1)*(T j-paddedReverse (j+2) (T j-1-1)) at hr
  have hone : paddedReverse (j+2) 1=P j := by
    have hh := reverse_high_zeros 1 (j+1) 1 (by decide)
    rw [reverse_one] at hh
    simpa [P,show 1+(j+1)=j+2 by omega] using hh
  have hc:=reverse_complement (j+2) 1 (by change 1<T j; omega)
  rw [hone] at hc
  change paddedReverse (j+2) (T j-1-1)+P j+1=T j at hc
  rw [hr,show T j-paddedReverse (j+2) (T j-1-1)=P j+1 by omega]

theorem step_Kgap (j g : Nat) : step (Kgap j g)=Sgap j g := by
  rw [step,reverse_Kgap]
  unfold Kgap Sgap
  rw [←Nat.mul_add]
  have he:=T_split j
  have h:=T_ge j
  rw [show T j-1+(P j+1)=11*P j by omega]

theorem safe_Kgap (j g : Nat) : ¬Palindrome (Kgap j g) := by
  intro hbad
  unfold Palindrome at hbad
  rw [reverse_Kgap,Kgap] at hbad
  have hT:=T_ge j
  have hH:=H_ge j g
  have he:=T_split j
  have hP:=P_ge j
  have hh:=Nat.eq_of_mul_eq_mul_left (show 0<H j g-1 by omega) hbad
  omega

theorem safe_ten_mul (n : Nat) (hn : 0<n) (hz : 10∣n) : ¬Palindrome n := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hr := AstraModular.reverse10_mod10 n d L hc
  intro hp
  unfold Palindrome at hp
  rw [hp,Nat.mod_eq_zero_of_dvd hz] at hr
  exact (Nat.ne_of_gt hc.2.2.1) hr.symm

theorem safe_Sgap (j g : Nat) : ¬Palindrome (Sgap j g) := by
  have h:=H_ge j g
  have hT:=T_ge j
  have hP:=P_ge j
  apply safe_ten_mul
  · unfold Sgap
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (by omega))
  · refine ⟨(H j g-1)*(11*10^j),?_⟩
    unfold Sgap P
    rw [Nat.pow_succ]
    ac_rfl

-- Independent gap g=k+2 and smaller rank b=j+2.
def sep (k : Nat) := 10^(k+2)
def thirtyWord (j k : Nat) : List Block :=
  [(j+2,30),(k+2,sep k-30),(j+2,T j-31),(2,29)]

theorem sep_ge (k : Nat) : 100≤sep k := by
  unfold sep
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤k+2 by omega)

theorem thirty_bounded (j k : Nat) : Bounded (thirtyWord j k) := by
  have h:=T_ge j
  have h' :=sep_ge k
  change 30<T j ∧ sep k-30<sep k ∧ T j-31<T j ∧ 29<100 ∧ True
  exact ⟨by omega,by omega,by omega,by decide,True.intro⟩
theorem thirty_full (j k : Nat) : Full (thirtyWord j k) := by
  unfold thirtyWord
  have h:=T_ge j
  have h' :=sep_ge k
  refine full_cons (j+2) 30 _ (by change 30<T j; omega)
    (full_cons (k+2) (sep k-30) _ (by change sep k-30<sep k; omega)
      (full_cons (j+2) (T j-31) _ (by change T j-31<T j; omega) ?_))
  exact full_single 2 29 (by decide) (by decide) (by decide)

theorem thirty_num (j k : Nat) : num (thirtyWord j k)=
    30+T j*(sep k-30+sep k*(T j-31+29*T j)) := by
  simp [thirtyWord,num,T,sep,Nat.mul_comm]

theorem thirty_num_eq (j k : Nat) : num (thirtyWord j k)=30*Kgap j (k+2) := by
  have hT:=T_ge j
  have hs:=sep_ge k
  have hH:=H_ge j (k+2)
  have hprod : T j*sep k=H j (k+2) := by rw [H_split]; rfl
  have h1 := congrArg (fun z=>T j*z) (Nat.sub_add_cancel (show 30≤sep k by omega))
  simp only [Nat.mul_add] at h1
  rw [hprod] at h1
  have h2 := congrArg (fun z=>H j (k+2)*z) (Nat.sub_add_cancel (show 31≤T j by omega))
  simp only [Nat.mul_add] at h2
  have h3 := congrArg (fun z=>H j (k+2)*z) (Nat.sub_add_cancel (show 1≤T j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have h4 := congrArg (fun z=>z*(T j-1)) (Nat.sub_add_cancel (show 1≤H j (k+2) by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h4
  have he : 30+T j*(sep k-30+sep k*(T j-31+29*T j)) =
      30+T j*(sep k-30)+H j (k+2)*(T j-31)+29*(H j (k+2)*T j) := by
    simp only [Nat.mul_add]
    rw [←hprod]
    ac_rfl
  rw [thirty_num,he]
  unfold Kgap
  omega

private theorem rev29 : paddedReverse 2 29=92 := by decide +kernel
private theorem rev30 : paddedReverse 2 30=3 := by decide +kernel

theorem thirty_back (j k : Nat) : backwards (thirtyWord j k)=
    92+100*(paddedReverse (j+2) (T j-31)+T j*
      (paddedReverse (k+2) (sep k-30)+sep k*paddedReverse (j+2) 30)) := by
  simp only [thirtyWord,backwards,scale,rev29,Nat.zero_add,Nat.one_mul,Nat.mul_one]
  simp [T,sep,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rev30_pad (j : Nat) : paddedReverse (j+2) 30=3*10^j := by
  have h:=reverse_high_zeros 2 j 30 (by decide)
  rw [rev30] at h
  simpa [show 2+j=j+2 by omega,Nat.mul_comm] using h
theorem rev29_pad (k : Nat) : paddedReverse (k+2) 29=92*10^k := by
  have h:=reverse_high_zeros 2 k 29 (by decide)
  rw [rev29] at h
  simpa [show 2+k=k+2 by omega,Nat.mul_comm] using h

theorem thirty_rev_eq (j k : Nat) :
    backwards (thirtyWord j k)=(H j (k+2)-1)*(3*T j+8) := by
  have hT:=T_ge j
  have hs:=sep_ge k
  have hH:=H_ge j (k+2)
  have hprod : T j*sep k=H j (k+2) := by rw [H_split]; rfl
  have ht : T j=100*10^j := by simp [T,Nat.pow_add,Nat.mul_comm]
  have hsep : sep k=100*10^k := by simp [sep,Nat.pow_add,Nat.mul_comm]
  have h1 := reverse_complement (j+2) 30 (by change 30<T j; omega)
  rw [rev30_pad] at h1
  change paddedReverse (j+2) (T j-1-30)+3*10^j+1=T j at h1
  rw [show T j-1-30=T j-31 by omega] at h1
  have h2 := reverse_complement (k+2) 29 (by change 29<sep k; omega)
  rw [rev29_pad] at h2
  change paddedReverse (k+2) (sep k-1-29)+92*10^k+1=sep k at h2
  rw [show sep k-1-29=sep k-30 by omega] at h2
  have h1' := congrArg (fun z=>100*z) h1
  simp only [Nat.mul_add,Nat.mul_one] at h1'
  have h3 : 100*(3*10^j)=3*T j := by rw [ht]; ac_rfl
  rw [h3] at h1'
  have h2' := congrArg (fun z=>(100*T j)*z) h2
  simp only [Nat.mul_add,Nat.mul_one] at h2'
  have h4 : (100*T j)*(92*10^k)=92*H j (k+2) := by rw [←hprod,hsep]; ac_rfl
  have h5 : (100*T j)*sep k=100*H j (k+2) := by rw [←hprod]; ac_rfl
  rw [h4,h5] at h2'
  have he : 92+100*(paddedReverse (j+2) (T j-31)+T j*
      (paddedReverse (k+2) (sep k-30)+sep k*(3*10^j))) =
      92+100*paddedReverse (j+2) (T j-31)+(100*T j)*paddedReverse (k+2) (sep k-30)+
        3*(H j (k+2)*T j) := by
    simp only [Nat.mul_add]
    rw [←hprod,ht]
    ac_rfl
  rw [thirty_back,rev30_pad,he]
  have h6 := congrArg (fun z=>z*(3*T j+8)) (Nat.sub_add_cancel (show 1≤H j (k+2) by omega))
  simp only [Nat.add_mul,Nat.one_mul] at h6
  have h7 : H j (k+2)*(3*T j)=3*(H j (k+2)*T j) := by ac_rfl
  have h8 : H j (k+2)*8=8*H j (k+2) := by ac_rfl
  have hsum : H j (k+2)*(3*T j+8)=3*(H j (k+2)*T j)+8*H j (k+2) := by
    rw [Nat.mul_add,h7,h8]
  rw [hsum] at h6
  omega

def U1 (j : Nat) := 33*T j-22
def U2 (j : Nat) := 55*T j+55

theorem step_thirty (j k : Nat) :
    step (30*Kgap j (k+2))=(H j (k+2)-1)*U1 j := by
  rw [←thirty_num_eq,step,actual_reverse _ (thirty_bounded j k) (thirty_full j k),
    thirty_num_eq,thirty_rev_eq]
  unfold Kgap U1
  have he : 30*((H j (k+2)-1)*(T j-1)) =
      (H j (k+2)-1)*(30*(T j-1)) := by ac_rfl
  rw [he,←Nat.mul_add]
  have hT:=T_ge j
  rw [show 30*(T j-1)+(3*T j+8)=33*T j-22 by omega]

-- The two middle coefficient blocks have exact true width b+2.
def uw1 (j : Nat) : List Block := [(2,77),(j,10^j-1),(2,32)]
def uw2 (j : Nat) : List Block := [(2,54),(j,0),(2,55)]

theorem uw1_bounded (j : Nat) : Bounded (uw1 j) := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  simp [uw1,Bounded] <;> omega
theorem uw2_bounded (j : Nat) : Bounded (uw2 j) := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  simp [uw2,Bounded] <;> omega
theorem uw1_full (j : Nat) : Full (uw1 j) := by
  unfold uw1
  have h : 0<10^j := Nat.pow_pos (by decide)
  refine full_cons 2 77 _ (by decide) (full_cons j (10^j-1) _ (by omega) ?_)
  exact full_single 2 32 (by decide) (by decide) (by decide)
theorem uw2_full (j : Nat) : Full (uw2 j) := by
  unfold uw2
  have h : 0<10^j := Nat.pow_pos (by decide)
  refine full_cons 2 54 _ (by decide) (full_cons j 0 _ h ?_)
  exact full_single 2 55 (by decide) (by decide) (by decide)

private theorem r32 : paddedReverse 2 32=23 := by decide +kernel
private theorem r77 : paddedReverse 2 77=77 := by decide +kernel
private theorem r54 : paddedReverse 2 54=45 := by decide +kernel
private theorem r55 : paddedReverse 2 55=55 := by decide +kernel

theorem uw1_num (j : Nat) : num (uw1 j)=U1 j-1 := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  have ht : T j=100*10^j := by simp [T,Nat.pow_add,Nat.mul_comm]
  have hz : 100*(10^j-1)+100=100*10^j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z=>100*z)
      (Nat.sub_add_cancel (show 1≤10^j by omega))
  have he : num (uw1 j)=77+100*(10^j-1)+(100*32)*10^j := by
    simp [uw1,num,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [he,U1,ht]
  omega
theorem uw1_back (j : Nat) : backwards (uw1 j)=78*T j-77 := by
  have h : 0<10^j := Nat.pow_pos (by decide)
  have ht : T j=100*10^j := by simp [T,Nat.pow_add,Nat.mul_comm]
  have hz : 100*(10^j-1)+100=100*10^j := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun z=>100*z)
      (Nat.sub_add_cancel (show 1≤10^j by omega))
  have he : backwards (uw1 j)=23+100*(10^j-1)+(100*77)*10^j := by
    simp only [uw1,backwards,scale,reverse_nines,r32,r77]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [he,ht]
  omega

theorem uw2_num (j : Nat) : num (uw2 j)=U2 j-1 := by
  have ht : T j=100*10^j := by simp [T,Nat.pow_add,Nat.mul_comm]
  have he : num (uw2 j)=54+(100*55)*10^j := by
    simp [uw2,num,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he,U2,ht]
  omega
theorem uw2_back (j : Nat) : backwards (uw2 j)=45*T j+55 := by
  have ht : T j=100*10^j := by simp [T,Nat.pow_add,Nat.mul_comm]
  rw [ht]
  simp only [uw2,backwards,scale,reverse_zero,r54,r55]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]

theorem reverse_U1 (j k : Nat) :
    reverse10 ((H j (k+2)-1)*U1 j)=(H j (k+2)-1)*(22*T j+77) := by
  have hT:=T_ge j
  have hH : H j (k+2)≥100*T j := by
    rw [H_split]
    have hs:=sep_ge k
    unfold sep at hs
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (T j) hs
  have hpow : H j (k+2)=10^(j+4+k) := by unfold H; congr 1; omega
  have hpow' : 10^(j+4)=100*T j := by
    unfold T
    rw [show j+4=(j+2)+2 by omega]
    simp [Nat.pow_add,Nat.mul_comm]
  have hf:=uw1_full j
  have hw : width (uw1 j)=j+4 := by simp [uw1,width] <;> omega
  unfold Full at hf
  rw [uw1_num,hw] at hf
  have hu : 0<U1 j := by unfold U1; omega
  have hh : U1 j<H j (k+2) := by unfold U1; omega
  have hr:=reverse_factor (j+4) k (U1 j) (by omega) hu (by rwa [←hpow]) hf.2.1 hf.2.2
  rw [←hpow] at hr
  have hrev:=padded_num (uw1 j) (uw1_bounded j)
  rw [hw,uw1_num,uw1_back] at hrev
  rw [hr,hpow',hrev,show 100*T j-(78*T j-77)=22*T j+77 by omega]

theorem reverse_U2 (j k : Nat) :
    reverse10 ((H j (k+2)-1)*U2 j)=(H j (k+2)-1)*(55*T j-55) := by
  have hT:=T_ge j
  have hH : H j (k+2)≥100*T j := by
    rw [H_split]
    have hs:=sep_ge k
    unfold sep at hs
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (T j) hs
  have hpow : H j (k+2)=10^(j+4+k) := by unfold H; congr 1; omega
  have hpow' : 10^(j+4)=100*T j := by
    unfold T
    rw [show j+4=(j+2)+2 by omega]
    simp [Nat.pow_add,Nat.mul_comm]
  have hf:=uw2_full j
  have hw : width (uw2 j)=j+4 := by simp [uw2,width] <;> omega
  unfold Full at hf
  rw [uw2_num,hw] at hf
  have hu : 0<U2 j := by unfold U2; omega
  have hh : U2 j<H j (k+2) := by unfold U2; omega
  have hr:=reverse_factor (j+4) k (U2 j) (by omega) hu (by rwa [←hpow]) hf.2.1 hf.2.2
  rw [←hpow] at hr
  have hrev:=padded_num (uw2 j) (uw2_bounded j)
  rw [hw,uw2_num,uw2_back] at hrev
  rw [hr,hpow',hrev,show 100*T j-(45*T j+55)=55*T j-55 by omega]

theorem step_U1 (j k : Nat) :
    step ((H j (k+2)-1)*U1 j)=(H j (k+2)-1)*U2 j := by
  rw [step,reverse_U1,←Nat.mul_add]
  have h:=T_ge j
  unfold U1 U2
  rw [show 33*T j-22+(22*T j+77)=55*T j+55 by omega]

theorem step_U2 (j k : Nat) :
    step ((H j (k+2)-1)*U2 j)=Sgap (j+2) k := by
  rw [step,reverse_U2,←Nat.mul_add]
  have h:=T_ge j
  unfold U2 Sgap
  rw [show 55*T j+55+(55*T j-55)=110*T j by omega]
  have hH : H j (k+2)=H (j+2) k := by unfold H; congr 1; omega
  have hP : P (j+2)=10*T j := by
    unfold P T
    rw [Nat.pow_succ,Nat.mul_comm]
  rw [hH,hP,show (110:Nat)=11*10 by decide]
  ac_rfl

theorem safe_thirty (j k : Nat) : ¬Palindrome (30*Kgap j (k+2)) := by
  have hT:=T_ge j
  have hH:=H_ge j (k+2)
  apply safe_ten_mul
  · apply Nat.mul_pos (by decide)
    unfold Kgap
    exact Nat.mul_pos (by omega) (by omega)
  · refine ⟨3*Kgap j (k+2),?_⟩
    rw [←Nat.mul_assoc]

theorem safe_U1 (j k : Nat) : ¬Palindrome ((H j (k+2)-1)*U1 j) := by
  intro hb
  unfold Palindrome at hb
  rw [reverse_U1] at hb
  have hT:=T_ge j
  have hH:=H_ge j (k+2)
  have he:=Nat.eq_of_mul_eq_mul_left (show 0<H j (k+2)-1 by omega) hb
  unfold U1 at he
  omega

theorem safe_U2 (j k : Nat) : ¬Palindrome ((H j (k+2)-1)*U2 j) := by
  intro hb
  unfold Palindrome at hb
  rw [reverse_U2] at hb
  have hT:=T_ge j
  have hH:=H_ge j (k+2)
  have he:=Nat.eq_of_mul_eq_mul_left (show 0<H j (k+2)-1 by omega) hb
  unfold U2 at he
  omega

theorem independent_gap_relay (j k : Nat) :
    step (Kgap j (k+2))=Sgap j (k+2) ∧
    ¬Palindrome (Kgap j (k+2)) ∧ ¬Palindrome (Sgap j (k+2)) ∧
    orbit (30*Kgap j (k+2)) 3=Sgap (j+2) k ∧
    ∀ t, t≤3 → ¬Palindrome (orbit (30*Kgap j (k+2)) t) := by
  refine ⟨step_Kgap j (k+2),safe_Kgap j (k+2),safe_Sgap j (k+2),?_,?_⟩
  · change step (step (step (30*Kgap j (k+2))))=_
    rw [step_thirty,step_U1,step_U2]
  · intro t ht
    have ht' : t=0∨t=1∨t=2∨t=3 := by omega
    rcases ht' with rfl|rfl|rfl|rfl
    · exact safe_thirty j k
    · change ¬Palindrome (step (30*Kgap j (k+2)))
      rw [step_thirty]
      exact safe_U1 j k
    · change ¬Palindrome (step (step (30*Kgap j (k+2))))
      rw [step_thirty,step_U1]
      exact safe_U2 j k
    · change ¬Palindrome (step (step (step (30*Kgap j (k+2)))))
      rw [step_thirty,step_U1,step_U2]
      exact safe_Sgap (j+2) k

#print axioms reverse_factor
#print axioms step_Kgap
#print axioms independent_gap_relay
end Fusion196.IndependentGapRankRelay
