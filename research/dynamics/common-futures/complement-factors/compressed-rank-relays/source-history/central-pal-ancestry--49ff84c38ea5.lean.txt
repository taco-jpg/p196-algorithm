import CentralPalCascade

namespace Fusion196.CentralPalAncestry
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.CentralPalCascade
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def N (v m : Nat) := 100*U v m-1099*10^v+11
def F (v m : Nat) := 111*U v m+1099*W v m+10
def nw (v m : Nat) : List Block := [(2,11),(v-2,0),(4,8901),(v+m,10^(v+m)-1)]
def fw (v m : Nat) : List Block :=
  [(v,10),(m,10^m-1099),(5,1098),(v-3,0),(3,111)]

private theorem p_ge (n b : Nat) (h:b≤n) : 10^b≤10^n :=
  Nat.pow_le_pow_right (by decide : 0<10) h
private theorem p_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem p2 (v : Nat) (hv:6≤v) : 100*10^(v-2)=10^v := by
  rw [show 100=10^2 by decide,←Nat.pow_add,show 2+(v-2)=v by omega]
private theorem p3 (v : Nat) (hv:6≤v) : 10^(v-3)*1000=10^v := by
  rw [show 1000=10^3 by decide,←Nat.pow_add,show v-3+3=v by omega]
private theorem pU (v m : Nat) : U v m=100*(10^v*10^(v+m)) := by
  unfold U
  rw [show 100=10^2 by decide,←Nat.pow_add,←Nat.pow_add]
  congr 1
  omega
private theorem pS (v m : Nat) : 10^(v+m)=10^v*10^m := Nat.pow_add 10 v m
private theorem Wbal (v m : Nat) :
    W v m+10^v=10^(v+m) := by
  unfold W
  rw [pS,Nat.mul_sub_left_distrib,Nat.mul_one]
  have hh:=Nat.mul_le_mul_left (10^v) (show 1≤10^m from p_pos m)
  simp only [Nat.mul_one] at hh
  omega

theorem nw_bound (v m : Nat) : Bounded (nw v m) := by
  exact ⟨by decide,p_pos _,by decide,by have h:=p_pos (v+m); omega,True.intro⟩
theorem nw_full (v m : Nat) (hv:6≤v) : Full (nw v m) := by
  unfold nw
  refine full_cons 2 11 _ (by decide) (full_cons (v-2) 0 _ (p_pos _) (full_cons 4 8901 _ (by decide) ?_))
  apply full_single
  · omega
  · have h:=p_pos (v+m-1)
    have hp:10^(v+m)=10*10^(v+m-1):=by
      rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(v+m-1)=v+m by omega]
    omega
  · have h:=p_pos (v+m)
    omega
theorem fw_bound (v m : Nat) (hv:6≤v) (_hm:6≤m) : Bounded (fw v m) := by
  have hV:=p_ge v 2 (by omega)
  have hM:=p_pos m
  exact ⟨by omega,by omega,by decide,p_pos _,by decide,True.intro⟩
theorem fw_full (v m : Nat) (hv:6≤v) (_hm:6≤m) : Full (fw v m) := by
  have hV:=p_ge v 2 (by omega)
  have hM:=p_pos m
  unfold fw
  exact full_cons _ _ _ (by omega)
    (full_cons _ _ _ (by omega)
      (full_cons _ _ _ (by decide)
        (full_cons _ _ _ (p_pos _) (full_single 3 111 (by decide) (by decide) (by decide)))))

private theorem r11 : paddedReverse 2 11=11 := by decide +kernel
private theorem r8901 : paddedReverse 4 8901=1098 := by decide +kernel
private theorem r1098 : paddedReverse 4 1098=8901 := by decide +kernel
private theorem r1098p : paddedReverse 5 1098=89010 := by decide +kernel
private theorem r111 : paddedReverse 3 111=111 := by decide +kernel
private theorem r010 : paddedReverse 3 10=10 := by decide +kernel

theorem nw_value (v m : Nat) (hv:6≤v) : num (nw v m)=N v m := by
  have hP:=p_ge (v+m) 4 (by omega)
  have hsub : 10^v*(10^(v+m)-1)+10^v=10^v*10^(v+m) := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun t=>10^v*t)
      (Nat.sub_add_cancel (show 1≤10^(v+m) by omega))
  have he : num (nw v m)=11+8901*10^v+10000*(10^v*(10^(v+m)-1)) := by
    simp only [nw,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [←p2 v hv]
    simp only [show (10:Nat)^2=100 by decide, show (10:Nat)^4=10000 by decide]
    ac_rfl
  rw [he,N,pU]
  have hprod : 10^v≤10^v*10^(v+m) := by
    simpa using Nat.mul_le_mul_left (10^v) (show 1≤10^(v+m) by omega)
  omega

theorem nw_reverse (v m : Nat) (hv:6≤v) :
    reverse10 (N v m)=11*U v m+1099*10^(v+m)-1 := by
  rw [←nw_value v m hv,actual_reverse _ (nw_bound v m) (nw_full v m hv)]
  have he : backwards (nw v m)=10^(v+m)-1+1098*10^(v+m)+11*U v m := by
    simp only [nw,backwards,scale,reverse_nines,reverse_zero,r11,r8901,
      Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one]
    rw [pU,←p2 v hv]
    simp only [show (10:Nat)^4=100*100 by decide]
    ac_rfl
  rw [he]
  have h:=p_pos (v+m)
  omega

theorem fw_value (v m : Nat) (hv:6≤v) (hm:6≤m) : num (fw v m)=F v m := by
  have hM:=p_ge m 4 (by omega)
  have hc:=factor_blocks (10^m) 1099 (p_pos m) (by decide) (by omega)
  have he : num (fw v m)=10+10^v*((10^m-1099)+10^m*1098)+U v m*111 := by
    simp only [fw,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add]
    rw [←power_u v m 3 (by omega)]
    ac_rfl
  rw [he,show 1098=1099-1 by decide,hc]
  unfold F W
  ac_rfl

theorem fw_reverse (v m : Nat) (hv:6≤v) (hm:6≤m) :
    reverse10 (F v m)=10*U v m+10990*W v m+111 := by
  rw [←fw_value v m hv hm,actual_reverse _ (fw_bound v m hv hm) (fw_full v m hv hm)]
  have hR:=reverse_high_zeros 3 (v-3) 10 (by decide)
  rw [show 3+(v-3)=v by omega,r010] at hR
  have hcent:=central_rev 4 m 1099 (by decide) (by omega)
    (by decide) (by decide) (by decide)
  rw [show 1099-1=1098 by decide,r1098] at hcent
  have hcent2 : 89010+10^5*paddedReverse m (10^m-1099)=(10^m-1)*10990 := by
    calc
      _ = 10*(8901+10^4*paddedReverse m (10^m-1099)) := by
        simp only [Nat.mul_add, ←Nat.mul_assoc, show (10:Nat)^5=100000 by decide, show (10:Nat)^4=10000 by decide]
      _ = _ := by
        rw [hcent]
        simp only [show (10^4:Nat)-8901=1099 by decide]
        rw [show 10990=10*1099 by decide]
        ac_rfl
  have he : backwards (fw v m)=111+10^v*(89010+10^5*paddedReverse m (10^m-1099))+
      10*U v m := by
    simp only [fw,backwards,scale,reverse_zero,r1098p,r111,hR,
      Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.mul_add]
    rw [←power_u v m 3 (by omega),←p3 v hv]
    simp only [show (10:Nat)^3=1000 by decide, show (2:Nat)+3=5 by decide]
    ac_rfl
  rw [he,hcent2]
  unfold W
  ac_rfl

theorem steps (v m : Nat) (hv:6≤v) (hm:6≤m) :
    step (N v m)=F v m ∧ step (F v m)=Y1 v m := by
  constructor
  · rw [step,nw_reverse v m hv]
    have hW:=Wbal v m
    have hU:=pU v m
    have hS:=p_ge (v+m) 4 (by omega)
    have hV:=p_pos v
    have hprod:10^v≤10^v*10^(v+m):=by
      simpa using Nat.mul_le_mul_left (10^v) (show 1≤10^(v+m) by omega)
    have hprod2:10000*10^v≤10^v*10^(v+m):=by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (10^v) hS
    unfold N F
    omega
  · rw [step,fw_reverse v m hv hm]
    unfold F Y1 poly
    simp only [Nat.mul_add,Nat.mul_one]
    omega

theorem true_widths (v m : Nat) (hv:6≤v) (hm:6≤m) :
    (10^(2*v+m+3)≤N v m ∧ N v m<10^(2*v+m+4)) ∧
    (10^(2*v+m+4)≤F v m ∧ F v m<10^(2*v+m+5)) := by
  have hn:width (nw v m)=2*v+m+4 := by simp [nw,width]; omega
  have hf:width (fw v m)=2*v+m+5 := by simp [fw,width]; omega
  have hA := (nw_full v m hv).2
  have hB := (fw_full v m hv hm).2
  rw [hn,nw_value v m hv,show 2*v+m+4-1=2*v+m+3 by omega] at hA
  rw [hf,fw_value v m hv hm,show 2*v+m+5-1=2*v+m+4 by omega] at hB
  exact ⟨hA,hB⟩

theorem safety (v m : Nat) (hv:6≤v) (hm:6≤m) :
    ¬Palindrome (N v m) ∧ ¬Palindrome (F v m) ∧ ¬Palindrome (Y1 v m) := by
  have hS:=p_ge (v+m) 4 (by omega)
  have hV:=p_pos v
  have hU:=pU v m
  have hW:=Wbal v m
  have hProd: 10000*10^v≤10^v*10^(v+m):=by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (10^v) hS
  have hSProd : 100*10^(v+m)≤U v m := by
    rw [pU]
    have he := Nat.mul_le_mul_right (10^(v+m)) (show 1≤10^v from hV)
    have he' := Nat.mul_le_mul_left 100 he
    simpa only [Nat.one_mul] using he'
  refine ⟨?_,?_,(cascade_safe v m hv hm).2.2.2.1⟩
  · unfold Palindrome
    rw [nw_reverse v m hv]
    unfold N
    omega
  · unfold Palindrome
    rw [fw_reverse v m hv hm]
    unfold F
    omega

theorem center_digit (v k : Nat) (hv:6≤v) (hk:1≤k) :
    ∃ j r : Nat, F v (2*k+4)=(10*j+9)*10^(v+k+4)+r ∧ r<10^(v+k+4) := by
  let m:=2*k+4
  let E:=v+k+4
  let H:=10^E
  let T:=10^v
  let J:=111*10^(2*v+m+2-(E+1))+1099*10^(v+m-(E+1))
  have hp1 : U v m=10*H*10^(2*v+m+2-(E+1)) := by
    unfold U H E m
    rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  have hp2 : 10^(v+m)=10*H*10^(v+m-(E+1)) := by
    unfold H E m
    rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  have hF : F v m+1099*T=10*H*J+10 := by
    have hw:=Wbal v m
    change W v m+T=10^(v+m) at hw
    unfold F
    have h1 : 1099*W v m+1099*T=1099*10^(v+m) := by rw [←Nat.mul_add,hw]
    rw [hp2] at h1
    rw [hp1]
    have h2 : 111*(10*H*10^(2*v+m+2-(E+1)))+
         1099*(10*H*10^(v+m-(E+1)))=10*H*J := by
      unfold J
      rw [Nat.mul_add]
      ac_rfl
    omega
  have hJ : 0<J := by
    unfold J
    exact Nat.add_pos_left (Nat.mul_pos (by decide) (p_pos _)) _
  have hHT : H=T*10^(k+4) := by
    unfold H E T
    rw [show v+k+4=v+(k+4) by omega,Nat.pow_add]
  have hD:10000*T≤H:=by
    rw [hHT]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left T (p_ge (k+4) 4 (by omega))
  have ht : 100≤T := p_ge v 2 (by omega)
  have hH : 0<H := p_pos E
  have hleft : (10*(J-1)+9)*H+H=10*H*J := by
    have hj : 10*(J-1)+9+1=10*J := by omega
    calc
      _ = (10*(J-1)+9+1)*H := by simp [Nat.add_mul]
      _ = _ := by rw [hj]; ac_rfl

  refine ⟨J-1,H-1099*T+10,?_,?_⟩
  · change F v m=(10*(J-1)+9)*H+(H-1099*T+10)
    omega
  · change H-1099*T+10<H
    omega

theorem safe_ancestry (v m : Nat) (hv:6≤v) (hm:6≤m) :
    orbit (N v m) 2=Y1 v m ∧
    (∀ t, t≤2 → ¬Palindrome (orbit (N v m) t)) := by
  have hs:=steps v m hv hm
  have hsafe:=safety v m hv hm
  constructor
  · change step (step (N v m))=Y1 v m
    rw [hs.1,hs.2]
  · intro t ht
    have ht':t=0∨t=1∨t=2 := by omega
    rcases ht' with rfl|rfl|rfl
    · exact hsafe.1
    · change ¬Palindrome (step (N v m))
      rw [hs.1]
      exact hsafe.2.1
    · change ¬Palindrome (step (step (N v m)))
      rw [hs.1,hs.2]
      exact hsafe.2.2

#print axioms steps
#print axioms true_widths
#print axioms center_digit
#print axioms safe_ancestry
end Fusion196.CentralPalAncestry
