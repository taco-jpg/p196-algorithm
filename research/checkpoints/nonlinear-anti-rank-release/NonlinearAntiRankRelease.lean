import CompressedRankBridge
import P196.Foundations.PalHighTailAlias

/-! Nonlinear, finite actual rank release 2s -> 3s+1 (s odd).
The source has the old minus factor, not merely a same-rank label.
No return to an independently wider source or Lychrel proof is asserted. -/
namespace Fusion196.NonlinearAntiRankRelease
open Lychrel196 DecimalDigits DecimalQuantitativeMass X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def s (t : Nat) := 2*t+1
def p (t : Nat) := 3*s t
def U (t : Nat) := 100^t
def Z (t : Nat) := 10^(s t)
def R (t : Nat) := Z t*(Z t*Z t)
def M (t : Nat) := Z t-1
def G : Nat → Nat
  | 0 => 0
  | t+1 => G t + 100^t
theorem G_succ (t : Nat) : G (t+1)=G t+100^t := rfl
def W (t : Nat) := 9*G t+9*U t
def Vc (t : Nat) := 90*G t
def C (t : Nat) := 81*G t+U t
def alt (a b i : Nat) := if i%2=0 then a else b

theorem altsum (t a b : Nat) :
    value (alt a b) (2*t+1)=(a+10*b)*G t+a*U t := by
  induction t with
  | zero => simp [value,alt,G,U]
  | succ t ih =>
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega,value,value,ih]
    have h1:10^(2*t+1)=10*U t := by unfold U;rw [Nat.pow_succ,Nat.pow_mul];ac_rfl
    have h2:10^(2*t+1+1)=100^(t+1) := by
      rw [show 2*t+1+1=2*(t+1) by omega,Nat.pow_mul]
    have he:alt a b (2*t+1)=b:=by simp [alt]
    have hf:alt a b (2*t+1+1)=a:=by simp [alt];omega
    rw [he,hf,h1,h2]
    rw [G_succ]
    unfold U
    simp only [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc,Nat.reduceMul]
    ac_rfl

theorem alt_reverse (t a b : Nat) (ha:a≤9) (hb:b≤9) :
    paddedReverse (s t) (value (alt a b) (s t))=value (alt a b) (s t) := by
  rw [reverse_value _ _ (by intro i hi;unfold alt;split <;> omega)]
  apply value_congr
  intro i hi
  have hh:(s t-1-i)%2=i%2:=by unfold s at *;omega
  simp [reflected,alt,hh]

theorem W_rev (t : Nat) : paddedReverse (s t) (W t)=W t := by
  have he:value (alt 9 0) (s t)=W t:=by rw [s,altsum];simp [W]
  rw [←he];exact alt_reverse _ _ _ (by decide) (by decide)

theorem V_rev (t : Nat) : paddedReverse (s t) (Vc t)=Vc t := by
  have he:value (alt 0 9) (s t)=Vc t:=by rw [s,altsum];simp [Vc]
  rw [←he];exact alt_reverse _ _ _ (by decide) (by decide)

theorem C_rev (t : Nat) : paddedReverse (s t) (C t)=C t := by
  have he:value (alt 1 8) (s t)=C t:=by rw [s,altsum];simp [C]
  rw [←he];exact alt_reverse _ _ _ (by decide) (by decide)

theorem U_power (t : Nat) : 99*G t+1=U t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [G_succ]
    unfold U at *
    rw [Nat.pow_succ]
    omega
theorem Z_eq (t : Nat) : Z t=10*U t := by unfold Z s U;rw [Nat.pow_succ,Nat.pow_mul];ac_rfl
theorem R_eq (t : Nat) : R t=10^(p t) := by
  unfold R Z p
  rw [←Nat.pow_add,←Nat.pow_add]
  congr 1;omega

theorem scalar_relations (t : Nat) :
    W t+Vc t=M t ∧ C t=2*Vc t+1 ∧ 11*W t=10*Z t-1 ∧ 11*C t=2*Z t-9 := by
  have hu:=U_power t
  have hz:=Z_eq t
  unfold W Vc C M
  omega

theorem bounds (t : Nat) :
    10^(s t-1)≤W t ∧ W t<Z t ∧ Vc t<Z t ∧ C t<Z t ∧ 0<W t := by
  have hu:=U_power t
  have hz:=Z_eq t
  have hp:0<U t:=Nat.pow_pos (by decide)
  have he:10^(s t-1)=U t:=by unfold s U;rw [show 2*t+1-1=2*t by omega,Nat.pow_mul]
  rw [he]
  unfold W Vc C
  omega

theorem W_units (t : Nat) : W t%10=9 := by
  have he:11*W t=10*Z t-1:=(scalar_relations t).2.2.1
  have hp:0<Z t:=Nat.pow_pos (by decide)
  omega

theorem Wpred_rev (t : Nat) : paddedReverse (s t) (W t-1)+U t=W t := by
  have hu:=W_units t
  have hr:=reverse_predecessor_unit (s t-1) (W t) (by omega)
  rw [show s t-1+1=s t by unfold s;omega,W_rev] at hr
  have he:10^(s t-1)=U t:=by unfold s U;rw [show 2*t+1-1=2*t by omega,Nat.pow_mul]
  rw [he] at hr
  exact hr

def D0 (t : Nat) := M t+Z t*(Vc t+Z t*W t)
def D1 (t : Nat) := (W t-1)+Z t*(C t+Z t*((W t-1)+Z t))
def N0 (t : Nat) := (R t+1)*D0 t
def N1 (t : Nat) := (R t+1)*D1 t
def N2 (t : Nat) := (R t+1)*(10*R t-1)
def N3 (t : Nat) := 11*R t*(10*R t-1)

theorem d0_full (t : Nat) :
    Full [(s t,M t),(s t,Vc t),(s t,W t)] := by
  have hb:=bounds t
  apply full_cons _ _ _ (by change M t<Z t;unfold M;have hp:0<Z t:=Nat.pow_pos (by decide);omega)
  apply full_cons _ _ _ hb.2.2.1
  exact full_single _ _ (by unfold s;omega) hb.1 hb.2.1

theorem d0_reverse (t : Nat) : reverse10 (D0 t)=W t+Z t*(Vc t+Z t*M t) := by
  have hb:=bounds t
  have he:=ordinary_reverse_three_blocks (s t) (s t) (s t) (M t) (Vc t) (W t)
    (by change M t<Z t;unfold M;have hp:0<Z t:=Nat.pow_pos (by decide);omega)
    hb.2.2.1 hb.2.1 (by unfold s;omega) hb.1
  rw [W_rev,V_rev,show paddedReverse (s t) (M t)=M t by unfold M Z;exact reverse_nines _] at he
  exact he

theorem d0_clock (t : Nat) : step (D0 t)=D1 t := by
  unfold step
  rw [d0_reverse]
  have he:=scalar_relations t
  have hsum:W t+M t=Z t+(W t-1):=by
    have hw:0<W t:=(bounds t).2.2.2.2
    have hp:0<Z t:=Nat.pow_pos (by decide)
    unfold M;omega
  have hgroup:D0 t+(W t+Z t*(Vc t+Z t*M t))=
      (W t+M t)+Z t*(2*Vc t+Z t*(W t+M t)):=by
    unfold D0
    simp only [Nat.mul_add,show 2*Vc t=Vc t+Vc t by omega]
    ac_rfl
  rw [hgroup,hsum]
  unfold D1
  simp only [Nat.mul_add]
  have he1:=congrArg (fun n:Nat=>Z t*n) he.2.1
  simp only [Nat.mul_add,Nat.mul_one] at he1
  omega

theorem d1_full (t : Nat) :
    Full [(s t,W t-1),(s t,C t),(s t,W t-1),(1,1)] := by
  have hb:=bounds t
  have hw:W t-1<Z t:=by omega
  exact full_cons _ _ _ hw (full_cons _ _ _ hb.2.2.2.1
    (full_cons _ _ _ hw (full_single _ _ (by decide) (by decide) (by decide))))

theorem d1_reverse (t : Nat) : reverse10 (D1 t)=
    1+10*paddedReverse (s t) (W t-1)+10*Z t*C t+
      10*Z t*Z t*paddedReverse (s t) (W t-1) := by
  have hb:=bounds t
  have hw:W t-1<Z t:=by omega
  have he:=actual_reverse [(s t,W t-1),(s t,C t),(s t,W t-1),(1,1)]
    (by exact ⟨hw,hb.2.2.2.1,hw,by decide,trivial⟩) (d1_full t)
  have hn:num [(s t,W t-1),(s t,C t),(s t,W t-1),(1,1)]=D1 t:=by simp [num,D1,Z]
  rw [hn] at he
  simp only [backwards,scale,reverse_one,Nat.reduceMod,Nat.pow_one,Nat.mul_one,Nat.zero_add,
    C_rev] at he
  rw [he]
  unfold Z
  ac_rfl

theorem d1_clock (t : Nat) : step (D1 t)=10*R t-1 := by
  let A:=W t-1
  let Y:=paddedReverse (s t) A
  let K:=A+10*Y
  have hr:=Wpred_rev t
  change Y+U t=W t at hr
  have hz:=Z_eq t
  have hs:=scalar_relations t
  have hw:0<W t:=(bounds t).2.2.2.2
  have hp:0<Z t:=Nat.pow_pos (by decide)
  have hK:K+2=9*Z t:=by unfold K A;omega
  have hC:11*C t+9=2*Z t:=by omega
  have hcgroup:Z t*C t+10*Z t*C t=Z t*(11*C t):=by
    rw [show (11:Nat)=1+10 by decide,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    ac_rfl
  have hKgroup:Z t*Z t*A+10*Z t*Z t*Y=Z t*Z t*K:=by
    unfold K;simp only [Nat.mul_add];ac_rfl
  have hh:step (D1 t)+1=R t+Z t*Z t*K+Z t*(11*C t)+(K+2):=by
    unfold step
    rw [d1_reverse]
    change D1 t+(1+10*Y+10*Z t*C t+10*Z t*Z t*Y)+1=_
    unfold D1 R
    change A+Z t*(C t+Z t*(A+Z t))+(1+10*Y+10*Z t*C t+10*Z t*Z t*Y)+1=_
    simp only [Nat.mul_add]
    calc
      _ = Z t*(Z t*Z t)+(Z t*(Z t*A)+10*Z t*Z t*Y)+
          (Z t*C t+10*Z t*C t)+(A+10*Y+2) := by
            rw [show (2:Nat)=1+1 by decide]
            ac_rfl
      _ = _ := by
        rw [show Z t*(Z t*A)=Z t*Z t*A by ac_rfl,hKgroup,hcgroup]
  have hkt:=congrArg (fun x:Nat=>Z t*Z t*x) hK
  have hct:=congrArg (fun x:Nat=>Z t*x) hC
  simp only [Nat.mul_add] at hkt hct
  have hk' : Z t*Z t*K+2*(Z t*Z t)=9*R t:=by
    rw [show Z t*Z t*(9*Z t)=9*R t by unfold R;ac_rfl,
        show Z t*Z t*2=2*(Z t*Z t) by ac_rfl] at hkt
    exact hkt
  have hc' : Z t*(11*C t)+9*Z t=2*(Z t*Z t):=by
    rw [show Z t*9=9*Z t by ac_rfl,show Z t*(2*Z t)=2*(Z t*Z t) by ac_rfl] at hct
    exact hct
  rw [hK] at hh
  omega

theorem full_intervals (t : Nat) :
    10^(p t-1)≤D0 t ∧ D0 t<R t ∧ R t≤D1 t ∧ D1 t<10*R t := by
  have h0:=(d0_full t)
  have h1:=(d1_full t)
  change 0<s t+(s t+(s t+0)) ∧ 10^(s t+(s t+(s t+0))-1)≤D0 t ∧
    D0 t<10^(s t+(s t+(s t+0))) at h0
  have hn:num [(s t,W t-1),(s t,C t),(s t,W t-1),(1,1)]=D1 t:=by simp [num,D1,Z]
  unfold Full at h1
  rw [hn] at h1
  change 0<s t+(s t+(s t+(1+0))) ∧
    10^(s t+(s t+(s t+(1+0)))-1)≤D1 t ∧ D1 t<10^(s t+(s t+(s t+(1+0)))) at h1
  rw [show s t+(s t+(s t+0))=p t by unfold p;omega,←R_eq] at h0
  rw [show s t+(s t+(s t+(1+0)))=p t+1 by unfold p;omega,
      Nat.add_sub_cancel,Nat.pow_succ,←R_eq] at h1
  exact ⟨h0.2.1,h0.2.2,h1.2.1,by rw [Nat.mul_comm];exact h1.2.2⟩

theorem n0_clock (t : Nat) : step (N0 t)=N1 t := by
  have hb:=full_intervals t
  have hp:0<p t:=by unfold p s;omega
  have hbound:D0 t<10^(p t):=by rw [←R_eq];exact hb.2.1
  have hf:=full_cons (p t) (D0 t) [(p t,D0 t)] hbound
    (full_single _ _ hp hb.1 hbound)
  have he:=actual_reverse [(p t,D0 t),(p t,D0 t)]
    (by exact ⟨hbound,hbound,trivial⟩) hf
  have hnum:num [(p t,D0 t),(p t,D0 t)]=N0 t:=by
    simp only [num,←R_eq,Nat.mul_zero,Nat.add_zero,N0,Nat.add_mul,Nat.one_mul]
    ac_rfl
  rw [hnum] at he
  simp only [backwards,scale,Nat.mul_one,Nat.zero_add,←R_eq] at he
  rw [←reverse_canonical (p t) (D0 t) hp hb.1 hbound] at he
  unfold step
  rw [he]
  unfold N0 N1
  rw [←d0_clock]
  unfold step
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
  ac_rfl

def B (t : Nat) := D1 t-R t

theorem pow_units (p : Nat) (hp:0<p) : 10^p%10=0 := by
  rw [show p=(p-1).succ by omega,Nat.pow_succ,Nat.mul_mod]
  simp

theorem D1_units (t : Nat) : D1 t%10=8 := by
  have hz:Z t%10=0:=pow_units _ (by unfold s;omega)
  have hu:=W_units t
  have hw:0<W t:=(bounds t).2.2.2.2
  have hpred:(W t-1)%10=8:=by omega
  unfold D1
  simp [Nat.add_mod,Nat.mul_mod,hz,hpred]

theorem B_bounds (t : Nat) : B t<R t ∧ B t%10=8 ∧ B t+1<R t := by
  have hf:=full_intervals t
  have hb:D1 t=R t+B t:=by unfold B;omega
  have hp:R t%10=0:=by rw [R_eq];exact pow_units _ (by unfold p s;omega)
  have hu:=D1_units t
  rw [hb,Nat.add_mod,hp,Nat.zero_add,Nat.mod_mod] at hu
  have hsmall:num [(s t,W t-1),(s t,C t),(s t,W t-1)]<10^(width [(s t,W t-1),(s t,C t),(s t,W t-1)]) := by
    apply num_lt
    have hB:=bounds t
    exact ⟨by change W t-1<Z t;omega,hB.2.2.2.1,
      by change W t-1<Z t;omega,trivial⟩
  change (W t-1)+Z t*(C t+Z t*((W t-1)+10^(s t)*0))<10^(s t+(s t+(s t+0))) at hsmall
  simp only [Nat.mul_zero,Nat.add_zero] at hsmall
  rw [show s t+(s t+s t)=p t by unfold p;omega,←R_eq] at hsmall
  have hd:D1 t=R t+((W t-1)+Z t*(C t+Z t*(W t-1))):=by
    unfold D1 R
    simp only [Nat.mul_add]
    ac_rfl
  have hlt:B t<R t:=by omega
  exact ⟨hlt,hu,by omega⟩

theorem n1_clock (t : Nat) : step (N1 t)=N2 t := by
  let b:=B t
  have hb:=B_bounds t
  change b<R t ∧ b%10=8 ∧ b+1<R t at hb
  have hD:D1 t=R t+b:=by unfold b B;have hh:=full_intervals t;omega
  have hbp:b<10^(p t):=by rw [←R_eq];exact hb.1
  have hbp1:b+1<10^(p t):=by rw [←R_eq];exact hb.2.2
  have hrevD:=actual_reverse [(p t,b),(1,1)]
    (by exact ⟨hbp,by decide,trivial⟩)
    (full_cons _ _ _ hbp (full_single _ _ (by decide) (by decide) (by decide)))
  have hnD:num [(p t,b),(1,1)]=D1 t:=by simp [num,←R_eq,hD,Nat.add_comm]
  rw [hnD] at hrevD
  simp only [backwards,scale,Nat.mul_one,Nat.pow_one,Nat.zero_add,reverse_one,Nat.reduceMod] at hrevD
  have hrev:=actual_reverse [(p t,b),(p t,b+1),(1,1)]
    (by exact ⟨hbp,hbp1,by decide,trivial⟩)
    (full_cons _ _ _ hbp
      (full_cons _ _ _ hbp1 (full_single _ _ (by decide) (by decide) (by decide))))
  have hn:num [(p t,b),(p t,b+1),(1,1)]=N1 t:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_one,←R_eq,N1,hD,Nat.mul_add,Nat.add_mul]
    ac_rfl
  rw [hn] at hrev
  simp only [backwards,scale,Nat.mul_one,Nat.pow_one,Nat.zero_add,reverse_one,Nat.reduceMod,←R_eq] at hrev
  have he:=reverse_predecessor_unit (p t-1) (b+1) (by omega)
  rw [show p t-1+1=p t by unfold p s;omega,show b+1-1=b by omega] at he
  have hh:10*10^(p t-1)=R t:=by rw [Nat.mul_comm,R_eq,←Nat.pow_succ,show (p t-1).succ=p t by unfold p s;omega]
  have he1:=congrArg (fun y:Nat=>10*y) he
  change 10*(paddedReverse (p t) b+10^(p t-1))=10*paddedReverse (p t) (b+1) at he1
  rw [Nat.mul_add,hh] at he1
  have hRprod:reverse10 (N1 t)=(R t+1)*reverse10 (D1 t):=by
    rw [hrev,hrevD]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    have hm:R t*(10*paddedReverse (p t) b)=R t*10*paddedReverse (p t) b:=by ac_rfl
    rw [hm]
    omega
  unfold step
  rw [hRprod,N1,←Nat.mul_add]
  change (R t+1)*step (D1 t)=N2 t
  rw [d1_clock,N2]

theorem n2_clock (t : Nat) : step (N2 t)=N3 t := by
  have hR : 0<R t:= by rw [R_eq];exact Nat.pow_pos (by decide)
  have hRp : 8<R t:=by
    rw [R_eq];have hle:10^1≤10^(p t):=Nat.pow_le_pow_right (by decide : 0<10) (by unfold p s;omega);omega
  have hnum:num [(p t,R t-1),(p t,8),(2,10)]=N2 t:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,←R_eq,N2,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.mul_add]
    have he:10*R t*R t≥R t:=by have ht:=Nat.mul_le_mul_right (R t) (show 1≤10*R t by omega);simpa using ht
    rw [show R t*(R t*10)=10*R t*R t by ac_rfl,show R t*(10*R t)=10*R t*R t by ac_rfl]
    omega
  have hr:=actual_reverse [(p t,R t-1),(p t,8),(2,10)]
    (by rw [Bounded,Bounded,Bounded,←R_eq];exact ⟨by omega,hRp,by decide,trivial⟩)
    (full_cons _ _ _ (by rw [←R_eq];omega)
      (full_cons _ _ _ (by rw [←R_eq];exact hRp) (full_single _ _ (by decide) (by decide) (by decide))))
  rw [hnum] at hr
  simp only [backwards,scale,Nat.mul_one,Nat.zero_add,←R_eq] at hr
  have h8:paddedReverse (p t) 8=8*10^(p t-1):=by
    have he:=reverse_high_zeros 1 (p t-1) 8 (by decide)
    rw [show 1+(p t-1)=p t by unfold p s;omega,reverse_one] at he
    simpa [Nat.mul_comm] using he
  have hr2:paddedReverse 2 10=1:=by decide
  rw [hr2,h8,show paddedReverse (p t) (R t-1)=R t-1 by rw [R_eq];exact reverse_nines _] at hr
  unfold step N3
  rw [hr,←hnum]
  simp only [num,Nat.mul_zero,Nat.add_zero,←R_eq,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.mul_add,Nat.reducePow]
  have h10:10^(p t-1)*10=R t:=by rw [←Nat.pow_succ,R_eq,show (p t-1).succ=p t by unfold p s;omega]
  rw [show 100*(8*10^(p t-1))=80*R t by rw [←h10];omega]
  rw [show R t*(R t*10)=10*R t*R t by ac_rfl,show 11*R t*(10*R t)=110*R t*R t by ac_rfl]
  rw [show R t*100*R t=100*R t*R t by ac_rfl,show R t*100=100*R t by ac_rfl]
  have he:10*R t*R t+100*R t*R t=110*R t*R t:=by
    rw [←Nat.add_mul,←Nat.add_mul]
  have hle:100*R t≤100*R t*R t:=by
    simpa using Nat.mul_le_mul_left (100*R t) (show 1≤R t by omega)
  have hpos:11*R t≤110*R t*R t:=by
    have he:=Nat.mul_le_mul_left (R t) (show 11≤110*R t by omega)
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he
  omega


theorem M_large (t : Nat) (ht:0<t) : 18<M t := by
  have hs:3≤s t:=by unfold s;omega
  have hp:10^3≤Z t:=Nat.pow_le_pow_right (by decide : 0<10) hs
  unfold M
  omega

theorem Z_mod (t : Nat) (ht:0<t) : Z t%M t=1 := by
  have hh:=M_large t ht
  have he:Z t=M t+1:=by unfold M;have hp:0<Z t:=Nat.pow_pos (by decide);omega
  rw [he,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem d0_dvd (t : Nat) (ht:0<t) : M t∣D0 t := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have hsum:W t+Vc t=M t:=(scalar_relations t).1
  have he:=congrArg (fun x:Nat=>x%M t) hsum
  change (W t+Vc t)%M t=M t%M t at he
  rw [Nat.add_mod,Nat.mod_self] at he
  unfold D0
  simpa [Nat.add_mod,Nat.mul_mod,Z_mod t ht,Nat.add_comm] using he

theorem d1_dvd (t : Nat) (ht:0<t) : M t∣D1 t := by
  rw [←d0_clock]
  unfold step
  apply Nat.dvd_add (d0_dvd t ht)
  rw [d0_reverse]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have hsum:W t+Vc t=M t:=(scalar_relations t).1
  have he:=congrArg (fun x:Nat=>x%M t) hsum
  change (W t+Vc t)%M t=M t%M t at he
  rw [Nat.add_mod,Nat.mod_self] at he
  simpa [Nat.add_mod,Nat.mul_mod,Z_mod t ht] using he

theorem plus_factor (t : Nat) : R t+1=(Z t+1)*(Z t*Z t-Z t+1) := by
  have hz:0<Z t:=Nat.pow_pos (by decide)
  have hzle:Z t≤Z t*Z t:=by have hh:=Nat.mul_le_mul_left (Z t) (show 1≤Z t by omega);simpa using hh
  rw [show Z t*Z t-Z t+1=Z t*Z t+1-Z t by omega,Nat.mul_sub_left_distrib]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  rw [show Z t*(Z t*Z t)=R t by rfl]
  have hle:Z t*Z t+Z t≤R t+Z t*Z t+Z t+1:=by omega
  omega

theorem minus_factor (t : Nat) : Z t*Z t-1=M t*(Z t+1) := by
  have hz:0<Z t:=Nat.pow_pos (by decide)
  unfold M
  rw [Nat.mul_add,Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_one]
  have hh:Z t≤Z t*Z t:=by have hh:=Nat.mul_le_mul_left (Z t) (show 1≤Z t by omega);simpa using hh
  omega

theorem old_ranks (t : Nat) (ht:0<t) :
    (Z t*Z t-1)∣N0 t ∧ (Z t*Z t-1)∣N1 t := by
  obtain ⟨a,ha⟩:=d0_dvd t ht
  obtain ⟨b,hb⟩:=d1_dvd t ht
  constructor
  · refine ⟨(Z t*Z t-Z t+1)*a,?_⟩
    rw [N0,ha,plus_factor,minus_factor]
    ac_rfl
  · refine ⟨(Z t*Z t-Z t+1)*b,?_⟩
    rw [N1,hb,plus_factor,minus_factor]
    ac_rfl

theorem rank_release (t : Nat) (ht:0<t) :
    (10*R t-1)∣N2 t ∧ ¬M t∣N2 t := by
  constructor
  · exact ⟨R t+1,by unfold N2;ac_rfl⟩
  · have hz:=Z_mod t ht
    have hr:R t%M t=1:=by
      have hh:=M_large t ht
      unfold R
      simp [Nat.mul_mod,hz,show 1%M t=1 by exact Nat.mod_eq_of_lt (by omega)]
    have hM:M t<R t:=by
      unfold M R
      have hp:0<Z t:=Nat.pow_pos (by decide)
      have hle:Z t≤Z t*(Z t*Z t):=by
        have h1:1≤Z t*Z t:=Nat.mul_pos (by omega) (by omega)
        have hs:=Nat.mul_le_mul_left (Z t) h1
        simpa using hs
      omega
    have hm1:(R t+1)%M t=2:=by
      have hh:=M_large t ht
      rw [Nat.add_mod,hr,Nat.mod_eq_of_lt (show 1<M t by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hm2:(10*R t-1)%M t=9:=by
      have hh:=M_large t ht
      have he:R t=M t*(R t/M t)+1:=by have h:=Nat.mod_add_div (R t) (M t);rw [hr] at h;omega
      have hh1:=congrArg (fun n:Nat=>10*n) he
      change 10*R t=10*(M t*(R t/M t)+1) at hh1
      rw [Nat.mul_add,show 10*(M t*(R t/M t))=M t*(10*(R t/M t)) by ac_rfl] at hh1
      have hN:10*R t-1=M t*(10*(R t/M t))+9:=by omega
      rw [hN,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    intro hd
    have hD:=Nat.dvd_iff_mod_eq_zero.mp hd
    unfold N2 at hD
    rw [Nat.mul_mod,hm1,hm2] at hD
    have hh:=M_large t ht
    have hrem: (2*9)%M t=18:=Nat.mod_eq_of_lt (by omega)
    rw [hrem] at hD
    contradiction

theorem n0_safe (t : Nat) (ht:0<t) : ¬Palindrome (N0 t) := by
  intro he
  unfold Palindrome at he
  have hclock:=n0_clock t
  unfold step at hclock
  rw [he,N0,N1,←Nat.mul_add] at hclock
  have hh: D0 t+D0 t=D1 t:=Nat.mul_left_cancel (by omega : 0<R t+1) hclock
  have hD:=d0_clock t
  unfold step at hD
  have hrev:reverse10 (D0 t)=D0 t:=by omega
  rw [d0_reverse] at hrev
  have hB:=bounds t
  have h1:(D0 t)%Z t=M t:=by
    have hs: M t<Z t:=by unfold M;have hp:0<Z t:=Nat.pow_pos (by decide);omega
    unfold D0
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hs]
  have h2:(W t+Z t*(Vc t+Z t*M t))%Z t=W t:=by
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hB.2.1]
  rw [←hrev,h2] at h1
  have hs:=scalar_relations t
  have hU:100≤U t:=by
    unfold U;have hle:100^1≤100^t:=Nat.pow_le_pow_right (by decide : 0<100) (by omega);exact hle
  have hG:=U_power t
  unfold Vc at hs
  omega

theorem n_units (t : Nat) :
    N1 t%10=8 ∧ N2 t%10=9 ∧ N3 t%10=0 := by
  have hr:R t%10=0:=by rw [R_eq];exact pow_units _ (by unfold p s;omega)
  have hd:=D1_units t
  have hM:(10*R t-1)%10=9:=by
    have hp:0<R t:=by rw [R_eq];exact Nat.pow_pos (by decide)
    omega
  unfold N1 N2 N3
  simp [Nat.add_mod,Nat.mul_mod,hr,hd,hM]

theorem n1_safe (t : Nat) : ¬Palindrome (N1 t) := by
  intro he;unfold Palindrome at he
  have h:=n1_clock t;unfold step at h;rw [he] at h
  have hh:=congrArg (fun x:Nat=>x%10) h
  have hs:=n_units t
  simp [Nat.add_mod,hs.1,hs.2.1] at hh

theorem n2_safe (t : Nat) : ¬Palindrome (N2 t) := by
  intro he;unfold Palindrome at he
  have h:=n2_clock t;unfold step at h;rw [he] at h
  have hh:=congrArg (fun x:Nat=>x%10) h
  have hs:=n_units t
  simp [Nat.add_mod,hs.2.1,hs.2.2] at hh

theorem n3_bounds (t : Nat) :
    100*R t*R t≤N3 t ∧ N3 t<200*R t*R t := by
  have hp:2≤R t:=by rw [R_eq];have he:10^1≤10^(p t):=Nat.pow_le_pow_right (by decide : 0<10) (by unfold p s;omega);omega
  unfold N3
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have he:11*R t*(10*R t)=110*R t*R t:=by ac_rfl
  rw [he]
  have h1:11*R t≤10*R t*R t:=by
    have hh:=Nat.mul_le_mul_left (R t) (show 11≤10*R t by omega)
    rw [show R t*(10*R t)=10*R t*R t by ac_rfl,Nat.mul_comm (R t) 11] at hh
    exact hh
  rw [show 100*R t*R t=100*(R t*R t) by ac_rfl,show 200*R t*R t=200*(R t*R t) by ac_rfl]
  rw [show 110*R t*R t=110*(R t*R t) by ac_rfl]
  rw [show 10*R t*R t=10*(R t*R t) by ac_rfl] at h1
  have hp':0<R t*R t:=Nat.mul_pos (by omega) (by omega)
  omega

theorem n3_safe (t : Nat) : ¬Palindrome (N3 t) := by
  let k:=2*p t+2
  let T:=10^k
  have hT : T=100*R t*R t:=by
    unfold T k
    rw [R_eq,show 2*p t+2=2+(p t+p t) by omega,Nat.pow_add,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have hb:=n3_bounds t
  have h1:T≤N3 t:=by rw [hT];exact hb.1
  have h2:N3 t<2*T:=by rw [hT];simpa only [←Nat.mul_assoc,Nat.reduceMul] using hb.2
  have hnum:N3 t=(N3 t-T)+10^k*1:=by change _=N3 t-T+T*1;omega
  have hhi:N3 t<10^(k+1):=by rw [Nat.pow_succ];change N3 t<T*10;omega
  have hr:=reverse_canonical (k+1) (N3 t) (by omega) (by simpa [T] using h1) hhi
  rw [hnum,reverse_blocks k 1 (N3 t-T) 1 (by change _<T;omega) (by decide),
      reverse_one] at hr
  rw [←hnum] at hr
  intro he;unfold Palindrome at he
  rw [he] at hr
  have hm:=congrArg (fun x:Nat=>x%10) hr
  simp [Nat.add_mod,Nat.mul_mod,(n_units t).2.2] at hm

theorem rank_release_safe (t : Nat) (ht:0<t) :
    step (N0 t)=N1 t ∧ step (N1 t)=N2 t ∧ step (N2 t)=N3 t ∧
      ¬Palindrome (N0 t) ∧ ¬Palindrome (N1 t) ∧ ¬Palindrome (N2 t) ∧ ¬Palindrome (N3 t)
        ∧ (Z t*Z t-1)∣N0 t ∧ (Z t*Z t-1)∣N1 t ∧ (10*R t-1)∣N2 t ∧ ¬M t∣N2 t :=
  ⟨n0_clock t,n1_clock t,n2_clock t,n0_safe t ht,n1_safe t,n2_safe t,n3_safe t,
    (old_ranks t ht).1,(old_ranks t ht).2,(rank_release t ht).1,(rank_release t ht).2⟩

theorem true_widths (t : Nat) :
    decimalLength (N0 t)=2*p t ∧ decimalLength (N1 t)=2*p t+1 ∧
      decimalLength (N2 t)=2*p t+2 ∧ decimalLength (N3 t)=2*p t+3 := by
  have h:=full_intervals t
  have hp:0<p t:=by unfold p s;omega
  have hD:D0 t<10^(p t):=by rw [←R_eq];exact h.2.1
  have f0:=full_cons _ _ _ hD (full_single _ _ hp h.1 hD)
  have hn0:num [(p t,D0 t),(p t,D0 t)]=N0 t:=by
    simp only [num,←R_eq,Nat.mul_zero,Nat.add_zero,N0,Nat.add_mul,Nat.one_mul];ac_rfl
  have hb:=B_bounds t
  have hb0:B t<10^(p t):=by rw [←R_eq];exact hb.1
  have hb1:B t+1<10^(p t):=by rw [←R_eq];exact hb.2.2
  have hD1:D1 t=R t+B t:=by unfold B;omega
  have f1:=full_cons _ _ _ hb0 (full_cons _ _ _ hb1
    (full_single 1 1 (by decide) (by decide) (by decide)))
  have hn1:num [(p t,B t),(p t,B t+1),(1,1)]=N1 t:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_one,←R_eq,N1,hD1,Nat.mul_add,Nat.add_mul];ac_rfl
  have hRp:8<R t:=by
    rw [R_eq];have hle:10^1≤10^(p t):=Nat.pow_le_pow_right (by decide : 0<10) hp;omega
  have f2:=full_cons (p t) (R t-1) _ (by rw [←R_eq];omega)
    (full_cons (p t) 8 _ (by rw [←R_eq];exact hRp)
      (full_single 2 10 (by decide) (by decide) (by decide)))
  have hn2:num [(p t,R t-1),(p t,8),(2,10)]=N2 t:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,←R_eq,N2,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.mul_add]
    have he:10*R t*R t≥R t:=by have ht:=Nat.mul_le_mul_right (R t) (show 1≤10*R t by omega);simpa using ht
    rw [show R t*(R t*10)=10*R t*R t by ac_rfl,show R t*(10*R t)=10*R t*R t by ac_rfl]
    omega
  have wf (xs : List Block) (hf:Full xs) : decimalLength (num xs)=width xs :=
    Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  have w0:=wf [(p t,D0 t),(p t,D0 t)] f0
  have w1:=wf [(p t,B t),(p t,B t+1),(1,1)] f1
  have w2:=wf [(p t,R t-1),(p t,8),(2,10)] f2
  rw [hn0] at w0
  rw [hn1] at w1
  rw [hn2] at w2
  simp only [width] at w0 w1 w2
  refine ⟨by omega,by omega,by omega,?_⟩
  have h3:=n3_bounds t
  have hp2:10^(2*p t+2)=100*R t*R t:=by
    rw [R_eq,show 2*p t+2=2+(p t+p t) by omega,Nat.pow_add,Nat.pow_add]
    simp only [Nat.reducePow];ac_rfl
  apply Fusion196.PalHighTailAlias.width_from_bounds _ _ (by omega)
  · rw [show 2*p t+3-1=2*p t+2 by omega,hp2];exact h3.1
  · rw [show 2*p t+3=(2*p t+2)+1 by omega,Nat.pow_succ,hp2]
    rw [show 100*R t*R t*10=1000*(R t*R t) by ac_rfl]
    rw [show 200*R t*R t=200*(R t*R t) by ac_rfl] at h3
    omega

#print axioms true_widths
#print axioms d0_clock
#print axioms d1_clock
#print axioms n0_clock
#print axioms n1_clock
#print axioms n2_clock
#print axioms old_ranks
#print axioms rank_release
#print axioms rank_release_safe

end Fusion196.NonlinearAntiRankRelease
