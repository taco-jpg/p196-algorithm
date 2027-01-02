import NegativeDerivativeRegulator
import DerivativePhysicalBounds
import DerivativeMaskGeometry
import P196.Foundations.SafeComponent

namespace Fusion196.NegativeMaskedPal1
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Run Good length Phi mask)
open Fusion196.DerivativeNumericAdapter (rank bits9 connected_of_same_next)
open Fusion196.DerivativePhysicalBounds (pal_cap_phi)
open Fusion196.DerivativeMaskGeometry (highGap highRun highest_pair_bound)
open Fusion196.NegativeDerivativeOracle
open Fusion196.NegativeDerivativeRegulator (step_pal_mask Phi_append)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h

def AS (a:Nat):=2011*10^(a-4)
def AL (a:Nat):=1101*10^(a-3)
def AO (a:Nat):=1111*10^(a-3)

theorem cap_pair (a:Nat) (ha:5≤a) :
    AS a+Phi a 1091=AO a ∧ 1091+Phi a (AS a)=10989 ∧
    AL a+Phi (a+1) 1000=AO a ∧ 1000+Phi (a+1) (AL a)=10989 := by
  have hp1:Phi a (AS a)=9898:=by
    unfold AS
    have he:Phi (4+(a-4)) (2011*10^(a-4))=Phi 4 2011:=Phi_append 4 (a-4) 2011 (by decide) (by decide)
    rw [show 4+(a-4)=a by omega] at he
    rw [he]
    decide +kernel
  have hp2:Phi (a+1) (AL a)=9989:=by
    unfold AL
    have he:Phi (4+(a-3)) (1101*10^(a-3))=Phi 4 1101:=Phi_append 4 (a-3) 1101 (by decide) (by decide)
    rw [show 4+(a-3)=a+1 by omega] at he
    rw [he]
    decide +kernel
  have hrev:=reverse_high_zeros 4 (a-4) (1091-1) (by decide)
  rw [show 4+(a-4)=a by omega,show paddedReverse 4 (1091-1)=901 by decide +kernel] at hrev
  have hp3:Phi a 1091=9099*10^(a-4):=by
    unfold Phi
    rw [hrev,show 10^a=10000*10^(a-4) by rw [show (10000:Nat)=10^4 by decide,←Nat.pow_add,show 4+(a-4)=a by omega]]
    have h:=congrArg (fun t=>10^(a-4)*t) (show (9099:Nat)+901=10000 by decide)
    simp only [Nat.mul_add] at h
    rw [Nat.mul_comm (10^(a-4)) 10000,Nat.mul_comm (10^(a-4)) 9099] at h
    omega
  have hrev2:=reverse_high_zeros 3 (a-2) (1000-1) (by decide)
  rw [show 3+(a-2)=a+1 by omega,show paddedReverse 3 (1000-1)=999 by decide +kernel] at hrev2
  have hp4:Phi (a+1) 1000=10*10^(a-3):=by
    unfold Phi
    rw [hrev2,show 10^(a+1)=10000*10^(a-3) by rw [show (10000:Nat)=10^4 by decide,←Nat.pow_add,show 4+(a-3)=a+1 by omega],
      show 10^(a-2)=10*(10^(a-3)) by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-3)=a-2 by omega]]
    have h:10*10^(a-3)*999=9990*10^(a-3):=by rw [show (9990:Nat)=10*999 by decide];ac_rfl
    rw [h]
    omega
  rw [hp1,hp2,hp3,hp4]
  have hp5:10^(a-3)=10*10^(a-4):=by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-4)=a-3 by omega]
  unfold AS AL AO
  rw [hp5]
  omega

theorem shifted_pal (M Z s : Nat) (_hM:0<M) (hZ:Z<10^(M-1))
    (hpal:paddedReverse (M-1) Z=Z) :
    paddedReverse (M-1+2*s) (10^s*Z)=10^s*Z := by
  have h1:=reverse_high_zeros (M-1) s Z hZ
  have h2:=reverse_low_zeros s (M-1+s) Z (Nat.lt_of_lt_of_le hZ (pow_le _ _ (by omega)))
  rw [h1,hpal,show s+(M-1+s)=M-1+2*s by omega] at h2
  exact h2

/-- Literal pal quotient word: 100, the complemented shifted mask,
001. The digit complement and all padded widths are physical. -/
def palWord (L W:Nat) : List Block := [(3,1),(L,W),(3,100)]

theorem pal_word (L W:Nat) (hW:W<10^L) (hp:paddedReverse L W=W) :
    Palindrome (num (palWord L W)) := by
  have hb:Bounded (palWord L W):=⟨by decide,hW,by decide,True.intro⟩
  have hf:Full (palWord L W):=full_cons 3 1 _ (by decide)
    (full_cons L W _ hW (full_single 3 100 (by decide) (by decide) (by decide)))
  unfold Palindrome
  rw [actual_reverse _ hb hf]
  simp only [palWord,backwards,num,scale,hp,show paddedReverse 3 1=100 by decide +kernel,
    show paddedReverse 3 100=1 by decide +kernel,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  ac_rfl

theorem pal_word_step (L W:Nat) (hW:W<10^L) (hp:paddedReverse L W=W) :
    step (10*num (palWord L W))=11*num (palWord L W) := by
  let w:=(1,0)::palWord L W
  have he:num w=10*num (palWord L W):=by simp [w,num]
  have hb:Bounded w:=⟨by decide,by decide,hW,by decide,True.intro⟩
  have hf:Full w:=full_cons 1 0 _ (by decide) (full_cons 3 1 _ (by decide)
    (full_cons L W _ hW (full_single 3 100 (by decide) (by decide) (by decide))))
  have hr:=actual_reverse w hb hf
  rw [he] at hr
  change reverse10 (10*num (palWord L W))=backwards (palWord L W)+scale (palWord L W)*paddedReverse 1 0 at hr
  rw [reverse_zero,Nat.mul_zero,Nat.add_zero] at hr
  have hbp:Bounded (palWord L W):=⟨by decide,hW,by decide,True.intro⟩
  have hfp:Full (palWord L W):=full_cons 3 1 _ (by decide)
    (full_cons L W _ hW (full_single 3 100 (by decide) (by decide) (by decide)))
  rw [←actual_reverse _ hbp hfp] at hr
  have hh:=pal_word L W hW hp
  unfold Palindrome at hh
  rw [hh] at hr
  unfold step;rw [hr];omega


private theorem cap_bounds (a:Nat) (ha:5≤a) :
    10^(a-1)≤AS a-1 ∧ AS a<10^a ∧ (1091:Nat)<10^a ∧
    10^a≤AL a-1 ∧ AL a<10^(a+1) ∧ (1000:Nat)<10^(a+1) := by
  let T:=10^(a-4)
  have ht:10≤T:=by unfold T;exact pow_le 1 _ (by omega)
  have h1:10^(a-3)=10*T:=by unfold T;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-4)=a-3 by omega]
  have h2:10^(a-1)=1000*T:=by unfold T;rw [show (1000:Nat)=10^3 by decide,←Nat.pow_add,show 3+(a-4)=a-1 by omega]
  have h3:10^a=10000*T:=by unfold T;rw [show (10000:Nat)=10^4 by decide,←Nat.pow_add,show 4+(a-4)=a by omega]
  have h4:10^(a+1)=100000*T:=by unfold T;rw [show (100000:Nat)=10^5 by decide,←Nat.pow_add,show 5+(a-4)=a+1 by omega]
  unfold AS AL
  change 10^(a-1)≤2011*T-1 ∧ 2011*T<10^a ∧ 1091<10^a ∧
    10^a≤1101*10^(a-3)-1 ∧ 1101*10^(a-3)<10^(a+1) ∧ 1000<10^(a+1)
  rw [h1,h2,h3,h4]
  omega

private theorem nonpal_head111_tail011 (k n : Nat) (hk:1≤k)
    (hl:111*10^k≤n) (hu:n<112*10^k) (hmod:n%1000=11) : ¬Palindrome n := by
  let q:=n/1000
  have hn:1000*q+11=n:=by
    have hm:=Nat.mod_add_div n 1000
    rw [hmod] at hm
    unfold q;omega
  have hp:10^k=10^(k-1)*10:=by
    calc
      _=10^(k-1+1):=by congr 1 <;> omega
      _=_:=by rw [Nat.pow_succ]
  have hqlo:10^(k-1)≤q:=by rw [hp] at hl;have h:=pow_pos (k-1);omega
  have hqhi:q<10^k:=by omega
  have hb:Bounded [(3,11),(k,q)]:=⟨by decide,hqhi,True.intro⟩
  have hf:Full [(3,11),(k,q)]:=full_cons 3 11 _ (by decide)
    (full_single k q (by omega) hqlo hqhi)
  have he:num [(3,11),(k,q)]=n:=by
    change 11+10^3*(q+10^k*0)=n
    simp only [Nat.mul_zero,Nat.add_zero];omega
  have hR:=actual_reverse _ hb hf
  rw [he] at hR
  simp only [backwards,scale,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.pow_zero] at hR
  change reverse10 n=paddedReverse k q+10^k*paddedReverse 3 11 at hR
  rw [show paddedReverse 3 11=110 by decide +kernel] at hR
  have hlt:=paddedReverse_lt k q
  intro hp'
  unfold Palindrome at hp'
  rw [hp'] at hR
  omega


private theorem pair_actual (k V j h g : Nat) (rs : List Run)
    (hk:2≤k) (hVlo:10≤V) (hVhi:V<100) (hVU:V%10≠0)
    (hVp:paddedReverse 2 V=V)
    (hj:2*k+2≤j) (hGood:Good (k+2) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    let a:=2*k+1
    let M:=rank j h g rs
    let Z:=bits9 j h g rs
    let nS:=NN a (AS a) 1091 (V*10^k) j h g rs
    let nL:=NN (a+1) (AL a) 1000 (90*10^k) j h g rs
    let y:=AO a*10^M-10989-110*10^k*Z
    step nS=y ∧ step nL=y ∧ ¬Palindrome nS ∧ ¬Palindrome nL ∧
    10^(M+a-1)≤nS ∧ nS<10^(M+a) ∧
    10^(M+a)≤nL ∧ nL<10^(M+a+1) ∧
    Z<10^(M-1) ∧ 110*10^k*Z<10^(M-1) ∧ y+10989+110*10^k*Z=AO a*10^M ∧ 6≤M := by
  let a:=2*k+1
  let c:=k+2
  let M:=rank j h g rs
  let L:=length ((h,g)::rs)
  let Z:=bits9 j h g rs
  let Cs:=V*10^k
  let Cl:=90*10^k
  let F:=110*10^k
  let nS:=NN a (AS a) 1091 Cs j h g rs
  let nL:=NN (a+1) (AL a) 1000 Cl j h g rs
  let y:=AO a*10^M-10989-F*Z
  have ha:5≤a:=by unfold a;omega
  obtain ⟨haS,hAhi,hBshi,haL,hALhi,hBlhi⟩:=cap_bounds a ha
  obtain ⟨hAcs,hBcs,hAcl,hBcl⟩:=cap_pair a ha
  have hCs:0<Cs:=Nat.mul_pos (by omega) (pow_pos _)
  have hCl:0<Cl:=Nat.mul_pos (by decide) (pow_pos _)
  have hCshi:Cs<10^c:=by unfold Cs c;rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm (10^k) 100];exact Nat.mul_lt_mul_of_pos_right hVhi (pow_pos _)
  have hClhi:Cl<10^c:=by unfold Cl c;rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm (10^k) 100];exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos _)
  have hPhiCs:Phi c Cs=Phi 2 V:=by unfold c Cs;rw [show k+2=2+k by omega,Phi_append 2 k V (by omega) hVhi]
  have hPhiCl:Phi c Cl=2:=by unfold c Cl;rw [show k+2=2+k by omega,Phi_append 2 k 90 (by decide) (by decide)];decide +kernel
  have hVc:V+Phi 2 V=110:=pal_cap_phi 2 V (by decide) hVhi hVU hVp
  have hF1:Cs+10^(a+1-c)*Phi c Cs=F:=by
    unfold Cs F;rw [show a+1-c=k by unfold a c;omega,hPhiCs,show 10^k*Phi 2 V=Phi 2 V*10^k by ac_rfl,←Nat.add_mul,hVc]
  have hF2:Cl+10^(a+1+1-c)*Phi c Cl=F:=by
    unfold Cl F;rw [show a+1+1-c=k+1 by unfold a c;omega,hPhiCl,Nat.pow_succ]
    rw [show 10^k*10*2=20*10^k by rw [show (20:Nat)=10*2 by decide];ac_rfl,←Nat.add_mul]
  obtain ⟨_,hmaskhi,hL⟩:=highest_pair_bound h g rs
  rw [hTop] at hmaskhi hL
  change mask ((h,g)::rs)<10^(L-(j+1)) at hmaskhi
  have hL0:j+1≤L:=by change j+1+highRun ((h,g)::rs)≤L at hL;omega
  have hZinner:Z<10^(M-1-j):=by
    have he:=Nat.mul_lt_mul_of_pos_left hmaskhi (pow_pos j)
    rw [←Nat.pow_add,show j+(L-(j+1))=M-1-j by unfold M rank L;omega] at he
    exact he
  have hZ:Z<10^(M-1):=Nat.lt_of_lt_of_le hZinner (pow_le _ _ (by omega))
  have hFhi:F<10^(a+1):=by
    unfold F
    have hp:1000≤10^(k+2):=pow_le 3 _ (by omega)
    have hp2:10^(a+1)=10^k*10^(k+2):=by unfold a;rw [←Nat.pow_add];congr 1;omega
    rw [hp2,Nat.mul_comm (10^k) (10^(k+2))]
    exact Nat.mul_lt_mul_of_pos_right (show 110<10^(k+2) by omega) (pow_pos k)
  have hMF:10^(a+1)*10^(M-1-j)≤10^(M-1):=by
    rw [←Nat.pow_add];apply pow_le;unfold M rank L a at *;omega
  have hFZ:F*Z<10^(M-1):=Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le hFhi (Nat.le_of_lt hZinner) (pow_pos _)) hMF
  have hCsF:Cs≤F:=by unfold Cs F;exact Nat.mul_le_mul_right (10^k) (by omega)
  have hClF:Cl≤F:=by unfold Cl F;exact Nat.mul_le_mul_right (10^k) (by omega)
  have hCsZ:Cs*Z<10^(M-1):=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Z hCsF) hFZ
  have hClZ:Cl*Z<10^(M-1):=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Z hClF) hFZ
  have hMlo:6≤M:=by unfold M rank;omega
  have hPbound:100000≤10^(M-1):=pow_le 5 _ (by omega)
  have hMP:10^M=10^(M-1)*10:=by
    calc
      _=10^(M-1+1):=by congr 1 <;> omega
      _=_:=by rw [Nat.pow_succ]
  have hY:10989+F*Z<10^M:=by rw [hMP];omega
  have hS:1091+Cs*Z<10^M:=by rw [hMP];omega
  have hL':1000+Cl*Z<10^M:=by rw [hMP];omega
  have hAOpos:0<AO a:=by unfold AO;have h:=pow_pos (a-3);omega
  have hYprod:10^M≤AO a*10^M:=by
    have he:=Nat.mul_le_mul_right (10^M) (show 1≤AO a by omega)
    simpa only [Nat.one_mul] using he
  have hy:y+10989+F*Z=AO a*10^M:=by unfold y;omega
  have hStepS:=step_pal_mask a (AS a) a 1091 c Cs j h g (by unfold a;omega)
    haS hAhi (by decide) hBshi (by omega) (by omega) hCs hCshi (by unfold c a;omega) rs hGood hZ hpal
  have hStepL:=step_pal_mask (a+1) (AL a) (a+1) 1000 c Cl j h g (by omega)
    haL hALhi (by decide) hBlhi (by omega) (by omega) hCl hClhi (by unfold c a;omega) rs hGood hZ hpal
  change step nS+(1091+Phi a (AS a))+(Cs+10^(a+1-c)*Phi c Cs)*Z=
    (AS a+10^(a-a)*Phi a 1091)*10^M at hStepS
  change step nL+(1000+Phi (a+1) (AL a))+(Cl+10^(a+1+1-c)*Phi c Cl)*Z=
    (AL a+10^((a+1)-(a+1))*Phi (a+1) 1000)*10^M at hStepL
  simp only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at hStepS hStepL
  rw [hAcs,hBcs,hF1] at hStepS
  rw [hAcl,hBcl,hF2] at hStepL
  have eS:step nS=y:=by omega
  have eL:step nL=y:=by omega
  have hnS:=whole_num a (AS a) a 1091 c Cs j h g (by unfold AS;have hp:=pow_pos (a-4);omega)
    (by decide) hBshi (by omega) hCs hCshi rs hGood
  have hnL:=whole_num (a+1) (AL a) (a+1) 1000 c Cl j h g (by unfold AL;have hp:=pow_pos (a-3);omega)
    (by decide) hBlhi (by omega) hCl hClhi rs hGood
  change nS+1091+Cs*Z=AS a*10^M at hnS
  change nL+1000+Cl*Z=AL a*10^M at hnL
  have hpow:10^(a-3)=10*10^(a-4):=by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-4)=a-3 by omega]
  have hT:0<10^(a-4):=pow_pos _
  have hSY:2*nS<y:=by
    have hcap:2*AS a+1≤AO a:=by unfold AS AO;rw [hpow];omega
    have hm:=Nat.mul_le_mul_right (10^M) hcap
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hm
    omega
  have hYL:y<2*nL:=by
    have hcap:AO a+2≤2*AL a:=by unfold AL AO;have hp:=pow_pos (a-3);omega
    have hm:=Nat.mul_le_mul_right (10^M) hcap
    simp only [Nat.add_mul,Nat.mul_assoc] at hm
    omega
  have sS:¬Palindrome nS:=by intro hp;unfold Palindrome at hp;unfold step at eS;rw [hp] at eS;omega
  have sL:¬Palindrome nL:=by intro hp;unfold Palindrome at hp;unfold step at eL;rw [hp] at eL;omega
  have wS:10^(M+a-1)≤nS ∧ nS<10^(M+a):=by
    have hw:width (negWhole a (AS a) 1091 Cs j h g rs)=M+a:=by rw [whole_width];unfold M rank;omega
    have hf:=(whole_good a (AS a) a 1091 c Cs j h g (by omega) haS hAhi (by decide) hBshi
      (by omega) hCs hCshi rs hGood).2.2
    rw [hw] at hf;exact hf
  have wL:10^(M+a)≤nL ∧ nL<10^(M+a+1):=by
    have hw:width (negWhole (a+1) (AL a) 1000 Cl j h g rs)=M+a+1:=by rw [whole_width];unfold M rank;omega
    have hf:=(whole_good (a+1) (AL a) (a+1) 1000 c Cl j h g (by omega) haL hALhi (by decide) hBlhi
      (by omega) hCl hClhi rs hGood).2.2
    rw [hw,show M+a+1-1=M+a by omega] at hf;exact hf
  exact ⟨eS,eL,sS,sL,wS.1,wS.2,wL.1,wL.2,hZ,hFZ,hy,hMlo⟩

private theorem quotient_actual (k M Z : Nat) (hk:2≤k) (hMlo:6≤M)
    (hZ:Z<10^(M-1)) (hpal:paddedReverse (M-1) Z=Z) :
    let a:=2*k+1
    let F:=110*10^k
    let y:=AO a*10^M-10989-F*Z
    let J:=M+a-6
    let W:=10^J-1-10^(k-2)*Z
    let P:=num (palWord J W)
    (y+10989+F*Z=AO a*10^M) →
    step (10*P)=y ∧ Palindrome P ∧ ¬Palindrome (10*P) ∧
    10^(M+a-1)≤P ∧ P<10^(M+a) := by
  let a:=2*k+1
  let F:=110*10^k
  let y:=AO a*10^M-10989-F*Z
  let J:=M+a-6
  let W:=10^J-1-10^(k-2)*Z
  let P:=num (palWord J W)
  change (y+10989+F*Z=AO a*10^M) → step (10*P)=y ∧ Palindrome P ∧ ¬Palindrome (10*P) ∧ 10^(M+a-1)≤P ∧ P<10^(M+a)
  intro hy
  have hJ:J=M-1+2*(k-2):=by unfold J a;omega
  have hShift:10^(k-2)*Z<10^J:=by
    rw [hJ,show M-1+2*(k-2)=(k-2)+(M-1+(k-2)) by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hZ (pow_le _ _ (by omega))) (pow_pos _)
  have hW:W<10^J:=by unfold W;have hp:=pow_pos J;omega
  have hPalZ:paddedReverse J (10^(k-2)*Z)=10^(k-2)*Z:=by
    rw [hJ];exact shifted_pal M Z (k-2) (by omega) hZ hpal
  have hPalW:paddedReverse J W=W:=by
    have he:=reverse_complement J (10^(k-2)*Z) hShift
    rw [hPalZ] at he
    change paddedReverse J W+10^(k-2)*Z+1=10^J at he
    unfold W at *
    omega
  have pPal:Palindrome P:=pal_word J W hW hPalW
  have pstep:step (10*P)=11*P:=pal_word_step J W hW hPalW
  have pnum:P+999+10^(k+1)*Z=101*10^(M+a-3):=by
    have he:P=1+1000*W+100000*10^J:=by
      unfold P palWord
      simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
      rw [show (10:Nat)^3=1000 by decide,show (100000:Nat)=1000*100 by decide]
      ac_rfl
    have hw:W+1+10^(k-2)*Z=10^J:=by unfold W;omega
    have hm:=congrArg (fun t=>1000*t) hw
    simp only [Nat.mul_add,Nat.mul_one] at hm
    rw [show 1000*(10^(k-2)*Z)=10^(k+1)*Z by
      rw [←Nat.mul_assoc,show (1000:Nat)=10^3 by decide,←Nat.pow_add,show 3+(k-2)=k+1 by omega]] at hm
    have hp:101*10^(M+a-3)=101000*10^J:=by
      unfold J
      rw [show M+a-3=3+(M+a-6) by omega,Nat.pow_add,←Nat.mul_assoc,show (101:Nat)*10^3=101000 by decide]
    rw [hp,he]
    omega
  have eP:step (10*P)=y:=by
    have hm:=congrArg (fun t=>11*t) pnum
    simp only [Nat.mul_add] at hm
    rw [show 11*(10^(k+1)*Z)=F*Z by unfold F;rw [Nat.pow_succ,show (110:Nat)=10*11 by decide];ac_rfl,
      show 11*(101*10^(M+a-3))=AO a*10^M by unfold AO;rw [show M+a-3=M+(a-3) by omega,Nat.pow_add,show (1111:Nat)=11*101 by decide];ac_rfl] at hm
    rw [pstep];omega
  have pf:Full (palWord J W):=full_cons 3 1 _ (by decide)
    (full_cons J W _ hW (full_single 3 100 (by decide) (by decide) (by decide)))
  have pwidth:width (palWord J W)=M+a:=by unfold palWord J;simp [width];omega
  have wP:10^(M+a-1)≤P ∧ P<10^(M+a):=by
    have hp:=pf.2;rw [pwidth] at hp;exact hp
  have sP:¬Palindrome (10*P):=by
    intro hp
    unfold Palindrome at hp
    have hh:step (10*P)=10*P+10*P:=by unfold step;rw [hp]
    rw [pstep] at hh
    have hpp:=pow_pos (M+a-1)
    omega
  exact ⟨eP,pPal,sP,wP.1,wP.2⟩

private theorem common_safe (k M Z : Nat) (hk:2≤k) (hMlo:6≤M)
    (hFZ:110*10^k*Z<10^(M-1)) (hZmod:∃ E, Z=1000*E) :
    let a:=2*k+1
    let F:=110*10^k
    let y:=AO a*10^M-10989-F*Z
    (y+10989+F*Z=AO a*10^M) → ¬Palindrome y := by
  let a:=2*k+1
  let F:=110*10^k
  let y:=AO a*10^M-10989-F*Z
  change (y+10989+F*Z=AO a*10^M) → ¬Palindrome y
  intro hy
  change F*Z<10^(M-1) at hFZ
  have ha:5≤a:=by unfold a;omega
  have hPbound:100000≤10^(M-1):=pow_le 5 _ (by omega)
  have hMP:10^M=10^(M-1)*10:=by
    calc
      _=10^(M-1+1):=by congr 1 <;> omega
      _=_:=by rw [Nat.pow_succ]
  let m:=M+a-2
  have hm:1≤m:=by unfold m;omega
  have hTpos:0<10^(a-3):=pow_pos _
  have hylo:111*10^m≤y:=by
    have hcap:1110*10^(a-3)+1≤AO a:=by unfold AO;omega
    have hh:=Nat.mul_le_mul_right (10^M) hcap
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hh
    have hp:10^m=10^M*(10*10^(a-3)):=by unfold m;rw [show M+a-2=M+(a-2) by omega,Nat.pow_add,show 10^(a-2)=10*10^(a-3) by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-3)=a-2 by omega]]
    rw [hp,show 111*(10^M*(10*10^(a-3)))=1110*(10^(a-3)*10^M) by rw [show (1110:Nat)=111*10 by decide];ac_rfl]
    omega
  have hyhi:y<112*10^m:=by
    have hcap:AO a<1120*10^(a-3):=by unfold AO;omega
    have hh:=Nat.mul_lt_mul_of_pos_right hcap (pow_pos M)
    have hp:10^m=10^M*(10*10^(a-3)):=by unfold m;rw [show M+a-2=M+(a-2) by omega,Nat.pow_add,show 10^(a-2)=10*10^(a-3) by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-3)=a-2 by omega]]
    rw [hp,show 112*(10^M*(10*10^(a-3)))=1120*10^(a-3)*10^M by rw [show (1120:Nat)=112*10 by decide];ac_rfl]
    omega
  have hymod:y%1000=11:=by
    obtain ⟨E,hzfac⟩:=hZmod
    have hmfac:10^M=1000*10^(M-3):=by rw [show (1000:Nat)=10^3 by decide,←Nat.pow_add,show 3+(M-3)=M by omega]
    rw [hmfac,hzfac,show AO a*(1000*10^(M-3))=1000*(AO a*10^(M-3)) by ac_rfl,show F*(1000*E)=1000*(F*E) by ac_rfl] at hy
    omega
  exact nonpal_head111_tail011 m y hm hylo hyhi hymod
/-- An actual negative width+1 edge with arbitrary pal binary holes
whose common future is also the first actual successor of a Pal1
literal. The quotient is a realized palindrome, not an assertion that
the folded source itself is palindromic. -/
theorem actual_masked_pal1 (k V j h g : Nat) (rs : List Run)
    (hk:2≤k) (hVlo:10≤V) (hVhi:V<100) (hVU:V%10≠0)
    (hVp:paddedReverse 2 V=V)
    (hj:2*k+2≤j) (hGood:Good (k+2) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    let a:=2*k+1
    let M:=rank j h g rs
    let Z:=bits9 j h g rs
    let nS:=NN a (AS a) 1091 (V*10^k) j h g rs
    let nL:=NN (a+1) (AL a) 1000 (90*10^k) j h g rs
    let y:=AO a*10^M-10989-110*10^k*Z
    let P:=num (palWord (M+a-6) (10^(M+a-6)-1-10^(k-2)*Z))
    step nS=y ∧ step nL=y ∧ step (10*P)=y ∧ Palindrome P ∧
    ¬Palindrome nS ∧ ¬Palindrome nL ∧ ¬Palindrome (10*P) ∧ ¬Palindrome y ∧
    10^(M+a-1)≤nS ∧ nS<10^(M+a) ∧
    10^(M+a)≤nL ∧ nL<10^(M+a+1) ∧
    10^(M+a-1)≤P ∧ P<10^(M+a) ∧
    SafeComponent.Connected step Palindrome nS nL ∧
    SafeComponent.Connected step Palindrome nS (10*P) := by
  let a:=2*k+1
  let c:=k+2
  let M:=rank j h g rs
  let L:=length ((h,g)::rs)
  let Z:=bits9 j h g rs
  let Cs:=V*10^k
  let Cl:=90*10^k
  let F:=110*10^k
  let nS:=NN a (AS a) 1091 Cs j h g rs
  let nL:=NN (a+1) (AL a) 1000 Cl j h g rs
  let y:=AO a*10^M-10989-F*Z
  let J:=M+a-6
  let W:=10^J-1-10^(k-2)*Z
  let P:=num (palWord J W)
  obtain ⟨eS,eL,sS,sL,wS1,wS2,wL1,wL2,hZ,hFZ,hy,hMlo⟩:=
    pair_actual k V j h g rs hk hVlo hVhi hVU hVp hj hGood hTop hpal
  obtain ⟨eP,pPal,sP,wP1,wP2⟩:=quotient_actual k M Z hk hMlo hZ hpal hy
  have hZmod:∃ E, Z=1000*E:=by
    refine ⟨10^(j-3)*mask ((h,g)::rs),?_⟩
    unfold Z bits9
    rw [show 10^j=1000*10^(j-3) by
      rw [show (1000:Nat)=10^3 by decide,←Nat.pow_add,show 3+(j-3)=j by omega]]
    ac_rfl
  have sy:=common_safe k M Z hk hMlo hFZ hZmod hy
  exact ⟨eS,eL,eP,pPal,sS,sL,sP,sy,wS1,wS2,wL1,wL2,wP1,wP2,
    connected_of_same_next _ _ (eS.trans eL.symm) sS sL,
    connected_of_same_next _ _ (eS.trans eP.symm) sS sP⟩

#print axioms actual_masked_pal1
#print axioms cap_pair
#print axioms shifted_pal
#print axioms pal_word_step
end Fusion196.NegativeMaskedPal1
