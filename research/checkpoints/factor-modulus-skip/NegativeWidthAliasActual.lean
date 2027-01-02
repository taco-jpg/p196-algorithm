import NegativeWidthAlias
import DerivativeSafeEndpoints

namespace Fusion196.NegativeWidthAliasActual
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Run Good length Phi mask)
open Fusion196.DerivativeNumericAdapter (rank bits9 connected_of_same_next)
open Fusion196.DerivativePhysicalBounds (pal_cap_phi)
open Fusion196.DerivativeMaskGeometry (highGap highRun highest_pair_bound)
open Fusion196.NegativeDerivativeOracle
open Fusion196.NegativeDerivativeRegulator (step_pal_mask Phi_append)
open Fusion196.NegativeWidthAlias
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h

/-- A leading 12 and trailing 11 are incompatible under the actual
decimal reverse, even if the full numeral is very large. -/
private theorem nonpal_head12_tail11 (k n : Nat) (hk:1≤k)
    (hl:12*10^k≤n) (hu:n<13*10^k) (hmod:n%100=11) : ¬Palindrome n := by
  let q:=n/100
  have hn:100*q+11=n:=by
    have hm:=Nat.mod_add_div n 100
    rw [hmod] at hm
    unfold q;omega
  have hp:10^k=10^(k-1)*10:=by
    calc
      _=10^(k-1+1):=by congr 1;omega
      _=_:=by rw [Nat.pow_succ]
  have hqlo:10^(k-1)≤q:=by rw [hp] at hl;have h:=pow_pos (k-1);omega
  have hqhi:q<10^k:=by omega
  have hb:Bounded [(2,11),(k,q)]:=⟨by decide,hqhi,True.intro⟩
  have hf:Full [(2,11),(k,q)]:=full_cons 2 11 _ (by decide)
    (full_single k q (by omega) hqlo hqhi)
  have he:num [(2,11),(k,q)]=n:=by
    change 11+10^2*(q+10^k*0)=n
    simp only [Nat.mul_zero,Nat.add_zero]
    omega
  have hR:=actual_reverse _ hb hf
  rw [he] at hR
  simp only [backwards,scale,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero,Nat.pow_zero] at hR
  change reverse10 n=paddedReverse k q+10^k*paddedReverse 2 11 at hR
  rw [show paddedReverse 2 11=11 by decide +kernel] at hR
  have hlt:=paddedReverse_lt k q
  intro hp'
  unfold Palindrome at hp'
  rw [hp'] at hR
  omega

private theorem p100 (a:Nat) (ha:2≤a) : 10^a=100*T a := by
  unfold T
  rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(a-2)=a by omega]
private theorem p1000 (a:Nat) (ha:2≤a) : 10^(a+1)=1000*T a:=by
  rw [Nat.pow_succ,p100 a ha,show (1000:Nat)=100*10 by decide];ac_rfl

/-- A genuine width-one negative derivative same-next edge with
arbitrary symmetric long-run mask. The two source widths are
M+a and M+a+1. All three actual numbers are nonpalindromic. -/
theorem actual_width_alias (k r V j h g : Nat) (rs : List Run)
    (hk:1≤k) (hr:2≤r) (ha:r+2≤2*k+1)
    (hVlo:10≤V) (hVhi:V<100) (hVU:V%10≠0)
    (hVp:paddedReverse 2 V=V)
    (hj:2*k+2≤j)
    (hGood:Good (k+2) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    let a:=2*k+1
    let M:=rank j h g rs
    let Z:=bits9 j h g rs
    let nS:=NN a (AS a r) (BS r) (V*10^k) j h g rs
    let nL:=NN (a+1) (AL a r) (BL r) (90*10^k) j h g rs
    let y:=AO a*10^M-BO r-110*10^k*Z
    step nS=y ∧ step nL=y ∧
    ¬Palindrome nS ∧ ¬Palindrome nL ∧ ¬Palindrome y ∧
    10^(M+a-1)≤nS ∧ nS<10^(M+a) ∧
    10^(M+a)≤nL ∧ nL<10^(M+a+1) ∧
    10^(M+a)≤y ∧ y<10^(M+a+1) ∧
    SafeComponent.Connected step Palindrome nS nL := by
  let a:=2*k+1
  let c:=k+2
  let M:=rank j h g rs
  let L:=length ((h,g)::rs)
  let Z:=bits9 j h g rs
  let Cs:=V*10^k
  let Cl:=90*10^k
  let F:=110*10^k
  let nS:=NN a (AS a r) (BS r) Cs j h g rs
  let nL:=NN (a+1) (AL a r) (BL r) Cl j h g rs
  let y:=AO a*10^M-BO r-F*Z
  have ha':r+2≤a:=ha
  have hT:100≤T a:=by unfold T;change (10:Nat)^2≤10^(a-2);exact pow_le _ _ (by omega)
  have hQ:0<Q a r:=pow_pos _
  have hQT:Q a r≤T a:=pow_le _ _ (by omega)
  have hHT:H r≤T a:=pow_le _ _ (by omega)
  have hH:100≤H r:=pow_le 2 r hr
  have hP:=p100 a (by omega)
  have hP':=p1000 a (by omega)
  have hP1:10^(a-1)=10*T a:=by
    unfold T;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-2)=a-1 by omega]
  obtain ⟨haS,hAhi,hBs,hBshi,haL,hALhi,hBl,hBlhi⟩:=cap_bounds a r hr ha'
  obtain ⟨hAcs,hBcs,hAcl,hBcl⟩:=cap_alias a r hr ha'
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
    rw [←Nat.pow_add]
    apply pow_le
    unfold M rank L a at *
    omega
  have hFZ:F*Z<10^(M-1):=Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le hFhi (Nat.le_of_lt hZinner) (pow_pos _)) hMF
  have hCsF:Cs≤F:=by unfold Cs F;exact Nat.mul_le_mul_right (10^k) (by omega)
  have hClF:Cl≤F:=by unfold Cl F;exact Nat.mul_le_mul_right (10^k) (by omega)
  have hCsZ:Cs*Z<10^(M-1):=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Z hCsF) hFZ
  have hClZ:Cl*Z<10^(M-1):=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Z hClF) hFZ
  have hPbound:10^a≤10^(M-1):=pow_le _ _ (by unfold M rank;omega)
  have hTbound:100*T a≤10^(M-1):=by rw [←hP];exact hPbound
  have hBO:BO r<10^(M-1):=by unfold BO;omega
  have hBsb:BS r<10^(M-1):=by unfold BS;omega
  have hBlb:BL r<10^(M-1):=by unfold BL;omega
  have hMP:10^M=10^(M-1)*10:=by
    calc
      _=10^(M-1+1):=by congr 1;unfold M rank;omega
      _=_:=by rw [Nat.pow_succ]
  have hY:BO r+F*Z<10^M:=by rw [hMP];omega
  have hS:BS r+Cs*Z<10^M:=by rw [hMP];omega
  have hL':BL r+Cl*Z<10^M:=by rw [hMP];omega
  have hYtop:0<AO a:=by unfold AO;omega
  have hYprod:10^M≤AO a*10^M:=by
    have he:=Nat.mul_le_mul_right (10^M) (show 1≤AO a by omega)
    simpa only [Nat.one_mul] using he
  have hy:y+BO r+F*Z=AO a*10^M:=by unfold y;omega
  have hStepS:=step_pal_mask a (AS a r) a (BS r) c Cs j h g (by unfold a;omega)
    haS hAhi hBs hBshi (by omega) (by omega) hCs hCshi (by unfold c a;omega) rs hGood hZ hpal
  have hStepL:=step_pal_mask (a+1) (AL a r) (a+1) (BL r) c Cl j h g (by omega)
    haL hALhi hBl hBlhi (by omega) (by omega) hCl hClhi (by unfold c a;omega) rs hGood hZ hpal
  change step nS+(BS r+Phi a (AS a r))+(Cs+10^(a+1-c)*Phi c Cs)*Z=
    (AS a r+10^(a-a)*Phi a (BS r))*10^M at hStepS
  change step nL+(BL r+Phi (a+1) (AL a r))+(Cl+10^(a+1+1-c)*Phi c Cl)*Z=
    (AL a r+10^((a+1)-(a+1))*Phi (a+1) (BL r))*10^M at hStepL
  simp only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at hStepS hStepL
  rw [hAcs,hBcs,hF1] at hStepS
  rw [hAcl,hBcl,hF2] at hStepL
  have eS:step nS=y:=by omega
  have eL:step nL=y:=by omega
  have hnS:=whole_num a (AS a r) a (BS r) c Cs j h g (by unfold AS;omega)
    hBs hBshi (by omega) hCs hCshi rs hGood
  have hnL:=whole_num (a+1) (AL a r) (a+1) (BL r) c Cl j h g (by unfold AL;omega)
    hBl hBlhi (by omega) hCl hClhi rs hGood
  change nS+BS r+Cs*Z=AS a r*10^M at hnS
  change nL+BL r+Cl*Z=AL a r*10^M at hnL
  have hSY:2*nS<y:=by
    have hcap:2*AS a r+1<AO a:=by unfold AS AO;omega
    have hm:=Nat.mul_le_mul_right (10^M) (show 2*AS a r+1≤AO a by omega)
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hm
    omega
  have hYL:y<2*nL:=by
    have hcap:AO a+2<2*AL a r:=by unfold AL AO;omega
    have hm:=Nat.mul_le_mul_right (10^M) (show AO a+2≤2*AL a r by omega)
    simp only [Nat.add_mul,Nat.mul_assoc] at hm
    omega
  have sS:¬Palindrome nS:=by intro hp;unfold Palindrome at hp;unfold step at eS;rw [hp] at eS;omega
  have sL:¬Palindrome nL:=by intro hp;unfold Palindrome at hp;unfold step at eL;rw [hp] at eL;omega
  have hYP:10^(M+a-1)=10^M*(10*T a):=by
    rw [←hP1,←Nat.pow_add,show M+(a-1)=M+a-1 by omega]
  have hLo:12*10^(M+a-1)≤y:=by
    have hm:=Nat.mul_le_mul_right (10^M) (show 120*T a+1≤AO a by unfold AO;omega)
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hm
    rw [hYP,show 12*(10^M*(10*T a))=120*(T a*10^M) by rw [show (120:Nat)=12*10 by decide];ac_rfl]
    omega
  have hHi:y<13*10^(M+a-1):=by
    have hm:=Nat.mul_lt_mul_of_pos_right (show AO a<130*T a by unfold AO;omega) (pow_pos M)
    rw [hYP,show 13*(10^M*(10*T a))=130*T a*10^M by rw [show (130:Nat)=13*10 by decide];ac_rfl]
    omega
  have hYmod:y%100=11:=by
    have hM2:2≤M:=by unfold M rank;omega
    have hMfac:10^M=100*10^(M-2):=by rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(M-2)=M by omega]
    have hHfac:H r=100*10^(r-2):=by unfold H;rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(r-2)=r by omega]
    have hZfac:Z=100*(10^(j-2)*mask ((h,g)::rs)):=by
      unfold Z bits9
      rw [show 10^j=100*10^(j-2) by rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(j-2)=j by omega]]
      ac_rfl
    unfold BO at hy
    rw [hMfac,hHfac,hZfac,
      show AO a*(100*10^(M-2))=100*(AO a*10^(M-2)) by ac_rfl,
      show 11*(100*10^(r-2))=100*(11*10^(r-2)) by ac_rfl,
      show F*(100*(10^(j-2)*mask ((h,g)::rs)))=100*(F*(10^(j-2)*mask ((h,g)::rs))) by ac_rfl] at hy
    omega
  have sy:=nonpal_head12_tail11 (M+a-1) y (by unfold M rank a;omega) hLo hHi hYmod
  have wS:10^(M+a-1)≤nS ∧ nS<10^(M+a):=by
    have hw:width (negWhole a (AS a r) (BS r) Cs j h g rs)=M+a:=by rw [whole_width];unfold M rank;omega
    have hf:=(whole_good a (AS a r) a (BS r) c Cs j h g (by omega) haS hAhi hBs hBshi
      (by omega) hCs hCshi rs hGood).2.2
    rw [hw] at hf
    exact hf
  have wL:10^(M+a)≤nL ∧ nL<10^(M+a+1):=by
    have hw:width (negWhole (a+1) (AL a r) (BL r) Cl j h g rs)=M+a+1:=by rw [whole_width];unfold M rank;omega
    have hf:=(whole_good (a+1) (AL a r) (a+1) (BL r) c Cl j h g (by omega) haL hALhi hBl hBlhi
      (by omega) hCl hClhi rs hGood).2.2
    rw [hw,show M+a+1-1=M+a by omega] at hf
    exact hf
  have wY:10^(M+a)≤y ∧ y<10^(M+a+1):=by
    have hp:10^(M+a)=10^(M+a-1)*10:=by
      calc
        _=10^(M+a-1+1):=by congr 1 <;> omega
        _=_:=by rw [Nat.pow_succ]
    rw [hp,Nat.pow_succ,hp]
    omega
  have hEq:step nS=step nL:=eS.trans eL.symm
  change step nS=y ∧ step nL=y ∧ ¬Palindrome nS ∧ ¬Palindrome nL ∧ ¬Palindrome y ∧
    10^(M+a-1)≤nS ∧ nS<10^(M+a) ∧ 10^(M+a)≤nL ∧ nL<10^(M+a+1) ∧
    10^(M+a)≤y ∧ y<10^(M+a+1) ∧ SafeComponent.Connected step Palindrome nS nL
  exact ⟨eS,eL,sS,sL,sy,wS.1,wS.2,wL.1,wL.2,wY.1,wY.2,connected_of_same_next nS nL hEq sS sL⟩

#print axioms actual_width_alias
end Fusion196.NegativeWidthAliasActual
