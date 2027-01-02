import ReachedSignedGauge
namespace Fusion196.DynamicSignedQuotientLedger
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

theorem output_column (N L i:Nat)(hL:0<L)(hlo:10^(L-1)≤N)(hhi:N<10^L)(hi:i<L):
    (paddedDigits (step N) i:Int)+10*bc (actualRaw N L) (i+1)=
      actualRaw N L i+bc (actualRaw N L) i :=by
  let q:=actualRaw N L
  let g:=(bc q L).toNat
  have hq:=actualRaw_eval N L hL hlo hhi
  change iv q L=(step N:Int) at hq
  have hb:=actualCarry_bound N L L
  change 0≤bc q L∧bc q L≤1 at hb
  have hg:(g:Int)=bc q L:=Int.toNat_of_nonneg hb.1
  have hg1:g≤1:=by omega
  have hV:=bc_value q L
  rw [hq,iv_nat,←hg,show (10:Int)^L=↑((10:Nat)^L) by exact (Int.natCast_pow 10 L).symm] at hV
  have hVlt:value (nd q) L<10^L:=value_lt_ten_pow _ _ (fun i _=>nd_bound _ _)
  have hstep:step N=value (nd q) L+g*10^L:=by omega
  have hm:step N<10^(L+1):=by
    rw [Nat.pow_succ,hstep]
    rcases (show g=0∨g=1 by omega) with h|h <;> rw [h] <;> omega
  let f:=fun i:Nat=>if i<L then nd q i else g
  have hfL:value f L=value (nd q) L:=by apply value_congr;intro j hj;simp [f,hj]
  have hfV:value f (L+1)=step N:=by rw [value,hfL,hstep];simp [f]
  have hfB:∀j,j<L+1→f j≤9:=by intro j hj;unfold f;split <;> (first | exact nd_bound _ _ | omega)
  have hfd:=value_injective f (paddedDigits (step N)) (L+1) hfB (fun j _=>paddedDigits_bound _ j) (by rw [hfV,paddedDigits_value _ _ hm])
  have hh:=hfd i (by omega)
  simp [f,hi] at hh
  rw [←hh]
  exact bc_column q i

def extRaw (P d i:Nat):Int := if i<d then raw (paddedDigits P) d i else 0
def extCarry (P d i:Nat):Int := if i≤d then bc (raw (paddedDigits P) d) i else 0
def iprev (f:Nat→Int)(i:Nat):Int := if i=0 then 0 else f (i-1)

theorem quotient_column_extended (P:Nat)(hp:0<P)(i:Nat)(hi:i≤axis P):
    let d:=axis P
    (paddedDigits (quoNext P) i:Int)=extRaw P d i+extCarry P d i-10*extCarry P d (i+1):=by
  let d:=axis P
  obtain ⟨h1,h2,hB,hFlat,hLow,hHigh⟩:=normalize_actual P hp
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨hd',hP',hlo',hhi'⟩:=source_width (quoNext P) hQp
  change ∀j,j<d→nd (raw (paddedDigits P) d) j=paddedDigits (quoNext P) j at hLow
  change axis (quoNext P)=d+1→(paddedDigits (quoNext P) d:Int)=bc (raw (paddedDigits P) d) d at hHigh
  change i≤d at hi
  change (paddedDigits (quoNext P) i:Int)=extRaw P d i+extCarry P d i-10*extCarry P d (i+1)
  by_cases hl:i<d
  · rw [←hLow i hl,extRaw,if_pos hl,extCarry,if_pos (by omega:i≤d),extCarry,if_pos (by omega:i+1≤d)]
    have hr:=bc_column (raw (paddedDigits P) d) i
    omega
  · have hh:i=d:=by omega
    rw [hh,extRaw,if_neg (by omega:¬d<d),extCarry,if_pos (by omega:d≤d),extCarry,if_neg (by omega:¬d+1≤d)]
    by_cases hf:axis (quoNext P)=d
    · have h0:paddedDigits (quoNext P) d=0:=digit_high_zero _ _ (by simpa [hf] using hP')
      rw [h0,hFlat hf]
      simp
    · have hg:axis (quoNext P)=d+1:=by change d≤axis (quoNext P) at h1;change axis (quoNext P)≤d+1 at h2;omega
      rw [hHigh hg]
      omega

theorem folded_mul_column (P:Nat)(hp:0<P)(i:Nat)(hi:i≤axis P):
    let d:=axis P
    let c:=fun j=>(mc (paddedDigits P) j:Int)
    actualRaw (11*P) (d+1) i =
      extRaw P d i+iprev (extRaw P d) i+c i-10*c (i+1)+10*c (d-i)-c (d+1-i):=by
  let d:=axis P
  let p:=paddedDigits P
  let c:=fun j=>(mc p j:Int)
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨hC,hV,hD⟩:=mul_actual P d hP hhi
  have hp0:p d=0:=digit_high_zero P d hP
  have hcol:∀j,j≤d→(paddedDigits (11*P) j:Int)=(p j:Int)+(prev p j:Int)+c j-10*c (j+1):=by
    intro j hj
    have h:=mc_column p j
    rw [←hD j (by omega)]
    change (md p j:Int)=(p j:Int)+(prev p j:Int)+c j-10*c (j+1)
    dsimp [c]
    omega
  change i≤d at hi
  change actualRaw (11*P) (d+1) i=extRaw P d i+iprev (extRaw P d) i+c i-10*c (i+1)+10*c (d-i)-c (d+1-i)
  unfold actualRaw
  rw [show d+1-1-i=d-i by omega,hcol i hi,hcol (d-i) (by omega)]
  by_cases h0:i=0
  · rw [h0,Nat.sub_zero,extRaw,if_pos (show 0<d by exact hd),iprev,if_pos rfl]
    unfold raw
    simp only [Nat.sub_zero,Nat.zero_add,prev,if_pos rfl,if_neg (show d≠0 by omega)]
    change (p 0:Int)+0+c 0-10*c 1+((p d:Int)+(p (d-1):Int)+c d-10*c (d+1))=((p 0:Int)+(p (d-1):Int)-9*c d)+0+c 0-10*c 1+10*c d-c (d+1)
    have hzero:c (d+1)=0:=by unfold c p;rw [hC];rfl
    rw [hp0,hzero]
    omega
  · by_cases hD0:i=d
    · rw [hD0]
      simp only [extRaw,iprev,if_neg (show ¬d<d by omega),if_neg (show d≠0 by omega),if_pos (show d-1<d by omega),prev,raw]
      rw [show d-d=0 by omega,if_pos rfl,show d+1-d=1 by omega,show d-1-(d-1)=0 by omega,show d-(d-1)=1 by omega]
      simp only [Nat.zero_add]
      change (p d:Int)+(p (d-1):Int)+c d-10*c (d+1)+((p 0:Int)+0+c 0-10*c 1)=
        0+((p (d-1):Int)+(p 0:Int)-9*c 1)+c d-10*c (d+1)+10*c 0-c 1
      have hzero:c 0=0:=rfl
      rw [hp0,hzero]
      omega
    · have hil:i<d:=by omega
      have hip:i-1<d:=by omega
      rw [extRaw,if_pos hil,iprev,if_neg h0,extRaw,if_pos hip]
      unfold raw prev
      rw [if_neg h0,if_neg (show d-i≠0 by omega),show d-1-(i-1)=d-i by omega,show d-(i-1)=d+1-i by omega,show d-i-1=d-1-i by omega]
      change (p i:Int)+(p (i-1):Int)+c i-10*c (i+1)+((p (d-i):Int)+(p (d-1-i):Int)+c (d-i)-10*c (d-i+1))=
        ((p i:Int)+(p (d-1-i):Int)-9*c (d-i))+((p (i-1):Int)+(p (d-i):Int)-9*c (d+1-i))+c i-10*c (i+1)+10*c (d-i)-c (d+1-i)
      rw [show d-i+1=d+1-i by omega]
      omega


def carryMix (P d i:Nat):Int :=
    (mc (paddedDigits (quoNext P)) i:Int)-(mc (paddedDigits P) i:Int)+
    (mc (paddedDigits P) (d+1-i):Int)+extCarry P d i+iprev (extCarry P d) i

theorem actual_carry_mix (P:Nat)(hp:0<P):
    let d:=axis P
    ∀i,i≤d+1→bc (actualRaw (11*P) (d+1)) i=carryMix P d i:=by
  let d:=axis P
  let P':=quoNext P
  let d':=axis P'
  let p:=paddedDigits P
  let p':=paddedDigits P'
  let c:=fun j=>(mc p j:Int)
  let c':=fun j=>(mc p' j:Int)
  let b:=extCarry P d
  let q:=extRaw P d
  let k:=bc (actualRaw (11*P) (d+1))
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨hC,hV,hD⟩:=mul_actual P d hP hhi
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨hd',hP',hlo',hhi'⟩:=source_width P' hQp
  obtain ⟨hC',hV',hD'⟩:=mul_actual P' d' hP' hhi'
  obtain ⟨h1,h2⟩:=axis_change P hp
  change d≤d' at h1
  have hk:∀j,j≤d→(paddedDigits (step (11*P)) j:Int)+10*k (j+1)=actualRaw (11*P) (d+1) j+k j:=by
    intro j hj
    exact output_column (11*P) (d+1) j (by omega) (by simpa using hlo) hhi (by omega)
  have hn':∀j,j≤d→(paddedDigits (step (11*P)) j:Int)=(p' j:Int)+(prev p' j:Int)+c' j-10*c' (j+1):=by
    intro j hj
    rw [←hQ,←hD' j (by omega)]
    have h:=mc_column p' j
    change (md p' j:Int)=(p' j:Int)+(prev p' j:Int)+c' j-10*c' (j+1)
    unfold c'
    omega
  have hq':∀j,j≤d→(p' j:Int)=q j+b j-10*b (j+1):=by
    intro j hj
    exact quotient_column_extended P hp j hj
  have hqprev:∀j,j≤d→(prev p' j:Int)=iprev q j+iprev b j-10*b j:=by
    intro j hj
    by_cases hz:j=0
    · rw [hz]
      simp [prev,iprev,b,extCarry,bc]
    · unfold prev iprev
      rw [if_neg hz,if_neg hz,if_neg hz,hq' (j-1) (by omega),show j-1+1=j by omega]
  have hstep:∀j,j≤d→k j-10*k (j+1)=carryMix P d j-10*carryMix P d (j+1):=by
    intro j hj
    have hK:=hk j hj
    have hN:=hn' j hj
    have hR:=folded_mul_column P hp j hj
    change actualRaw (11*P) (d+1) j=q j+iprev q j+c j-10*c (j+1)+10*c (d-j)-c (d+1-j) at hR
    have hA:=hq' j hj
    have hB:=hqprev j hj
    unfold carryMix
    change k j-10*k (j+1)=c' j-c j+c (d+1-j)+b j+iprev b j-10*(c' (j+1)-c (j+1)+c (d+1-(j+1))+b (j+1)+iprev b (j+1))
    rw [show d+1-(j+1)=d-j by omega,show iprev b (j+1)=b j by simp [iprev]]
    omega
  change ∀i,i≤d+1→k i=carryMix P d i
  intro i
  induction i with
  | zero=>
    intro _
    have hc0:c (d+1)=0:=by unfold c p;rw [hC];rfl
    change k 0=c' 0-c 0+c (d+1-0)+b 0+iprev b 0
    have hk0:k 0=0:=rfl
    have hb0:b 0=0:=by simp [b,extCarry,bc]
    have hC0:c 0=0:=rfl
    have hC'0:c' 0=0:=rfl
    rw [hk0,hb0,hC0,hC'0,Nat.sub_zero,hc0]
    simp [iprev]
  | succ i ih=>
    intro hi
    have h:=ih (by omega)
    have h' :=hstep i (by omega)
    omega

#print axioms actual_carry_mix

def pairedGauge (P d g i:Nat):Int :=
  -(if g≤i then extCarry P d (i-g) else 0)-extCarry P d (d+g-i)

theorem gauge_unique (δ e a A:Nat→Int)(m:Nat)
    (h0:a 0=A 0)
    (ha:∀i,i<m→δ i=9*e i+10*a (i+1)-a i)
    (hA:∀i,i<m→δ i=9*e i+10*A (i+1)-A i):
    ∀i,i≤m→a i=A i:=by
  intro i
  induction i with
  | zero=>intro _;exact h0
  | succ i ih=>
    intro hi
    have h1:=ih (by omega)
    have h2:=ha i (by omega)
    have h3:=hA i (by omega)
    omega

theorem transported_gauge (P:Nat)(hp:0<P):
    let d:=axis P
    let Q:=quoNext P
    let D:=axis Q
    let g:=D-d
    let m:=D+g
    let δ:=shiftedSkew Q D g
    let e:=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
    let a:=bc (fun i=>δ i-9*e i)
    (∀i,i≤m→a i=pairedGauge P d g i) ∧
      (∀i,i≤m→-1≤pairedGauge P d g i∧pairedGauge P d g i≤1):=by
  let d:=axis P
  let Q:=quoNext P
  let D:=axis Q
  let g:=D-d
  let m:=D+g
  let δ:=shiftedSkew Q D g
  let e:=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
  let a:=bc (fun i=>δ i-9*e i)
  let A:=pairedGauge P d g
  let b:=extCarry P d
  let q:=extRaw P d
  let c:=fun j=>(mc (paddedDigits P) j:Int)
  let c':=fun j=>(mc (paddedDigits Q) j:Int)
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨hC,hV,hD⟩:=mul_actual P d hP hhi
  obtain ⟨h1,h2,hB,hFlat,hLow,hHigh⟩:=normalize_actual P hp
  change d≤D at h1
  change D≤d+1 at h2
  have hg:g≤1:=by unfold g;omega
  have hDg:D=d+g:=by unfold g;omega
  obtain ⟨hNlen,hnlo,hnhi⟩:=decimalLength_bounds (11*P) (by omega)
  have hL:decimalLength (11*P)=d+1:=by unfold d axis;omega
  obtain ⟨hG,hGD,ha0,ham,ha,hcol,hsym,hsum,hgrad⟩:=reached_gauge (11*P) Q (by omega) hQp hQ.symm
  change axis Q+1=decimalLength (11*P)+(bc (actualRaw (11*P) (decimalLength (11*P))) (decimalLength (11*P))).toNat at hGD
  rw [hL] at hGD
  have hgg:(bc (actualRaw (11*P) (d+1)) (d+1)).toNat=g:=by unfold g D;omega
  rw [hL,hgg] at ha0 ham ha hcol
  change a 0=0 at ha0
  change ∀i,i≤m→-1≤a i∧a i≤1 at ha
  change ∀i,i<m→δ i=9*e i+10*a (i+1)-a i at hcol
  have hb0:b 0=0:=by simp [b,extCarry,bc]
  have hbeyond:∀i,d<i→b i=0:=by intro i hi;unfold b extCarry;rw [if_neg (by omega : ¬i≤d)]
  have hc0:c 0=0:=rfl
  have hcEnd:c (d+1)=0:=by unfold c;rw [hC];rfl
  have hQcol:∀i,i≤d→(paddedDigits Q i:Int)=q i+b i-10*b (i+1):=fun i hi=>quotient_column_extended P hp i hi
  have hQtop:(paddedDigits Q d:Int)=b d:=by
    rw [hQcol d (by omega)]
    have hz:q d=0:=by simp [q,extRaw]
    rw [hz,hbeyond (d+1) (by omega)]
    omega
  have hrawAnti:∀i,i<d→q i-q (d-1-i)=9*(c (i+1)-c (d-i)):=by
    intro i hi
    unfold q extRaw
    rw [if_pos hi,if_pos (by omega:d-1-i<d)]
    unfold raw
    rw [show d-1-(d-1-i)=i by omega,show d-(d-1-i)=i+1 by omega]
    unfold c
    omega
  have heForm:∀i,i<D→e i= -c (D-i)+c (d+1-(D-i))+b (D-i)+iprev b (D-i):=by
    intro i hi
    have hK:=actual_carry_mix P hp (D-i) (by omega)
    change bc (actualRaw (11*P) (d+1)) (D-i)=c' (D-i)-c (D-i)+c (d+1-(D-i))+b (D-i)+iprev b (D-i) at hK
    unfold e oldMask mulMask
    rw [if_pos hi,hK]
    unfold c'
    omega
  have hA0:A 0=0:=by
    unfold A pairedGauge
    by_cases hz:g=0
    · rw [hz,if_pos (by omega:0≤0),Nat.sub_zero,Nat.add_zero,Nat.sub_zero]
      change -b 0-b d=0
      have hf:D=d:=by omega
      have hbD:b d=0:=by unfold b extCarry;rw [if_pos (by omega:d≤d),hFlat hf]
      rw [hb0,hbD]
      omega
    · have hg1:g=1:=by omega
      rw [hg1,if_neg (by omega:¬1≤0),Nat.sub_zero]
      change -(0:Int)-b (d+1)=0
      rw [hbeyond (d+1) (by omega)]
      omega
  have hAcol:∀i,i<m→δ i=9*e i+10*A (i+1)-A i:=by
    intro i hi
    by_cases hz:g=0
    · have hDd:D=d:=by omega
      have him:i<d:=by unfold m at hi;omega
      have hj:d-1-i<d:=by omega
      have hR:=hrawAnti i him
      have hpa:=hQcol i (by omega)
      have hpb:=hQcol (d-1-i) (by omega)
      have hu:=heForm i (by omega)
      rw [hDd,show d+1-(d-i)=i+1 by omega,iprev,if_neg (by omega:d-i≠0),show d-i-1=d-1-i by omega] at hu
      unfold δ shiftedSkew shiftedDigit reflectedDigit A pairedGauge
      rw [hz,hDd,if_pos (by omega:0≤i),if_pos him,if_pos (by omega:0≤i+1),if_pos (by omega:0≤i)]
      simp only [Nat.sub_zero,Nat.add_zero]
      change (paddedDigits Q i:Int)-(paddedDigits Q (d-1-i):Int)=9*e i+10*(-b (i+1)-b (d-(i+1)))-(-b i-b (d-i))
      rw [show d-(i+1)=d-1-i by omega,show d-1-i+1=d-i by omega] at *
      omega
    · have hg1:g=1:=by omega
      have hDd:D=d+1:=by omega
      have hiD:i<d+2:=by unfold m at hi;omega
      by_cases hzero:i=0
      · have hu:=heForm 0 (by omega)
        rw [hDd,Nat.sub_zero,Nat.sub_self,hcEnd,hc0,hbeyond (d+1) (by omega),iprev,if_neg (by omega:d+1≠0),show d+1-1=d by omega] at hu
        have hA1:A 1= -b d:=by
          unfold A pairedGauge
          rw [hg1,if_pos (by omega:1≤1),show 1-1=0 by omega,show d+1-1=d by omega]
          change -b 0-b d= -b d
          rw [hb0];omega
        rw [hzero,hA0,hA1]
        unfold δ shiftedSkew shiftedDigit reflectedDigit
        rw [hg1,hDd,if_neg (by omega:¬1≤0),if_pos (by omega:0<d+1),show d+1-1-0=d by omega,hQtop]
        omega
      · by_cases hlast:i=d+1
        · have he0:e (d+1)=0:=by unfold e oldMask mulMask;rw [hDd,Nat.sub_self,if_neg (by omega:¬d+1<d+1)];simp [bc]
          have hAend:A (d+2)=0:=by
            unfold A pairedGauge
            rw [hg1,if_pos (by omega:1≤d+2),show d+2-1=d+1 by omega,show d+1-(d+2)=0 by omega]
            change -b (d+1)-b 0=0
            rw [hb0,hbeyond (d+1) (by omega)];omega
          have hAprev:A (d+1)= -b d:=by
            unfold A pairedGauge
            rw [hg1,if_pos (by omega:1≤d+1),show d+1-1=d by omega,Nat.sub_self]
            change -b d-b 0= -b d
            rw [hb0];omega
          rw [hlast,show d+1+1=d+2 by omega,hAend,hAprev,he0]
          unfold δ shiftedSkew shiftedDigit reflectedDigit
          rw [hg1,hDd,if_pos (by omega:1≤d+1),show d+1-1=d by omega,if_neg (by omega:¬d+1<d+1),hQtop]
          omega
        · have him:i≤d:=by omega
          have hij:i-1<d:=by omega
          have hR:=hrawAnti (i-1) hij
          rw [show d-1-(i-1)=d-i by omega,show i-1+1=i by omega,show d-(i-1)=d+1-i by omega] at hR
          have hpa:=hQcol (i-1) (by omega)
          have hpb:=hQcol (d-i) (by omega)
          have hu:=heForm i (by omega)
          rw [hDd,show d+1-(d+1-i)=i by omega,iprev,if_neg (by omega:d+1-i≠0),show d+1-i-1=d-i by omega] at hu
          unfold δ shiftedSkew shiftedDigit reflectedDigit A pairedGauge
          rw [hg1,hDd,if_pos (by omega:1≤i),if_pos (by omega:i<d+1),if_pos (by omega:1≤i+1),if_pos (by omega:1≤i),show d+1-1-i=d-i by omega,show i+1-1=i by omega,show d+1-(i+1)=d-i by omega]
          change (paddedDigits Q (i-1):Int)-(paddedDigits Q (d-i):Int)=9*e i+10*(-b i-b (d-i))-(-b (i-1)-b (d+1-i))
          rw [show i-1+1=i by omega] at hpa
          rw [show d-i+1=d+1-i by omega] at hpb
          omega
  have hEq:=gauge_unique δ e a A m (by rw [ha0,hA0]) hcol hAcol
  change (∀i,i≤m→a i=A i)∧(∀i,i≤m→-1≤A i∧A i≤1)
  exact ⟨hEq,fun i hi=>by rw [←hEq i hi];exact ha i hi⟩

#print axioms transported_gauge
end Fusion196.DynamicSignedQuotientLedger
