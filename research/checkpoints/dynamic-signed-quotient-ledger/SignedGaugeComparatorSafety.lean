import TransportedSignedGauge
import SignedImbalanceSafety
namespace Fusion196.DynamicSignedQuotientLedger
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

theorem oldMask_bound (N L d i:Nat):0≤oldMask N L d i∧oldMask N L d i≤1:=
  actualCarry_bound N L (d-i)

theorem iv_binary_digits (f:Nat→Int)(P m:Nat)(hf:∀i,i<m→0≤f i∧f i≤1)
    (hP:P<10^m)(hv:iv f m=(P:Int)):
    ∀i,i<m→f i=(paddedDigits P i:Int):=by
  let F:=fun i=>(f i).toNat
  have hF:∀i,i<m→(F i:Int)=f i:=by intro i hi;exact Int.toNat_of_nonneg (hf i hi).1
  have hB:∀i,i<m→F i≤9:=by intro i hi;have h:=hf i hi;have h2:=hF i hi;omega
  have hV:iv (fun i=>(F i:Int)) m=iv f m:=iv_congr _ _ _ hF
  rw [iv_nat,hv] at hV
  have hV':value F m=P:=by omega
  have hh:=value_injective F (paddedDigits P) m hB (fun i _=>paddedDigits_bound _ i) (by rw [hV',paddedDigits_value _ _ hP])
  intro i hi
  rw [←hF i hi,hh i hi]

theorem small_mul_carry_zero (p:Nat→Nat)(d:Nat)(hp:∀i,i<d→p i≤1):
    ∀i,i≤d→mc p i=0:=by
  intro i
  induction i with
  | zero=>intro _;rfl
  | succ i ih=>
    intro hi
    have h1:=ih (by omega)
    have h2:=hp i (by omega)
    have h3:prev p i≤1:=by unfold prev;split;omega;exact hp _ (by omega)
    rw [mc,h1]
    omega

theorem reached_pal_mask (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P)(hpal:Palindrome (11*P)):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    (g=0→∀i,i<d+g→oldMask N L d i=0) ∧
      (g=1→∀i,i<d→mulMask P d i=0) :=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  obtain ⟨hL,hlo,hhi⟩:=decimalLength_bounds N hn
  obtain ⟨hg,hwidth,hR⟩:=source_sum_carry N L hL hlo hhi
  obtain ⟨hd,hP,hPlo,hPhi⟩:=source_width P hp
  have hdL:d+1=L+g:=by unfold d axis;rw [←hs,hwidth];omega
  change g≤1 at hg
  change (reverse10 (step N):Int)=(10:Int)^g*(step N:Int)-99*(if g=0 then rv (bc (actualRaw N L)) L else rv (fun i=>bc (actualRaw N L) (i+1)) L) at hR
  rw [hs,←oldMask_eval N L d g hL hg hdL] at hR
  unfold Palindrome at hpal
  rw [hpal] at hR
  change (g=0→∀i,i<d+g→oldMask N L d i=0)∧(g=1→∀i,i<d→mulMask P d i=0)
  constructor
  · intro h0
    have hzero:iv (oldMask N L d) (d+g)=0:=by rw [h0,Int.pow_zero,Int.one_mul] at hR;rw [h0];omega
    have hh:=iv_binary_digits (oldMask N L d) 0 (d+g) (fun i _=>oldMask_bound N L d i) (Nat.pow_pos (by decide)) (by simpa using hzero)
    intro i hi
    rw [hh i hi,digit_formula]
    simp
  · intro h1
    have hv:iv (oldMask N L d) (d+g)=(P:Int):=by
      rw [h1,show (10:Int)^1=10 by decide,Int.natCast_mul] at hR
      rw [h1]
      omega
    have hP2:P<10^(d+g):=Nat.lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega))
    have hh:=iv_binary_digits (oldMask N L d) P (d+g) (fun i _=>oldMask_bound N L d i) hP2 hv
    have hpSmall:∀i,i<d→paddedDigits P i≤1:=by
      intro i hi
      have h:=hh i (by omega)
      have hb:=oldMask_bound N L d i
      omega
    intro i hi
    rw [mulMask,if_pos hi,small_mul_carry_zero (paddedDigits P) d hpSmall (d-i) (by omega)]
    rfl

theorem reached_pal_gauge_sign (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P)(hpal:Palindrome (11*P)):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    let m:=d+g
    let δ:=shiftedSkew P d g
    let e:=fun i=>oldMask N L d i-mulMask P d i
    let a:=bc (fun i=>δ i-9*e i)
    (g=0→∀i,i≤m→0≤a i) ∧ (g=1→∀i,i≤m→a i≤0) ∧
      (∀i,i<m→-1≤δ i∧δ i≤1):=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  let m:=d+g
  let δ:=shiftedSkew P d g
  let e:=fun i=>oldMask N L d i-mulMask P d i
  let a:=bc (fun i=>δ i-9*e i)
  obtain ⟨hg,hL,h0,hm,ha,hcol,hsym,hsum,hgrad⟩:=reached_gauge N P hn hp hs
  obtain ⟨hD,hC⟩:=reached_pal_mask N P hn hp hs hpal
  change g≤1 at hg
  change a 0=0 at h0
  change ∀i,i≤m→-1≤a i∧a i≤1 at ha
  change ∀i,i<m→δ i=9*e i+10*a (i+1)-a i at hcol
  change ∀i,i<m→e i+e (m-1-i)=-(a i+a (i+1)) at hsum
  change ∀i,i<m→δ i=(if a i=0∧a (i+1)=0 then 9*e i else a (i+1)-a i) at hgrad
  change g=0→∀i,i<m→oldMask N L d i=0 at hD
  change g=1→∀i,i<d→mulMask P d i=0 at hC
  have he0:g=0→∀i,i<m→e i≤0:=by
    intro hg0 i hi
    unfold e
    rw [hD hg0 i hi]
    unfold mulMask
    split <;> omega
  have he1:g=1→∀i,i<m→0≤e i:=by
    intro hg1 i hi
    have hM:mulMask P d i=0:=by
      by_cases hh:i<d
      · exact hC hg1 i hh
      · simp [mulMask,hh]
    unfold e
    rw [hM]
    have h:=oldMask_bound N L d i
    omega
  have ha0:g=0→∀i,i≤m→0≤a i:=by
    intro hg0 i
    induction i with
    | zero=>intro _;rw [h0];omega
    | succ i ih=>
      intro hi
      have h1:=ih (by omega)
      have h2:=hcol i (by omega)
      have h3:=he0 hg0 i (by omega)
      have h4:=shiftedSkew_bound P d g i
      change -9≤δ i∧δ i≤9 at h4
      omega
  have ha1:g=1→∀i,i≤m→a i≤0:=by
    intro hg1 i
    induction i with
    | zero=>intro _;rw [h0];omega
    | succ i ih=>
      intro hi
      have h1:=ih (by omega)
      have h2:=hcol i (by omega)
      have h3:=he1 hg1 i (by omega)
      have h4:=shiftedSkew_bound P d g i
      change -9≤δ i∧δ i≤9 at h4
      omega
  refine ⟨ha0,ha1,?_⟩
  change ∀i,i<m→-1≤δ i∧δ i≤1
  intro i hi
  have h1:=ha i (by omega)
  have h2:=ha (i+1) (by omega)
  have hE:=hsum i hi
  rw [hgrad i hi]
  rcases (show g=0∨g=1 by omega) with hh|hh
  · have h3:=ha0 hh i (by omega)
    have h4:=ha0 hh (i+1) (by omega)
    have h5:=he0 hh i hi
    have h6:=he0 hh (m-1-i) (by omega)
    split <;> omega
  · have h3:=ha1 hh i (by omega)
    have h4:=ha1 hh (i+1) (by omega)
    have h5:=he1 hh i hi
    have h6:=he1 hh (m-1-i) (by omega)
    split <;> omega

theorem reached_large_skew_safe (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    (∃i,i<d+g∧(shiftedSkew P d g i < -1∨1<shiftedSkew P d g i))→¬Palindrome (11*P):=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  change (∃i,i<d+g∧(shiftedSkew P d g i < -1∨1<shiftedSkew P d g i))→¬Palindrome (11*P)
  intro hex hpal
  obtain ⟨i,hi,hbad⟩:=hex
  obtain ⟨_,_,hh⟩:=reached_pal_gauge_sign N P hn hp hs hpal
  change ∀j,j<d+g→-1≤shiftedSkew P d g j∧shiftedSkew P d g j≤1 at hh
  have h:=hh i hi
  omega

#print axioms reached_pal_mask
#print axioms reached_pal_gauge_sign
#print axioms reached_large_skew_safe

theorem next_pal_paired_sign (P:Nat)(hp:0<P)(hpal:Palindrome (11*quoNext P)):
    let d:=axis P
    let Q:=quoNext P
    let D:=axis Q
    let g:=D-d
    (g=0→∀j,j≤d→extCarry P d j+extCarry P d (d-j)≤0) ∧
    (g=1→∀j,j≤d→0≤extCarry P d j+extCarry P d (d-j)):=by
  let d:=axis P
  let Q:=quoNext P
  let D:=axis Q
  let g:=D-d
  let m:=D+g
  let δ:=shiftedSkew Q D g
  let e:=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
  let a:=bc (fun i=>δ i-9*e i)
  obtain ⟨h1,h2⟩:=axis_change P hp
  change d≤D at h1
  change D≤d+1 at h2
  have hDg:D=d+g:=by unfold g;omega
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨hLen,hlo,hhi⟩:=decimalLength_bounds (11*P) (by omega)
  have hL:decimalLength (11*P)=d+1:=by unfold d axis;omega
  obtain ⟨hg,hGD,_,_,_,_,_,_,_⟩:=reached_gauge (11*P) Q (by omega) hQp hQ.symm
  change D+1=decimalLength (11*P)+(bc (actualRaw (11*P) (decimalLength (11*P))) (decimalLength (11*P))).toNat at hGD
  rw [hL] at hGD
  have hgg:(bc (actualRaw (11*P) (d+1)) (d+1)).toNat=g:=by unfold g;omega
  obtain ⟨ha0,ha1,_⟩:=reached_pal_gauge_sign (11*P) Q (by omega) hQp hQ.symm hpal
  rw [hL,hgg] at ha0 ha1
  change g=0→∀i,i≤m→0≤a i at ha0
  change g=1→∀i,i≤m→a i≤0 at ha1
  obtain ⟨hEq,_⟩:=transported_gauge P hp
  change ∀i,i≤m→a i=pairedGauge P d g i at hEq
  have hpaired:∀j,j≤d→a (j+g)= -extCarry P d j-extCarry P d (d-j):=by
    intro j hj
    rw [hEq (j+g) (by omega),pairedGauge,if_pos (by omega:g≤j+g),show j+g-g=j by omega,show d+g-(j+g)=d-j by omega]
  change (g=0→∀j,j≤d→extCarry P d j+extCarry P d (d-j)≤0)∧(g=1→∀j,j≤d→0≤extCarry P d j+extCarry P d (d-j))
  constructor
  · intro hh j hj
    have h:=ha0 hh (j+g) (by omega)
    rw [hpaired j hj] at h
    omega
  · intro hh j hj
    have h:=ha1 hh (j+g) (by omega)
    rw [hpaired j hj] at h
    omega

theorem mixed_paired_safe (P:Nat)(hp:0<P)
    (hpos:∃j,j≤axis P∧0<extCarry P (axis P) j+extCarry P (axis P) (axis P-j))
    (hneg:∃j,j≤axis P∧extCarry P (axis P) j+extCarry P (axis P) (axis P-j)<0):
    ¬Palindrome (11*quoNext P):=by
  intro hpal
  obtain ⟨h0,h1⟩:=next_pal_paired_sign P hp hpal
  obtain ⟨ha,hb⟩:=axis_change P hp
  rcases (show axis (quoNext P)-axis P=0∨axis (quoNext P)-axis P=1 by omega) with hh|hh
  · obtain ⟨j,hj,hbad⟩:=hpos
    have h:=h0 hh j hj
    omega
  · obtain ⟨j,hj,hbad⟩:=hneg
    have h:=h1 hh j hj
    omega

def referenceRaw (P g i:Nat):Int := (paddedDigits P i:Int)+shiftedDigit P g i
def affineRaw (N P L d g i:Nat):Int := referenceRaw P g i-9*oldMask N L d i

theorem referenceRaw_bound (P g i:Nat):0≤referenceRaw P g i∧referenceRaw P g i≤18:=by
  unfold referenceRaw shiftedDigit
  have h1:=paddedDigits_bound P i
  have h2:=paddedDigits_bound P (i-g)
  split <;> omega

theorem referenceCarry_bound (P g i:Nat):0≤bc (referenceRaw P g) i∧bc (referenceRaw P g) i≤1:=by
  induction i with
  | zero=>simp [bc]
  | succ i ih=>
    have h:=referenceRaw_bound P g i
    simp only [bc]
    omega

theorem reached_affine_carry (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    let δ:=shiftedSkew P d g
    let e:=fun i=>oldMask N L d i-mulMask P d i
    let a:=bc (fun i=>δ i-9*e i)
    ∀i,i≤d→bc (affineRaw N P L d g) i=bc (raw (paddedDigits P) d) i+a i:=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  let δ:=shiftedSkew P d g
  let e:=fun i=>oldMask N L d i-mulMask P d i
  let a:=bc (fun i=>δ i-9*e i)
  let q:=raw (paddedDigits P) d
  let F:=affineRaw N P L d g
  obtain ⟨hg,hL,h0,hm,ha,hcol,hsym,hsum,hgrad⟩:=reached_gauge N P hn hp hs
  change a 0=0 at h0
  change ∀i,i<d+g→δ i=9*e i+10*a (i+1)-a i at hcol
  have hraw:∀i,i<d→q i=F i-10*a (i+1)+a i:=by
    intro i hi
    have h:=hcol i (by omega)
    unfold δ shiftedSkew reflectedDigit e mulMask at h
    rw [if_pos hi,if_pos hi] at h
    unfold q raw F affineRaw referenceRaw
    omega
  change ∀i,i≤d→bc F i=bc q i+a i
  intro i
  induction i with
  | zero=>intro _;rw [h0];simp [bc]
  | succ i ih=>
    intro hi
    have h:=ih (by omega)
    have hr:=hraw i (by omega)
    rw [bc,bc,hr,h]
    omega

def comparator (N P L d g i:Nat):Int :=
    bc (referenceRaw P g) i-bc (affineRaw N P L d g) i

theorem binary_comparator (N P L d g:Nat):
    (∀i,0≤comparator N P L d g i∧comparator N P L d g i≤1)∧
    (∀i,comparator N P L d g (i+1)=1↔
      (nd (referenceRaw P g) i:Int)<9*oldMask N L d i+comparator N P L d g i):=by
  let r:=referenceRaw P g
  let f:=affineRaw N P L d g
  let U:=comparator N P L d g
  have hF:∀i,f i=r i-9*oldMask N L d i:=fun _=>rfl
  have hcomp:∀i,0≤U i∧U i≤1:=by
    intro i
    induction i with
    | zero=>simp [U,comparator,bc]
    | succ i ih=>
      have h:=oldMask_bound N L d i
      change 0≤bc r (i+1)-bc f (i+1)∧bc r (i+1)-bc f (i+1)≤1
      change 0≤bc r i-bc f i∧bc r i-bc f i≤1 at ih
      rw [bc,bc,hF i]
      omega
  refine ⟨hcomp,?_⟩
  intro i
  change U (i+1)=1↔(nd r i:Int)<9*oldMask N L d i+U i
  have h1:=bc_column r i
  have h2:=bc_column f i
  have h3:0≤(nd f i:Int)∧(nd f i:Int)≤9:=by have h:=nd_bound f i;omega
  have h4:0≤(nd r i:Int)∧(nd r i:Int)≤9:=by have h:=nd_bound r i;omega
  have h5:=hcomp i
  have h6:=hcomp (i+1)
  rw [hF i] at h2
  unfold U comparator at *
  change 0≤bc r i-bc f i∧bc r i-bc f i≤1 at h5
  change 0≤bc r (i+1)-bc f (i+1)∧bc r (i+1)-bc f (i+1)≤1 at h6
  change bc r (i+1)-bc f (i+1)=1↔(nd r i:Int)<9*oldMask N L d i+(bc r i-bc f i)
  omega

theorem refCarry_growth (P i:Nat):bc (referenceRaw P 1) i=(mc (paddedDigits P) i:Int):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [bc,ih,mc]
    unfold referenceRaw shiftedDigit prev
    by_cases h:i=0
    · rw [h,if_neg (by decide:¬1≤0),if_pos rfl]
      simp [mc]
      have hh:=paddedDigits_bound P 0
      omega
    · rw [if_pos (by omega:1≤i),if_neg h]
      omega

#print axioms next_pal_paired_sign
#print axioms mixed_paired_safe
#print axioms reached_affine_carry
#print axioms binary_comparator
#print axioms refCarry_growth

theorem next_slip_transport (P:Nat)(hp:0<P):
    let d:=axis P
    let Q:=quoNext P
    let D:=axis Q
    let g:=D-d
    let δ:=shiftedSkew Q D g
    let e:=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
    let a:=bc (fun i=>δ i-9*e i)
    let b:=extCarry P d
    let C:=fun i=>(mc (paddedDigits P) i:Int)-b i
    ∀j,0<j→j≤d→e (j-1+g)+a (j+g)=C j-C (d+1-j):=by
  let d:=axis P
  let Q:=quoNext P
  let D:=axis Q
  let g:=D-d
  let δ:=shiftedSkew Q D g
  let e:=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
  let a:=bc (fun i=>δ i-9*e i)
  let b:=extCarry P d
  let c:=fun i=>(mc (paddedDigits P) i:Int)
  let C:=fun i=>c i-b i
  obtain ⟨h1,h2⟩:=axis_change P hp
  change d≤D at h1
  change D≤d+1 at h2
  have hD:D=d+g:=by unfold g;omega
  obtain ⟨hEq,_⟩:=transported_gauge P hp
  change ∀i,i≤D+g→a i=pairedGauge P d g i at hEq
  change ∀j,0<j→j≤d→e (j-1+g)+a (j+g)=C j-C (d+1-j)
  intro j hj hjd
  have hi:j-1+g<D:=by omega
  have hK:=actual_carry_mix P hp (d+1-j) (by omega)
  change bc (actualRaw (11*P) (d+1)) (d+1-j)=carryMix P d (d+1-j) at hK
  have he:e (j-1+g)= -c (d+1-j)+c j+b (d+1-j)+b (d-j):=by
    unfold e oldMask mulMask
    rw [if_pos hi,show D-(j-1+g)=d+1-j by omega,hK]
    unfold carryMix
    rw [show d+1-(d+1-j)=j by omega,iprev,if_neg (by omega:d+1-j≠0),show d+1-j-1=d-j by omega]
    change (mc (paddedDigits Q) (d+1-j):Int)-(mc (paddedDigits P) (d+1-j):Int)+(mc (paddedDigits P) j:Int)+b (d+1-j)+b (d-j)-(mc (paddedDigits Q) (d+1-j):Int)= -c (d+1-j)+c j+b (d+1-j)+b (d-j)
    unfold c
    omega
  have ha:a (j+g)= -b j-b (d-j):=by
    rw [hEq (j+g) (by omega),pairedGauge,if_pos (by omega:g≤j+g),show j+g-g=j by omega,show d+g-(j+g)=d-j by omega]
  rw [he,ha]
  unfold C
  omega

theorem gauge_slip_form (δ e a:Nat→Int)(m i:Nat)(hi:i<m)
    (hgrad:∀i,i<m→δ i=if a i=0∧a (i+1)=0 then 9*e i else a (i+1)-a i)
    (hcol:∀i,i<m→δ i=9*e i+10*a (i+1)-a i):
    e i+a (i+1)≠0→δ i=9*(e i+a (i+1)):=by
  intro hh
  have h1:=hgrad i hi
  have h2:=hcol i hi
  by_cases hz:a i=0∧a (i+1)=0
  · rw [if_pos hz] at h1
    rw [hz.2]
    omega
  · rw [if_neg hz] at h1
    exfalso
    apply hh
    omega

theorem prior_growth_slip_safe (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P)
    (hg1:(bc (actualRaw N (decimalLength N)) (decimalLength N)).toNat=1)
    (hex:∃j,0<j∧j≤axis P∧
      comparator N P (decimalLength N) (axis P) 1 j≠
      comparator N P (decimalLength N) (axis P) 1 (axis P+1-j)):
    ¬Palindrome (11*quoNext P):=by
  let L:=decimalLength N
  let d:=axis P
  let g:=1
  let δ:=shiftedSkew P d g
  let e:=fun i=>oldMask N L d i-mulMask P d i
  let a:=bc (fun i=>δ i-9*e i)
  let U:=comparator N P L d g
  let b:=extCarry P d
  let Q:=quoNext P
  let D:=axis Q
  let G:=D-d
  let m:=D+G
  let δ':=shiftedSkew Q D G
  let e':=fun i=>oldMask (11*P) (d+1) D i-mulMask Q D i
  let a':=bc (fun i=>δ' i-9*e' i)
  obtain ⟨hg,hL,h0,hm,ha,hcol,hsym,hsum,hgrad⟩:=reached_gauge N P hn hp hs
  rw [hg1] at hsym
  change ∀i,i≤d+1→a i=a (d+1-i) at hsym
  have hAff:=reached_affine_carry N P hn hp hs
  dsimp only at hAff
  rw [hg1] at hAff
  change ∀i,i≤d→bc (affineRaw N P L d g) i=bc (raw (paddedDigits P) d) i+a i at hAff
  have hU:∀i,i≤d→(mc (paddedDigits P) i:Int)-b i=a i+U i:=by
    intro i hi
    unfold U comparator g b extCarry
    rw [if_pos hi,refCarry_growth,hAff i hi]
    omega
  obtain ⟨j,hj,hjd,hneq⟩:=hex
  change 0<j at hj
  change j≤d at hjd
  change U j≠U (d+1-j) at hneq
  have hslip:=next_slip_transport P hp j hj hjd
  change e' (j-1+G)+a' (j+G)=(mc (paddedDigits P) j:Int)-b j-((mc (paddedDigits P) (d+1-j):Int)-b (d+1-j)) at hslip
  rw [hU j hjd,hU (d+1-j) (by omega),hsym j (by omega)] at hslip
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨h1,h2⟩:=axis_change P hp
  change d≤D at h1
  change D≤d+1 at h2
  have hDG:D=d+G:=by unfold G;omega
  have hlen:decimalLength (11*P)=d+1:=by
    obtain ⟨h,_,_⟩:=decimalLength_bounds (11*P) (by omega)
    unfold d axis
    omega
  obtain ⟨hG,hDG2,_,_,_,hcol',_,_,hgrad'⟩:=reached_gauge (11*P) Q (by omega) hQp hQ.symm
  change D+1=decimalLength (11*P)+(bc (actualRaw (11*P) (decimalLength (11*P))) (decimalLength (11*P))).toNat at hDG2
  rw [hlen] at hDG2
  have hGG:(bc (actualRaw (11*P) (d+1)) (d+1)).toNat=G:=by omega
  rw [hlen,hGG] at hcol' hgrad'
  change ∀i,i<m→δ' i=9*e' i+10*a' (i+1)-a' i at hcol'
  change ∀i,i<m→δ' i=(if a' i=0∧a' (i+1)=0 then 9*e' i else a' (i+1)-a' i) at hgrad'
  have hi:j-1+G<m:=by unfold m;omega
  have hep:e' (j-1+G)+a' (j-1+G+1)≠0:=by
    rw [show j-1+G+1=j+G by omega]
    omega
  have hδ:=gauge_slip_form δ' e' a' m (j-1+G) hi hgrad' hcol' hep
  have hsafe:=reached_large_skew_safe (11*P) Q (by omega) hQp hQ.symm
  dsimp only at hsafe
  rw [hlen,hGG] at hsafe
  apply hsafe
  change ∃i,i<m∧(δ' i < -1∨1<δ' i)
  refine ⟨j-1+G,hi,?_⟩
  omega

#print axioms next_slip_transport
#print axioms gauge_slip_form
#print axioms prior_growth_slip_safe
end Fusion196.DynamicSignedQuotientLedger
