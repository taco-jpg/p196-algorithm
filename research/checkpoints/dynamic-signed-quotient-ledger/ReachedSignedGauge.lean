import DynamicSignedQuotientLedger
namespace Fusion196.DynamicSignedQuotientLedger
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

def actualRaw (N L i : Nat) : Int :=
  (paddedDigits N i:Int)+(paddedDigits N (L-1-i):Int)

theorem actualRaw_bound (N L i:Nat):0≤actualRaw N L i ∧ actualRaw N L i≤18:=by
  unfold actualRaw
  have h1:=paddedDigits_bound N i
  have h2:=paddedDigits_bound N (L-1-i)
  omega

theorem actualRaw_eval (N L:Nat)(hL:0<L)(hlo:10^(L-1)≤N)(hhi:N<10^L):
    iv (actualRaw N L) L=(step N:Int):=by
  unfold actualRaw
  rw [iv_add,iv_nat,paddedDigits_value _ _ hhi,←rv_reflect (fun i=>(paddedDigits N i:Int)) L,rv_nat]
  unfold step
  rw [reverse_canonical L N hL hlo hhi]
  rfl

theorem actualRaw_rev (N L:Nat):rv (actualRaw N L) L=iv (actualRaw N L) L:=by
  rw [rv_reflect]
  apply iv_congr
  intro i hi
  unfold actualRaw
  rw [show L-1-(L-1-i)=i by omega]
  omega

theorem actualCarry_bound (N L i:Nat):0≤bc (actualRaw N L) i ∧ bc (actualRaw N L) i≤1:=by
  induction i with
  | zero=>simp [bc]
  | succ i ih=>
    have h:=actualRaw_bound N L i
    simp only [bc]
    omega

theorem rev_carry (q:Nat→Int)(L:Nat):
    rv (fun i=>bc q (i+1)) L=10*rv (bc q) L+bc q L:=by
  induction L with
  | zero=>simp [rv,bc]
  | succ L ih=>simp only [rv,ih]

theorem rev_nd_carry (q:Nat→Int)(L:Nat):
    rv (fun i=>(nd q i:Int)) L=rv q L+rv (bc q) L-10*rv (fun i=>bc q (i+1)) L:=by
  rw [rv_congr _ (fun i=>q i+bc q i-10*bc q (i+1)) L (fun i _=>by have h:=bc_column q i;change (nd q i:Int)=q i+bc q i-10*bc q (i+1);omega),rv_sub,rv_add,rv_mul]

theorem source_sum_carry (N L:Nat)(hL:0<L)(hlo:10^(L-1)≤N)(hhi:N<10^L):
    let q:=actualRaw N L
    let g:=(bc q L).toNat
    g≤1 ∧ decimalLength (step N)=L+g ∧
      (reverse10 (step N):Int)=(10:Int)^g*(step N:Int)-99*(if g=0 then rv (bc q) L else rv (fun i=>bc q (i+1)) L) :=by
  let q:=actualRaw N L
  let g:=(bc q L).toNat
  have hq:=actualRaw_eval N L hL hlo hhi
  change iv q L=(step N:Int) at hq
  have hb:=actualCarry_bound N L L
  change 0≤bc q L ∧ bc q L≤1 at hb
  have hg:(g:Int)=bc q L:=Int.toNat_of_nonneg hb.1
  have hg1:g≤1:=by omega
  have hn:0<step N:=by unfold step;have hh:0<10^(L-1):=Nat.pow_pos (by decide);omega
  have hV:=bc_value q L
  rw [hq,iv_nat,←hg,show (10:Int)^L=↑((10:Nat)^L) by exact (Int.natCast_pow 10 L).symm] at hV
  have hVlt:value (nd q) L<10^L:=value_lt_ten_pow _ _ (fun i _=>nd_bound _ _)
  have hstep:step N=value (nd q) L+g*10^L:=by omega
  have hN: N≤step N:=by unfold step;omega
  have hgCases:g=0∨g=1:=by omega
  have hwidthlo:10^(L+g-1)≤step N:=by
    rcases hgCases with h0|h1
    · simpa [h0] using Nat.le_trans hlo hN
    · rw [h1,show L+1-1=L by omega,hstep,h1];omega
  have hwidthhi:step N<10^(L+g):=by
    rcases hgCases with h0|h1
    · rw [h0,Nat.add_zero,hstep,h0];omega
    · rw [h1,Nat.pow_succ,hstep,h1];omega
  obtain ⟨hD,hDlo,hDhi⟩:=decimalLength_bounds (step N) hn
  have hlen:decimalLength (step N)=L+g:=by
    apply Nat.le_antisymm
    · by_cases hh:decimalLength (step N)≤L+g
      · exact hh
      · have hp:10^(L+g)≤10^(decimalLength (step N)-1):=Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · by_cases hh:L+g≤decimalLength (step N)
      · exact hh
      · have hp:10^(decimalLength (step N))≤10^(L+g-1):=Nat.pow_le_pow_right (by decide) (by omega)
        omega
  let f:=fun i:Nat=> if i<L then nd q i else g
  have hfL:value f L=value (nd q) L:=by apply value_congr;intro i hi;simp [f,hi]
  have hfV:value f (L+1)=step N:=by rw [value,hfL,hstep];simp [f]
  have hfB:∀i,i<L+1→f i≤9:=by intro i hi;unfold f;split <;> (first | exact nd_bound _ _ | omega)
  have hm:step N<10^(L+1):=Nat.lt_of_lt_of_le hwidthhi (Nat.pow_le_pow_right (by decide) (by omega))
  have hfd:=value_injective f (paddedDigits (step N)) (L+1) hfB (fun i _=>paddedDigits_bound _ i) (by rw [hfV,paddedDigits_value _ _ hm])
  have hrv:rv (fun i=>(nd q i:Int)) L=(step N:Int)+rv (bc q) L-10*rv (fun i=>bc q (i+1)) L:=by
    rw [rev_nd_carry,actualRaw_rev N L,hq]
  have hrev:=rev_carry q L
  refine ⟨hg1,hlen,?_⟩
  change (reverse10 (step N):Int)=(10:Int)^g*(step N:Int)-99*(if g=0 then rv (bc q) L else rv (fun i=>bc q (i+1)) L)
  rcases hgCases with h0|h1
  · have hbc:bc q L=0:=by omega
    have hR:(reverse10 (step N):Int)=rv (fun i=>(nd q i:Int)) L:=by
      rw [rv_nat,reverse_canonical L (step N) hL (by simpa [h0] using hwidthlo) (by simpa [h0] using hwidthhi)]
      unfold paddedReverse
      congr 1
      apply value_congr
      intro i hi
      unfold reflected
      have hh:=hfd (L-1-i) (by omega)
      simpa [f,show L-1-i<L by omega] using hh.symm
    rw [h0,if_pos rfl,Int.pow_zero,Int.one_mul,hR]
    omega
  · have hbc:bc q L=1:=by omega
    have hR:(reverse10 (step N):Int)=10*rv (fun i=>(nd q i:Int)) L+1:=by
      have hh:(reverse10 (step N):Int)=rv (fun i=>(f i:Int)) (L+1):=by
        rw [rv_nat,reverse_canonical (L+1) (step N) (by omega) (by simpa [h1] using hwidthlo) (by simpa [h1] using hwidthhi)]
        unfold paddedReverse
        congr 1
        apply value_congr
        intro i hi
        unfold reflected
        exact (hfd _ (by omega)).symm
      rw [hh,rv]
      have hr:rv (fun i=>(f i:Int)) L=rv (fun i=>(nd q i:Int)) L:=by apply rv_congr;intro i hi;simp [f,hi]
      rw [hr]
      simp [f,h1]
    rw [h1,if_neg (by decide:1≠0),show (10:Int)^1=10 by decide,hR]
    omega

def shiftedDigit (P g i:Nat):Int := if g≤i then (paddedDigits P (i-g):Int) else 0
def reflectedDigit (P d i:Nat):Int := if i<d then (paddedDigits P (d-1-i):Int) else 0
def shiftedSkew (P d g i:Nat):Int := shiftedDigit P g i-reflectedDigit P d i

theorem shiftedSkew_bound (P d g i:Nat):-9≤shiftedSkew P d g i∧shiftedSkew P d g i≤9:=by
  unfold shiftedSkew shiftedDigit reflectedDigit
  have h1:=paddedDigits_bound P (i-g)
  have h2:=paddedDigits_bound P (d-1-i)
  split <;> split <;> omega

theorem shift_reflect_eq (P d g i:Nat)(hi:i<d+g):
    shiftedDigit P g i=reflectedDigit P d (d+g-1-i):=by
  unfold shiftedDigit reflectedDigit
  by_cases hh:g≤i
  · rw [if_pos hh,if_pos (by omega : d+g-1-i<d)]
    rw [show d-1-(d+g-1-i)=i-g by omega]
  · rw [if_neg hh,if_neg (by omega : ¬d+g-1-i<d)]

theorem shiftedSkew_anti (P d g i:Nat)(hi:i<d+g):
    shiftedSkew P d g i+shiftedSkew P d g (d+g-1-i)=0:=by
  unfold shiftedSkew
  rw [shift_reflect_eq P d g i hi,shift_reflect_eq P d g (d+g-1-i) (by omega),show d+g-1-(d+g-1-i)=i by omega]
  omega

theorem reflectedDigit_eval (P d g:Nat)(hg:g≤1):
    iv (reflectedDigit P d) (d+g)=rv (fun i=>(paddedDigits P i:Int)) d:=by
  have hR:iv (reflectedDigit P d) d=rv (fun i=>(paddedDigits P i:Int)) d:=by
    rw [rv_reflect]
    apply iv_congr
    intro i hi
    simp [reflectedDigit,hi]
  by_cases hh:g=0
  · simpa [hh] using hR
  · have h1:g=1:=by omega
    rw [h1,iv,hR]
    simp [reflectedDigit]

theorem shiftedDigit_eval (P d g:Nat)(hg:g≤1)(hp:P<10^d):
    iv (shiftedDigit P g) (d+g)=(10:Int)^g*(P:Int):=by
  by_cases hh:g=0
  · rw [hh,Nat.add_zero,Int.pow_zero,Int.one_mul]
    unfold shiftedDigit
    have he:iv (fun i=> if 0≤i then (paddedDigits P (i-0):Int) else 0) d=iv (fun i=>(paddedDigits P i:Int)) d:=by apply iv_congr;intro i hi;simp
    rw [he,iv_nat,paddedDigits_value _ _ hp]
  · have h1:g=1:=by omega
    rw [h1,iv_shift]
    have he:iv (fun i=>shiftedDigit P 1 (i+1)) d=iv (fun i=>(paddedDigits P i:Int)) d:=by
      apply iv_congr
      intro i hi
      simp [shiftedDigit]
    rw [he,iv_nat,paddedDigits_value _ _ hp]
    simp [shiftedDigit]

def oldMask (N L d i:Nat):Int := bc (actualRaw N L) (d-i)
def mulMask (P d i:Nat):Int := if i<d then (mc (paddedDigits P) (d-i):Int) else 0

theorem mulMask_eval (P d g:Nat)(hg:g≤1):
    iv (mulMask P d) (d+g)=rv (fun i=>(mc (paddedDigits P) (i+1):Int)) d:=by
  have he:iv (mulMask P d) d=rv (fun i=>(mc (paddedDigits P) (i+1):Int)) d:=by
    rw [rv_reflect]
    apply iv_congr
    intro i hi
    rw [mulMask,if_pos hi,show d-i=d-1-i+1 by omega]
  by_cases hh:g=0
  · simpa [hh] using he
  · have h1:g=1:=by omega
    rw [h1,iv,he]
    simp [mulMask]

theorem oldMask_eval (N L d g:Nat)(hL:0<L)(hg:g≤1)(hd:d+1=L+g):
    iv (oldMask N L d) (d+g)=if g=0 then rv (bc (actualRaw N L)) L else rv (fun i=>bc (actualRaw N L) (i+1)) L:=by
  let q:=actualRaw N L
  by_cases hh:g=0
  · have hLd:L=d+1:=by omega
    rw [hh,Nat.add_zero,if_pos rfl,hLd,rv_shift]
    have he:iv (oldMask N (d+1) d) d=rv (fun i=>bc (actualRaw N (d+1)) (i+1)) d:=by
      rw [rv_reflect]
      apply iv_congr
      intro i hi
      unfold oldMask
      rw [show d-i=d-1-i+1 by omega]
    rw [he]
    simp [bc]
  · have h1:g=1:=by omega
    have hLd:L=d:=by omega
    rw [h1,if_neg (by decide:1≠0),hLd,iv]
    have he:iv (oldMask N d d) d=rv (fun i=>bc (actualRaw N d) (i+1)) d:=by
      rw [rv_reflect]
      apply iv_congr
      intro i hi
      unfold oldMask
      rw [show d-i=d-1-i+1 by omega]
    rw [he]
    simp [oldMask,bc]

theorem actual_skew_eval (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    g≤1∧d+1=L+g∧
      iv (shiftedSkew P d g) (d+g)=9*iv (fun i=>oldMask N L d i-mulMask P d i) (d+g):=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  obtain ⟨hL,hlo,hhi⟩:=decimalLength_bounds N hn
  obtain ⟨hg,hwidth,hR⟩:=source_sum_carry N L hL hlo hhi
  obtain ⟨hd,hP,hPlo,hPhi⟩:=source_width P hp
  change g≤1 at hg
  change decimalLength (step N)=L+g at hwidth
  have hdL:d+1=L+g:=by unfold d axis;rw [←hs,hwidth];omega
  change (reverse10 (step N):Int)=(10:Int)^g*(step N:Int)-99*(if g=0 then rv (bc (actualRaw N L)) L else rv (fun i=>bc (actualRaw N L) (i+1)) L) at hR
  rw [hs,←oldMask_eval N L d g hL hg hdL] at hR
  have hR2:=reverse_eval P d hP (by omega) hPlo hPhi
  rw [←reflectedDigit_eval P d g hg,←mulMask_eval P d g hg] at hR2
  refine ⟨hg,hdL,?_⟩
  change iv (shiftedSkew P d g) (d+g)=9*iv (fun i=>oldMask N L d i-mulMask P d i) (d+g)
  unfold shiftedSkew
  rw [iv_sub,iv_sub,shiftedDigit_eval P d g hg hP]
  rw [Int.natCast_mul] at hR
  change (reverse10 (11*P):Int)=(10:Int)^g*(11*(P:Int))-99*iv (oldMask N L d) (d+g) at hR
  rw [show (10:Int)^g*(11*(P:Int))=11*((10:Int)^g*(P:Int)) by ac_rfl] at hR
  omega

theorem zero_gauge (δ e:Nat→Int)(m:Nat)
    (hd:∀i,i<m→-9≤δ i∧δ i≤9)(he:∀i,i<m→-1≤e i∧e i≤1)
    (hv:iv δ m=9*iv e m):
    let q:=fun i=>δ i-9*e i
    let a:=bc q
    a 0=0 ∧ a m=0 ∧ (∀i,i≤m→-1≤a i∧a i≤1) ∧
      (∀i,i<m→δ i=9*e i+10*a (i+1)-a i):=by
  let q:=fun i=>δ i-9*e i
  let a:=bc q
  have hq:iv q m=0:=by unfold q;rw [iv_sub,iv_mul,hv];omega
  have hwide:∀i,i≤m→-2≤a i∧a i≤1:=by
    intro i
    induction i with
    | zero=>intro _;simp [a,bc]
    | succ i ih=>
      intro hi
      have ha:=ih (by omega)
      have hh:=hd i (by omega)
      have hE:=he i (by omega)
      change -2≤(q i+bc q i)/10∧(q i+bc q i)/10≤1
      change -2≤bc q i∧bc q i≤1 at ha
      have hr:q i=δ i-9*e i:=rfl
      omega
  have hV:=bc_value q m
  rw [hq,iv_nat,show (10:Int)^m=↑((10:Nat)^m) by exact (Int.natCast_pow 10 m).symm] at hV
  have hlt:value (nd q) m<10^m:=value_lt_ten_pow _ _ (fun i _=>nd_bound _ _)
  have hm:=hwide m (by omega)
  change -2≤bc q m∧bc q m≤1 at hm
  have hEnd:bc q m=0:=by
    have hc:bc q m=(-2:Int)∨bc q m=(-1:Int)∨bc q m=0∨bc q m=1:=by omega
    rcases hc with h|h|h|h
    · rw [h,show (-2:Int)*↑((10:Nat)^m)=-(2*↑((10:Nat)^m)) by omega] at hV;omega
    · rw [h,Int.neg_mul,Int.one_mul] at hV;omega
    · exact h
    · rw [h,Int.one_mul] at hV;omega
  have hval:value (nd q) m=0:=by rw [hEnd,Int.zero_mul,Int.add_zero] at hV;omega
  have hzero:∀i,i<m→nd q i=0:=by
    have hh:=value_injective (nd q) (paddedDigits 0) m (fun i _=>nd_bound _ _) (fun i _=>paddedDigits_bound _ i)
      (by rw [hval,paddedDigits_value _ _ (Nat.pow_pos (by decide))])
    intro i hi
    rw [hh i hi,digit_formula]
    simp
  have hcol:∀i,i<m→δ i=9*e i+10*a (i+1)-a i:=by
    intro i hi
    have hh:=bc_column q i
    rw [hzero i hi] at hh
    change (0:Int)+10*a (i+1)=δ i-9*e i+a i at hh
    omega
  have ha:∀i,i≤m→-1≤a i∧a i≤1:=by
    intro i
    induction i with
    | zero=>intro _;simp [a,bc]
    | succ i ih=>
      intro hi
      have hh:=hcol i (by omega)
      have h1:=hd i (by omega)
      have h2:=he i (by omega)
      have h3:=ih (by omega)
      omega
  exact ⟨rfl,hEnd,ha,hcol⟩

theorem symmetric_gauge (δ e a:Nat→Int)(m:Nat)
    (hd:∀i,i<m→-9≤δ i∧δ i≤9)
    (he:∀i,i<m→-1≤e i∧e i≤1)
    (ha0:a 0=0)(ham:a m=0)(ha:∀i,i≤m→-1≤a i∧a i≤1)
    (hanti:∀i,i<m→δ i+δ (m-1-i)=0)
    (hcol:∀i,i<m→δ i=9*e i+10*a (i+1)-a i):
    (∀i,i≤m→a i=a (m-i)) ∧
      (∀i,i<m→e i+e (m-1-i)=-(a i+a (i+1))) ∧
      (∀i,i<m→δ i=(if a i=0∧a (i+1)=0 then 9*e i else a (i+1)-a i)):=by
  have hsym:∀i,i≤m→a i=a (m-i):=by
    intro i
    induction i with
    | zero=>intro _;simp [ha0,ham]
    | succ i ih=>
      intro hi
      have h1:=ih (by omega)
      have h2:=hcol i (by omega)
      have h3:=hcol (m-1-i) (by omega)
      have h4:=hanti i (by omega)
      have h5:=ha i (by omega)
      have h6:=ha (i+1) (by omega)
      have h7:=ha (m-1-i) (by omega)
      have h8:=ha (m-i) (by omega)
      rw [show m-1-i+1=m-i by omega] at h3
      rw [show m-(i+1)=m-1-i by omega]
      omega
  have hsum:∀i,i<m→e i+e (m-1-i)=-(a i+a (i+1)):=by
    intro i hi
    have h1:=hcol i hi
    have h2:=hcol (m-1-i) (by omega)
    have h3:=hanti i hi
    have hs1:=hsym i (by omega)
    have hs2:=hsym (i+1) (by omega)
    rw [show m-1-i+1=m-i by omega,←hs1,show m-1-i=m-(i+1) by omega,←hs2] at h2
    rw [show m-(i+1)=m-1-i by omega] at h2
    omega
  refine ⟨hsym,hsum,?_⟩
  intro i hi
  have h1:=hcol i hi
  have h2:=hsum i hi
  have h3:=hd i hi
  have h4:=he i hi
  have h5:=he (m-1-i) (by omega)
  have h6:=ha i (by omega)
  have h7:=ha (i+1) (by omega)
  split <;> omega


theorem reached_gauge (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    let m:=d+g
    let δ:=shiftedSkew P d g
    let e:=fun i=>oldMask N L d i-mulMask P d i
    let a:=bc (fun i=>δ i-9*e i)
    g≤1∧d+1=L+g∧a 0=0∧a m=0∧
      (∀i,i≤m→-1≤a i∧a i≤1)∧
      (∀i,i<m→δ i=9*e i+10*a (i+1)-a i)∧
      (∀i,i≤m→a i=a (m-i))∧
      (∀i,i<m→e i+e (m-1-i)=-(a i+a (i+1)))∧
      (∀i,i<m→δ i=if a i=0∧a (i+1)=0 then 9*e i else a (i+1)-a i) :=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  let m:=d+g
  let δ:=shiftedSkew P d g
  let e:=fun i=>oldMask N L d i-mulMask P d i
  let a:=bc (fun i=>δ i-9*e i)
  obtain ⟨hg,hL,hv⟩:=actual_skew_eval N P hn hp hs
  have hδ:∀i,i<m→-9≤δ i∧δ i≤9:=fun i _=>shiftedSkew_bound P d g i
  have he:∀i,i<m→-1≤e i∧e i≤1:=by
    intro i hi
    have h1:=actualCarry_bound N L (d-i)
    have h2:=mc_bound (paddedDigits P) (fun j=>paddedDigits_bound P j) (d-i)
    unfold e oldMask mulMask
    split <;> omega
  have hanti:∀i,i<m→δ i+δ (m-1-i)=0:=fun i hi=>shiftedSkew_anti P d g i hi
  obtain ⟨ha0,ham,ha,hcol⟩:=zero_gauge δ e m hδ he hv
  obtain ⟨hsym,hsum,hgrad⟩:=symmetric_gauge δ e a m hδ he ha0 ham ha hanti hcol
  exact ⟨hg,hL,ha0,ham,ha,hcol,hsym,hsum,hgrad⟩

theorem forbidden_reached_skew (N P:Nat)(hn:0<N)(hp:0<P)(hs:step N=11*P):
    let L:=decimalLength N
    let d:=axis P
    let g:=(bc (actualRaw N L) L).toNat
    ∀i,i<d+g→(shiftedSkew P d g i=-9∨shiftedSkew P d g i=9∨
                (-2≤shiftedSkew P d g i∧shiftedSkew P d g i≤2)):=by
  let L:=decimalLength N
  let d:=axis P
  let g:=(bc (actualRaw N L) L).toNat
  let m:=d+g
  let δ:=shiftedSkew P d g
  let e:=fun i=>oldMask N L d i-mulMask P d i
  let a:=bc (fun i=>δ i-9*e i)
  obtain ⟨hg,hL,h0,hm,ha,hc,hsym,he,hgrad⟩:=reached_gauge N P hn hp hs
  change ∀i,i<m→δ i=-9∨δ i=9∨(-2≤δ i∧δ i≤2)
  intro i hi
  change (∀j,j≤m→-1≤a j∧a j≤1) at ha
  change ∀j,j<m→δ j=(if a j=0∧a (j+1)=0 then 9*e j else a (j+1)-a j) at hgrad
  have h1:=hgrad i hi
  change δ i=(if a i=0∧a (i+1)=0 then 9*e i else a (i+1)-a i) at h1
  have h2:=ha i (by omega)
  have h3:=ha (i+1) (by omega)
  have hE:-1≤e i∧e i≤1:=by
    have h1:=actualCarry_bound N L (d-i)
    have h2:=mc_bound (paddedDigits P) (fun j=>paddedDigits_bound P j) (d-i)
    unfold e oldMask mulMask
    split <;> omega
  rw [h1]
  split <;> omega

#print axioms source_sum_carry
#print axioms actual_skew_eval
#print axioms zero_gauge
#print axioms symmetric_gauge
#print axioms reached_gauge
#print axioms forbidden_reached_skew
end Fusion196.DynamicSignedQuotientLedger
