import AntiMaskMigrationResidue
import MixedTimerCRT

namespace Fusion196.AntiMaskLaneCounts
open Lychrel196 DecimalDigits
open Fusion196.AntiMaskAdjacentRank Fusion196.AntiMaskMigrationResidue
open Fusion196.SignedBlockOracle (v v_snoc)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def count (f : Nat→Nat) : Nat→Nat
  | 0=>0
  | n+1=>count f n+f n

theorem count_congr (f g:Nat→Nat)(n:Nat)(h:∀i,i<n→f i=g i):count f n=count g n:=by
  induction n with
  | zero =>rfl
  | succ n ih => rw [count,count,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem count_add (f g:Nat→Nat)(n:Nat):
    count (fun i=>f i+g i) n=count f n+count g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [count,ih];omega

theorem count_ones (n:Nat):count (fun _=>1) n=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [count,ih]

theorem count_shift (f:Nat→Nat)(n:Nat):
    count f (n+1)=f 0+count (fun i=>f (i+1)) n:=by
  induction n with
  | zero=>simp [count]
  | succ n ih=>
    change count f (n+1)+f (n+1)=f 0+(count (fun i=>f (i+1)) n+f (n+1))
    rw [ih];omega

theorem count_reflect (f:Nat→Nat)(n:Nat):
    count (fun i=>f (n-1-i)) n=count f n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [count_shift]
    simp only [Nat.add_sub_cancel,Nat.sub_zero]
    have he:count (fun i=>f (n-(i+1))) n=count (fun i=>f (n-1-i)) n:=by
      apply count_congr
      intro i hi
      rw [show n-(i+1)=n-1-i by omega]
    rw [he,ih,count]
    omega

theorem count_threshold (q a:Nat):
    count (fun l=>if l<a then 1 else 0) q=min q a:=by
  induction q with
  | zero=>simp [count]
  | succ q ih=>
    rw [count,ih]
    by_cases h:q<a
    · rw [if_pos h,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    · rw [if_neg h,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),Nat.add_zero]

theorem count_shifted_threshold (q a:Nat)(hq:0<q):
    count (fun l=>if 0<l∧l≤a then 1 else 0) q=min (q-1) a:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
  rw [count_shift,show k+1-1=k by omega]
  simp only [Nat.lt_irrefl,false_and,if_false,Nat.zero_add]
  have he:count (fun i=>if 0<i+1∧i+1≤a then 1 else 0) k=
      count (fun i=>if i<a then 1 else 0) k:=by
    apply count_congr
    intro i hi
    by_cases hh:i<a
    · rw [if_pos (by omega),if_pos hh]
    · rw [if_neg (by omega),if_neg hh]
  rw [he,count_threshold]

/-- A lane-residue word. The low half of each lane is independently chosen,
the opposite half is the literal complemented reflection across the full
finite word. -/
def targetCount (r A C k u:Nat):Nat :=
  if u=0 then A+k else if u=r-1 then C-k else if u%2=0 then A else C

def lowBit (r A C k u l:Nat):Nat :=
  if u=0 then if 0<l∧l≤A+k then 1 else 0
  else if l<targetCount r A C k u then 1 else 0

def laneBit (p q A C k u l:Nat):Nat :=
  if u<p then lowBit (2*p) A C k u l
  else 1-lowBit (2*p) A C k (2*p-1-u) (q-1-l)

def word (p q A C k i:Nat):Nat :=
  if i<q*(2*p) then laneBit p q A C k (i%(2*p)) (i/(2*p)) else 0

private theorem lowBit_le (r A C k u l:Nat):lowBit r A C k u l≤1:=by
  unfold lowBit;split
  · split <;> decide
  · split <;> decide

private theorem laneBit_le (p q A C k u l:Nat):laneBit p q A C k u l≤1:=by
  unfold laneBit
  split
  · exact lowBit_le _ _ _ _ _ _
  · omega

theorem word_bit (p q A C k i:Nat):word p q A C k i≤1:=by
  unfold word
  split
  · exact laneBit_le _ _ _ _ _ _ _
  · decide

private theorem block_mod (r l u:Nat)(hu:u<r):(l*r+u)%r=u:=by
  rw [Nat.mul_comm l r,Nat.mul_add_mod,Nat.mod_eq_of_lt hu]
private theorem block_div (r l u:Nat)(hr:0<r)(hu:u<r):(l*r+u)/r=l:=by
  rw [Nat.mul_comm l r,Nat.mul_add_div hr,Nat.div_eq_of_lt hu,Nat.add_zero]

theorem word_lane (p q A C k u l:Nat)(hp:0<p)(hu:u<2*p)(hl:l<q):
    word p q A C k (l*(2*p)+u)=laneBit p q A C k u l:=by
  have hh:=Nat.mul_le_mul_right (2*p) (show l+1≤q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hh
  unfold word
  rw [if_pos (by omega),block_mod _ _ _ hu,block_div _ _ _ (by omega) hu]

private theorem reflected_idx (r q u l:Nat)(hu:u<r)(hl:l<q):
    q*r-1-(l*r+u)=(q-1-l)*r+(r-1-u):=by
  have h1:(q-1-l)*r+(l*r+r)=q*r:=by
    calc
      _=((q-1-l)+l+1)*r:=by simp only [Nat.add_mul,Nat.one_mul];ac_rfl
      _=_:=by rw [show q-1-l+l+1=q by omega]
  omega

private theorem lane_anti (p q A C k u l:Nat)(hu:u<2*p)(hl:l<q):
    laneBit p q A C k u l+laneBit p q A C k (2*p-1-u) (q-1-l)=1:=by
  unfold laneBit
  by_cases he:u<p
  · rw [if_pos he,if_neg (by omega),show 2*p-1-(2*p-1-u)=u by omega,
      show q-1-(q-1-l)=l by omega]
    have hh:=lowBit_le (2*p) A C k u l
    omega
  · rw [if_neg he,if_pos (by omega)]
    have hh:=lowBit_le (2*p) A C k (2*p-1-u) (q-1-l)
    omega

theorem make_word (p q A C k:Nat)(hp:2≤p)(hQ:q=A+C)(hA:0<A)(hC:k<C):
    Word (q*(2*p)-1) (word p q A C k):=by
  have hq:1<q:=by omega
  have hm:4≤q*(2*p):=by
    have he:=Nat.mul_le_mul (show 1≤q by omega) (show 4≤2*p by omega)
    simp only [Nat.one_mul] at he;exact he
  refine ⟨by omega,word_bit _ _ _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    simp [word,show ¬i<q*(2*p) by omega]
  · intro i hi
    let l:=i/(2*p)
    let u:=i%(2*p)
    have hu:u<2*p:=Nat.mod_lt i (by omega)
    have hl:l<q:=(Nat.div_lt_iff_lt_mul (by omega : 0<2*p)).2 (by omega)
    have he:l*(2*p)+u=i:=by simpa [l,u,Nat.mul_comm] using Nat.div_add_mod i (2*p)
    have hl2:q-1-l<q:=Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    have hu2:2*p-1-u<2*p:=by omega
    rw [←he,reflected_idx (2*p) q u l hu hl,
      word_lane _ _ _ _ _ u l (by omega) hu hl,
      word_lane _ _ _ _ _ (2*p-1-u) (q-1-l) (by omega) hu2 hl2]
    exact lane_anti _ _ _ _ _ _ _ hu hl
  · have he:=word_lane p q A C k 0 0 (by omega) (by omega) (by omega)
    simpa [laneBit,lowBit,show 0<p by omega] using he
  · have he:=word_lane p q A C k 1 0 (by omega) (by omega) (by omega)
    simpa [laneBit,lowBit,targetCount,show 1<p by omega,show 1≠2*p-1 by omega,show 0<C by omega] using he

def laneSum (b:Nat→Nat)(r q u:Nat):Nat:=count (fun l=>b (l*r+u)) q

private theorem count_low (r q A C k u:Nat)(hq:q=A+C)(hA:0<A)(hC:k<C):
    count (lowBit r A C k u) q=targetCount r A C k u:=by
  by_cases hz:u=0
  · subst u
    change count (fun l=>if 0<l∧l≤A+k then 1 else 0) q=A+k
    rw [count_shifted_threshold _ _ (by omega),Nat.min_eq_right (by omega)]
  · have hh:count (lowBit r A C k u) q=count (fun l=>if l<targetCount r A C k u then 1 else 0) q:=by
      apply count_congr
      intro i _
      simp [lowBit,hz]
    rw [hh,count_threshold,Nat.min_eq_right]
    unfold targetCount
    split
    · omega
    · split
      · omega
      · split <;> omega

private theorem count_upper (p q A C k u:Nat)(hQ:q=A+C)(hA:0<A)(hC:k<C)
    (_hp:u<2*p)(hu:p≤u):
    count (laneBit p q A C k u) q=q-targetCount (2*p) A C k (2*p-1-u):=by
  have he:count (fun l=>laneBit p q A C k u l + lowBit (2*p) A C k (2*p-1-u) (q-1-l)) q=q:=by
    apply Eq.trans _ (count_ones q)
    apply count_congr
    intro l hl
    unfold laneBit
    rw [if_neg (by omega)]
    have hb:=lowBit_le (2*p) A C k (2*p-1-u) (q-1-l)
    omega
  rw [count_add,count_reflect,count_low _ _ _ _ _ _ hQ hA hC] at he
  omega

private theorem count_reflected_target (p q A C k u:Nat)(hp:0<p)(hu:u<2*p)
    (hQ:q=A+C)(hC:k≤C):
    targetCount (2*p) A C k u+targetCount (2*p) A C k (2*p-1-u)=q:=by
  by_cases h0:u=0
  · subst u;simp [targetCount,show 2*p-1≠0 by omega];omega
  · by_cases h1:u=2*p-1
    · subst u
      simp [targetCount,show 2*p-1≠0 by omega];omega
    · have h2:2*p-1-u≠0:=by omega
      have h3:2*p-1-u≠2*p-1:=by omega
      simp only [targetCount,h0,h1,h2,h3,if_false]
      by_cases hm:u%2=0
      · rw [if_pos hm,if_neg (by omega)];omega
      · rw [if_neg hm,if_pos (by omega)];omega

theorem exact_lane_counts (p q A C k u:Nat)(hp:2≤p)(hu:u<2*p)
    (hQ:q=A+C)(hA:0<A)(hC:k<C):
    laneSum (word p q A C k) (2*p) q u=targetCount (2*p) A C k u:=by
  unfold laneSum
  rw [show count (fun l=>word p q A C k (l*(2*p)+u)) q=count (laneBit p q A C k u) q by
    apply count_congr
    intro l hl
    exact word_lane _ _ _ _ _ _ _ (by omega) hu hl]
  by_cases h:u<p
  · rw [show count (laneBit p q A C k u) q=count (lowBit (2*p) A C k u) q by
      apply count_congr
      intro i _
      simp [laneBit,h]]
    exact count_low _ _ _ _ _ _ hQ hA hC
  · rw [count_upper _ _ _ _ _ _ hQ hA hC hu (by omega)]
    have he:=count_reflected_target p q A C k u (by omega) hu hQ (by omega)
    omega


/-- Signed-base polynomial evaluation of an ordinary finite coefficient word. -/
def ipoly (P:Int)(a:Nat→Nat):Nat→Int
  | 0=>0
  | n+1=>ipoly P a n+(a n:Int)*P^n

theorem ipoly_congr (P:Int)(a b:Nat→Nat)(n:Nat)(h:∀i,i<n→a i=b i):
    ipoly P a n=ipoly P b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ipoly,ipoly,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem ipoly_add (P:Int)(a b:Nat→Nat)(n:Nat):
    ipoly P (fun i=>a i+b i) n=ipoly P a n+ipoly P b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [ipoly,ih,Int.natCast_add,Int.add_mul];omega

theorem ipoly_mul (P:Int)(a:Nat→Nat)(c n:Nat):
    ipoly P (fun i=>c*a i) n=(c:Int)*ipoly P a n:=by
  induction n with
  | zero=>simp [ipoly]
  | succ n ih=>simp only [ipoly,ih,Int.natCast_mul,Int.mul_add,Int.mul_assoc]

theorem ipoly_v (P d:Nat)(a:Nat→Nat):ipoly P a (d+1)=(v P a d:Int):=by
  induction d with
  | zero=>simp [ipoly,v]
  | succ d ih=>rw [ipoly,ih,v_snoc];simp [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]

private theorem ipow_add (P:Int)(a b:Nat):P^(a+b)=P^a*P^b:=by
  induction b with
  | zero=>simp
  | succ b ih=>rw [show a+(b+1)=a+b+1 by omega,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

private theorem ipow_mul (P:Int)(a b:Nat):P^(a*b)=(P^a)^b:=by
  induction b with
  | zero=>simp
  | succ b ih=>rw [Nat.mul_add,Nat.mul_one,ipow_add,ih,Int.pow_succ]

theorem ipoly_split (P:Int)(a:Nat→Nat)(l n:Nat):
    ipoly P a (l+n)=ipoly P a l+P^l*ipoly P (fun i=>a (l+i)) n:=by
  induction n with
  | zero=>simp [ipoly]
  | succ n ih=>
    rw [show l+(n+1)=l+n+1 by omega,ipoly,ih,ipoly,ipow_add,Int.mul_add]
    rw [show (a (l+n):Int)*(P^l*P^n)=P^l*((a (l+n):Int)*P^n) by ac_rfl]
    omega

theorem aggregate_cong (M:Nat)(P:Int)(b:Nat→Nat)(r q:Nat)
    (hz:Cong M (P^r) 1):
    Cong M (ipoly P b (q*r)) (ipoly P (laneSum b r q) r):=by
  induction q with
  | zero =>
    have hz0:∀ n,ipoly P (fun _=>0) n=0:=by
      intro n;induction n with
      | zero=>rfl
      | succ n ih=>simp [ipoly,ih]
    have he:ipoly P (laneSum b r 0) r=0:=by
      rw [←hz0 r]
      apply ipoly_congr
      intro i _
      rfl
    simp [ipoly,he,cong_refl]
  | succ q ih =>
    rw [Nat.add_mul,Nat.one_mul,ipoly_split]
    have hh:Cong M (P^(q*r)) 1:=by
      have he:=cong_pow hz q
      rw [←ipow_mul,Nat.mul_comm] at he
      have hOne:∀ n:Nat,(1:Int)^n=1:=by
        intro n;induction n with
        | zero=>rfl
        | succ n ih=>rw [Int.pow_succ,ih,Int.mul_one]
      rwa [hOne q] at he
    have hshift:=cong_mul_const hh (ipoly P (fun i=>b (q*r+i)) r)
    rw [Int.mul_one,Int.mul_comm] at hshift
    have he:ipoly P (laneSum b r (q+1)) r=
        ipoly P (laneSum b r q) r+ipoly P (fun i=>b (q*r+i)) r:=by
      rw [←ipoly_add]
      apply ipoly_congr
      intro i hi
      rfl
    rw [he]
    exact cong_add ih hshift

def altCount (A C i:Nat):Nat := if i%2=0 then A else C
def pulse (j k i:Nat):Nat := if i=j then k else 0

theorem ipoly_pulse (P:Int)(j k n:Nat):
    ipoly P (pulse j k) n=if j<n then (k:Int)*P^j else 0:=by
  induction n with
  | zero=>simp [ipoly]
  | succ n ih=>
    rw [ipoly,ih]
    by_cases hj:j=n
    · subst j;simp [pulse]
    · by_cases hh:j<n
      · simp [pulse,hj,show n≠j by omega,hh,show j<n+1 by omega]
      · simp [pulse,hj,show n≠j by omega,hh,show ¬j<n+1 by omega]

theorem target_balance (P:Int)(r A C k:Nat)(hr:2≤r)(hC:k≤C)(heven:r%2=0):
    ipoly P (targetCount r A C k) r+(k:Int)*P^(r-1)=ipoly P (altCount A C) r+(k:Int):=by
  have he:=ipoly_congr P (fun i=>targetCount r A C k i+pulse (r-1) k i)
    (fun i=>altCount A C i+pulse 0 k i) r (by
      intro i hi
      by_cases h0:i=0
      · subst i;simp [targetCount,pulse,altCount,show 0≠r-1 by omega]
      · by_cases h1:i=r-1
        · subst i
          simp [targetCount,pulse,altCount,show r-1≠0 by omega,show (r-1)%2≠0 by omega]
          omega
        · simp [targetCount,pulse,altCount,h0,h1])
  rw [ipoly_add,ipoly_add,ipoly_pulse,ipoly_pulse,if_pos (by omega),if_pos (by omega),Int.pow_zero,Int.mul_one] at he
  exact he

theorem alt_geom (P:Int)(A C p:Nat):
    (P^2-1)*ipoly P (altCount A C) (2*p)=((A:Int)+P*C)*(P^(2*p)-1):=by
  induction p with
  | zero=>simp [ipoly]
  | succ p ih=>
    rw [show 2*(p+1)=2*p+2 by omega,ipoly,ipoly]
    simp only [altCount,show (2*p)%2=0 by omega,if_true,show (2*p+1)%2≠0 by omega,if_false]
    rw [show P^(2*p+2)=P^(2*p)*P^2 by rw [ipow_add],Int.pow_succ P (2*p)]
    have he:ipoly P (altCount A C) (2*p)+(A:Int)*P^(2*p)+(C:Int)*(P^(2*p)*P)=
        ipoly P (altCount A C) (2*p)+((A:Int)+P*C)*P^(2*p):=by rw [Int.add_mul];ac_rfl
    rw [he,Int.mul_add,ih]
    rw [show (P^2-1)*(((A:Int)+P*C)*P^(2*p))=((A:Int)+P*C)*(P^(2*p)*(P^2-1)) by ac_rfl]
    rw [←Int.mul_add]
    congr 1
    rw [Int.mul_sub,Int.mul_one]
    omega

theorem alt_negative (A C p:Nat):
    ipoly (-1) (altCount A C) (2*p)=(p:Int)*((A:Int)-C):=by
  have hn:(n:Nat)→(-1:Int)^(2*n)=1:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>rw [show 2*(n+1)=2*n+2 by omega,ipow_add,ih];decide
  induction p with
  | zero=>simp [ipoly]
  | succ p ih=>
    rw [show 2*(p+1)=2*p+2 by omega,ipoly,ipoly]
    simp only [altCount,show (2*p)%2=0 by omega,if_true,show (2*p+1)%2≠0 by omega,if_false]
    rw [Int.pow_succ,hn,Int.mul_one,Int.one_mul,ih]
    simp only [Int.natCast_succ,Int.add_mul]
    omega


private theorem pow_one_cong (M:Nat)(P:Int)(n:Nat)(h:Cong M P 1):Cong M (P^n) 1:=by
  have he:=cong_pow h n
  have ho:∀ i:Nat,(1:Int)^i=1:=by
    intro i;induction i with
    | zero=>rfl
    | succ i ih=>rw [Int.pow_succ,ih,Int.mul_one]
  rwa [ho n] at he

private theorem decimal_cong (r:Nat):
    Cong (10^r-1) (10^r:Int) 1:=by
  unfold Cong
  refine ⟨1,?_⟩
  rw [Int.mul_one,Int.ofNat_sub (show 1≤(10:Nat)^r by exact Nat.pow_pos (by decide)),Int.natCast_pow]
  rfl

private theorem aggregate_target (p q A C k:Nat)(hp:2≤p)(hQ:q=A+C)(hA:0<A)(hC:k<C)
    (P:Int)(M:Nat)(hz:Cong M (P^(2*p)) 1):
    Cong M (ipoly P (word p q A C k) (q*(2*p))) (ipoly P (targetCount (2*p) A C k) (2*p)):=by
  have he:=aggregate_cong M P (word p q A C k) (2*p) q hz
  have hv:=ipoly_congr P (laneSum (word p q A C k) (2*p) q) (targetCount (2*p) A C k) (2*p)
    (fun u hu=>exact_lane_counts _ _ _ _ _ _ hp hu hQ hA hC)
  rwa [hv] at he

theorem decimal_target (p A C k:Nat)(hp:2≤p)(hC:k≤C)
    (hK:Cong (10^(2*p)-1) (891*(k:Int)) 990):
    Cong (10^(2*p)-1) (99*ipoly 10 (targetCount (2*p) A C k) (2*p)) 99:=by
  let r:=2*p
  let M:=10^r-1
  let U:=ipoly 10 (altCount A C) r
  let V:=ipoly 10 (targetCount r A C k) r
  have hB:=alt_geom 10 A C p
  change (99:Int)*U=((A:Int)+10*C)*(10^r-1) at hB
  have hT:=target_balance 10 r A C k (by unfold r;omega) hC (by unfold r;omega)
  change V+(k:Int)*10^(r-1)=U+k at hT
  have hpow:10^(r-1)*10=(10:Int)^r:=by rw [←Int.pow_succ,show r-1+1=r by unfold r;omega]
  have he:990*V-891*(k:Int)=990*U-99*(k:Int)*(10^r-1):=by
    have hh:=congrArg (fun n:Int=>990*n) hT
    change 990*(V+(k:Int)*10^(r-1))=990*(U+k) at hh
    rw [Int.mul_add,Int.mul_add] at hh
    have hn:990*((k:Int)*10^(r-1))=99*(k:Int)*(10^r):=by
      rw [←hpow,show (990:Int)=99*10 by decide];ac_rfl
    rw [hn] at hh
    rw [Int.mul_sub,Int.mul_one]
    omega
  have hM:(M:Int)=(10:Int)^r-1:=by
    unfold M
    rw [Int.ofNat_sub (show 1≤(10:Nat)^r by exact Nat.pow_pos (by decide)),Int.natCast_pow];rfl
  have h1:Cong M (990*V) (891*(k:Int)):=by
    unfold Cong
    rw [he,show (990:Int)*U=10*(99*U) by rw [show (990:Int)=10*99 by decide,Int.mul_assoc],
      hB,←hM]
    refine ⟨10*((A:Int)+10*C)-99*(k:Int),?_⟩
    rw [Int.mul_sub]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have h2:=cong_trans h1 hK
  have h3:=cong_mul_const h2 ((10:Int)^(r-1))
  have h4:Cong M ((10:Int)^r*(99*V)) ((10:Int)^r*99):=by
    rw [←hpow]
    rw [show (990:Int)=10*99 by decide] at h3
    simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using h3
  have hR:=decimal_cong r
  have h5:=cong_mul_const hR (99*V)
  have h6:=cong_mul_const hR 99
  rw [Int.mul_one,Int.mul_comm (99*V)] at h5
  rw [Int.mul_one,Int.mul_comm 99] at h6
  exact cong_trans (cong_symm h5) (cong_trans h4 h6)

theorem word_residue (p q A C k:Nat)(hp:2≤p)(hQ:q=A+C)(hA:0<A)(hC:k<C)
    (hK:Cong (10^(2*p)-1) (891*(k:Int)) 990):
    Cong (10^(2*p)-1) (99*(v 10 (word p q A C k) (q*(2*p)-1):Int))
      (15*(10^(q*(2*p)):Int)+84):=by
  let r:=2*p
  let m:=q*r
  let d:=m-1
  let M:=10^r-1
  have hm:0<m:=by unfold m r;exact Nat.mul_pos (by omega) (by omega)
  have hdm:d+1=m:=by unfold d;omega
  have hR:=decimal_cong r
  have hAgt:=aggregate_target p q A C k hp hQ hA hC 10 M hR
  have hT:=decimal_target p A C k hp (by omega) hK
  have h1:=cong_trans (cong_mul_const hAgt 99) hT
  have hpow:=pow_one_cong M (10^r) q hR
  rw [←ipow_mul,Nat.mul_comm] at hpow
  have h2:=cong_add (cong_mul_const hpow 15) (cong_refl M 84)
  have he:ipoly 10 (word p q A C k) m=(v 10 (word p q A C k) d:Int):=by
    rw [←hdm]
    exact ipoly_v 10 d (word p q A C k)
  change Cong M (99*ipoly 10 (word p q A C k) m) 99 at h1
  rw [he] at h1
  change Cong M (15*(10^m:Int)+84) 99 at h2
  exact cong_trans h1 (cong_symm h2)

theorem base_cong (M:Nat)(P Q:Int)(b:Nat→Nat)(n:Nat)(h:Cong M P Q):
    Cong M (ipoly P b n) (ipoly Q b n):=by
  induction n with
  | zero=>exact cong_refl _ _
  | succ n ih=>rw [ipoly,ipoly];exact cong_add ih (cong_mul_const (cong_pow h n) (b n:Int))

private theorem neg_pow_even (p:Nat):(-1:Int)^(2*p)=1:=by
  induction p with
  | zero=>rfl
  | succ p ih=>rw [show 2*(p+1)=2*p+2 by omega,ipow_add,ih];decide

private theorem neg_pow_odd (p:Nat)(hp:0<p):(-1:Int)^(2*p-1)=-1:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:p≠0)
  rw [show 2*(j+1)-1=2*j+1 by omega,Int.pow_succ,neg_pow_even]
  decide

theorem alt_target (p A C k:Nat)(hp:2≤p)(hC:k≤C)(hAC:p*A+2*k=p*C+5):
    ipoly (-1) (targetCount (2*p) A C k) (2*p)=5:=by
  have hT:=target_balance (-1) (2*p) A C k (by omega) hC (by omega)
  rw [neg_pow_odd _ (by omega),alt_negative,Int.mul_neg,Int.mul_one,Int.mul_sub] at hT
  have hc:=congrArg (fun n:Nat=>(n:Int)) hAC
  simp only [Int.natCast_add,Int.natCast_mul] at hc
  omega

theorem word_alt_cong (s p q A C k:Nat)(hp:2≤p)(hQ:q=A+C)(hA:0<A)(hC:k<C)
    (hAC:p*A+2*k=p*C+5):
    Cong (10^s+1) (ipoly (10^s:Int) (word p q A C k) (q*(2*p))) 5:=by
  let M:=10^s+1
  have hP:Cong M (10^s:Int) (-1):=by
    unfold Cong
    refine ⟨1,?_⟩
    rw [Int.mul_one]
    unfold M
    simp [Int.natCast_add,Int.natCast_pow,Int.sub_neg]
  have hN:Cong M ((-1:Int)^(2*p)) 1:=by rw [neg_pow_even];exact cong_refl _ _
  have h1:=base_cong M (10^s) (-1) (word p q A C k) (q*(2*p)) hP
  have h2:=aggregate_target p q A C k hp hQ hA hC (-1) M hN
  rw [alt_target p A C k hp (by omega) hAC] at h2
  exact cong_trans h1 h2

#print axioms word_residue
#print axioms word_alt_cong
end Fusion196.AntiMaskLaneCounts