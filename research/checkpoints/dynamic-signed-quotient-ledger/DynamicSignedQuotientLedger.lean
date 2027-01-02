import CompressedRankBridge
import P196.Foundations.SafeComponent

namespace Fusion196.DynamicSignedQuotientLedger
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

def iv (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => iv f n+f n*10^n

def rv (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => 10*rv f n+f n

def sm (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sm f n+f n

theorem iv_congr (f g : Nat → Int)(n : Nat)(h : ∀i,i<n→f i=g i) : iv f n=iv g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iv,iv,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem rv_congr (f g : Nat → Int)(n : Nat)(h : ∀i,i<n→f i=g i) : rv f n=rv g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [rv,rv,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sm_congr (f g : Nat → Int)(n : Nat)(h : ∀i,i<n→f i=g i) : sm f n=sm g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sm,sm,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem iv_add (f g : Nat → Int)(n : Nat) : iv (fun i=>f i+g i) n=iv f n+iv g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iv,ih,Int.add_mul];omega

theorem rv_add (f g : Nat → Int)(n : Nat) : rv (fun i=>f i+g i) n=rv f n+rv g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [rv,ih,Int.mul_add];omega

theorem iv_mul (c : Int)(f : Nat → Int)(n : Nat):iv (fun i=>c*f i) n=c*iv f n := by
  induction n with
  | zero=>simp [iv]
  | succ n ih=>simp only [iv,ih,Int.mul_add,Int.mul_assoc]

theorem rv_mul (c : Int)(f : Nat → Int)(n : Nat):rv (fun i=>c*f i) n=c*rv f n := by
  induction n with
  | zero=>simp [rv]
  | succ n ih=>
    simp only [rv,ih,Int.mul_add]
    rw [show 10*(c*rv f n)=c*(10*rv f n) by ac_rfl]

theorem iv_sub (f g : Nat → Int)(n : Nat):iv (fun i=>f i-g i) n=iv f n-iv g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iv,ih,Int.sub_mul];omega

theorem rv_sub (f g : Nat → Int)(n : Nat):rv (fun i=>f i-g i) n=rv f n-rv g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [rv,ih,Int.mul_sub];omega

theorem sm_add (f g : Nat → Int)(n : Nat):sm (fun i=>f i+g i) n=sm f n+sm g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [sm,ih];omega

theorem sm_sub (f g : Nat → Int)(n : Nat):sm (fun i=>f i-g i) n=sm f n-sm g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [sm,ih];omega

theorem sm_mul (c : Int)(f : Nat → Int)(n : Nat):sm (fun i=>c*f i) n=c*sm f n:=by
  induction n with
  | zero=>simp [sm]
  | succ n ih=>simp only [sm,ih,Int.mul_add]

theorem iv_shift (f : Nat → Int)(n : Nat):iv f (n+1)=f 0+10*iv (fun i=>f (i+1)) n:=by
  induction n with
  | zero=>simp [iv]
  | succ n ih=>
    rw [iv,ih]
    simp only [iv,Int.mul_add,Int.pow_succ]
    ac_rfl

theorem rv_shift (f : Nat → Int)(n : Nat):rv f (n+1)=f 0*10^n+rv (fun i=>f (i+1)) n:=by
  induction n with
  | zero=>simp [rv]
  | succ n ih=>
    rw [rv,ih]
    simp only [rv,Int.mul_add,Int.pow_succ]
    ac_rfl

theorem sm_shift (f : Nat → Int)(n : Nat):sm f (n+1)=f 0+sm (fun i=>f (i+1)) n:=by
  induction n with
  | zero=>simp [sm]
  | succ n ih=>rw [sm,ih,sm];omega

theorem rv_reflect (f : Nat → Int)(n : Nat):rv f n=iv (fun i=>f (n-1-i)) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [rv,ih,iv_shift]
    have h:iv (fun i=>f (n-1-i)) n=iv (fun i=>f (n+1-1-(i+1))) n:=by
      apply iv_congr
      intro i hi
      congr 1
      omega
    rw [h]
    simp only [Nat.sub_zero,Nat.add_sub_cancel]
    omega

theorem sm_reflect (f : Nat → Int)(n : Nat):sm (fun i=>f (n-1-i)) n=sm f n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [sm_shift,sm]
    have h:sm (fun i=>f (n+1-1-(i+1))) n=sm (fun i=>f (n-1-i)) n:=by
      apply sm_congr
      intro i hi
      congr 1
      omega
    rw [h,ih]
    simp only [Nat.sub_zero,Nat.add_sub_cancel]
    omega

theorem iv_nat (f : Nat → Nat)(n : Nat):iv (fun i=> (f i:Int)) n=(value f n:Int):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iv,value,ih,Int.natCast_add,Int.natCast_mul,Int.natCast_pow];rfl

theorem rv_nat (f : Nat → Nat)(n : Nat):rv (fun i=>(f i:Int)) n=(value (reflected f n) n:Int):=by
  rw [rv_reflect]
  exact iv_nat _ _

def prev (p : Nat → Nat)(i : Nat) : Nat := if i=0 then 0 else p (i-1)

def mc (p : Nat → Nat) : Nat → Nat
  | 0=>0
  | i+1=>(p i+prev p i+mc p i)/10

def md (p : Nat → Nat)(i : Nat):Nat := (p i+prev p i+mc p i)%10

theorem mc_bound (p : Nat → Nat)(h : ∀i,p i≤9)(i : Nat):mc p i≤1:=by
  induction i with
  | zero=>simp [mc]
  | succ i ih=>
    have h1:=h i
    have h2:prev p i≤9:=by unfold prev;split;omega;exact h _
    simp only [mc]
    omega

theorem md_bound (p : Nat → Nat)(i : Nat):md p i≤9:=by unfold md;omega

theorem mc_column (p : Nat → Nat)(i : Nat):
    md p i+10*mc p (i+1)=p i+prev p i+mc p i:=by
  unfold md
  rw [mc]
  exact Nat.mod_add_div _ _

theorem mc_value (p : Nat → Nat)(n : Nat):
    value (md p) n+mc p n*10^n=value p n+value (prev p) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:=congrArg (fun x:Nat=>x*10^n) (mc_column p n)
    simp only [Nat.add_mul,Nat.mul_assoc] at h
    simp only [value,Nat.pow_succ]
    rw [show mc p (n+1)*(10^n*10)=10*(mc p (n+1)*10^n) by ac_rfl]
    have he:10*mc p (n+1)*10^n=10*(mc p (n+1)*10^n):=by ac_rfl
    omega

theorem prev_value (p : Nat → Nat)(d : Nat):value (prev p) (d+1)=10*value p d:=by
  rw [value_shift]
  have h:value (fun i=>prev p (i+1)) d=value p d:=by
    apply value_congr
    intro i hi
    simp [prev]
  rw [h]
  simp [prev]

theorem digit_formula (n i : Nat):paddedDigits n i=n/10^i%10:=by
  induction i generalizing n with
  | zero=>simp [paddedDigits]
  | succ i ih=>rw [paddedDigits,ih,Nat.div_div_eq_div_mul,Nat.pow_succ];rw [Nat.mul_comm]

theorem digit_high_zero (n d : Nat)(h:n<10^d):paddedDigits n d=0:=by rw [digit_formula,Nat.div_eq_of_lt h]

theorem mul_actual (P d : Nat)(hp:P<10^d)(hn:11*P<10^(d+1)):
    let p:=paddedDigits P
    mc p (d+1)=0 ∧ value (md p) (d+1)=11*P ∧
      ∀i,i<d+1→md p i=paddedDigits (11*P) i := by
  let p:=paddedDigits P
  have hp0:p d=0:=digit_high_zero P d hp
  have hV:value p (d+1)=P:=by rw [value,hp0,Nat.zero_mul,Nat.add_zero,paddedDigits_value P d hp]
  have hM:=mc_value p (d+1)
  rw [hV,prev_value,paddedDigits_value P d hp] at hM
  have hC:mc p (d+1)=0:=by
    by_cases he:mc p (d+1)=0
    · exact he
    · have hm:10^(d+1)≤mc p (d+1)*10^(d+1):=by
        have h:=Nat.mul_le_mul_right (10^(d+1)) (show 1≤mc p (d+1) by omega)
        simpa using h
      omega
  have hVn:value (md p) (d+1)=11*P:=by rw [hC,Nat.zero_mul,Nat.add_zero] at hM;omega
  exact ⟨hC,hVn,value_injective (md p) (paddedDigits (11*P)) (d+1)
    (fun i _=>md_bound p i) (fun i _=>paddedDigits_bound _ i)
    (by rw [hVn,paddedDigits_value _ _ hn])⟩

def raw (p : Nat → Nat)(d i : Nat):Int := (p i:Int)+(p (d-1-i):Int)-9*(mc p (d-i):Int)

theorem raw_range (p : Nat → Nat)(d i : Nat)(h:∀j,p j≤9):
    -9≤raw p d i ∧ raw p d i≤18:=by
  have h0:=h i
  have h1:=h (d-1-i)
  have h2:=mc_bound p h (d-i)
  unfold raw
  omega

theorem raw_eval (P d : Nat)(hp:P<10^d):
    iv (raw (paddedDigits P) d) d=(P:Int)+rv (fun i=>(paddedDigits P i:Int)) d-
       9*rv (fun i=>(mc (paddedDigits P) (i+1):Int)) d:=by
  let p:=paddedDigits P
  unfold raw
  rw [iv_sub,iv_add,iv_nat,paddedDigits_value _ _ hp,iv_mul,rv_reflect,rv_reflect]
  congr 1
  congr 1
  apply iv_congr
  intro i hi
  rw [show d-1-i+1=d-i by omega]

theorem reverse_eval (P d : Nat)(hp:P<10^d)(hn0:0<11*P)
    (hn1:10^d≤11*P)(hn2:11*P<10^(d+1)):
    (reverse10 (11*P):Int)=11*rv (fun i=>(paddedDigits P i:Int)) d-
      99*rv (fun i=>(mc (paddedDigits P) (i+1):Int)) d:=by
  let p:=paddedDigits P
  obtain ⟨hC,hV,hD⟩:=mul_actual P d hp hn2
  have hP:p d=0:=digit_high_zero P d hp
  have hEq:rv (fun i=>(md p i:Int)) (d+1)=(reverse10 (11*P):Int):=by
    rw [rv_nat,reverse_canonical (d+1) (11*P) (by omega) (by simpa using hn1) hn2]
    unfold paddedReverse
    congr 1
    apply value_congr
    intro i hi
    unfold reflected
    exact hD _ (by omega)
  have hcol:∀i, (md p i:Int)=(p i:Int)+(prev p i:Int)+(mc p i:Int)-10*(mc p (i+1):Int):=by
    intro i
    have h:=mc_column p i
    omega
  rw [←hEq,rv_congr _ (fun i=>(p i:Int)+(prev p i:Int)+(mc p i:Int)-10*(mc p (i+1):Int)) _ (fun i _=>hcol i),rv_sub,rv_add,rv_add,rv_mul]
  have h1:rv (fun i=>(p i:Int)) (d+1)=10*rv (fun i=>(p i:Int)) d:=by rw [rv,hP];simp
  have h2:rv (fun i=>(prev p i:Int)) (d+1)=rv (fun i=>(p i:Int)) d:=by
    rw [rv_shift]
    have h:rv (fun i=>(prev p (i+1):Int)) d=rv (fun i=>(p i:Int)) d:=by
      apply rv_congr
      intro i hi
      simp [prev]
    rw [h]
    simp [prev]
  have h3:rv (fun i=>(mc p i:Int)) (d+1)=rv (fun i=>(mc p (i+1):Int)) d:=by rw [rv_shift];simp [mc]
  have h4:rv (fun i=>(mc p (i+1):Int)) (d+1)=10*rv (fun i=>(mc p (i+1):Int)) d:=by rw [rv,hC];simp
  rw [h1,h2,h3,h4]
  change _=11*rv (fun i=>(p i:Int)) d-99*rv (fun i=>(mc p (i+1):Int)) d
  omega

theorem step_eval (P d : Nat)(hp:P<10^d)(hn0:0<11*P)
    (hn1:10^d≤11*P)(hn2:11*P<10^(d+1)):
    (step (11*P):Int)=11*iv (raw (paddedDigits P) d) d:=by
  rw [raw_eval P d hp]
  unfold step
  simp only [Int.natCast_add,Int.natCast_mul]
  rw [reverse_eval P d hp hn0 hn1 hn2]
  omega

def bc (q : Nat → Int) : Nat → Int
  | 0=>0
  | i+1=>(q i+bc q i)/10

def nd (q : Nat → Int)(i : Nat) : Nat := ((q i+bc q i)%10).toNat

theorem bc_bound (q : Nat → Int)(d : Nat)(h : ∀i,i<d→-9≤q i ∧ q i≤18):
    ∀i,i≤d→-1≤bc q i ∧ bc q i≤1:=by
  intro i
  induction i with
  | zero=>intro _;simp [bc]
  | succ i ih=>
    intro hi
    have hb:=ih (by omega)
    have hq:=h i (by omega)
    simp only [bc]
    omega

theorem nd_eq (q : Nat → Int)(i : Nat):
    (nd q i:Int)=(q i+bc q i)%10:=by
  unfold nd
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem nd_bound (q : Nat → Int)(i : Nat):nd q i≤9:=by
  have h:=nd_eq q i
  have hh:=Int.emod_lt_of_pos (q i+bc q i) (by decide:0<(10:Int))
  omega

theorem bc_column (q : Nat → Int)(i : Nat):
    (nd q i:Int)+10*bc q (i+1)=q i+bc q i:=by
  rw [nd_eq,bc]
  have h:=Int.ediv_add_emod (q i+bc q i) 10
  omega

theorem bc_value (q : Nat → Int)(n : Nat):
    iv (fun i=>(nd q i:Int)) n+bc q n*10^n=iv q n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:=congrArg (fun x:Int=>x*10^n) (bc_column q n)
    simp only [Int.add_mul,Int.mul_assoc] at h
    simp only [iv,Int.pow_succ]
    rw [show bc q (n+1)*(10^n*10)=10*(bc q (n+1)*10^n) by ac_rfl]
    omega

theorem bc_sum (q : Nat → Int)(n : Nat):
    sm (fun i=>(nd q i:Int)) n+bc q n=sm q n-9*sm (fun i=>bc q (i+1)) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:=bc_column q n
    simp only [sm]
    omega

theorem raw_sum (p : Nat → Nat)(d : Nat):
    sm (raw p d) d=2*sm (fun i=>(p i:Int)) d-9*sm (fun i=>(mc p (i+1):Int)) d:=by
  unfold raw
  rw [sm_sub,sm_add,sm_mul,sm_reflect (fun i=>(p i:Int)) d]
  have he:sm (fun i=>(mc p (d-i):Int)) d=sm (fun i=>(mc p (d-1-i+1):Int)) d:=by
    apply sm_congr
    intro i hi
    rw [show d-i=d-1-i+1 by omega]
  rw [he,sm_reflect (fun i=>(mc p (i+1):Int)) d]
  omega

def axis (P : Nat):Nat := decimalLength (11*P)-1

def quoNext (P : Nat):Nat := step (11*P)/11

theorem source_width (P : Nat)(hp:0<P):
    let d:=axis P
    0<d ∧ P<10^d ∧ 10^d≤11*P ∧ 11*P<10^(d+1):=by
  let n:=11*P
  let L:=decimalLength n
  let d:=axis P
  have hn:0<n:=by unfold n;omega
  obtain ⟨hL,hlo,hhi⟩:=decimalLength_bounds n hn
  change 0<L at hL
  change 10^(L-1)≤n at hlo
  change n<10^L at hhi
  have hL2:2≤L:=by
    by_cases h:2≤L
    · exact h
    · have hh:L=1:=by omega
      rw [hh] at hhi
      unfold n at hhi
      omega
  have hd:d+1=L:=by change L-1+1=L;omega
  have hd0:0<d:=by omega
  have hlo0:10^d≤n:=by change 10^(L-1)≤n;exact hlo
  rw [←hd,Nat.pow_succ] at hhi
  have hp0:P<10^d:=by unfold n at hhi;omega
  change 0<d ∧ P<10^d ∧ 10^d≤n ∧ n<10^(d+1)
  exact ⟨hd0,hp0,hlo0,by rw [Nat.pow_succ];exact hhi⟩

theorem quo_step (P : Nat)(hp:0<P):
  let d:=axis P
  let q:=raw (paddedDigits P) d
  (step (11*P):Int)=11*iv q d ∧
  11*quoNext P=step (11*P) ∧
  (quoNext P:Int)=iv q d ∧ 0<quoNext P := by
  let d:=axis P
  let q:=raw (paddedDigits P) d
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  have hn0:0<11*P:=by omega
  have he: (step (11*P):Int)=11*iv q d:=step_eval P d hP hn0 hlo hhi
  have hp2:0<step (11*P):=by unfold step;omega
  have hQ:11*quoNext P=step (11*P):=by
    unfold quoNext
    omega
  have hQ2:(quoNext P:Int)=iv q d:=by omega
  have hQ3:0<quoNext P:=by omega
  exact ⟨he,hQ,hQ2,hQ3⟩

theorem axis_change (P : Nat)(hp:0<P):
    axis P≤axis (quoNext P) ∧ axis (quoNext P)≤axis P+1 := by
  let n:=11*P
  let N:=step n
  let L:=decimalLength n
  let L':=decimalLength N
  have hn:0<n:=by unfold n;omega
  have hN:0<N:=by unfold N step;omega
  obtain ⟨hL,hlo,hhi⟩:=decimalLength_bounds n hn
  obtain ⟨hL',hlo',hhi'⟩:=decimalLength_bounds N hN
  change 0<L at hL
  change 10^(L-1)≤n at hlo
  change n<10^L at hhi
  change 0<L' at hL'
  change 10^(L'-1)≤N at hlo'
  change N<10^L' at hhi'
  have hrev:reverse10 n<10^L:=by
    rw [reverse_canonical L n hL hlo hhi]
    exact paddedReverse_lt _ _
  have hNN:N<10^(L+1):=by
    unfold N step
    rw [Nat.pow_succ]
    omega
  have hnN:n≤N:=by unfold N step;omega
  have h1:L≤L':=by
    by_cases h:L≤L'
    · exact h
    · have hh:10^L'≤10^(L-1):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have h2:L'≤L+1:=by
    by_cases h:L'≤L+1
    · exact h
    · have hh:10^(L+1)≤10^(L'-1):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hQ:11*quoNext P=N:=(quo_step P hp).2.1
  unfold axis
  rw [hQ]
  change L-1≤L'-1 ∧ L'-1≤(L-1)+1
  omega

theorem normalize_actual (P : Nat)(hp:0<P):
    let d:=axis P
    let d':=axis (quoNext P)
    let q:=raw (paddedDigits P) d
    d≤d' ∧ d'≤d+1 ∧ (bc q d=0 ∨ bc q d=1) ∧
      (d'=d→bc q d=0) ∧
      (∀i,i<d→nd q i=paddedDigits (quoNext P) i) ∧
      (d'=d+1→(paddedDigits (quoNext P) d:Int)=bc q d) := by
  let d:=axis P
  let d':=axis (quoNext P)
  let q:=raw (paddedDigits P) d
  obtain ⟨h1,h2⟩:=axis_change P hp
  obtain ⟨he,hQ,hQv,hQp⟩:=quo_step P hp
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨hd',hP',hlo',hhi'⟩:=source_width (quoNext P) hQp
  change d≤d' at h1
  change d'≤d+1 at h2
  change quoNext P<10^d' at hP'
  have hpow:(10:Int)^d=↑((10:Nat)^d):=(Int.natCast_pow 10 d).symm
  have hb:=bc_bound q d (fun i _=>raw_range _ _ _ (fun j=>paddedDigits_bound P j)) d (by omega)
  have hV:=bc_value q d
  rw [←hQv,iv_nat,hpow] at hV
  have hVlt:value (nd q) d<10^d:=value_lt_ten_pow _ _ (fun i _=>nd_bound _ _)
  have hB:bc q d=0 ∨ bc q d=1:=by
    by_cases h:bc q d<0
    · have him:bc q d=(-1:Int):=by omega
      rw [him,Int.neg_mul,Int.one_mul] at hV
      omega
    · omega
  have hFlat:d'=d→bc q d=0:=by
    intro hf
    by_cases hm:bc q d=0
    · exact hm
    · have hB1:bc q d=1:=by omega
      rw [hB1,Int.one_mul] at hV
      rw [hf] at hP'
      omega
  let f:=fun i:Nat=>if i<d then nd q i else (bc q d).toNat
  have hf0:∀i,i<d+1→f i≤9:=by
    intro i hi
    unfold f
    split
    · exact nd_bound _ _
    · omega
  have hfV:value f d=value (nd q) d:=by apply value_congr;intro i hi;simp [f,hi]
  have hfV2:value f (d+1)=quoNext P:=by
    rw [value,hfV]
    have hfd:f d=(bc q d).toNat:=by simp [f]
    rw [hfd]
    have hbc:(↑(bc q d).toNat:Int)=bc q d:=Int.toNat_of_nonneg (by omega)
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul,hbc]
    exact hV
  have hlf:quoNext P<10^(d+1):=Nat.lt_of_lt_of_le hP' (Nat.pow_le_pow_right (by decide) h2)
  have hh:=value_injective f (paddedDigits (quoNext P)) (d+1) hf0 (fun i _=>paddedDigits_bound _ i)
    (by rw [hfV2,paddedDigits_value _ _ hlf])
  have hh0:∀i,i<d→nd q i=paddedDigits (quoNext P) i:=by
    intro i hi
    have he:=hh i (by omega)
    simpa [f,hi] using he
  have hh1:(paddedDigits (quoNext P) d:Int)=bc q d:=by
    have h:=hh d (by omega)
    simp [f] at h
    omega
  exact ⟨h1,h2,hB,hFlat,hh0,fun _=>hh1⟩

def charge (P : Nat):Int := 2*sm (fun i=>(paddedDigits P i:Int)) (axis P)-9*(axis P:Int)

def carryBalance (P : Nat):Int :=
  let d:=axis P
  let p:=paddedDigits P
  let q:=raw p d
  (d:Int)-2*(sm (fun i=>(mc p (i+1):Int)) d+sm (fun i=>bc q (i+1)) d)

theorem charge_step (P : Nat)(hp:0<P):
  charge (quoNext P)=2*charge P+9*(carryBalance P-(axis (quoNext P):Int)+(axis P:Int)) := by
  let d:=axis P
  let d':=axis (quoNext P)
  let p:=paddedDigits P
  let p':=paddedDigits (quoNext P)
  let q:=raw p d
  obtain ⟨h1,h2,hB,hFlat,hLow,hHigh⟩:=normalize_actual P hp
  have hS:sm (fun i=>(p' i:Int)) d=sm (fun i=>(nd q i:Int)) d:=by
    apply sm_congr
    intro i hi
    rw [hLow i hi]
  have hS2:sm (fun i=>(p' i:Int)) d'=sm (fun i=>(nd q i:Int)) d+bc q d:=by
    by_cases h:d'=d
    · rw [h,hS,hFlat h,Int.add_zero]
    · have hd:d'=d+1:=by omega
      rw [hd,sm,hS,hHigh hd]
  have hs:=bc_sum q d
  rw [raw_sum] at hs
  unfold charge carryBalance
  change 2*sm (fun i=>(p' i:Int)) d' -9*(d':Int)=
    2*(2*sm (fun i=>(p i:Int)) d-9*(d:Int))+9*((d:Int)-2*(sm (fun i=>(mc p (i+1):Int)) d+sm (fun i=>bc q (i+1)) d)-(d':Int)+(d:Int))
  omega

theorem endpoint_safe (P : Nat)(hp:0<P)
    (h : paddedDigits P 0 ≠ paddedDigits P (axis P-1)+mc (paddedDigits P) (axis P)):
    ¬Palindrome (11*P):=by
  let d:=axis P
  let p:=paddedDigits P
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨hC,hV,hD⟩:=mul_actual P d hP hhi
  have hp0:p d=0:=digit_high_zero P d hP
  have h0:md p 0=p 0:=by
    have hbd:p 0<10:=by change paddedDigits P 0<10;have :=paddedDigits_bound P 0;omega
    simp [md,prev,mc,Nat.mod_eq_of_lt hbd]
  have htop:md p d=p (d-1)+mc p d:=by
    have h:=mc_column p d
    rw [hC,Nat.mul_zero,Nat.add_zero] at h
    unfold prev at h
    rw [if_neg (by omega:d≠0),hp0,Nat.zero_add] at h
    exact h
  intro hpal
  unfold Palindrome at hpal
  rw [reverse_canonical (d+1) (11*P) (by omega) (by simpa using hlo) hhi] at hpal
  unfold paddedReverse at hpal
  have hVV:value (reflected (paddedDigits (11*P)) (d+1)) (d+1)=value (paddedDigits (11*P)) (d+1):=by
    rw [hpal,paddedDigits_value _ _ hhi]
  have hsym:=value_injective (reflected (paddedDigits (11*P)) (d+1)) (paddedDigits (11*P)) (d+1)
    (fun i _=>paddedDigits_bound _ _) (fun i _=>paddedDigits_bound _ _) hVV 0 (by omega)
  unfold reflected at hsym
  simp only [Nat.add_sub_cancel,Nat.sub_zero] at hsym
  rw [←hD d (by omega),←hD 0 (by omega),htop,h0] at hsym
  exact h hsym.symm

theorem opposite_endpoint_safe (P : Nat)(hp:0<P)
    (h : let a:=paddedDigits P 0; let b:=paddedDigits P (axis P-1);
       (a≤2 ∧ 7≤b) ∨ (b≤2 ∧ 7≤a)) : ¬Palindrome (11*P):=by
  have hC:=mc_bound (paddedDigits P) (fun i=>paddedDigits_bound P i) (axis P)
  apply endpoint_safe P hp
  rcases h with h|h <;> omega

def binaryDigit (a : Nat):Prop := a=0 ∨ a=9

theorem binary_carry_constant (p : Nat → Nat)(j : Nat)(hpos:0<j)
    (hbit:binaryDigit (p j))(he:p j=p (j-1))(h:∀i,p i≤9):
    9*mc p (j+1)=p j := by
  have hcb:=mc_bound p h j
  rw [mc]
  unfold prev
  rw [if_neg (by omega:j≠0),←he]
  rcases hbit with h0|h9 <;> omega

/-- Exact reflected wall impulse at every binary cell whose preceding run
has length at least two (constant cells need no run-length assumption). -/
theorem binary_wall_impulse (p : Nat → Nat)(j : Nat)(hj:2≤j)
    (h:∀i,p i≤9)(h0:binaryDigit (p j))(h1:binaryDigit (p (j-1)))
    (hstable:p j=p (j-1) ∨ p (j-1)=p (j-2)):
    (p j:Int)-9*(mc p (j+1):Int)=(p j:Int)-(p (j-1):Int) := by
  rcases hstable with he|he
  · have hh:=binary_carry_constant p j (by omega) h0 he h
    omega
  · by_cases hsame:p j=p (j-1)
    · have hh:=binary_carry_constant p j (by omega) h0 hsame h
      omega
    · have hc:=binary_carry_constant p (j-1) (by omega) h1
        (by rw [show j-1-1=j-2 by omega];exact he) h
      rw [show j-1+1=j by omega] at hc
      have hb:=mc_bound p h j
      have hsum:p j+p (j-1)=9:=by rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> omega
      have hcarry:mc p (j+1)=mc p j:=by
        rw [mc]
        unfold prev
        rw [if_neg (by omega:j≠0)]
        omega
      rw [hcarry]
      omega

theorem binary_raw_impulse (p : Nat → Nat)(d i : Nat)
    (hi:i<d)(hj:2≤d-1-i)(h:∀j,p j≤9)
    (h0:binaryDigit (p (d-1-i)))(h1:binaryDigit (p (d-1-i-1)))
    (hstable:p (d-1-i)=p (d-1-i-1) ∨ p (d-1-i-1)=p (d-1-i-2)):
    raw p d i=(p i:Int)+(p (d-1-i):Int)-(p (d-1-i-1):Int):=by
  have hh:=binary_wall_impulse p (d-1-i) hj h h0 h1 hstable
  rw [show d-1-i+1=d-i by omega] at hh
  unfold raw
  omega

/-- Signed normalization on a homogeneous binary stock: a borrow crosses
zeroes as nines; a positive carry crosses nines as zeroes; the first
opposite stock receives one endpoint defect and kills the signed carry. -/
theorem binary_normalize (q : Nat → Int)(i : Nat)
    (hb:-1≤bc q i ∧ bc q i≤1)(h:q i=0 ∨ q i=9):
  (q i=0 ∧ bc q i=-1 → nd q i=9 ∧ bc q (i+1)=-1) ∧
  (q i=0 ∧ bc q i=0 → nd q i=0 ∧ bc q (i+1)=0) ∧
  (q i=0 ∧ bc q i=1 → nd q i=1 ∧ bc q (i+1)=0) ∧
  (q i=9 ∧ bc q i=-1 → nd q i=8 ∧ bc q (i+1)=0) ∧
  (q i=9 ∧ bc q i=0 → nd q i=9 ∧ bc q (i+1)=0) ∧
  (q i=9 ∧ bc q i=1 → nd q i=0 ∧ bc q (i+1)=1) := by
  have hnd:=nd_bound q i
  have he:=bc_column q i
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro hh <;> omega

def mirrorError (p : Nat→Nat)(d i:Nat):Int := (p i:Int)+(p (d-1-i):Int)-9

theorem mirror_balance (p : Nat→Nat)(d i:Nat)(hi:i<d)
    (h:∀j,p j≤9)
    (he:-1≤mirrorError p d i ∧ mirrorError p d i≤1)
    (he':-1≤mirrorError (nd (raw p d)) d i ∧ mirrorError (nd (raw p d)) d i≤1):
    let q:=raw p d
    bc q (i+1)+bc q (d-i)=1-(mc p (i+1):Int)-(mc p (d-i):Int) ∧
    mirrorError (nd q) d i=2*mirrorError p d i+
      bc q i+bc q (d-1-i)-bc q (i+1)-bc q (d-i):=by
  let q:=raw p d
  have hb:=bc_bound q d (fun j _=>raw_range p d j h)
  have h0:=hb i (by omega)
  have h1:=hb (i+1) (by omega)
  have h2:=hb (d-1-i) (by omega)
  have h3:=hb (d-i) (by omega)
  have hc1:=mc_bound p h (i+1)
  have hc2:=mc_bound p h (d-i)
  have hr:=bc_column q i
  have hs:=bc_column q (d-1-i)
  rw [show d-1-i+1=d-i by omega] at hs
  have hrev:d-1-(d-1-i)=i:=by omega
  have hrev2:d-(d-1-i)=i+1:=by omega
  change (nd q i:Int)+10*bc q (i+1)=(p i:Int)+(p (d-1-i):Int)-9*(mc p (d-i):Int)+bc q i at hr
  change (nd q (d-1-i):Int)+10*bc q (d-i)=(p (d-1-i):Int)+(p (d-1-(d-1-i)):Int)-9*(mc p (d-(d-1-i)):Int)+bc q (d-1-i) at hs
  rw [hrev,hrev2] at hs
  change -1≤(nd q i:Int)+(nd q (d-1-i):Int)-9 ∧
    (nd q i:Int)+(nd q (d-1-i):Int)-9≤1 at he'
  unfold mirrorError at he
  change bc q (i+1)+bc q (d-i)=1-(mc p (i+1):Int)-(mc p (d-i):Int) ∧
    (nd q i:Int)+(nd q (d-1-i):Int)-9=2*((p i:Int)+(p (d-1-i):Int)-9)+bc q i+bc q (d-1-i)-bc q (i+1)-bc q (d-i)
  constructor <;> omega

/-- Under a true width increase the reflection of the next quotient is
shifted by one place. The extra mirror defect is *exactly* the neighboring
digit difference, not an artificial cap/padding adjustment. -/
theorem mirror_axis_shift (P : Nat)(hp:0<P)(i : Nat)(hi:i<axis P)
    (hg:axis (quoNext P)=axis P+1):
    let d:=axis P
    let p':=paddedDigits (quoNext P)
    let q:=raw (paddedDigits P) d
    mirrorError p' (d+1) i=mirrorError (nd q) d i+
      (p' (d-i):Int)-(p' (d-1-i):Int) := by
  obtain ⟨h1,h2,hB,hF,hLow,hTop⟩:=normalize_actual P hp
  dsimp only
  unfold mirrorError
  rw [show axis P+1-1-i=axis P-i by omega,hLow i hi,hLow (axis P-1-i) (by omega)]
  omega

#print axioms binary_wall_impulse
#print axioms binary_normalize
#print axioms mirror_balance
#print axioms mirror_axis_shift

#print axioms step_eval
#print axioms normalize_actual
#print axioms charge_step
#print axioms opposite_endpoint_safe

end Fusion196.DynamicSignedQuotientLedger

