import SmallSignedBlock

namespace Fusion196.AlignedPulseFiveClocks
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.SmallSignedBlock
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sign (b : Bool) : Int := if b then 1 else -1
def bit (b : Bool) : Int := if b then 1 else 0
def precision (p : Nat) : Nat := if p≤2 then 1 else if p≤4 then 2 else 3
def top (p : Nat) : Int :=
  match p with
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | 4 => 66
  | _ => 132

def gc (p : Nat) (s u v w : Bool) : Int :=
  sign s * (match p with
  | 0 => 2+2*bit v
  | 1 => -7+4*bit v
  | 2 => -3+8*bit v
  | 3 => 5+5*bit v-11*bit w
  | 4 => if v then 11 else -55-11*bit w
  | _ => 22*bit v-11*bit u-121*bit w)

def bor (c : Int) : Nat := if c<0 then 1 else 0
def lresp (h : Nat) (c : Int) (u v : Nat) : Int :=
  (if v=0 then (paddedReverse h (c-(u:Int)).toNat:Int)
    else -(paddedReverse h (-(c-(u:Int))-1).toNat:Int))+
    (10^h:Nat)*((v:Int)-(u:Int))

def isolate (u v w : Bool) : Prop := ¬(u=true ∧ v=true) ∧ ¬(v=true ∧ w=true)
instance (u v w : Bool) : Decidable (isolate u v w) := by unfold isolate; infer_instance

/-- Exact finite table, independent of block width. -/
theorem local_table :
    ∀ (p : Fin 5) (s u v w : Bool), isolate u v w →
      gc p s u v w+
        lresp (precision p) (gc p s w v u)
          (bor (gc p (!s) false w v)) (bor (gc p s w v u))=
      gc (p.val+1) s u v w := by
  decide

theorem nonzero_table :
    ∀ (p : Fin 5) (s u v w : Bool), isolate u v w →
      gc p s u v w≠0 ∧
      gc p s u v w ≠ -(10^(precision p):Nat) ∧
      -(10^(precision p):Nat)+1≤gc p s u v w ∧ gc p s u v w<(10^(precision p):Nat) := by
  decide

theorem irrelevant_prev :
    ∀ (p : Fin 5) (s u v w : Bool), gc p s u v w=gc p s false v w := by
  decide

def low (p : Nat) : Int := if p=4 then -44 else if p=5 then 22 else gc p true false false false

theorem low_sign :
    ∀ p : Fin 5, bor (low p)=bor (gc p true false false false) := by
  decide

theorem endpoints_table :
    ∀ p : Fin 5,
      low p+lresp (precision p) (top p)
        (bor (gc p false false false false)) 0=low (p.val+1) ∧
      top p+lresp (precision p) (low p) 0 (bor (low p))=top (p.val+1) := by
  decide

theorem top_bounds :
    ∀ p : Fin 5, let u:=bor (gc p false false false false)
      (10^(precision p-1):Nat)≤top p-(u:Int) ∧
      top p-(u:Int)<(10^(precision p):Nat) := by
  decide

theorem low_bounds :
    ∀ p : Fin 5, low p≠0 ∧
      -(10^(precision p):Nat)+1≤low p ∧ low p<(10^(precision p):Nat) := by
  decide

def M (r : Nat) := 24*(r+1)
def mb (r i : Nat) : Bool := decide (0<i ∧ i<M r ∧ (r+1)∣i)
def sg (i : Nat) : Bool := decide (i%2=0)
def coeff (r p i : Nat) : Int :=
  if i=M r then top p else if i=0 then low p
  else gc p (sg i) (mb r (i-1)) (mb r i) (mb r (i+1))
def borrow (r p i : Nat) : Nat :=
  if i=0 ∨ M r<i then 0 else bor (coeff r p (i-1))

theorem mb_zero (r : Nat) : mb r 0=false:=by simp [mb]
theorem mb_top (r : Nat) : mb r (M r)=false:=by simp [mb]
theorem mb_one (r : Nat) (hr:4≤r) : mb r 1=false:=by
  have h:¬(r+1)∣1:=by intro h;have :=Nat.le_of_dvd (by decide : 0<1) h;omega
  simp [mb,h]

theorem mb_sym (r i : Nat) (hi:i≤M r) : mb r (M r-i)=mb r i := by
  by_cases h0:i=0
  · subst i; simp [mb_zero,mb_top]
  by_cases ht:i=M r
  · subst i; simp [mb_zero,mb_top]
  have hi1:i<M r:=by omega
  have hm:(r+1)∣M r:=Nat.dvd_mul_left _ _
  have hdiv:(r+1)∣M r-i ↔ (r+1)∣i:=by
    constructor
    · intro h
      have hz:=Nat.dvd_sub hm h
      rw [show M r-(M r-i)=i by omega] at hz
      exact hz
    · exact Nat.dvd_sub hm
  unfold mb
  simp only [show 0<M r-i by omega,show M r-i<M r by omega,
    show 0<i by omega,hi1,true_and,hdiv]

theorem mb_last (r : Nat) (hr:4≤r) : mb r (M r-1)=false:=by
  have hm:1≤M r:=by unfold M;omega
  rw [mb_sym r 1 hm,mb_one r hr]

theorem adjacent (r i : Nat) (hr:4≤r) : ¬(mb r i=true ∧ mb r (i+1)=true) := by
  intro H
  have h1: (r+1)∣i:=(of_decide_eq_true H.1).2.2
  have h2: (r+1)∣i+1:=(of_decide_eq_true H.2).2.2
  have hs:=Nat.dvd_sub h2 h1
  rw [show i+1-i=1 by omega] at hs
  have :=Nat.le_of_dvd (by decide:0<1) hs
  omega

theorem local_isolate (r i : Nat) (hr:4≤r) (hi:0<i) :
    isolate (mb r (i-1)) (mb r i) (mb r (i+1)) := by
  unfold isolate
  have h:=adjacent r (i-1) hr
  rw [show i-1+1=i by omega] at h
  exact ⟨h,adjacent r i hr⟩

theorem sg_sym (r i : Nat) (hi:i≤M r) : sg (M r-i)=sg i := by
  have hm:M r%2=0:=by unfold M;omega
  have he:(M r-i)%2=i%2:=by omega
  simp [sg,he]
theorem sg_prev (i : Nat) (hi:0<i) : sg (i-1)=!sg i := by
  unfold sg
  by_cases h:i%2=0
  · simp [h,show (i-1)%2≠0 by omega]
  · simp [h,show (i-1)%2=0 by omega]

theorem sg_zero : sg 0=true:=by decide
theorem sg_top (r : Nat) : sg (M r)=true:=by unfold sg M; simp;omega
theorem sg_last (r : Nat) : sg (M r-1)=false:=by
  have hm:0<M r:=by unfold M;omega
  rw [sg_prev _ hm,sg_top];decide

theorem coeff_top (r p : Nat) : coeff r p (M r)=top p:=by simp [coeff]
theorem coeff_low (r p : Nat) : coeff r p 0=low p:=by
  have hm:0<M r:=by unfold M;omega
  simp [coeff,show 0≠M r by omega]
theorem coeff_mid (r p i : Nat) (hi:0<i) (hm:i<M r) :
    coeff r p i=gc p (sg i) (mb r (i-1)) (mb r i) (mb r (i+1)):=by
  simp [coeff,show i≠M r by omega,show i≠0 by omega]

theorem bor_bit (x : Int) : bor x≤1:=by unfold bor;split <;> decide
theorem borrow_bit (r p i : Nat) : borrow r p i≤1:=by
  unfold borrow
  split
  · decide
  · exact bor_bit _
theorem borrow_out (r p i : Nat) (hi:i<M r) :
    borrow r p (i+1)=bor (coeff r p i):=by
  simp [borrow,show ¬M r<i+1 by omega]
theorem borrow_zero (r p : Nat) : borrow r p 0=0:=by simp [borrow]
theorem borrow_end (r p : Nat) : borrow r p (M r+1)=0:=by simp [borrow,show M r<M r+1 by omega]

theorem borrow_in (r : Nat) (p : Fin 5) (i : Nat) (hr:4≤r)
    (hi:0<i) (hm:i≤M r) :
    borrow r p i=bor (gc p (sg (i-1)) false (mb r (i-1)) (mb r i)) := by
  unfold borrow
  rw [if_neg (by omega)]
  by_cases h:i=1
  · subst i
    simp only [show 1-1=0 by decide,coeff_low,sg_zero,mb_zero,mb_one r hr,low_sign]
  · rw [coeff_mid r p (i-1) (by omega) (by omega),irrelevant_prev p,
      show i-1+1=i by omega]

theorem borrow_top (r : Nat) (p : Fin 5) (hr:4≤r) :
    borrow r p (M r)=bor (gc p false false false false) := by
  have hm:0<M r:=by unfold M;omega
  rw [borrow_in r p _ hr hm (by omega),sg_last,mb_last r hr,mb_top]

theorem response_eq (r p i : Nat) :
    response (precision p) (coeff r p) (borrow r p) i=
      lresp (precision p) (coeff r p i) (borrow r p i) (borrow r p (i+1)) := rfl

theorem coeff_bounds (r : Nat) (p : Fin 5) (i : Nat) (hr:4≤r) (hi:i<M r) :
    coeff r p i≠0 ∧ -(10^(precision p):Nat)+1≤coeff r p i ∧
      coeff r p i<(10^(precision p):Nat) := by
  by_cases h:i=0
  · subst i
    rw [coeff_low];exact low_bounds p
  · rw [coeff_mid r p i (by omega) hi]
    have hh:=nonzero_table p (sg i) (mb r (i-1)) (mb r i) (mb r (i+1))
      (local_isolate r i hr (by omega))
    exact ⟨hh.1,hh.2.2⟩

theorem valid_rows (r : Nat) (p : Fin 5) (hr:4≤r) :
    Valid (precision p) (coeff r p) (borrow r p) (M r) := by
  refine ⟨fun i _=>borrow_bit r p i,?_,borrow_end r p,?_⟩
  · intro i hi
    by_cases ht:i=M r
    · subst i
      rw [borrow_end]
      have hh:=top_bounds p
      have hp:1≤10^(precision p-1):=Nat.pow_pos (by decide)
      unfold signed
      rw [coeff_top,borrow_top r p hr]
      omega
    · have hlt:i<M r:=by omega
      have hh:=coeff_bounds r p i hr hlt
      have hb:=borrow_bit r p i
      rw [borrow_out r p i hlt]
      unfold signed bor
      split <;> omega
  · unfold signed
    rw [coeff_top,borrow_top r p hr]
    exact (top_bounds p).1

theorem coefficient_step (r : Nat) (p : Fin 5) (i : Nat) (hr:4≤r) (hi:i≤M r) :
    coeff r p i+response (precision p) (coeff r p) (borrow r p) (M r-i)=
      coeff r (p.val+1) i := by
  by_cases h0:i=0
  · subst i
    rw [coeff_low,coeff_low,show M r-0=M r by omega,response_eq,coeff_top,
      borrow_end,borrow_top r p hr]
    exact (endpoints_table p).1
  by_cases ht:i=M r
  · subst i
    rw [coeff_top,coeff_top,show M r-M r=0 by omega,response_eq,coeff_low,
      borrow_zero,borrow_out r p 0 (by unfold M;omega),coeff_low]
    exact (endpoints_table p).2
  · have hpos:0<i:=by omega
    have hlt:i<M r:=by omega
    let j:=M r-i
    have hj:0<j:=by unfold j;omega
    have hjm:j<M r:=by unfold j;omega
    have hsym:sg j=sg i:=sg_sym r i hi
    have h1:mb r j=mb r i:=mb_sym r i hi
    have h2:mb r (j-1)=mb r (i+1):=by
      have hh:=mb_sym r (i+1) (by omega)
      rw [show M r-(i+1)=j-1 by unfold j;omega] at hh
      exact hh
    have h3:mb r (j+1)=mb r (i-1):=by
      have hh:=mb_sym r (i-1) (by omega)
      rw [show M r-(i-1)=j+1 by unfold j;omega] at hh
      exact hh
    have hc:=coeff_mid r p j hj hjm
    change coeff r p i+response (precision p) (coeff r p) (borrow r p) j=_
    rw [response_eq,borrow_in r p j hr hj (by omega),borrow_out r p j hjm,
      hc,sg_prev j hj,hsym,h1,h2,h3,coeff_mid r p i hpos hlt,
      coeff_mid r (p.val+1) i hpos hlt]
    exact local_table p (sg i) (mb r (i-1)) (mb r i) (mb r (i+1))
      (local_isolate r i hr hpos)

def numeral (r p : Nat) := num (pack r (precision p) (coeff r p) (borrow r p) (M r))
def val (r p : Nat) := V (10^r) (coeff r p) (M r)
theorem precision_bounds : ∀ p : Fin 5, 0<precision p ∧ precision p≤2 := by decide

theorem numeral_value (r : Nat) (p : Fin 5) (hr:4≤r) :
    (numeral r p:Int)=val r p := by
  have hp:=precision_bounds p
  have h:=pack_num r (precision p) (coeff r p) (borrow r p) (M r)
    (by omega) hp.1 (valid_rows r p hr)
  rw [borrow_zero] at h
  simpa [numeral,val] using h

theorem numeral_step (r : Nat) (p : Fin 5) (hr:4≤r) :
    (step (numeral r p):Int)=val r (p.val+1) := by
  have hp:=precision_bounds p
  have hh:=actual_step r (precision p) (coeff r p) (borrow r p) (M r)
    (by omega) hp.1 (valid_rows r p hr) (borrow_zero r p)
  rw [show step (numeral r p)=step (num (pack r (precision p) (coeff r p) (borrow r p) (M r))) by rfl]
  rw [hh]
  apply V_congr
  exact fun i hi=>coefficient_step r p i hr hi

theorem back_mod (r h : Nat) (c : Nat→Int) (b : Nat→Nat) (m : Nat) :
    backwards (pack r h c b m)%10^h=
      paddedReverse h (signed c b m).toNat %10^h := by
  induction m generalizing c b with
  | zero => simp [pack,backwards,scale]
  | succ m ih =>
    simp only [pack,backwards,pack_scale,ih,Nat.add_mod,Nat.mul_mod,
      Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    -- First expression reduced by the exact high cap modulus.
    rfl

theorem low_mod (r : Nat) (p : Fin 5) (hr:4≤r) :
    (numeral r p:Int)%(10^(precision p):Nat)=
      low p%(10^(precision p):Nat) := by
  rw [numeral_value r p hr]
  unfold val
  have hM:0<M r:=by unfold M;omega
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:M r≠0)
  rw [hm,V,coeff_low,Int.add_emod,Int.mul_emod]
  have hp:=precision_bounds p
  have hpow:10^r=10^(precision p)*10^(r-precision p):=by
    rw [←Nat.pow_add,show precision p+(r-precision p)=r by omega]
  have hi:((10^r:Nat):Int)%(10^(precision p):Nat)=0:=by
    rw [hpow,Int.natCast_mul,Int.mul_emod,Int.emod_self,Int.zero_mul,Int.zero_emod]
  rw [hi]
  simp [Int.emod_emod]

theorem reverse_low_mod (r : Nat) (p : Fin 5) (hr:4≤r) :
    reverse10 (numeral r p)%10^(precision p)=
      paddedReverse (precision p) (top p-(bor (gc p false false false false):Int)).toNat %
        10^(precision p) := by
  have hp:=precision_bounds p
  have hg:=pack_good r (precision p) (coeff r p) (borrow r p) (M r)
    (by omega) hp.1 (valid_rows r p hr)
  unfold numeral
  rw [actual_reverse _ hg.1 hg.2,back_mod,signed,coeff_top,borrow_top r p hr]

theorem nonpal_mod_table :
    ∀ p : Fin 5, low p%(10^(precision p):Nat) ≠
      (paddedReverse (precision p) (top p-(bor (gc p false false false false):Int)).toNat %
        10^(precision p):Nat) := by decide

theorem phase_safe (r : Nat) (p : Fin 5) (hr:4≤r) :
    ¬Palindrome (numeral r p) := by
  intro hp
  have h1:=low_mod r p hr
  have h2:=reverse_low_mod r p hr
  unfold Palindrome at hp
  rw [hp] at h2
  have h3:((numeral r p%(10^(precision p):Nat):Nat):Int)=
      (numeral r p:Int)%(10^(precision p):Nat) := by omega
  apply nonpal_mod_table p
  omega

theorem phase_width (r : Nat) (p : Fin 5) (hr:4≤r) :
    10^(r*M r+precision p-1)≤numeral r p ∧
      numeral r p<10^(r*M r+precision p) := by
  have hp:=precision_bounds p
  have hg:=pack_good r (precision p) (coeff r p) (borrow r p) (M r)
    (by omega) hp.1 (valid_rows r p hr)
  have hw:=pack_width r (precision p) (coeff r p) (borrow r p) (M r)
  have hf:=hg.2.2
  rw [hw] at hf
  exact hf

theorem step_phase (r : Nat) (p : Fin 4) (hr:4≤r) :
    step (numeral r p)=numeral r (p.val+1) := by
  let u : Fin 5 := ⟨p.val,by have :=p.isLt;omega⟩
  let v : Fin 5 := ⟨p.val+1,by have :=p.isLt;omega⟩
  have h1:=numeral_step r u hr
  have h2:=numeral_value r v hr
  change (step (numeral r p):Int)=val r (p.val+1) at h1
  change (numeral r (p.val+1):Int)=val r (p.val+1) at h2
  omega

theorem orbit_five (r : Nat) (hr:4≤r) :
    (orbit (numeral r 0) 5:Int)=val r 5 := by
  have h0:=step_phase r ⟨0,by decide⟩ hr
  have h1:=step_phase r ⟨1,by decide⟩ hr
  have h2:=step_phase r ⟨2,by decide⟩ hr
  have h3:=step_phase r ⟨3,by decide⟩ hr
  have h4:=numeral_step r ⟨4,by decide⟩ hr
  change step (numeral r 0)=numeral r 1 at h0
  change step (numeral r 1)=numeral r 2 at h1
  change step (numeral r 2)=numeral r 3 at h2
  change step (numeral r 3)=numeral r 4 at h3
  change (step (numeral r 4):Int)=val r 5 at h4
  simp only [orbit,h0,h1,h2,h3,h4]

def delta (j : Nat) (a : Int) (i : Nat) : Int := if i=j then a else 0
def markerSum (r : Nat) : Nat→Nat→Int
  | 0,_=>0
  | n+1,i=> markerSum r n i+delta ((n+1)*(r+1)) (sign (sg ((n+1)*(r+1)))) i

theorem marker_sum (r n i : Nat) :
    markerSum r n i=
      if 0<i ∧ i≤n*(r+1) ∧ (r+1)∣i then sign (sg i) else 0 := by
  induction n with
  | zero => rw [markerSum,if_neg (by omega)]
  | succ n ih =>
    rw [markerSum,ih]
    unfold delta
    by_cases he:i=(n+1)*(r+1)
    · rw [if_pos he]
      have hl:n*(r+1)<i:=by rw [he];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hp:0<i:=by omega
      have hd:(r+1)∣i:=by rw [he];exact Nat.dvd_mul_left _ _
      simp [he,hd,hp,show ¬i≤n*(r+1) by omega]
      -- The preceding simplification may use the displayed equation already.
      have hn:¬((n+1)*(r+1)≤n*(r+1)):=by
        have :=Nat.mul_lt_mul_of_pos_right (n:=n) (m:=n+1) (k:=r+1) (by omega) (by omega)
        omega
      simp [hn,Nat.dvd_mul_left]
    · rw [if_neg he,Int.add_zero]
      have hiff:(0<i ∧ i≤n*(r+1) ∧ (r+1)∣i) ↔
        (0<i ∧ i≤(n+1)*(r+1) ∧ (r+1)∣i):=by
        constructor
        · rintro ⟨hp,hl,hd⟩
          have hm:=Nat.mul_le_mul_right (r+1) (show n≤n+1 by omega)
          exact ⟨hp,by omega,hd⟩
        · rintro ⟨hp,hl,hd⟩
          obtain ⟨k,hk⟩:=hd
          have hle:k≤n+1:=by
            apply Nat.le_of_mul_le_mul_right _ (by omega:r+1>0)
            rw [Nat.mul_comm k (r+1),←hk]
            exact hl
          have hne:k≠n+1:=by
            intro h
            apply he
            rw [hk,h,Nat.mul_comm]
          have hm:=Nat.mul_le_mul_right (r+1) (show k≤n by omega)
          rw [Nat.mul_comm k (r+1),←hk] at hm
          exact ⟨hp,hm,⟨k,hk⟩⟩
      simp only [hiff]

theorem marker23 (r i : Nat) :
    markerSum r 23 i=sign (sg i)*bit (mb r i) := by
  rw [marker_sum]
  have hiff:(0<i ∧ i≤23*(r+1) ∧ (r+1)∣i) ↔
    (0<i ∧ i<M r ∧ (r+1)∣i):=by
    constructor
    · rintro ⟨hp,hl,hd⟩
      unfold M
      exact ⟨hp,by omega,hd⟩
    · rintro ⟨hp,hl,hd⟩
      obtain ⟨k,hk⟩:=hd
      have hklt:k<24:=by
        apply Nat.lt_of_mul_lt_mul_left
        rw [←hk,Nat.mul_comm (r+1) 24]
        exact hl
      have hm:=Nat.mul_le_mul_left (r+1) (show k≤23 by omega)
      rw [←hk,Nat.mul_comm] at hm
      exact ⟨hp,hm,⟨k,hk⟩⟩
  simp only [hiff]
  unfold mb bit
  split <;> rename_i h
  · simp [h]
  · simp [h]

def pc (r n i : Nat) : Int :=
  121*markerSum r n (i+1)+22*markerSum r n i+11*markerSum r n (i-1)

theorem pc0 (r : Nat) (hr:4≤r) : pc r 23 0=0 := by
  simp [pc,marker23,mb_zero,mb_one r hr,bit]

theorem pcTop (r : Nat) (hr:4≤r) : pc r 23 (M r)=0 := by
  have hh:mb r (M r+1)=false:=by simp [mb,show ¬M r+1<M r by omega]
  simp [pc,marker23,hh,mb_top,mb_last r hr,bit]

theorem sign_prev (i : Nat) (hi:0<i) : sign (sg (i-1))= -sign (sg i) := by
  rw [sg_prev i hi]
  cases sg i <;> decide

theorem sign_next (i : Nat) : sign (sg (i+1))= -sign (sg i) := by
  have h:=sign_prev (i+1) (by omega)
  rw [show i+1-1=i by omega] at h
  omega

theorem coeff5_decomp (r i : Nat) (hr:4≤r) (hi:i≤M r) :
    coeff r 5 i=delta 0 22 i+delta (M r) 132 i+pc r 23 i := by
  by_cases h0:i=0
  · subst i
    have hM:0<M r:=by unfold M;omega
    rw [coeff_low,pc0 r hr]
    simp [delta,low,show 0≠M r by omega]
  by_cases hm:i=M r
  · subst i
    have hM:0<M r:=by unfold M;omega
    rw [coeff_top,pcTop r hr]
    simp [delta,top,show M r≠0 by omega]
  · rw [coeff_mid r 5 i (by omega) (by omega)]
    simp only [delta,if_neg h0,if_neg hm,Int.zero_add]
    unfold gc pc
    rw [marker23,marker23,marker23,sign_prev i (by omega),sign_next i]
    simp only [Int.mul_add,Int.mul_sub]
    rw [show 121*(-sign (sg i)*bit (mb r (i+1)))=
      -(sign (sg i)*(121*bit (mb r (i+1)))) by simp [Int.mul_neg,Int.neg_mul];ac_rfl,
      show 11*(-sign (sg i)*bit (mb r (i-1)))=
      -(sign (sg i)*(11*bit (mb r (i-1)))) by simp [Int.mul_neg,Int.neg_mul];ac_rfl,
      show 22*(sign (sg i)*bit (mb r i))=sign (sg i)*(22*bit (mb r i)) by ac_rfl]
    omega

theorem V_zero (R m : Nat) : V R (fun _=>0) m=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 0+(R:Int)*V R (fun _=>0) m=0
    rw [ih];simp

theorem V_delta (R j m : Nat) (a : Int) (hj:j≤m) :
    V R (delta j a) m=a*(R:Int)^j := by
  induction m generalizing j with
  | zero =>
    have he:j=0:=by omega
    subst j
    simp [V,delta,Int.pow_zero]
  | succ m ih =>
    cases j with
    | zero =>
      have ht:tail (delta 0 a)=fun _=>0:=by funext i;simp [tail,delta]
      simp [V,ht,delta,V_zero,Int.pow_zero]
    | succ j =>
      have ht:tail (delta (j+1) a)=delta j a:=by
        funext i
        simp [tail,delta,show i+1=j+1 ↔ i=j by omega]
      simp only [V,ht,delta,show 0≠j+1 by omega,if_false,Int.zero_add]
      rw [ih j (by omega),Int.pow_succ (R:Int) j]
      ac_rfl

theorem V_mul (R m : Nat) (a : Int) (c : Nat→Int) :
    V R (fun i=>a*c i) m=a*V R c m := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    change a*c 0+(R:Int)*V R (fun i=>a*tail c i) m=
      a*(c 0+(R:Int)*V R (tail c) m)
    rw [ih,Int.mul_add]
    ac_rfl

theorem V_add3 (R m : Nat) (a b c : Nat→Int) :
    V R (fun i=>a i+b i+c i) m=V R a m+V R b m+V R c m := by
  rw [V_add R (fun i=>a i+b i) c,V_add]

def R (r : Nat) := 10^r
def X (r : Nat) := R r^(r+1)
def Z (r : Nat) := R r^r
def K (r : Nat) := 11*R r*R r+22*R r+121
def pulseValue (r : Nat) : Nat→Int
  | 0=>0
  | n+1=>pulseValue r n+sign (sg ((n+1)*(r+1)))*(K r:Nat)*(Z r:Nat)*(X r:Nat)^n

theorem pc_succ (r n i : Nat) :
    pc r (n+1) i=pc r n i+
      121*delta ((n+1)*(r+1)-1) (sign (sg ((n+1)*(r+1)))) i+
      22*delta ((n+1)*(r+1)) (sign (sg ((n+1)*(r+1)))) i+
      11*delta ((n+1)*(r+1)+1) (sign (sg ((n+1)*(r+1)))) i := by
  let j:=(n+1)*(r+1)
  have hj:0<j:=by unfold j;exact Nat.mul_pos (by omega) (by omega)
  have hplus: i+1=j ↔ i=j-1:=by omega
  have hminus:i-1=j ↔ i=j+1:=by omega
  simp only [pc,markerSum,Int.mul_add]
  change 121*markerSum r n (i+1)+121*delta j (sign (sg j)) (i+1)+
    (22*markerSum r n i+22*delta j (sign (sg j)) i)+
    (11*markerSum r n (i-1)+11*delta j (sign (sg j)) (i-1))=_
  simp only [delta,hplus,hminus]
  dsimp [j]
  omega

theorem V_pc (r n : Nat) (hr:4≤r) (hn:n≤23) :
    V (R r) (pc r n) (M r)=pulseValue r n := by
  induction n with
  | zero =>
    have hz:pc r 0=fun _=>0:=by funext i;simp [pc,markerSum]
    rw [hz,V_zero];rfl
  | succ n ih =>
    let j:=(n+1)*(r+1)
    have hj:0<j:=by unfold j;exact Nat.mul_pos (by omega) (by omega)
    have hjM:j+1≤M r:=by
      have hm:=Nat.mul_le_mul_right (r+1) (show n+1≤23 by omega)
      unfold j M
      omega
    have hEq:pc r (n+1)=fun i=>pc r n i+
        121*delta (j-1) (sign (sg j)) i+
        22*delta j (sign (sg j)) i+
        11*delta (j+1) (sign (sg j)) i:=by funext i;exact pc_succ r n i
    rw [hEq,V_add,V_add,V_add,V_mul,V_mul,V_mul,
      V_delta _ _ _ _ (by omega),V_delta _ _ _ _ (by omega),
      V_delta _ _ _ _ hjM,ih (by omega)]
    rw [show pulseValue r (n+1)=pulseValue r n+sign (sg ((n+1)*(r+1)))*(K r:Nat)*(Z r:Nat)*(X r:Nat)^n by rfl]
    change pulseValue r n+121*(sign (sg j)*(R r:Int)^(j-1))+
        22*(sign (sg j)*(R r:Int)^j)+11*(sign (sg j)*(R r:Int)^(j+1))=
      pulseValue r n+sign (sg j)*(K r:Nat)*(Z r:Nat)*(X r:Nat)^n
    have he:j-1=r+(r+1)*n:=by
      unfold j
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n (r+1)]
      omega
    have hpN:(R r)^(j-1)=Z r*(X r)^n:=by
      rw [he,Nat.pow_add,Nat.pow_mul]
      rfl
    have hpow:(R r:Int)^(j-1)=(Z r:Nat)*(X r:Nat)^n:=by exact_mod_cast hpN
    have hpow1:(R r:Int)^j=(R r:Int)*(R r:Int)^(j-1):=by
      calc
        _=(R r:Int)^((j-1)+1):=by congr 1
        _=_:=by rw [Int.pow_succ];ac_rfl
    have hpow2:(R r:Int)^(j+1)=(R r:Int)*(R r:Int)*(R r:Int)^(j-1):=by
      rw [Int.pow_succ,hpow1]
      ac_rfl
    rw [hpow2,hpow1,hpow]
    unfold K
    simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add,Int.add_mul]
    rw [show 121*(sign (sg j)*((Z r:Nat)*(X r:Nat)^n))=
      sign (sg j)*121*(Z r:Nat)*(X r:Nat)^n by ac_rfl,
      show 22*(sign (sg j)*((R r:Int)*((Z r:Nat)*(X r:Nat)^n)))=
      sign (sg j)*(22*(R r:Int))*(Z r:Nat)*(X r:Nat)^n by ac_rfl,
      show 11*(sign (sg j)*((R r:Int)*(R r:Int)*((Z r:Nat)*(X r:Nat)^n)))=
      sign (sg j)*(11*(R r:Int)*(R r:Int))*(Z r:Nat)*(X r:Nat)^n by ac_rfl]
    change pulseValue r n+sign (sg j)*121*(Z r:Nat)*(X r:Nat)^n+
      sign (sg j)*(22*(R r:Int))*(Z r:Nat)*(X r:Nat)^n+
      sign (sg j)*(11*(R r:Int)*(R r:Int))*(Z r:Nat)*(X r:Nat)^n =
      pulseValue r n+(sign (sg j)*(11*(R r:Int)*(R r:Int))*(Z r:Nat)*(X r:Nat)^n+
        sign (sg j)*(22*(R r:Int))*(Z r:Nat)*(X r:Nat)^n+
        sign (sg j)*121*(Z r:Nat)*(X r:Nat)^n)
    omega

theorem val5_formula (r : Nat) (hr:4≤r) :
    val r 5=22+132*(R r:Int)^(M r)+pulseValue r 23 := by
  change V (R r) (coeff r 5) (M r)=_
  have h:=V_congr (R r) (coeff r 5) (fun i=>delta 0 22 i+delta (M r) 132 i+pc r 23 i)
    (M r) (fun i hi=>coeff5_decomp r i hr hi)
  rw [h,V_add3,V_delta _ _ _ _ (by omega),V_delta _ _ _ _ (by omega),V_pc r 23 hr (by decide)]
  simp [Int.pow_zero]

def geo (x : Nat) : Nat→Nat
  | 0=>0
  | n+1=>1+x*x*geo x n

theorem geo_snoc (x n : Nat) : geo x (n+1)=geo x n+x^(2*n) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    have hp:x^(2*(n+1))=x*x*x^(2*n):=by
      rw [show 2*(n+1)=2+2*n by omega,Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
      simp
    rw [show geo x (n+1+1)=1+x*x*geo x (n+1) by rfl,ih,Nat.mul_add,hp]
    have hgeo:geo x n+x^(2*n)=1+x*x*geo x n:=ih.symm.trans (by rfl)
    omega

theorem sg_mul_odd (r i : Nat) (he:r%2=0) :
    sg (i*(r+1))=sg i := by
  unfold sg
  rw [Nat.mul_mod]
  have h:(r+1)%2=1:=by omega
  rw [h,Nat.mul_one,Nat.mod_mod]

theorem pulse_pair (r n : Nat) (he:r%2=0) :
    pulseValue r (2*n)=
      (K r:Nat)*(Z r:Nat)*((X r:Int)-1)*(geo (X r) n:Nat) := by
  induction n with
  | zero => simp [pulseValue,geo]
  | succ n ih =>
    have h1:sg ((2*n+1)*(r+1))=false:=by
      rw [sg_mul_odd r (2*n+1) he]
      simp [sg,show (2*n+1)%2≠0 by omega]
    have h2:sg ((2*n+2)*(r+1))=true:=by
      rw [sg_mul_odd r (2*n+2) he]
      simp [sg,show (2*n+2)%2=0 by omega]
    rw [show 2*(n+1)=2*n+2 by omega]
    rw [show pulseValue r (2*n+2)=pulseValue r (2*n+1)+
      sign (sg ((2*n+2)*(r+1)))*(K r:Nat)*(Z r:Nat)*(X r:Nat)^(2*n+1) by rfl,
      show pulseValue r (2*n+1)=pulseValue r (2*n)+
      sign (sg ((2*n+1)*(r+1)))*(K r:Nat)*(Z r:Nat)*(X r:Nat)^(2*n) by rfl,
      ih,h1,h2,geo_snoc]
    simp only [sign,Int.neg_mul,Int.one_mul,Int.natCast_add,Int.natCast_pow,Int.mul_add,Int.mul_sub]
    simp only [Bool.false_eq_true,if_false,if_true,Int.neg_mul,Int.one_mul]
    rw [Int.pow_succ ((X r:Nat):Int) (2*n)]
    have ha:((K r:Nat):Int)*((Z r:Nat):Int)*(((X r:Nat):Int)-1)*((X r:Nat):Int)^(2*n)=
      ((K r:Nat):Int)*((Z r:Nat):Int)*((X r:Nat):Int)^((2*n)+1)-
      ((K r:Nat):Int)*((Z r:Nat):Int)*((X r:Nat):Int)^(2*n):=by
      rw [Int.mul_sub,Int.mul_one,Int.sub_mul,Int.pow_succ]
      congr 1
      ac_rfl
    -- Explicit local scalar relation, then arithmetic cancellation.
    simp only [Int.pow_succ] at ha
    simp only [Int.mul_sub,Int.mul_one,Int.sub_mul]
    rw [show ((K r:Nat):Int)*((Z r:Nat):Int)*((X r:Nat):Int)*((X r:Nat):Int)^(2*n)=
      ((K r:Nat):Int)*((Z r:Nat):Int)*(((X r:Nat):Int)^(2*n)*((X r:Nat):Int)) by ac_rfl]
    omega

theorem pulse_odd (r n : Nat) (he:r%2=0) :
    pulseValue r (2*n+1)=(K r:Nat)*(Z r:Nat)*
      ((X r:Int)*(geo (X r) n:Nat)-(geo (X r) (n+1):Nat)) := by
  have hp:=pulse_pair r n he
  have hs:sg ((2*n+1)*(r+1))=false:=by
    rw [sg_mul_odd r (2*n+1) he]
    simp [sg,show (2*n+1)%2≠0 by omega]
  rw [show pulseValue r (2*n+1)=pulseValue r (2*n)+
    sign (sg ((2*n+1)*(r+1)))*(K r:Nat)*(Z r:Nat)*(X r:Nat)^(2*n) by rfl,
    hp,hs,geo_snoc]
  simp only [sign,Bool.false_eq_true,if_false,Int.neg_mul,Int.natCast_add,Int.natCast_pow,
    Int.mul_sub,Int.mul_add,Int.mul_one,Int.sub_mul]
  rw [show ((K r:Nat):Int)*((Z r:Nat):Int)*((X r:Int)*(geo (X r) n:Nat))=
    ((K r:Nat):Int)*((Z r:Nat):Int)*(X r:Int)*(geo (X r) n:Nat) by ac_rfl]
  simp only [Int.one_mul]
  omega

theorem pulse23 (r : Nat) (he:r%2=0) :
    pulseValue r 23=(K r:Nat)*(Z r:Nat)*
      ((X r:Int)*(geo (X r) 11:Nat)-(geo (X r) 12:Nat)) :=
  pulse_odd r 11 he

theorem val5_closed (r : Nat) (hr:4≤r) (he:r%2=0) :
    val r 5=132*(X r:Int)^24+22+(K r:Nat)*(Z r:Nat)*
      ((X r:Int)*(geo (X r) 11:Nat)-(geo (X r) 12:Nat)) := by
  rw [val5_formula r hr,pulse23 r he]
  have hN:R r^(M r)=X r^24:=by
    unfold M X
    rw [Nat.mul_comm 24 (r+1),Nat.pow_mul]
  have hI:(R r:Int)^(M r)=(X r:Int)^24:=by exact_mod_cast hN
  rw [hI]
  omega

#print axioms val5_closed
#print axioms val5_formula
#print axioms phase_safe
#print axioms orbit_five
#print axioms numeral_step
#print axioms valid_rows
#print axioms local_table
#print axioms endpoints_table
#print axioms nonzero_table
end Fusion196.AlignedPulseFiveClocks
