import AntiMaskRankDoubling

namespace Fusion196.AntiMaskAdjacentRank
open Lychrel196
open Fusion196.SignedBlockOracle
open AntiMaskRankGain
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

structure Word (d : Nat) (b : Nat → Nat) : Prop where
  size : 2 ≤ d
  bit : ∀ i, b i ≤ 1
  zero : ∀ i, d < i → b i = 0
  anti : ∀ i, i ≤ d → b i + b (d-i) = 1
  first : b 0 = 0
  second : b 1 = 1

def aff (d : Nat) (b : Nat→Nat) (x y i : Nat) : Nat :=
  if i≤d then if b i=0 then x else y else 0

def tape (b : Nat→Nat) (rise : Bool) (i : Nat) : Nat :=
  if rise then if i=0 then 1 else b i else 1-b i

def firstTape (b : Nat→Nat) (i : Nat) := b i

private theorem bit_disj (d : Nat) (b : Nat→Nat) (h : Word d b) (i : Nat) :
    b i=0 ∨ b i=1 := by have := h.bit i; omega

private theorem last_bit (d : Nat) (b : Nat→Nat) (h : Word d b) : b d=1 := by
  have he:=h.anti 0 (by omega)
  simpa [h.first] using he

private theorem amp_eleven (n : Nat) (h : n≤9) : Amp 1 (11*n) := by
  have he:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨n=7∨n=8∨n=9:=by omega
  rcases he with he|he|he|he|he|he|he|he|he|he <;> subst n <;> unfold Amp T H <;> decide +kernel

private theorem aff_valid (d : Nat) (b : Nat→Nat) (x y : Nat)
    (hx:x≤9) (hy:y≤9) : Valid 1 (xp (aff d b x y)) (yp (aff d b x y)) (d+1) := by
  intro i hi
  have haf : ∀ j, aff d b x y j ≤ 9 := by
    intro j
    unfold aff
    split
    · split <;> omega
    · omega
  have hp : pre (aff d b x y) i ≤ 9 := by
    cases i with
    | zero => simp [pre]
    | succ i => exact haf i
  have hs:=haf i
  refine ⟨amp_eleven _ (by omega),amp_eleven _ (by omega),?_⟩
  unfold xp yp
  by_cases h:pre (aff d b x y) i≤aff d b x y i
  · left;rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]
  · right;rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]

private theorem aff_top (d : Nat) (b : Nat→Nat) (x y : Nat) (h:Word d b) (hy:0<y) :
    0<xp (aff d b x y) (d+1) := by
  have hh:=last_bit d b h
  simp [xp,pre,aff,hh,show ¬ d+1≤d by omega]
  omega

private theorem out_local (a c t : Nat) (ht:t≤1) :
    out (11*(a-c)) (11*(c-a)) t =
      if a<c then 1 else if c<a then 0 else t := by
  unfold out
  by_cases h:a<c
  · rw [if_pos h,show a-c=0 by omega]
    simp only [Nat.mul_zero]
    rw [if_pos (by omega)]
  · rw [if_neg h]
    by_cases h':c<a
    · rw [if_pos h',show c-a=0 by omega]
      simp only [Nat.mul_zero,Nat.zero_add]
      rw [if_neg (by omega)]
    · have e:a=c:=by omega
      subst c
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.lt_irrefl,if_false]
      by_cases ht0:t=0
      · simp [ht0]
      · have ht1:t=1:=by omega
        simp [ht1]

private theorem aff_in (d : Nat) (b : Nat→Nat) (x y i : Nat) (hi:i≤d) :
    aff d b x y i=if b i=0 then x else y := by simp [aff,hi]

private theorem rising_next (d : Nat) (b : Nat→Nat) (x y i t : Nat)
    (h:Word d b) (hxy:x<y) (hi:i+1≤d)
    (ht:t≤1) (he:t=b i) :
    out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) t=b (i+1) := by
  change out (11*(aff d b x y i-aff d b x y (i+1))) (11*(aff d b x y (i+1)-aff d b x y i)) t=_
  rw [out_local _ _ _ ht,aff_in d b x y i (by omega),aff_in d b x y (i+1) hi,he]
  rcases bit_disj d b h i with h0|h0 <;>
    rcases bit_disj d b h (i+1) with h1|h1 <;> simp [h0,h1,hxy,show ¬y<x by omega]

private theorem falling_next (d : Nat) (b : Nat→Nat) (x y i t : Nat)
    (h:Word d b) (hxy:y<x) (hi:i+1≤d)
    (ht:t≤1) (he:t=1-b i) :
    out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) t=1-b (i+1) := by
  change out (11*(aff d b x y i-aff d b x y (i+1))) (11*(aff d b x y (i+1)-aff d b x y i)) t=_
  rw [out_local _ _ _ ht,aff_in d b x y i (by omega),aff_in d b x y (i+1) hi,he]
  rcases bit_disj d b h i with h0|h0 <;>
    rcases bit_disj d b h (i+1) with h1|h1 <;> simp [h0,h1,hxy,show ¬x<y by omega]

private theorem init_aff (d : Nat) (b : Nat→Nat) (x y : Nat) (h:Word d b) :
    out (xp (aff d b x y) 0) (yp (aff d b x y) 0) 0=if x=0 then 0 else 1 := by
  unfold xp yp pre
  rw [out_local _ _ _ (by decide),aff_in _ _ _ _ _ (by omega),h.first]
  simp only [if_true]
  by_cases hx:x=0
  · simp [hx]
  · simp [hx,show 0<x by omega,show ¬x<0 by omega]

private theorem rising_guard (d : Nat) (b : Nat→Nat) (x y : Nat)
    (h:Word d b) (hxy:x<y) (hx:x=0) :
    out (xp (aff d b x y) 0) (yp (aff d b x y) 0) 0=b 0 ∧
    ∀ i,i<d → out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) (b i)=b (i+1) := by
  constructor
  · rw [init_aff _ _ _ _ h,hx,h.first]; rfl
  · intro i hi
    exact rising_next _ _ _ _ _ _ h hxy (by omega) (h.bit _) rfl

private theorem falling_guard (d : Nat) (b : Nat→Nat) (x y : Nat)
    (h:Word d b) (hxy:y<x) :
    out (xp (aff d b x y) 0) (yp (aff d b x y) 0) 0=1-b 0 ∧
    ∀ i,i<d → out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) (1-b i)=1-b (i+1) := by
  constructor
  · rw [init_aff _ _ _ _ h,h.first,if_neg (by omega)]
  · intro i hi
    exact falling_next _ _ _ _ _ _ h hxy (by omega) (by omega) rfl

private theorem rising_exception (d : Nat) (b : Nat→Nat) (x y : Nat)
    (h:Word d b) (hxy:x<y) (hx:0<x) :
    out (xp (aff d b x y) 0) (yp (aff d b x y) 0) 0=tape b true 0 ∧
    ∀ i,i<d → out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) (tape b true i)=tape b true (i+1) := by
  constructor
  · rw [init_aff _ _ _ _ h,if_neg (by omega)]; rfl
  · intro i hi
    by_cases hz:i=0
    · subst i
      change out (11*(aff d b x y 0-aff d b x y 1)) (11*(aff d b x y 1-aff d b x y 0)) 1=_
      rw [out_local _ _ _ (by decide),aff_in d b x y 0 (by omega),aff_in d b x y 1 (by have := h.size;omega),h.first,h.second]
      simp [tape,hxy,h.second,show ¬y<x by omega]
    · have he:tape b true i=b i:=by simp [tape,hz]
      have he2:tape b true (i+1)=b (i+1):=by simp [tape]
      rw [he,he2]
      exact rising_next _ _ _ _ _ _ h hxy (by omega) (h.bit _) rfl

private theorem step_aff (s d : Nat) (b : Nat→Nat) (x y : Nat) (g u : Nat→Nat)
    (hs:2≤s) (h:Word d b) (hx:x≤9) (hy:y≤9) (hypos:0<y)
    (hb0:out (xp (aff d b x y) 0) (yp (aff d b x y) 0) 0=u 0)
    (hb:∀ i,i<d → out (xp (aff d b x y) (i+1)) (yp (aff d b x y) (i+1)) (u i)=u (i+1))
    (hg:∀ i,i≤d → g i+aff d b x y (d-i)=aff d b x y i+10*u (d-i)) :
    step (numA s (aff d b x y) d)=numA s g d := by
  exact exact_guarded_step s d (aff d b x y) g u hs (by simp [aff,show ¬ d+1≤d by omega]) (aff_valid _ _ _ _ hx hy)
    (aff_top _ _ _ _ h hypos) hb0 hb hg

private theorem update_bits (d : Nat) (b : Nat→Nat) (h:Word d b) (i:Nat) (hi:i≤d) :
    (b i=0 ∧ b (d-i)=1)∨(b i=1 ∧ b (d-i)=0) := by
  have ha:=h.anti i hi
  rcases bit_disj _ _ h i with h0|h0
  · left;omega
  · right;omega

def resultTape (d : Nat) (b : Nat→Nat) (i:Nat) :=
  aff d b 4 6 i+(if i=d then 10 else 0)

theorem step0 (s d : Nat) (b : Nat→Nat) (hs:2≤s) (h:Word d b) :
    step (numA s (aff d b 0 1) d)=numA s (aff d b 9 1) d := by
  obtain ⟨h0,hb⟩:=rising_guard d b 0 1 h (by decide) rfl
  apply step_aff _ _ _ _ _ _ b hs h (by decide) (by decide) (by decide) h0 hb
  intro i hi
  rcases update_bits _ _ h i hi with ⟨he,hf⟩|⟨he,hf⟩ <;>
    simp [aff,hi,show d-i≤d by omega,he,hf]

theorem step1 (s d : Nat) (b : Nat→Nat) (hs:2≤s) (h:Word d b) :
    step (numA s (aff d b 9 1) d)=numA s (aff d b 8 2) d := by
  obtain ⟨h0,hb⟩:=falling_guard d b 9 1 h (by decide)
  apply step_aff _ _ _ _ _ _ (fun i=>1-b i) hs h (by decide) (by decide) (by decide) h0 hb
  intro i hi
  rcases update_bits _ _ h i hi with ⟨he,hf⟩|⟨he,hf⟩ <;>
    simp [aff,hi,show d-i≤d by omega,he,hf]

theorem step2 (s d : Nat) (b : Nat→Nat) (hs:2≤s) (h:Word d b) :
    step (numA s (aff d b 8 2) d)=numA s (aff d b 6 4) d := by
  obtain ⟨h0,hb⟩:=falling_guard d b 8 2 h (by decide)
  apply step_aff _ _ _ _ _ _ (fun i=>1-b i) hs h (by decide) (by decide) (by decide) h0 hb
  intro i hi
  rcases update_bits _ _ h i hi with ⟨he,hf⟩|⟨he,hf⟩ <;>
    simp [aff,hi,show d-i≤d by omega,he,hf]

theorem step3 (s d : Nat) (b : Nat→Nat) (hs:2≤s) (h:Word d b) :
    step (numA s (aff d b 6 4) d)=numA s (aff d b 2 8) d := by
  obtain ⟨h0,hb⟩:=falling_guard d b 6 4 h (by decide)
  apply step_aff _ _ _ _ _ _ (fun i=>1-b i) hs h (by decide) (by decide) (by decide) h0 hb
  intro i hi
  rcases update_bits _ _ h i hi with ⟨he,hf⟩|⟨he,hf⟩ <;>
    simp [aff,hi,show d-i≤d by omega,he,hf]

theorem step4 (s d : Nat) (b : Nat→Nat) (hs:2≤s) (h:Word d b) :
    step (numA s (aff d b 2 8) d)=numA s (resultTape d b) d := by
  obtain ⟨h0,hb⟩:=rising_exception d b 2 8 h (by decide) (by decide)
  apply step_aff _ _ _ _ _ _ (tape b true) hs h (by decide) (by decide) (by decide) h0 hb
  intro i hi
  by_cases hz:i=d
  · subst i
    simp [resultTape,aff,tape,h.first,last_bit _ _ h]
  · have hz2:d-i≠0:=by omega
    rcases update_bits _ _ h i hi with ⟨he,hf⟩|⟨he,hf⟩ <;>
      simp [resultTape,aff,tape,hi,show d-i≤d by omega,hz,hz2,he,hf]


private theorem aff_bounded (d : Nat) (b : Nat→Nat) (x y i : Nat) (hx:x≤9) (hy:y≤9) :
    aff d b x y i≤9 := by
  unfold aff
  split
  · split <;> omega
  · omega

private theorem val_eq_of_pal_general (s d : Nat) (f g : Nat→Nat) (hs:3≤s)
    (hstep:step (numA s f d)=numA s g d)
    (hp:Palindrome (numA s f d)) :
    v (10^s) g d=2*v (10^s) f d := by
  have hS:1000≤10^s:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have he:numA s g d=2*numA s f d:=by
    rw [←hstep]
    unfold step Palindrome at *
    omega
  unfold numA at he
  rw [show 2*(11*(10^s-1)*v (10^s) f d)=11*(10^s-1)*(2*v (10^s) f d) by ac_rfl] at he
  exact Nat.mul_left_cancel (show 0<11*(10^s-1) by omega) he

private theorem safe_low_general (s d : Nat) (f g : Nat→Nat) (hs:3≤s)
    (hstep:step (numA s f d)=numA s g d)
    (hf:f 0≤9) (hg:g 0≤16) (hne:g 0≠2*f 0) :
    ¬Palindrome (numA s f d) := by
  intro hp
  have he:=val_eq_of_pal_general s d f g hs hstep hp
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hmod:=congrArg (fun n:Nat=>n%S) he
  change v S g d%S=(2*v S f d)%S at hmod
  rw [val_mod_base,Nat.mul_mod,val_mod_base,
    Nat.mod_eq_of_lt (show g 0<S by omega),
    Nat.mod_eq_of_lt (show f 0<S by omega),
    Nat.mod_eq_of_lt (show 2<S by omega),
    Nat.mod_eq_of_lt (show 2*f 0<S by omega)] at hmod
  exact hne hmod

theorem safe0 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (aff d b 0 1) d) := by
  apply safe_low_general _ _ _ _ hs (step0 s d b (by omega) h) <;> simp [aff,h.first]

theorem safe1 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (aff d b 9 1) d) := by
  apply safe_low_general _ _ _ _ hs (step1 s d b (by omega) h) <;> simp [aff,h.first]

theorem safe2 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (aff d b 8 2) d) := by
  apply safe_low_general _ _ _ _ hs (step2 s d b (by omega) h) <;> simp [aff,h.first]

theorem safe3 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (aff d b 6 4) d) := by
  apply safe_low_general _ _ _ _ hs (step3 s d b (by omega) h) <;> simp [aff,h.first]

theorem safe4 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (aff d b 2 8) d) := by
  intro hp
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hSS:=Nat.mul_le_mul_right S hS
  have he:=val_eq_of_pal_general s d (aff d b 2 8) (resultTape d b) hs (step4 s d b (by omega) h) hp
  have hmod:=congrArg (fun n:Nat=>n%(S*S)) he
  have hd:d-2+2=d:=by have :=h.size;omega
  change v S (resultTape d b) d%(S*S)=(2*v S (aff d b 2 8) d)%(S*S) at hmod
  rw [←hd,val_mod_two,Nat.mul_mod,val_mod_two] at hmod
  have hz:0≠d:=by have :=h.size;omega
  have ho:1≠d:=by have :=h.size;omega
  have ht:1≤d:=by have :=h.size;omega
  simp only [hd,aff,resultTape,h.first,h.second,hz,ho,ht,show 0≤d by omega,if_true,if_false,Nat.add_zero,show ¬(1:Nat)=0 by decide] at hmod
  rw [Nat.mod_eq_of_lt (show 4+S*6<S*S by omega),
    Nat.mod_eq_of_lt (show 2<S*S by omega),
    Nat.mod_eq_of_lt (show 2+S*8<S*S by omega),
    Nat.mod_eq_of_lt (show 2*(2+S*8)<S*S by omega)] at hmod
  omega

private theorem top_bounds_general (S d : Nat) (f : Nat→Nat) (hS:0<S)
    (hd:0<d) (hb:∀ i,i<d → f i<S) :
    f d*S^d≤v S f d ∧ v S f d<(f d+1)*S^d := by
  obtain ⟨e,he⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  subst d
  have h:=val_lt S f e hS (fun i hi=>hb i (by omega))
  rw [v_snoc S f e,Nat.add_mul,Nat.one_mul]
  simp only [Nat.succ_eq_add_one]
  omega

theorem small_width (s d : Nat) (b : Nat→Nat) (x y : Nat)
    (hs:3≤s) (h:Word d b) (hx:x≤9) (hy:y≤8) (hpos:0<y) :
    10^((d+1)*s+1)≤numA s (aff d b x y) d ∧ numA s (aff d b x y) d<10^((d+1)*s+2) := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hb:∀ i,i<d → aff d b x y i<S:=by
    intro i hi
    have hb:=aff_bounded d b x y i hx (by omega)
    omega
  obtain ⟨ht0,ht1⟩:=top_bounds_general S d (aff d b x y) (by omega) (by have :=h.size;omega) hb
  have htop:aff d b x y d=y:=by simp [aff,last_bit _ _ h]
  rw [htop] at ht0 ht1
  have hl:=Nat.mul_le_mul_right (S^d) (show 1≤y by omega)
  rw [Nat.one_mul] at hl
  have hu:=Nat.mul_le_mul_right (S^d) (show y+1≤9 by omega)
  have hnlo:S^d≤v S (aff d b x y) d:=by omega
  have hnhi:v S (aff d b x y) d<9*S^d:=by omega
  have hc1:10*S≤11*(S-1):=by omega
  have hc2:11*(S-1)≤11*S:=by omega
  have l:=Nat.mul_le_mul hc1 hnlo
  have u:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (v S (aff d b x y) d) hc2)
      (Nat.mul_lt_mul_of_pos_left hnhi (show 0<11*S by omega))
  rw [show 10*S*S^d=10*S^(d+1) by rw [Nat.pow_succ];ac_rfl] at l
  rw [show 11*S*(9*S^d)=99*S^(d+1) by rw [Nat.pow_succ,show 99=11*9 by decide];ac_rfl] at u
  have hbase:S^(d+1)=10^((d+1)*s):=by unfold S;rw [←Nat.pow_mul,Nat.mul_comm]
  have he1:10^((d+1)*s+1)=10*S^(d+1):=by rw [Nat.pow_succ,←hbase,Nat.mul_comm]
  have he2:10^((d+1)*s+2)=100*S^(d+1):=by rw [Nat.pow_add,←hbase]; exact Nat.mul_comm _ _
  unfold numA
  rw [he1,he2]
  exact ⟨l,Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ (by decide : 99≤100))⟩

theorem wide_width (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    10^((d+1)*s+2)≤numA s (resultTape d b) d ∧ numA s (resultTape d b) d<2*10^((d+1)*s+2) := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hb:∀ i,i<d → resultTape d b i<S:=by
    intro i hi
    have hb:=aff_bounded d b 4 6 i (by decide) (by decide)
    simp [resultTape,show i≠d by omega]
    omega
  obtain ⟨hl,hu⟩:=top_bounds_general S d (resultTape d b) (by omega) (by have :=h.size;omega) hb
  have htop:resultTape d b d=16:=by simp [resultTape,aff,last_bit _ _ h]
  rw [htop] at hl hu
  have hc:100*S≤11*(S-1)*16:=by omega
  have hcl:11*(S-1)*(16*S^d)≤11*(S-1)*v S (resultTape d b) d:=Nat.mul_le_mul_left _ hl
  have lc:=Nat.mul_le_mul_right (S^d) hc
  rw [show 11*(S-1)*16*S^d=11*(S-1)*(16*S^d) by ac_rfl,
      show 100*S*S^d=100*S^(d+1) by rw [Nat.pow_succ];ac_rfl] at lc
  have hc2:11*(S-1)≤11*S:=by omega
  have u:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (v S (resultTape d b) d) hc2)
      (Nat.mul_lt_mul_of_pos_left hu (show 0<11*S by omega))
  have hnorm:11*S*(17*S^d)=187*S^(d+1):=by rw [Nat.pow_succ,show 187=11*17 by decide];ac_rfl
  change 11*(S-1)*v S (resultTape d b) d<11*S*(17*S^d) at u
  rw [hnorm] at u
  have hbase:S^(d+1)=10^((d+1)*s):=by unfold S;rw [←Nat.pow_mul,Nat.mul_comm]
  have he2:10^((d+1)*s+2)=100*S^(d+1):=by rw [Nat.pow_add,←hbase]; exact Nat.mul_comm _ _
  unfold numA
  rw [he2,←Nat.mul_assoc]
  exact ⟨Nat.le_trans lc hcl,Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ (by decide : 187≤2*100))⟩


open DecimalDigits ModularAutonomy

theorem result_units (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    numA s (resultTape d b) d%10=6 := by
  let S:=10^s
  have hS:1000≤S:=Nat.pow_le_pow_right (by decide : 0<10) hs
  have hs10:S=10*10^(s-1):=by
    change 10^s=10*10^(s-1)
    rw [Nat.mul_comm,←Nat.pow_succ,show (s-1).succ=s by omega]
  have hdvd:10∣S:=⟨10^(s-1),hs10⟩
  have hz:0≠d:=by have :=h.size;omega
  have hv:v S (resultTape d b) d%10=4 := by
    rw [←Nat.mod_mod_of_dvd _ hdvd,val_mod_base]
    have he:resultTape d b 0=4:=by simp [resultTape,aff,h.first,hz]
    rw [he,Nat.mod_eq_of_lt (show 4<S by omega)]
  have hM:S-1=10*(10^(s-1)-1)+9:=by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,←hs10]
    omega
  have hm:(S-1)%10=9:=by rw [hM,Nat.mul_add_mod_self_left]
  change (11*(S-1)*v S (resultTape d b) d)%10=6
  rw [Nat.mul_mod,Nat.mul_mod 11 (S-1),hm,hv]

theorem safe5 (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
    ¬Palindrome (numA s (resultTape d b) d) := by
  intro hp
  let k:=(d+1)*s+2
  let n:=numA s (resultTape d b) d
  obtain ⟨hl,hh⟩:=wide_width s d b hs h
  change 10^k≤n at hl
  change n<2*10^k at hh
  have hhi:n<10^(k+1):=by
    rw [Nat.pow_succ]
    change n<10^k*10
    omega
  have hlow:10^(k+1-1)≤n:=by rw [show k+1-1=k by omega];exact hl
  obtain ⟨dig,hd⟩:=canonical_of_pow_bounds n (k+1) (by omega) hlow hhi
  have hlead:=canonical_lead_of_interval n k 1 dig hd (by simpa only [Nat.one_mul] using hl) hh
  have hr:=AstraModular.reverse10_mod10 n dig (k+1) hd
  rw [show k+1-1=k by omega,hlead] at hr
  have he:=congrArg (fun x:Nat=>x%10) hp
  change reverse10 n%10=n%10 at he
  have hnmod:n%10=6:=result_units s d b hs h
  omega

theorem arbitrary_macro (s d : Nat) (b : Nat→Nat) (hs:3≤s) (h:Word d b) :
  step (numA s (aff d b 0 1) d)=numA s (aff d b 9 1) d ∧
  step (numA s (aff d b 9 1) d)=numA s (aff d b 8 2) d ∧
  step (numA s (aff d b 8 2) d)=numA s (aff d b 6 4) d ∧
  step (numA s (aff d b 6 4) d)=numA s (aff d b 2 8) d ∧
  step (numA s (aff d b 2 8) d)=numA s (resultTape d b) d ∧
  ¬Palindrome (numA s (aff d b 0 1) d) ∧
  ¬Palindrome (numA s (aff d b 9 1) d) ∧
  ¬Palindrome (numA s (aff d b 8 2) d) ∧
  ¬Palindrome (numA s (aff d b 6 4) d) ∧
  ¬Palindrome (numA s (aff d b 2 8) d) ∧
  ¬Palindrome (numA s (resultTape d b) d) :=
  ⟨step0 s d b (by omega) h,step1 s d b (by omega) h,step2 s d b (by omega) h,
  step3 s d b (by omega) h,step4 s d b (by omega) h,safe0 s d b hs h,safe1 s d b hs h,
  safe2 s d b hs h,safe3 s d b hs h,safe4 s d b hs h,safe5 s d b hs h⟩

#print axioms arbitrary_macro
#print axioms result_units
#print axioms small_width
#print axioms wide_width
end Fusion196.AntiMaskAdjacentRank