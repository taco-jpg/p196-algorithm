import AntiPlateauLayout
import AlignedPulseRank
namespace Fusion196.AlignedPulseStock
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge Fusion196.CompressedRankBridge
open Fusion196.AdjacentBlockAlias (cat valCat catBound)
open Fusion196.BinaryPalBorrowGauge (value_lt_pow)
open Fusion196.AntiPlateauLayout (L t Stock)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def tape : List Block→Nat→Nat
  | [] => fun _=>0
  | (w,a)::xs=>cat (paddedDigits a) w (tape xs)

theorem tape_value (xs : List Block) (hb:Bounded xs) :
    value (tape xs) (width xs)=num xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    rcases x with ⟨w,a⟩
    rcases hb with ⟨ha,hxs⟩
    simp only [tape,width,num,valCat,paddedDigits_value a w ha,ih hxs]

theorem tape_bound (xs : List Block) : ∀ i,i<width xs→tape xs i≤9 := by
  induction xs with
  | nil=>intro i hi; simp [width] at hi
  | cons x xs ih =>
    rcases x with ⟨w,a⟩
    exact catBound (fun i _=>paddedDigits_bound a i) ih

theorem tape_append_hi (xs ys : List Block) (i : Nat) (hi:width xs≤i) :
    tape (xs++ys) i=tape ys (i-width xs) := by
  induction xs generalizing i with
  | nil=>simp [width]
  | cons x xs ih =>
    rcases x with ⟨w,a⟩
    simp only [width] at hi ⊢
    simp only [List.cons_append,tape,cat,if_neg (by omega:¬i<w)]
    rw [ih (i-w) (by omega),show i-w-width xs=i-(w+width xs) by omega]

theorem tape_cons_lo (w a : Nat) (xs : List Block) (i : Nat) (hi:i<w) :
    tape ((w,a)::xs) i=paddedDigits a i := by simp [tape,cat,hi]

theorem digits_zero_high (a i : Nat) (ha:a<10^i) : paddedDigits a i=0 := by
  induction i generalizing a with
  | zero =>
    have h0:a=0:=by simpa using ha
    subst a; decide
  | succ i ih =>
    unfold paddedDigits
    apply ih
    apply (Nat.div_lt_iff_lt_mul (by decide:0<10)).mpr
    simpa [Nat.pow_succ] using ha

theorem digits_comp (w a i : Nat) (ha:a<10^w) (hi:i<w) :
    paddedDigits (10^w-1-a) i=9-paddedDigits a i := by
  have hv:=value_nineComp_add (paddedDigits a) w (fun j _=>paddedDigits_bound a j)
  rw [paddedDigits_value a w ha] at hv
  have h1:value (nineComp (paddedDigits a)) w=10^w-1-a:=by omega
  have hlt:10^w-1-a<10^w:=by have :=Nat.pow_pos (n:=w) (by decide:0<10);omega
  have he:=paddedDigits_value (10^w-1-a) w hlt
  have hh:=value_injective (paddedDigits (10^w-1-a)) (nineComp (paddedDigits a)) w
    (fun j _=>paddedDigits_bound _ j) (by intro j hj;unfold nineComp;omega) (by omega)
  exact hh i hi

theorem digits_nine_high (w a i : Nat) (ha:0<a) (ha2:a≤10^i) (hi:i<w) :
    paddedDigits (10^w-a) i=9 := by
  have hle:10^i≤10^w:=Nat.pow_le_pow_right (by decide:0<10) (by omega)
  have h1:a-1<10^w:=by omega
  rw [show 10^w-a=10^w-1-(a-1) by omega,digits_comp w (a-1) i h1 hi,
    digits_zero_high (a-1) i (by omega)]

theorem pairs_split (r a b n k : Nat) :
    AlignedPulseRank.pairs r a b (n+k)=
      AlignedPulseRank.pairs r a b n++AlignedPulseRank.pairs r a b k := by
  induction n with
  | zero => simp [AlignedPulseRank.pairs]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega,AlignedPulseRank.pairs,ih,
      AlignedPulseRank.pairs]
    simp [List.append_assoc]

def w (r : Nat) := AlignedPulseRank.word r (AlignedPulseRank.aneg r) (AlignedPulseRank.apos r)
def d (r : Nat) := tape (w r)

theorem stock_width (r : Nat) (hr:4≤r) :
    width (w r)=L r := by
  unfold w
  rw [AlignedPulseRank.word_width r _ _ hr]
  unfold L Fusion196.AntiPlateauLayout.N t AlignedPulseRank.g
  ac_rfl

theorem aneg_short (r : Nat) (hr:4≤r) : AlignedPulseRank.aneg r<10^(r+3) := by
  have hg:=AlignedPulseRank.R_ge r hr
  unfold AlignedPulseRank.aneg AlignedPulseRank.R at *
  rw [Nat.pow_add,show 10^3=1000 by decide,Nat.mul_comm (10^r)]
  omega

theorem apos_short (r : Nat) (hr:4≤r) : AlignedPulseRank.apos r<10^(r+3) := by
  have hg:=AlignedPulseRank.R_ge r hr
  unfold AlignedPulseRank.apos AlignedPulseRank.R at *
  rw [Nat.pow_add,show 10^3=1000 by decide,Nat.mul_comm (10^r)]
  omega

theorem actual_stock0 (r i : Nat) (_hr:4≤r)
    (hl:3≤i) (hu:i<AlignedPulseRank.g r-r) : d r i=0 := by
  unfold d w AlignedPulseRank.word
  simp only [List.singleton_append]
  rw [tape_cons_lo _ _ _ _ hu]
  apply digits_zero_high
  have he:10^3≤10^i:=Nat.pow_le_pow_right (by decide : 0<10) hl
  omega

theorem interior_odd (r j i : Nat) (hr:4≤r) (hj:j<11)
    (hl:(2*j+1)*AlignedPulseRank.g r+3≤i) (hu:i<(2*j+2)*AlignedPulseRank.g r-r) :
    d r i=9 := by
  let a:=AlignedPulseRank.aneg r
  let b:=AlignedPulseRank.apos r
  let g:=AlignedPulseRank.g r
  let pre:List Block:=[(g-r,22)]++AlignedPulseRank.pairs r a b j
  let post:List Block:=AlignedPulseRank.pairs r a b (11-j)++
    [(g+r,AlignedPulseRank.X r*AlignedPulseRank.R r-a),(3,131)]
  have hw:w r=pre++post:=by
    unfold w AlignedPulseRank.word pre post
    have hs:=pairs_split r (AlignedPulseRank.aneg r) (AlignedPulseRank.apos r) j (11-j)
    rw [show j+(11-j)=11 by omega] at hs
    rw [hs]
    simp [List.append_assoc,a,b,g]
  have hpre:width pre=(2*j+1)*g-r:=by
    unfold pre
    rw [AlignedPulseRank.width_append,AlignedPulseRank.pairs_width]
    simp only [width,Nat.add_zero]
    have hg:=AlignedPulseRank.ge_g r hr
    change g-r+2*g*j=(2*j+1)*g-r
    rw [Nat.add_mul,Nat.one_mul,show 2*j*g=2*g*j by ac_rfl]
    omega
  change (2*j+1)*g+3≤i at hl
  change i<(2*j+2)*g-r at hu
  have hg0:r≤g:=by have :=AlignedPulseRank.ge_g r hr;unfold g;omega
  have hg1:r≤(2*j+1)*g:=by
    have hh:=Nat.mul_le_mul_right g (show 1≤2*j+1 by omega)
    simp at hh
    omega
  have hi:width pre≤i:=by rw [hpre];omega
  have hlow:r+3≤i-width pre:=by rw [hpre];omega
  have hhigh:i-width pre<g:=by
    rw [hpre]
    rw [show (2*j+2)*g=(2*j+1)*g+g by
      rw [show 2*j+2=2*j+1+1 by omega,Nat.add_mul,Nat.one_mul]] at hu
    omega
  have hpost:post=AlignedPulseRank.pairWord r a b++
    (AlignedPulseRank.pairs r a b (10-j)++
      [(g+r,AlignedPulseRank.X r*AlignedPulseRank.R r-a),(3,131)]) := by
    unfold post
    rw [show 11-j=(10-j)+1 by omega,AlignedPulseRank.pairs,List.append_assoc]
  unfold d
  rw [hw,tape_append_hi _ _ _ hi,hpost]
  unfold AlignedPulseRank.pairWord
  simp only [List.cons_append]
  rw [tape_cons_lo _ _ _ _ hhigh]
  apply digits_nine_high
  · exact (AlignedPulseRank.a_bounds r hr).1.1
  · have hm:=Nat.pow_le_pow_right (by decide:0<10) hlow
    have hshort:=aneg_short r hr
    omega
  · exact hhigh

theorem interior_even (r j i : Nat) (hr:4≤r) (hj:j<11)
    (hl:(2*j+2)*AlignedPulseRank.g r+3≤i) (hu:i<(2*j+3)*AlignedPulseRank.g r-r) :
    d r i=0 := by
  let a:=AlignedPulseRank.aneg r
  let b:=AlignedPulseRank.apos r
  let g:=AlignedPulseRank.g r
  let pre:List Block:=[(g-r,22)]++AlignedPulseRank.pairs r a b j++[(g,AlignedPulseRank.X r-a)]
  let post:List Block:=[(g,b-1)]++AlignedPulseRank.pairs r a b (10-j)++
    [(g+r,AlignedPulseRank.X r*AlignedPulseRank.R r-a),(3,131)]
  have hw:w r=pre++post:=by
    unfold w AlignedPulseRank.word pre post
    have hs:=pairs_split r (AlignedPulseRank.aneg r) (AlignedPulseRank.apos r) j ((10-j)+1)
    rw [show j+((10-j)+1)=11 by omega] at hs
    rw [hs,AlignedPulseRank.pairs]
    simp [AlignedPulseRank.pairWord,List.append_assoc,a,b,g]
  have hpre:width pre=(2*j+2)*g-r:=by
    unfold pre
    rw [AlignedPulseRank.width_append,AlignedPulseRank.width_append,AlignedPulseRank.pairs_width]
    simp only [width,Nat.add_zero]
    have hg:=AlignedPulseRank.ge_g r hr
    change g-r+2*g*j+g=(2*j+2)*g-r
    rw [Nat.add_mul,show 2*j*g=2*g*j by ac_rfl]
    omega
  change (2*j+2)*g+3≤i at hl
  change i<(2*j+3)*g-r at hu
  have hg0:r≤g:=by have :=AlignedPulseRank.ge_g r hr;unfold g;omega
  have hg1:r≤(2*j+2)*g:=by
    have hh:=Nat.mul_le_mul_right g (show 1≤2*j+2 by omega)
    simp at hh
    omega
  have hi:width pre≤i:=by rw [hpre];omega
  have hlow:r+3≤i-width pre:=by rw [hpre];omega
  have hhigh:i-width pre<g:=by
    rw [hpre]
    rw [show (2*j+3)*g=(2*j+2)*g+g by
      rw [show 2*j+3=2*j+2+1 by omega,Nat.add_mul,Nat.one_mul]] at hu
    omega
  unfold d
  rw [hw,tape_append_hi _ _ _ hi]
  unfold post
  simp only [List.singleton_append,List.cons_append]
  rw [tape_cons_lo _ _ _ _ hhigh]
  apply digits_zero_high
  have hm:=Nat.pow_le_pow_right (by decide:0<10) hlow
  have hshort:=apos_short r hr
  change AlignedPulseRank.apos r-1<_
  omega

theorem last_odd (r i : Nat) (hr:4≤r)
    (hl:23*AlignedPulseRank.g r+3≤i) (hu:i<24*AlignedPulseRank.g r-r) : d r i=9 := by
  let a:=AlignedPulseRank.aneg r
  let b:=AlignedPulseRank.apos r
  let g:=AlignedPulseRank.g r
  let pre:List Block:=[(g-r,22)]++AlignedPulseRank.pairs r a b 11
  let post:List Block:=[(g+r,AlignedPulseRank.X r*AlignedPulseRank.R r-a),(3,131)]
  have hw:w r=pre++post:=by simp [w,AlignedPulseRank.word,pre,post,List.append_assoc,a,b,g]
  have hpre:width pre=23*g-r:=by
    unfold pre
    rw [AlignedPulseRank.width_append,AlignedPulseRank.pairs_width]
    simp only [width,Nat.add_zero]
    have hg:=AlignedPulseRank.ge_g r hr
    change g-r+2*g*11=23*g-r
    omega
  have hi:width pre≤i:=by rw [hpre];omega
  have hlow:r+3≤i-width pre:=by rw [hpre];omega
  have hhigh:i-width pre<g+r:=by rw [hpre];omega
  unfold d
  rw [hw,tape_append_hi _ _ _ hi]
  unfold post
  rw [tape_cons_lo _ _ _ _ hhigh]
  rw [show AlignedPulseRank.X r*AlignedPulseRank.R r=10^(g+r) by
    unfold AlignedPulseRank.X AlignedPulseRank.R g;rw [Nat.pow_add]]
  apply digits_nine_high
  · exact (AlignedPulseRank.a_bounds r hr).1.1
  · have hm:=Nat.pow_le_pow_right (by decide:0<10) hlow
    have hshort:=aneg_short r hr
    omega
  · exact hhigh

theorem actual_stock (r : Nat) (hr:44≤r) : Stock r (d r) := by
  intro j hj i hl hu
  have hg:t r=r+1:=rfl
  rw [hg,Nat.mul_assoc,show r*(r+1)=AlignedPulseRank.g r by rfl] at hl
  rw [hg,Nat.mul_assoc,show r*(r+1)=AlignedPulseRank.g r by rfl] at hu
  by_cases h0:j=0
  · subst j
    simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at hl hu ⊢
    exact actual_stock0 r i (by omega) hl hu
  by_cases hlast:j=23
  · subst j
    have h:=last_odd r i (by omega) hl (by omega)
    simpa using h
  by_cases he:j%2=0
  · let k:=(j-2)/2
    have hk:k<11:=by unfold k;omega
    have hjk:j=2*k+2:=by unfold k;omega
    rw [if_pos he]
    apply interior_even r k i (by omega) hk
    · rwa [←hjk]
    · rw [show 2*k+3=j+1 by omega];exact hu
  · let k:=(j-1)/2
    have hk:k<11:=by unfold k;omega
    have hjk:j=2*k+1:=by unfold k;omega
    rw [if_neg he]
    apply interior_odd r k i (by omega) hk
    · rwa [←hjk]
    · rw [show 2*k+2=j+1 by omega];exact hu

theorem d_bounded (r : Nat) (hr:4≤r) :
    ∀ i,i<L r→d r i≤9 := by
  intro i hi
  exact tape_bound (w r) i (by rw [stock_width r hr];exact hi)

theorem word_hyp (r : Nat) (hr:4≤r) :
    Bounded (w r) ∧ Full (w r) := by
  obtain ⟨⟨ha,haH⟩,⟨hb,hbH⟩⟩:=AlignedPulseRank.a_bounds r hr
  have hx:=AlignedPulseRank.H_le_X r hr
  exact ⟨AlignedPulseRank.word_bounded r _ _ hr ha (by omega) hb (by omega),
    AlignedPulseRank.word_full r _ _ hr ha (by omega) hb (by omega)⟩

theorem d_value (r : Nat) (hr:4≤r) :
    value (d r) (L r)=AlignedPulseRank.Yalias r := by
  rw [←stock_width r hr]
  exact tape_value (w r) (word_hyp r hr).1

theorem d_lead (r : Nat) (hr:4≤r) : 0<d r (L r-1) := by
  have h:=word_hyp r hr
  have hf:=h.2.2.1
  rw [stock_width r hr] at hf
  have hv:=d_value r hr
  have hL:0<L r:=by unfold L Fusion196.AntiPlateauLayout.N t;omega
  by_cases hz:d r (L r-1)=0
  · have hh:value (d r) (L r)=value (d r) (L r-1):=by
      calc
        value (d r) (L r)=value (d r) ((L r-1)+1):=congrArg (value (d r)) (by omega)
        _=value (d r) (L r-1):=by rw [value,hz];simp
    have ht:=value_lt_pow (d r) (L r-1) (fun i hi=>d_bounded r hr i (by omega))
    change 10^(L r-1)≤AlignedPulseRank.Yalias r at hf
    omega
  · omega

theorem value_unit (e : Nat→Nat) (l : Nat) (hl:0<l) (hb:e 0≤9) :
    value e l%10=e 0 := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:l≠0)
  rw [value_shift,Nat.add_mod,Nat.mul_mod]
  simp [Nat.mod_eq_of_lt (show e 0<10 by omega)]

theorem d_ends (r : Nat) (hr:4≤r) : d r 0=2 ∧ d r (L r-1)=1 := by
  have hL:0<L r:=by unfold L Fusion196.AntiPlateauLayout.N t;omega
  have hb:=d_bounded r hr
  have hv:=d_value r hr
  obtain ⟨⟨ha,haH⟩,⟨hb0,hbH⟩⟩:=AlignedPulseRank.a_bounds r hr
  have hx:=AlignedPulseRank.H_le_X r hr
  have h1:=AlignedPulseRank.num_units r _ _ hr (by omega:AlignedPulseRank.aneg r<AlignedPulseRank.X r) hb0
  have h2:=AlignedPulseRank.reverse_units_word r _ _ hr ha haH hb0 hbH
  change AlignedPulseRank.Yalias r%10=2 at h1
  change reverse10 (AlignedPulseRank.Yalias r)%10=1 at h2
  rw [←hv,value_unit _ _ hL (hb 0 hL)] at h1
  rw [←hv,reverse10_value _ _ hb (Or.inr (d_lead r hr)),
    value_unit _ _ hL (by unfold reflected;exact hb _ (by omega))] at h2
  change d r (L r-1-0)=1 at h2
  simp at h2
  exact ⟨h1,h2⟩

def flatDigits (r : Nat) := Fusion196.AntiPlateauMany.run (d r) (t r) (Fusion196.AntiPlateauLayout.plan r)
def flat (r : Nat) := value (flatDigits r) (L r)

theorem actual_flat (r : Nat) (hr:44≤r) :
    Fusion196.AntiPlateauMany.RunFacts (d r) (flatDigits r) (L r) (t r)
      (Fusion196.AntiPlateauLayout.plan r) :=
  Fusion196.AntiPlateauLayout.actual_layout r (d r) hr (actual_stock r hr)
    (d_bounded r (by omega)) (d_lead r (by omega))

theorem flat_component (r : Nat) (hr:44≤r) :
    step (flat r)=step (AlignedPulseRank.Yalias r) ∧
    10^(L r-1)≤flat r ∧ flat r<10^(L r) ∧ ¬Palindrome (flat r) ∧
    SafeComponent.Connected step Palindrome (AlignedPulseRank.Yalias r) (flat r) := by
  have hf:=actual_flat r hr
  have hv:=d_value r (by omega)
  have he:=d_ends r (by omega)
  have hL:0<L r:=by unfold L Fusion196.AntiPlateauLayout.N t;omega
  have hlead:0<flatDigits r (L r-1):=by rw [hf.ends.2,he.2];decide
  have hnext:step (flat r)=step (AlignedPulseRank.Yalias r):=by
    unfold flat
    rw [hf.next,hv]
  have hs:¬Palindrome (flat r):=by
    unfold flat
    rw [palindrome_value_iff _ _ hf.bounded (Or.inr hlead)]
    intro hp
    have h:=hp 0 hL
    rw [show L r-1-0=L r-1 by omega,hf.ends.1,hf.ends.2,he.1,he.2] at h
    contradiction
  obtain ⟨⟨ha,haH⟩,⟨hb,hbH⟩⟩:=AlignedPulseRank.a_bounds r (by omega)
  have hsrc:¬Palindrome (AlignedPulseRank.Yalias r):=
    AlignedPulseRank.word_safe r _ _ (by omega) ha haH hb hbH
  refine ⟨hnext,Fusion196.BinaryPalBorrowGauge.value_ge_pow _ _ hL hlead,
    value_lt_pow _ _ hf.bounded,hs,?_⟩
  apply SafeComponent.Connected.backward _ hs
  rw [hnext]
  exact SafeComponent.Connected.forward SafeComponent.Connected.refl hsrc

#print axioms flat_component
#print axioms actual_stock
end Fusion196.AlignedPulseStock
