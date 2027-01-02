import AntiMaskAdjacentRank
import LagTwoPalGauge
import AdjacentBlockAlias

namespace Fusion196.AntiMaskMarkerSmoothing
open Lychrel196 DecimalDigits
open Fusion196.AntiMaskAdjacentRank Fusion196.LagTwoPalGauge
open Fusion196.BinaryPalBorrowGauge (shift)
open Fusion196.AdjacentBlockAlias (cat valCat)
open Fusion196.SignedBlockOracle (v tail)
open AntiMaskRankGain (numA v_add v_mul pre)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def len (s d:Nat):Nat := (d+1)*s+1

def e (s d:Nat) (b:Nat→Nat) (i:Nat):Nat :=
  if i<d*s then 4+2*b (i/s)
  else if i=d*s then 6
  else if i<(d+1)*s then 7
  else if i=(d+1)*s then 1 else 0

def marker (s d i:Nat):Prop := 0<i ∧ i≤d*s ∧ i%s=0
instance (s d i:Nat):Decidable (marker s d i) := by unfold marker;infer_instance

def f (s d:Nat)(b:Nat→Nat)(i:Nat):Nat :=
  if marker s d i then 4+b (i/s)+b (i/s-1) else e s d b i

private theorem bit_disj (d:Nat)(b:Nat→Nat)(h:Word d b)(i:Nat):b i=0∨b i=1:=by
  have :=h.bit i;omega
private theorem last_bit (d:Nat)(b:Nat→Nat)(h:Word d b):b d=1:=by
  have hh:=h.anti 0 (by omega)
  simpa [h.first] using hh
private theorem penult_bit (d:Nat)(b:Nat→Nat)(h:Word d b):b (d-1)=0:=by
  have hh:=h.anti 1 (by have :=h.size;omega)
  rw [h.second] at hh
  omega

private theorem block_div (s j u:Nat)(hs:0<s)(hu:u<s):(j*s+u)/s=j:=by
  rw [Nat.mul_comm j s,Nat.mul_add_div hs,Nat.div_eq_of_lt hu,Nat.add_zero]
private theorem block_mod (s j u:Nat)(hu:u<s):(j*s+u)%s=u:=by
  rw [Nat.mul_comm j s,Nat.mul_add_mod,Nat.mod_eq_of_lt hu]
private theorem pos_le (s j t:Nat)(h:j≤t):j*s≤t*s:=Nat.mul_le_mul_right s h
private theorem pos_lt (s j t:Nat)(hs:0<s)(h:j<t):j*s<t*s:=Nat.mul_lt_mul_of_pos_right h hs

private theorem ordinary_e (s d:Nat)(b:Nat→Nat)(j u:Nat)(hs:0<s)(hj:j<d)(hu:u<s):
    e s d b (j*s+u)=4+2*b j:=by
  have hp:=pos_le s (j+1) d (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hp
  unfold e
  rw [if_pos (by omega),block_div _ _ _ hs hu]
private theorem at_marker (s d:Nat)(b:Nat→Nat)(h:Word d b)(j:Nat)(hs:0<s)(hj:j≤d):
    e s d b (j*s)=4+2*b j:=by
  by_cases he:j=d
  · subst j
    unfold e
    rw [if_neg (by omega),if_pos rfl,last_bit _ _ h]
  · have he:=ordinary_e s d b j 0 hs (by omega) hs
    simpa using he
private theorem top_inner (s d:Nat)(b:Nat→Nat)(u:Nat)(hu:0<u)(hU:u<s):
    e s d b (d*s+u)=7:=by
  unfold e
  rw [if_neg (by omega),if_neg (by omega),if_pos (by rw [Nat.add_mul,Nat.one_mul];omega)]
private theorem not_marker_offset (s d j u:Nat)(hu:0<u)(hU:u<s):
    ¬marker s d (j*s+u):=by
  intro h
  have he:=block_mod s j u hU
  unfold marker at h
  omega
private theorem f_nonmarker (s d:Nat)(b:Nat→Nat)(i:Nat)(hm:¬marker s d i):
    f s d b i=e s d b i:=by simp [f,hm]
private theorem f_offset (s d:Nat)(b:Nat→Nat)(j u:Nat)(hu:0<u)(hU:u<s):
    f s d b (j*s+u)=e s d b (j*s+u):=f_nonmarker _ _ _ _ (not_marker_offset _ _ _ _ hu hU)
private theorem f_marker (s d:Nat)(b:Nat→Nat)(j:Nat)(hs:0<s)(hj:0<j)(hJ:j≤d):
    f s d b (j*s)=4+b j+b (j-1):=by
  have hm:marker s d (j*s):=by
    refine ⟨Nat.mul_pos hj hs,pos_le _ _ _ hJ,?_⟩
    exact Nat.mul_mod_left _ _
  unfold f
  rw [if_pos hm,Nat.mul_div_cancel _ hs]

private theorem e_bound (s d:Nat)(b:Nat→Nat)(h:Word d b)(i:Nat):e s d b i≤9:=by
  have hh:=h.bit (i/s)
  unfold e
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega
private theorem f_bound (s d:Nat)(b:Nat→Nat)(h:Word d b)(i:Nat):f s d b i≤9:=by
  have h1:=h.bit (i/s)
  have h2:=h.bit (i/s-1)
  unfold f
  split
  · omega
  · exact e_bound _ _ _ h i

theorem e_full (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    FullWord (e s d b) (len s d):=by
  unfold len
  have hds:0<d*s:=Nat.mul_pos (by have :=h.size;omega) (by omega)
  have hdm:(d+1)*s=d*s+s:=by rw [Nat.add_mul,Nat.one_mul]
  refine ⟨by omega,e_bound _ _ _ h,?_,?_,?_,?_⟩
  · intro i hi
    unfold e
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · rw [show (d+1)*s+1-1=(d+1)*s by omega]
    unfold e
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  · have he:=top_inner s d b (s-1) (by omega) (by omega)
    rw [show (d+1)*s+1-2=d*s+(s-1) by omega]
    rw [he];decide
  · unfold e
    rw [if_pos hds,Nat.zero_div,h.first]

theorem f_full (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    FullWord (f s d b) (len s d):=by
  have he:=e_full s d b hs h
  have hdm:(d+1)*s=d*s+s:=by rw [Nat.add_mul,Nat.one_mul]
  refine ⟨he.size,f_bound _ _ _ h,?_,?_,?_,?_⟩
  · intro i hi
    rw [f_nonmarker _ _ _ _ (by intro hm;unfold marker at hm;unfold len at hi;omega)]
    exact he.zero i hi
  · rw [f_nonmarker _ _ _ _ (by intro hm;unfold marker len at hm;omega)]
    exact he.top
  · rw [f_nonmarker _ _ _ _ (by intro hm;unfold marker len at hm;omega)]
    exact he.second
  · rw [f_nonmarker _ _ _ _ (by simp [marker])]
    exact he.low

private theorem marker_repr (s d i:Nat)(hs:0<s)(hm:marker s d i):
    ∃ j,0<j∧j≤d∧i=j*s:=by
  unfold marker at hm
  let j:=i/s
  have he:=Nat.mod_add_div i s
  rw [hm.2.2,Nat.zero_add,Nat.mul_comm] at he
  change j*s=i at he
  have hj:0<j:=by
    by_cases hp:0<j
    · exact hp
    · have hz:j=0:=Nat.eq_zero_of_not_pos hp
      rw [hz,Nat.zero_mul] at he
      omega
  have hJ:j≤d:=by
    by_cases hh:j≤d
    · exact hh
    · have hlt:=pos_lt s d j hs (by omega)
      omega
  exact ⟨j,hj,hJ,he.symm⟩

private theorem mirror_marker (s d j:Nat)(_hs:0<s)(_hj:0<j)(hJ:j≤d):
    len s d-1-j*s=(d+1-j)*s:=by
  have he:j*s≤(d+1)*s:=pos_le _ _ _ (by omega)
  unfold len
  rw [show (d+1)*s+1-1=(d+1)*s by omega,Nat.sub_mul]

theorem reflected_gauge (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)
    (i:Nat)(hi:i<len s d):
    e s d b i+f s d b (len s d-1-i)=f s d b i+e s d b (len s d-1-i):=by
  let z:=len s d-1-i
  have hzi:len s d-1-z=i:=by unfold z;omega
  by_cases hm:marker s d i
  · obtain ⟨j,hj,hJ,he⟩:=marker_repr s d i (by omega) hm
    have hz:z=(d+1-j)*s:=by unfold z;rw [he,mirror_marker s d j (by omega) hj hJ]
    rw [he,show len s d-1-j*s=(d+1-j)*s by rw [mirror_marker s d j (by omega) hj hJ],
      at_marker _ _ _ h j (by omega) hJ,
      at_marker _ _ _ h (d+1-j) (by omega) (by omega),
      f_marker _ _ _ j (by omega) hj hJ,
      f_marker _ _ _ (d+1-j) (by omega) (by omega) (by omega)]
    have h1:=h.anti j hJ
    have h2:=h.anti (j-1) (by omega)
    rw [show d-(j-1)=d+1-j by omega] at h2
    rw [show d+1-j-1=d-j by omega]
    omega
  · have hmz:¬marker s d z:=by
      intro hh
      obtain ⟨j,hj,hJ,he⟩:=marker_repr s d z (by omega) hh
      have hi2:i=(d+1-j)*s:=by rw [←hzi,he,mirror_marker s d j (by omega) hj hJ]
      apply hm
      rw [hi2]
      exact ⟨Nat.mul_pos (by omega) (by omega),pos_le _ _ _ (by omega),Nat.mul_mod_left _ _⟩
    rw [f_nonmarker _ _ _ _ hm]
    change e s d b i+f s d b z=e s d b i+e s d b z
    rw [f_nonmarker _ _ _ _ hmz]


private theorem marker_prev (s j:Nat)(hj:0<j):j*s=(j-1)*s+s:=by
  calc
    j*s=(j-1+1)*s:=by rw [show j-1+1=j by omega]
    _=(j-1)*s+s:=by rw [Nat.add_mul,Nat.one_mul]

private theorem shift_marker_e (s d:Nat)(b:Nat→Nat)(hs:3≤s)(j:Nat)(hj:0<j)(hJ:j≤d):
    shift (e s d b) 2 (j*s)=4+2*b (j-1):=by
  have hp:=marker_prev s j hj
  unfold shift
  rw [if_pos (by omega),show j*s-2=(j-1)*s+(s-2) by omega]
  exact ordinary_e s d b (j-1) (s-2) (by omega) (by omega) (by omega)

private theorem shift_marker_f (s d:Nat)(b:Nat→Nat)(hs:3≤s)(j:Nat)(hj:0<j)(hJ:j≤d):
    shift (f s d b) 2 (j*s)=4+2*b (j-1):=by
  have hp:=marker_prev s j hj
  unfold shift
  rw [if_pos (by omega),show j*s-2=(j-1)*s+(s-2) by omega,
    f_offset s d b (j-1) (s-2) (by omega) (by omega)]
  exact ordinary_e s d b (j-1) (s-2) (by omega) (by omega) (by omega)

private theorem shift_next_e (s d:Nat)(b:Nat→Nat)(hs:3≤s)(j:Nat)(hj:0<j)(hJ:j≤d):
    shift (e s d b) 2 (j*s+1)=4+2*b (j-1):=by
  have hp:=marker_prev s j hj
  unfold shift
  rw [if_pos (by omega),show j*s+1-2=(j-1)*s+(s-1) by omega]
  exact ordinary_e s d b (j-1) (s-1) (by omega) (by omega) (by omega)

private theorem next_rise (s d:Nat)(b:Nat→Nat)(hs:3≤s)(j:Nat)(hj:0<j)(hJ:j<d)
    (h0:b (j-1)=0)(h1:b j=1):
    br (e s d b) (j*s+2)=1:=by
  rw [show j*s+2=(j*s+1)+1 by omega,br,shift_next_e s d b hs j hj (by omega),
    ordinary_e s d b j 1 (by omega) hJ (by omega),h0,h1]
  rw [if_pos (by omega)]

private theorem next_fall (s d:Nat)(b:Nat→Nat)(hs:3≤s)(j:Nat)(hj:0<j)(hJ:j<d)
    (h0:b (j-1)=1)(h1:b j=0):
    br (e s d b) (j*s+2)=0:=by
  have hb:=br_bit (e s d b) (j*s+1)
  rw [show j*s+2=(j*s+1)+1 by omega,br,shift_next_e s d b hs j hj (by omega),
    ordinary_e s d b j 1 (by omega) hJ (by omega),h0,h1]
  rw [if_neg (by omega)]

theorem borrow_equal (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)(i:Nat):
    br (e s d b) i=br (f s d b) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hb:=br_bit (e s d b) i
    rw [br,br,←ih]
    by_cases hm:marker s d i
    · obtain ⟨j,hj,hJ,he⟩:=marker_repr s d i (by omega) hm
      rw [he,shift_marker_e _ _ _ hs j hj hJ,shift_marker_f _ _ _ hs j hj hJ,
        at_marker _ _ _ h j (by omega) hJ,f_marker _ _ _ j (by omega) hj hJ]
      rw [he] at hb
      rcases bit_disj _ _ h (j-1) with h0|h0 <;>
        rcases bit_disj _ _ h j with h1|h1
      · simp [h0,h1]
      · rw [h0,h1,if_pos (by omega),if_pos (by omega)]
      · rw [h0,h1,if_neg (by omega),if_neg (by omega)]
      · simp [h0,h1]
    · by_cases hshift:2≤i∧marker s d (i-2)
      · obtain ⟨j,hj,hJ,he⟩:=marker_repr s d (i-2) (by omega) hshift.2
        have hie:i=j*s+2:=by omega
        rw [hie]
        have he0:shift (e s d b) 2 (j*s+2)=e s d b (j*s):=by unfold shift;rw [if_pos (by omega),Nat.add_sub_cancel]
        have hf0:shift (f s d b) 2 (j*s+2)=f s d b (j*s):=by unfold shift;rw [if_pos (by omega),Nat.add_sub_cancel]
        rw [he0,hf0,at_marker _ _ _ h j (by omega) hJ,f_marker _ _ _ j (by omega) hj hJ,
          f_offset s d b j 2 (by decide) (by omega)]
        by_cases hlast:j=d
        · subst j
          rw [top_inner s d b 2 (by decide) (by omega),last_bit _ _ h,penult_bit _ _ h]
          rw [if_pos (by omega),if_pos (by omega)]
        · have hjd:j<d:=by omega
          rw [ordinary_e s d b j 2 (by omega) hjd (by omega)]
          rcases bit_disj _ _ h (j-1) with h0|h0 <;>
            rcases bit_disj _ _ h j with h1|h1
          · simp [h0,h1]
          · rw [next_rise s d b hs j hj hjd h0 h1,h0,h1];decide
          · rw [next_fall s d b hs j hj hjd h0 h1,h0,h1];decide
          · simp [h0,h1]
      · have hsame:shift (e s d b) 2 i=shift (f s d b) 2 i:=by
          unfold shift
          by_cases hi:2≤i
          · rw [if_pos hi,if_pos hi,f_nonmarker _ _ _ _ (fun hh=>hshift ⟨hi,hh⟩)]
          · rw [if_neg hi,if_neg hi]
        rw [hsame,f_nonmarker _ _ _ _ hm]

theorem smooth_same_next (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    step (99*value (e s d b) (len s d))=step (99*value (f s d b) (len s d)) :=
  same_next _ _ _ (e_full s d b hs h) (f_full s d b hs h)
    (borrow_equal s d b hs h) (reflected_gauge s d b hs h)

theorem smooth_safe (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    ¬Palindrome (99*value (f s d b) (len s d)) :=
  safe _ _ (f_full s d b hs h)

theorem smooth_width (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    10^(len s d+1)≤99*value (f s d b) (len s d) ∧ 99*value (f s d b) (len s d)<10^(len s d+2) :=
  true_width _ _ (f_full s d b hs h)


def rep (s:Nat) := value (fun _=>1) s
theorem rep_balance (s:Nat):9*rep s+1=10^s:=by
  induction s with
  | zero => decide
  | succ s ih =>
    unfold rep at *
    simp only [value,Nat.one_mul,Nat.pow_succ,Nat.mul_add]
    omega

private theorem const_value (a s:Nat):value (fun _=>a) s=a*rep s:=by
  induction s with
  | zero => simp [value,rep]
  | succ s ih => unfold rep at *;simp only [value,Nat.one_mul,Nat.mul_add,ih]

def repeats (s:Nat)(a:Nat→Nat)(i:Nat):Nat := a (i/s)
def spikes (s:Nat)(a:Nat→Nat)(i:Nat):Nat := if i%s=0 then a (i/s) else 0

private theorem repeat_value (s d:Nat)(a:Nat→Nat)(hs:0<s):
    value (repeats s a) ((d+1)*s)=rep s*v (10^s) a d:=by
  induction d generalizing a with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,v]
    rw [show rep s*a 0=a 0*rep s by ac_rfl,←const_value]
    apply value_congr
    intro i hi
    simp [repeats,Nat.div_eq_of_lt hi]
  | succ d ih =>
    rw [show (d+1+1)*s=s+(d+1)*s by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]]
    have he:value (repeats s a) (s+(d+1)*s)=
        value (cat (fun _=>a 0) s (repeats s (tail a))) (s+(d+1)*s):=by
      apply value_congr
      intro i hi
      unfold repeats cat
      by_cases ht:i<s
      · rw [if_pos ht,Nat.div_eq_of_lt ht]
      · rw [if_neg ht]
        have he:i=(i-s)+s:=by omega
        have hdiv:i/s=(i-s)/s+1:=by
          calc
            i/s=((i-s)+s*1)/s:=by rw [Nat.mul_one,←he]
            _=(i-s)/s+1:=Nat.add_mul_div_left _ _ hs
        simp [tail,hdiv]
    rw [he,valCat,const_value,ih]
    simp only [v,Nat.mul_add]
    ac_rfl

private theorem spike_atom (s a:Nat)(hs:0<s):
    value (fun i=>if i=0 then a else 0) s=a:=by
  induction s with
  | zero => omega
  | succ j ih =>
    by_cases hj:j=0
    · subst j; simp [value]
    · rw [value,if_neg hj,Nat.zero_mul,Nat.add_zero]
      exact ih (by omega)

private theorem spike_value (s d:Nat)(a:Nat→Nat)(hs:0<s):
    value (spikes s a) ((d+1)*s)=v (10^s) a d:=by
  induction d generalizing a with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,v]
    rw [←spike_atom s (a 0) hs]
    apply value_congr
    intro i hi
    simp [spikes,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]
  | succ d ih =>
    rw [show (d+1+1)*s=s+(d+1)*s by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]]
    have he:value (spikes s a) (s+(d+1)*s)=
        value (cat (fun i=>if i=0 then a 0 else 0) s (spikes s (tail a))) (s+(d+1)*s):=by
      apply value_congr
      intro i hi
      unfold spikes cat
      by_cases ht:i<s
      · rw [if_pos ht,Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht]
      · rw [if_neg ht]
        have he:i=(i-s)+s:=by omega
        have hdiv:i/s=(i-s)/s+1:=by
          calc
            i/s=((i-s)+s*1)/s:=by rw [Nat.mul_one,←he]
            _=(i-s)/s+1:=Nat.add_mul_div_left _ _ hs
        have hmod:i%s=(i-s)%s:=by
          calc
            i%s=((i-s)+s*1)%s:=by rw [Nat.mul_one,←he]
            _=(i-s)%s:=Nat.add_mul_mod_self_left _ _ _
        rw [hmod,hdiv]
        rfl
    rw [he,valCat,spike_atom _ _ hs,ih]
    rfl

def extRep (s d:Nat)(b:Nat→Nat)(i:Nat):Nat :=
  if i<(d+1)*s then repeats s (aff d b 4 6) i else 0
def bump (s d:Nat)(i:Nat):Nat := if d*s<i ∧ i≤(d+1)*s then 1 else 0

private theorem e_decomp (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)(i:Nat):
    e s d b i=extRep s d b i+bump s d i:=by
  have hdm:(d+1)*s=d*s+s:=by rw [Nat.add_mul,Nat.one_mul]
  by_cases hi:i<d*s
  · have hdiv:i/s<d:=(Nat.div_lt_iff_lt_mul (by omega : 0<s)).2 hi
    simp [e,extRep,repeats,bump,aff,hi,show i<(d+1)*s by omega,show i/s≤d by omega,show ¬d*s<i by omega]
    have hbit:=h.bit (i/s)
    split <;> omega
  · by_cases hj:i=d*s
    · subst i
      simp [e,extRep,repeats,bump,aff,show ¬d*s<d*s by omega,
        show d*s<(d+1)*s by omega,Nat.mul_div_cancel _ (by omega : 0<s),last_bit _ _ h]
    · by_cases hk:i<(d+1)*s
      · have hdiv:i/s=d:=by
          have he:=Nat.div_add_mod i s
          have hr:=Nat.mod_lt i (by omega : 0<s)
          have hupper:i/s<d+1:=(Nat.div_lt_iff_lt_mul (by omega : 0<s)).2 hk
          by_cases hlow:i/s<d
          · have hh: i < d*s:= (Nat.div_lt_iff_lt_mul (by omega : 0<s)).1 hlow
            contradiction
          · omega
        simp [e,extRep,repeats,bump,aff,hi,hj,hk,hdiv,last_bit _ _ h,show d*s<i by omega,show i≤(d+1)*s by omega]
      · by_cases hl:i=(d+1)*s
        · subst i
          simp [e,extRep,bump,hi,hj,hk,show d*s<(d+1)*s by omega]
        · simp [e,extRep,bump,hi,hj,hk,hl,show ¬i≤(d+1)*s by omega]

private theorem extended_value (s d:Nat)(a:Nat→Nat)(hs:0<s):
    value (fun i=>if i<(d+1)*s then repeats s a i else 0) (len s d)=rep s*v (10^s) a d:=by
  unfold len
  simp only [value,Nat.lt_irrefl,if_false,Nat.zero_mul,Nat.add_zero]
  rw [show value (fun i=>if i<(d+1)*s then repeats s a i else 0) ((d+1)*s)=value (repeats s a) ((d+1)*s) by
    apply value_congr
    intro i hi
    rw [if_pos hi]]
  exact repeat_value _ _ _ hs

private theorem bump_value (s d:Nat)(_hs:0<s):
    value (bump s d) (len s d)=10^(d*s+1)*rep s:=by
  let a:Nat→Nat:=fun i=>if i<s then 1 else 0
  have he:len s d=s+(d*s+1):=by unfold len;rw [Nat.add_mul,Nat.one_mul];omega
  have hv:value (bump s d) (len s d)=value (shift a (d*s+1)) (len s d):=by
    apply value_congr
    intro i hi
    unfold bump shift a
    by_cases ht:d*s<i
    · rw [if_pos ⟨ht,by unfold len at hi;omega⟩,if_pos (by omega),if_pos (by unfold len at hi;rw [Nat.add_mul,Nat.one_mul] at hi;omega)]
    · rw [if_neg (by omega),if_neg (by omega)]
  rw [hv,he,Fusion196.BinaryPalBorrowGauge.shift_value a s (d*s+1)]
  have he':value a s=rep s:=by
    unfold rep
    apply value_congr
    intro i hi
    simp [a,hi]
  rw [he']

private theorem result_value (s d:Nat)(b:Nat→Nat)(h:Word d b):
    v (10^s) (resultTape d b) d=v (10^s) (aff d b 4 6) d+10*(10^s)^d:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by have :=h.size;omega : d≠0)
  subst d
  rw [Fusion196.SignedBlockOracle.v_snoc (10^s) (resultTape k.succ b) k,
    Fusion196.SignedBlockOracle.v_snoc (10^s) (aff k.succ b 4 6) k]
  have he:v (10^s) (resultTape k.succ b) k=v (10^s) (aff k.succ b 4 6) k:=by
    apply Fusion196.SignedBlockOracle.v_congr
    intro i hi
    simp [resultTape,show i≠k.succ by omega]
  rw [he]
  simp only [resultTape,if_true,Nat.add_mul]
  ac_rfl

theorem e_value (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    value (e s d b) (len s d)=rep s*v (10^s) (resultTape d b) d:=by
  have he:value (e s d b) (len s d)=value (fun i=>extRep s d b i+bump s d i) (len s d):=by
    apply value_congr
    intro i _
    exact e_decomp _ _ _ hs h i
  rw [he,value_add]
  unfold extRep
  rw [extended_value _ _ _ (by omega),bump_value _ _ (by omega),result_value _ _ _ h,Nat.mul_add]
  rw [Nat.pow_add,Nat.pow_one,Nat.mul_comm d s,Nat.pow_mul]
  ac_rfl

theorem e_original (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    99*value (e s d b) (len s d)=numA s (resultTape d b) d:=by
  rw [e_value _ _ _ hs h]
  have he:9*rep s=10^s-1:=by have :=rep_balance s;omega
  unfold numA
  rw [show 99*(rep s*v (10^s) (resultTape d b) d)=11*(9*rep s)*v (10^s) (resultTape d b) d by
    rw [show 99=11*9 by decide];ac_rfl,he]


def marked (s d:Nat)(a:Nat→Nat)(i:Nat):Nat :=
  if marker s d i then a (i/s) else 0

private theorem marked_value (s d:Nat)(a:Nat→Nat)(hs:0<s)(ha:a 0=0):
    value (marked s d a) (len s d)=v (10^s) a d:=by
  unfold len
  have hz:marked s d a ((d+1)*s)=0:=by
    unfold marked
    have hlt:=pos_lt s d (d+1) hs (by omega)
    rw [if_neg (by intro hm;unfold marker at hm;omega)]
  simp only [value,hz,Nat.zero_mul,Nat.add_zero]
  rw [show value (marked s d a) ((d+1)*s)=value (spikes s a) ((d+1)*s) by
    apply value_congr
    intro i hi
    unfold marked spikes
    by_cases hm:i%s=0
    · rw [if_pos hm]
      by_cases hi0:i=0
      · subst i; simp [marker,ha]
      · have hd:i/s<d+1:=(Nat.div_lt_iff_lt_mul hs).2 hi
        have hmul:=Nat.mod_add_div i s
        rw [hm,Nat.zero_add,Nat.mul_comm] at hmul
        have hle:i≤d*s:=by rw [←hmul]; exact pos_le _ _ _ (by omega)
        rw [if_pos ⟨by omega,hle,hm⟩]
    · rw [if_neg hm,if_neg (by intro hh;exact hm hh.2.2)]]
  exact spike_value _ _ _ hs

private theorem digit_eq (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b)(i:Nat):
    f s d b i+marked s d b i=e s d b i+marked s d (pre b) i:=by
  by_cases hm:marker s d i
  · obtain ⟨j,hj,hJ,he⟩:=marker_repr s d i (by omega) hm
    rw [he,f_marker _ _ _ j (by omega) hj hJ,at_marker _ _ _ h j (by omega) hJ]
    have hm':marker s d (j*s):=by rwa [←he]
    simp only [marked,hm',if_true,Nat.mul_div_cancel _ (by omega : 0<s)]
    have hp:pre b j=b (j-1):=by
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      simp [pre]
    rw [hp]
    omega
  · rw [f_nonmarker _ _ _ _ hm]
    simp [marked,hm]

theorem smooth_value_balance (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    value (f s d b) (len s d)+v (10^s) b d=value (e s d b) (len s d)+v (10^s) (pre b) d:=by
  have he:=value_congr (fun i=>f s d b i+marked s d b i)
      (fun i=>e s d b i+marked s d (pre b) i) (len s d)
      (fun i _=>digit_eq _ _ _ hs h i)
  rw [value_add,value_add,marked_value _ _ _ (by omega) h.first,
    marked_value _ _ _ (by omega) (by simp [pre])] at he
  exact he

private theorem prev_value (S d:Nat)(b:Nat→Nat)(h:Word d b):
    v S (pre b) d+S^(d+1)=S*v S b d:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by have :=h.size;omega : d≠0)
  subst d
  have htop:=last_bit _ _ h
  rw [Fusion196.SignedBlockOracle.v_snoc S b k,htop,Nat.one_mul,Nat.mul_add]
  change (0+S*v S (tail (pre b)) k)+S^(k+1+1)=S*v S b k+S*S^(k+1)
  rw [show tail (pre b)=b by rfl,Nat.zero_add,Nat.pow_succ,Nat.mul_comm (S^(k+1)) S]

private theorem rep_radix (S d:Nat)(hS:0<S):
    (S-1)*v S (fun _=>1) d+1=S^(d+1):=by
  induction d with
  | zero => simp [v];omega
  | succ d ih =>
    change (S-1)*(1+S*v S (fun _=>1) d)+1=S^(d+1+1)
    have he:=congrArg (fun n=>S*n) ih
    simp only [Nat.mul_add,Nat.mul_one] at he
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,
      show (S-1)*(S*v S (fun _=>1) d)=S*((S-1)*v S (fun _=>1) d) by ac_rfl]
    rw [Nat.mul_comm (S^(d+1)) S]
    omega

private theorem aff_value (S d:Nat)(b:Nat→Nat)(h:Word d b):
    v S (aff d b 4 6) d=4*v S (fun _=>1) d+2*v S b d:=by
  have he:=Fusion196.SignedBlockOracle.v_congr S (aff d b 4 6) (fun i=>4*1+2*b i) d (by
    intro i hi
    rcases bit_disj _ _ h i with h0|h0 <;> simp [aff,hi,h0])
  rw [v_add,v_mul,v_mul] at he
  exact he

private theorem e_balance (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    9*value (e s d b) (len s d)+4+2*v (10^s) b d+10*(10^s)^d =
      14*(10^s)^(d+1)+2*10^s*v (10^s) b d:=by
  let S:=10^s
  have hS:0<S:=Nat.pow_pos (by decide)
  have he:=e_value s d b hs h
  have h9:9*rep s=S-1:=by have :=rep_balance s;unfold S;omega
  rw [he,←Nat.mul_assoc,h9]
  change (S-1)*v S (resultTape d b) d+4+2*v S b d+10*S^d=14*S^(d+1)+2*S*v S b d
  have hv:=result_value s d b h
  change v S (resultTape d b) d=v S (aff d b 4 6) d+10*S^d at hv
  rw [aff_value _ _ _ h] at hv
  rw [hv]
  let R:=v S (fun _=>1) d
  let B:=v S b d
  have hR: (S-1)*R+1=S^(d+1):=rep_radix S d hS
  have hB: (S-1)*B+B=S*B:=by
    calc
      _=((S-1)+1)*B:=by rw [Nat.add_mul,Nat.one_mul]
      _=_:=by rw [Nat.sub_add_cancel (show 1≤S by omega)]
  have hX:(S-1)*S^d+S^d=S^(d+1):=by
    calc
      _=((S-1)+1)*S^d:=by rw [Nat.add_mul,Nat.one_mul]
      _=_:=by rw [Nat.sub_add_cancel (show 1≤S by omega),Nat.pow_succ,Nat.mul_comm]
  change (S-1)*(4*R+2*B+10*S^d)+4+2*B+10*S^d=14*S^(d+1)+2*S*B
  simp only [Nat.mul_add]
  rw [show (S-1)*(4*R)=4*((S-1)*R) by ac_rfl,
    show (S-1)*(2*B)=2*((S-1)*B) by ac_rfl,
    show (S-1)*(10*S^d)=10*((S-1)*S^d) by ac_rfl,
    show 2*S*B=2*(S*B) by ac_rfl]
  omega

theorem residue_balance (s d:Nat)(b:Nat→Nat)(hs:3≤s)(h:Word d b):
    9*value (f s d b) (len s d)+11*v (10^s) b d+10*(10^s)^d+4 =
      5*(10^s)^(d+1)+11*10^s*v (10^s) b d:=by
  have he:=e_balance s d b hs h
  have hf:=smooth_value_balance s d b hs h
  have hp:=prev_value (10^s) d b h
  rw [show 2*10^s*v (10^s) b d=2*(10^s*v (10^s) b d) by ac_rfl] at he
  rw [show 11*10^s*v (10^s) b d=11*(10^s*v (10^s) b d) by ac_rfl]
  omega

#print axioms smooth_same_next
#print axioms e_original
#print axioms residue_balance
end Fusion196.AntiMaskMarkerSmoothing