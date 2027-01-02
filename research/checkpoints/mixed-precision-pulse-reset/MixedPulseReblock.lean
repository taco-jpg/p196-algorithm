import MixedPulseReversal

namespace Fusion196.MixedPulseReversal
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

theorem step_balance_left (u v w d c A B k:Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) (hk:10^u=k*(10^d*10^(w-c))) :
 step (num (word u v w d A B)) +
   (A+phi d A)+10^d*10^(w-c)*10^v*(k*B+phi c B) =
  10^d*10^(w-c)*(k*B+phi c B)+10^u*10^v*10^w*(A+phi d A) := by
  have hnum:=num_balance u v w d A B hA hB hU hW
  have hrev:=reverse_balance u v w d c A B hA hB hU hW hda hcw hcv hd ha hAf hBf
  have he1:10^u*10^v*B=10^d*10^(w-c)*10^v*(k*B):=by rw [hk];ac_rfl
  have he2:10^u*B=10^d*10^(w-c)*(k*B):=by rw [hk];ac_rfl
  rw [he1,he2] at hnum
  simp only [Nat.mul_add,step]
  omega

theorem forward_word_right (u v w d c A B k d':Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) (hk:10^d*10^(w-c)=k*10^u)
 (hA':A+phi d A≤10^u) (hB':B+k*phi c B≤10^w) :
 step (num (word u v w d A B)) =
 num (word u v w d' (A+phi d A) (B+k*phi c B)) := by
  have h1:=step_balance u v w d c A B k hA hB hU hW hda hcw hcv hd ha hAf hBf hk
  have h2:=num_balance u v w d' (A+phi d A) (B+k*phi c B) (by omega) (by omega) hA' hB'
  omega

theorem forward_word_left (u v w d c A B k u' w' d':Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) (hk:10^u=k*(10^d*10^(w-c)))
 (hu':10^u'=10^d*10^(w-c)) (huw:u'+w'=u+w)
 (hA':A+phi d A≤10^u') (hB':k*B+phi c B≤10^w') :
 step (num (word u v w d A B)) =
 num (word u' v w' d' (A+phi d A) (k*B+phi c B)) := by
  have h1:=step_balance_left u v w d c A B k hA hB hU hW hda hcw hcv hd ha hAf hBf hk
  have hkpos:0<k:=by
    cases k with
    | zero =>
      rw [Nat.zero_mul] at hk
      have hp:0<10^u:=Nat.pow_pos (by decide)
      omega
    | succ k =>omega
  have hkb:0<k*B:=Nat.mul_pos hkpos hB
  have h2:=num_balance u' v w' d' (A+phi d A) (k*B+phi c B) (by omega) (by omega) hA' hB'
  have hp:10^u'*10^v*10^w'=10^u*10^v*10^w:=by
    rw [Nat.mul_comm (10^u') (10^v),Nat.mul_assoc,←Nat.pow_add,huw, Nat.pow_add]
    ac_rfl
  rw [hp,hu'] at h2
  omega

#print axioms step_balance_left
#print axioms forward_word_right
#print axioms forward_word_left

end Fusion196.MixedPulseReversal
