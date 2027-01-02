import MixedPulseReversal

namespace Fusion196.MixedPulseReversal
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

-- Small constant caps separated by a variable decimal power.
theorem phi_pos_balance (a b r p q:Nat) (hp:p<10^a)
 (hq:0<q) (hqfit:q-1<10^b) :
 phi (a+(b+r)) (p*10^(b+r)+q)
   +10^(a+r)*paddedReverse b (q-1)+paddedReverse a p =
   10^(a+(b+r)) := by
  have hqbig:q-1<10^(b+r):=
    Nat.lt_of_lt_of_le hqfit (Nat.pow_le_pow_right (by decide) (by omega))
  have he:p*10^(b+r)+q-1=(q-1)+10^(b+r)*p:=by
    rw [Nat.mul_comm p (10^(b+r))]
    omega
  have hrev:paddedReverse (a+(b+r)) (p*10^(b+r)+q-1)
     =10^(a+r)*paddedReverse b (q-1)+paddedReverse a p:=by
    rw [he, Nat.add_comm a (b+r), reverse_blocks (b+r) a (q-1) p hqbig hp,
      reverse_high_zeros b r (q-1) hqfit,Nat.pow_add]
    simp only [Nat.mul_assoc]
    ac_rfl
  unfold phi
  have ht:=Nat.sub_add_cancel (Nat.le_of_lt (paddedReverse_lt (a+(b+r)) (p*10^(b+r)+q-1)))
  omega

theorem phi_neg (a b r p q:Nat) (hp:0<p) (hpfit:p-1<10^a)
 (hq:0<q) (hqfit:q<10^b) :
 phi (a+(b+r)) (p*10^(b+r)-q) =
   10^(a+r)*paddedReverse b q + (10^a-paddedReverse a (p-1)) := by
  let Y:=10^(b+r)
  let K:=10^a
  let R:=10^r
  let Q:=paddedReverse b q
  let P:=paddedReverse a (p-1)
  have hqbig:q<Y:=Nat.lt_of_lt_of_le hqfit (Nat.pow_le_pow_right (by decide) (by omega))
  have hY:0<Y:=Nat.pow_pos (by decide)
  have hpw:1≤p:=by omega
  have hlin:(p-1)*Y+Y=p*Y:=by
    calc _=(p-1+1)*Y:=by rw [Nat.add_mul,Nat.one_mul]
         _=_:=by rw [Nat.sub_add_cancel hpw]
  have he:p*Y-q-1=(Y-1-q)+Y*(p-1):=by
    rw [Nat.mul_comm Y]
    omega
  have hv:Y-1-q<Y:=by omega
  have hrev0:paddedReverse (b+r) (Y-1-q)+paddedReverse (b+r) q+1=Y:=by
    exact reverse_complement (b+r) q hqbig
  have hrev1:paddedReverse (b+r) q=R*Q:=by
    unfold R Q
    rw [reverse_high_zeros b r q hqfit]
  have hrev:paddedReverse (a+(b+r)) (p*Y-q-1)=
      K*paddedReverse (b+r) (Y-1-q)+P:=by
    rw [he,Nat.add_comm a (b+r)]
    rw [reverse_blocks (b+r) a (Y-1-q) (p-1) hv hpfit]
    simp only [K,P]
    ac_rfl
  have hmul:=congrArg (fun z:Nat=>K*z) hrev0
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  rw [hrev1] at hmul
  have hp2:P<K:=paddedReverse_lt _ _
  have hcap:K-P+P=K:=Nat.sub_add_cancel (by omega)
  have hgoal : paddedReverse (a+(b+r)) (p*Y-q-1) +
       (K*R*Q+(K-P)) = K*Y := by
    rw [hrev]
    have hh:K*R*Q=K*(R*Q):=by ac_rfl
    rw [hh]
    omega
  unfold phi
  change 10^(a+(b+r))-paddedReverse (a+(b+r)) (p*Y-q-1)=
    10^(a+r)*Q+(K-P)
  have hx:10^(a+(b+r))=K*Y:=Nat.pow_add _ _ _
  have hz:10^(a+r)=K*R:=Nat.pow_add _ _ _
  rw [hx,hz]
  omega

theorem nonpal_gap (u v w d c A B:Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c)
 (hgap:A+2≤phi d A ∨ phi d A+2≤A) :
 reverse10 (num (word u v w d A B)) ≠ num (word u v w d A B) := by
  intro he
  have hn:=num_balance u v w d A B hA hB hU hW
  have hr:=reverse_balance u v w d c A B hA hB hU hW hda hcw hcv hd ha hAf hBf
  rw [he] at hr
  let U:=10^u
  let V:=10^v
  let W:=10^w
  let Z:=10^(w-c)
  let D:=10^d
  let C:=10^c
  let T:=U*V*W
  have hT:2≤T:=by
    have hbu:10^d≤10^u:=Nat.pow_le_pow_right (by decide) hda
    have hb0:10≤10^d:=by
      simpa using Nat.pow_le_pow_right (by decide :0<(10:Nat)) (show 1≤d by omega)
    have hUV:U≤U*V:=by
      have hV:1≤V:=Nat.pow_pos (by decide)
      simpa using Nat.mul_le_mul_left U hV
    have hUVW:U*V≤T:=by
      have hWpos:1≤W:=Nat.pow_pos (by decide)
      simpa [T] using Nat.mul_le_mul_left (U*V) hWpos
    change 10≤D at hb0
    change D≤U at hbu
    omega
  have hT3:3≤T:=by
    have hbu:10^d≤10^u:=Nat.pow_le_pow_right (by decide) hda
    have hb0:10≤10^d:=by
      simpa using Nat.pow_le_pow_right (by decide :0<(10:Nat)) (show 1≤d by omega)
    have hUV:U≤U*V:=by
      have hV:1≤V:=Nat.pow_pos (by decide)
      simpa using Nat.mul_le_mul_left U hV
    have hUVW:U*V≤T:=by
      have hWpos:1≤W:=Nat.pow_pos (by decide)
      simpa [T] using Nat.mul_le_mul_left (U*V) hWpos
    change 10≤D at hb0
    change D≤U at hbu
    omega
  have hBbound:U*V*B≤T:=Nat.mul_le_mul_left (U*V) hW
  have hphib:phi c B≤C:=Nat.sub_le ..
  have hDle:D≤U:=Nat.pow_le_pow_right (by decide) hda
  have hZW:Z*C=W:=by unfold Z C W;rw [←Nat.pow_add,show w-c+c=w by omega]
  have hbrev:D*Z*V*phi c B≤T:=by
    have hh:=Nat.mul_le_mul_left (D*Z*V) hphib
    have hg:D*Z*V*C=D*V*W:=by rw [←hZW];ac_rfl
    rw [hg] at hh
    have ht:=Nat.mul_le_mul_right (V*W) hDle
    have h0:D*V*W=D*(V*W):=by ac_rfl
    have h1:T=U*(V*W):=by unfold T;ac_rfl
    rw [h1]
    exact Nat.le_trans (by simpa only [h0] using hh) ht
  have hBpos:U*B≤U*V*B:=by
    have hv:1≤V:=Nat.pow_pos (by decide)
    have hm:=Nat.mul_le_mul_right (U*B) hv
    simp only [Nat.one_mul] at hm
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm
  have hbpos:D*Z*phi c B≤D*Z*V*phi c B:=by
    have hv:1≤V:=Nat.pow_pos (by decide)
    have hm:=Nat.mul_le_mul_right (D*Z*phi c B) hv
    simp only [Nat.one_mul] at hm
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm
  change num (word u v w d A B)+A+U*V*B=U*B+T*A at hn
  change num (word u v w d A B)+phi d A+D*Z*V*phi c B=T*phi d A+D*Z*phi c B at hr
  rcases hgap with hg|hg
  · have hc:=Nat.mul_le_mul_left (T-1) hg
    have hT1:T-1+1=T:=by omega
    have hAeq: (T-1)*A+A=T*A:=by
      calc _=(T-1+1)*A:=by rw [Nat.add_mul,Nat.one_mul]
           _=_:=by rw [hT1]
    have hP: (T-1)*phi d A+phi d A=T*phi d A:=by
      calc _=(T-1+1)*phi d A:=by rw [Nat.add_mul,Nat.one_mul]
           _=_:=by rw [hT1]
    rw [Nat.mul_add] at hc
    omega
  · have hc:=Nat.mul_le_mul_left (T-1) hg
    have hT1:T-1+1=T:=by omega
    have hAeq: (T-1)*A+A=T*A:=by
      calc _=(T-1+1)*A:=by rw [Nat.add_mul,Nat.one_mul]
           _=_:=by rw [hT1]
    have hP: (T-1)*phi d A+phi d A=T*phi d A:=by
      calc _=(T-1+1)*phi d A:=by rw [Nat.add_mul,Nat.one_mul]
           _=_:=by rw [hT1]
    rw [Nat.mul_add] at hc
    omega


#print axioms nonpal_gap
#print axioms phi_pos_balance
#print axioms phi_neg

end Fusion196.MixedPulseReversal
