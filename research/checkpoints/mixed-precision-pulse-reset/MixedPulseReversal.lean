import CompressedRankBridge

namespace Fusion196.MixedPulseReversal
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def word (u v w d A B : Nat) : List Block :=
 [(u,10^u-A),(v,B-1),(w,10^w-B),(d,A-1)]

theorem fullword (u v w d A B : Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w) (hV:B-1<10^v)
 (hd:0<d) (hAtop:10^(d-1)≤A-1) (hAfit:A-1<10^d) :
 Bounded (word u v w d A B) ∧ Full (word u v w d A B) := by
  have h0:10^u-A<10^u:=by omega
  have h2:10^w-B<10^w:=by omega
  refine ⟨⟨h0,hV,h2,hAfit,trivial⟩,?_⟩
  unfold word
  exact full_cons _ _ _ h0 (full_cons _ _ _ hV (full_cons _ _ _ h2
    (full_single _ _ hd hAtop hAfit)))

theorem num_balance (u v w d A B : Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w) :
 num (word u v w d A B)+A+10^u*10^v*B =
  10^u*B+10^u*10^v*10^w*A := by
  have ha: (A-1)+1=A:=by omega
  have hb: (B-1)+1=B:=by omega
  have h0:10^u-A+A=10^u:=by omega
  have h2:10^w-B+B=10^w:=by omega
  simp only [word,num,Nat.mul_zero,Nat.add_zero]
  calc
   _ = (10^u-A+A) + 10^u*(B-1) +
       10^u*10^v*(10^w-B+B) + 10^u*10^v*10^w*(A-1) := by
       simp only [Nat.mul_add,Nat.mul_assoc]
       ac_rfl
   _ = 10^u*((B-1)+1)+10^u*10^v*10^w*((A-1)+1) := by
       rw [h0,h2]
       simp only [Nat.mul_add,Nat.mul_one]
       ac_rfl
   _ = _ := by rw [hb,ha]

-- Padded negative block and low-precision cap identities.
theorem complement_rev (g c B:Nat) (hc:c≤g)
 (hB:0<B) (hfit:B-1<10^c) (hg:B≤10^g) :
 paddedReverse g (10^g-B) + 10^(g-c)*paddedReverse c (B-1)+1=10^g := by
  have he:10^g-1-(B-1)=10^g-B:=by omega
  have hfitg:B-1<10^g:=by omega
  have h := reverse_complement g (B-1) hfitg
  rw [he] at h
  have hh:paddedReverse g (B-1)=10^(g-c)*paddedReverse c (B-1):=by
    rw [show g=c+(g-c) by omega,reverse_high_zeros c (g-c) (B-1) hfit]
    rw [show c+(g-c)-c=g-c by omega]
  simpa [hh] using h

def phi (d a : Nat) := 10^d-paddedReverse d (a-1)

theorem reverse_balance (u v w d c A B : Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) :
 reverse10 (num (word u v w d A B)) + phi d A +
   10^d*10^(w-c)*10^v*phi c B =
  10^u*10^v*10^w*phi d A + 10^d*10^(w-c)*phi c B := by
  have hV:B-1<10^v:=Nat.lt_of_lt_of_le hBf
    (Nat.pow_le_pow_right (by decide :0<(10:Nat)) hcv)
  obtain ⟨hb,hf⟩:=fullword u v w d A B hA hB hU hW hV hd ha hAf
  rw [actual_reverse _ hb hf]
  let a := paddedReverse d (A-1)
  let b := paddedReverse c (B-1)
  let D := 10^d
  let C := 10^c
  let U := 10^u
  let V := 10^v
  let W := 10^w
  let P := 10^(u-d)
  let Z := 10^(w-c)
  let J := 10^(v-c)
  let x := paddedReverse u (U-A)
  let y := paddedReverse w (W-B)
  let m := paddedReverse v (B-1)
  have hD : a+phi d A=D := by
    unfold phi a D
    have h := paddedReverse_lt d (A-1)
    omega
  have hC : b+phi c B=C := by
    unfold phi b C
    have h := paddedReverse_lt c (B-1)
    omega
  have hUe : U=P*D:=by
    unfold U P D
    rw [←Nat.pow_add,show u-d+d=u by omega]
  have hWe : W=Z*C:=by
    unfold W Z C
    rw [←Nat.pow_add,show w-c+c=w by omega]
  have hVe : V=J*C:=by
    unfold V J C
    rw [←Nat.pow_add,show v-c+c=v by omega]
  have hx:x+P*a+1=U:=complement_rev u d A hda hA hAf hU
  have hy:y+Z*b+1=W:=complement_rev w c B hcw hB hBf hW
  have hm:m=J*b:=by
    unfold m J b
    rw [show v=c+(v-c) by omega,reverse_high_zeros c (v-c) (B-1) hBf]
    rw [show c+(v-c)-c=v-c by omega]
  have hback:backwards (word u v w d A B)=a+D*y+D*W*m+D*W*V*x := by
    simp only [word,backwards,scale,Nat.mul_one,Nat.zero_add]
    simp only [a,D,W,V,x,y,m,U]
    ac_rfl
  have hmid:D*W*m+D*Z*V*phi c B=D*W*V:=by
    rw [hm,hWe,hVe]
    calc
      _ = D*Z*J*C*(b+phi c B) := by simp only [Nat.mul_add,Nat.mul_assoc];ac_rfl
      _ = _ := by rw [hC];ac_rfl
  have hhi:D*y+D = D*Z*phi c B:=by
    have hh: y+1=Z*phi c B:=by
      have hh:W=Z*b+Z*phi c B:=by rw [hWe,←hC,Nat.mul_add]
      omega
    calc
      _ = D*(y+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [hh,Nat.mul_assoc]
  have hlo:D*W*V*x+D*W*V+U*V*W*a=D*U*V*W := by
    rw [hUe]
    calc
      _ = D*W*V*(x+P*a+1) := by simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one];ac_rfl
      _ = _ := by rw [hx,hUe];ac_rfl
  rw [hback]
  have hr:D*U*V*W=U*V*W*a+U*V*W*phi d A:=by
    rw [←hD,Nat.add_mul]
    simp only [Nat.add_mul]
    ac_rfl
  change a+D*y+D*W*m+D*W*V*x+phi d A+D*Z*V*phi c B =
    U*V*W*phi d A+D*Z*phi c B
  omega


theorem step_balance (u v w d c A B k:Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) (hk:10^d*10^(w-c)=k*10^u) :
 step (num (word u v w d A B)) +
   (A+phi d A)+10^u*10^v*(B+k*phi c B) =
  10^u*(B+k*phi c B)+10^u*10^v*10^w*(A+phi d A) := by
  have hnum:=num_balance u v w d A B hA hB hU hW
  have hrev:=reverse_balance u v w d c A B hA hB hU hW hda hcw hcv hd ha hAf hBf
  rw [hk] at hrev
  have he1:k*10^u*10^v*phi c B=10^u*10^v*(k*phi c B):=by ac_rfl
  have he2:k*10^u*phi c B=10^u*(k*phi c B):=by ac_rfl
  rw [he1,he2] at hrev
  simp only [Nat.mul_add,step]
  omega

theorem samefuture (u v w d c A B E F k:Nat)
 (hA:0<A) (hB:0<B) (hU:A≤10^u) (hW:B≤10^w)
 (hE:0<E) (hF:0<F) (heU:E≤10^u) (hfW:F≤10^w)
 (hda:d≤u) (hcw:c≤w) (hcv:c≤v)
 (hd:0<d) (ha:10^(d-1)≤A-1) (hAf:A-1<10^d)
 (hBf:B-1<10^c) (he:10^(d-1)≤E-1) (hEf:E-1<10^d)
 (hFf:F-1<10^c) (hk:10^d*10^(w-c)=k*10^u)
 (haeq:A+phi d A=E+phi d E) (hbeq:B+k*phi c B=F+k*phi c F) :
 step (num (word u v w d A B))=step (num (word u v w d E F)) := by
  have h1:=step_balance u v w d c A B k hA hB hU hW hda hcw hcv hd ha hAf hBf hk
  have h2:=step_balance u v w d c E F k hE hF heU hfW hda hcw hcv hd he hEf hFf hk
  rw [haeq,hbeq] at h1
  omega

#print axioms num_balance
#print axioms step_balance
#print axioms samefuture
#print axioms reverse_balance

end Fusion196.MixedPulseReversal
