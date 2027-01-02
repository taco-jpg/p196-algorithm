import NegativePal8Relay

namespace Fusion196.NegativePal8Alias
open DecimalDigits Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Phi)
open Fusion196.DerivativeNumericAdapter (connected_of_same_next)
open Fusion196.NegativePal8Relay
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

/-- LSD-first literal pal quotient:
84821 9^J 2367 0^H 7632 9^J 12848. -/
def word (J H : Nat) : List Block :=
  [(5,12848),(J,10^J-1),(4,7632),(H,0),(4,2367),(J,10^J-1),(5,84821)]

theorem word_bounded (J H:Nat) : Bounded (word J H) := by
  have hj:=pow_pos J
  have hh:=pow_pos H
  exact ⟨by decide,by omega,by decide,hh,by decide,by omega,by decide,True.intro⟩

theorem word_full (J H:Nat) : Full (word J H) := by
  have hj:=pow_pos J
  have hh:=pow_pos H
  exact full_cons 5 12848 _ (by decide)
    (full_cons J _ _ (by omega)
    (full_cons 4 7632 _ (by decide)
    (full_cons H 0 _ hh
    (full_cons 4 2367 _ (by decide)
    (full_cons J _ _ (by omega) (full_single 5 84821 (by decide) (by decide) (by decide)))))))

private theorem r12848:paddedReverse 5 12848=84821:=by decide +kernel
private theorem r84821:paddedReverse 5 84821=12848:=by decide +kernel
private theorem r7632:paddedReverse 4 7632=2367:=by decide +kernel
private theorem r2367:paddedReverse 4 2367=7632:=by decide +kernel

private theorem scale_append (xs ys:List Block) :
    scale (xs++ys)=scale xs*scale ys := by
  induction xs with
  | nil=>simp [scale]
  | cons z xs ih=>rcases z with ⟨w,d⟩;simp [scale,ih,Nat.mul_assoc]

private theorem num_append (xs ys:List Block) :
    num (xs++ys)=num xs+scale xs*num ys := by
  induction xs with
  | nil=>simp [num,scale]
  | cons z xs ih=>
    rcases z with ⟨w,d⟩
    simp only [List.cons_append,num,scale,ih,Nat.mul_add]
    ac_rfl

private theorem back_append (xs ys:List Block) :
    backwards (xs++ys)=backwards ys+scale ys*backwards xs := by
  induction xs with
  | nil=>simp [backwards,scale]
  | cons z xs ih=>
    rcases z with ⟨w,d⟩
    simp only [List.cons_append,backwards,scale_append,scale,ih,Nat.mul_add]
    ac_rfl

private theorem wrap_pal (w x y:Nat) (mid:List Block)
    (hmid:backwards mid=num mid)
    (hx:paddedReverse w x=y) (hy:paddedReverse w y=x) :
    backwards ((w,x)::(mid++[(w,y)]))=num ((w,x)::(mid++[(w,y)])) := by
  rw [show (w,x)::(mid++[(w,y)])=[(w,x)]++(mid++[(w,y)]) by rfl]
  simp only [back_append,num_append,scale_append,backwards,num,scale,hmid,hx,hy,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul,Nat.mul_one,Nat.mul_add]
  ac_rfl

theorem word_pal (J H:Nat) : Palindrome (num (word J H)) := by
  have h0:backwards ([(H,0)]:List Block)=num [(H,0)]:=by
    simp [backwards,num,scale,reverse_zero]
  have h1:=wrap_pal 4 7632 2367 [(H,0)] h0 r7632 r2367
  have h2:=wrap_pal J (10^J-1) (10^J-1) ((4,7632)::([(H,0)]++[(4,2367)]))
    h1 (reverse_nines J) (reverse_nines J)
  have h3:=wrap_pal 5 12848 84821 ((J,10^J-1)::(((4,7632)::([(H,0)]++[(4,2367)]))++[(J,10^J-1)]))
    h2 r12848 r84821
  unfold Palindrome
  rw [actual_reverse _ (word_bounded J H) (word_full J H)]
  exact h3

private theorem word_step (J H:Nat) : step (10*num (word J H))=11*num (word J H) := by
  let W:=(1,0)::word J H
  have hnum:num W=10*num (word J H):=by simp [W,num]
  have hb:Bounded W:=⟨by decide,word_bounded J H⟩
  have hf:Full W:=full_cons 1 0 _ (by decide) (word_full J H)
  have hR:=actual_reverse W hb hf
  rw [hnum] at hR
  change reverse10 (10*num (word J H))=backwards (word J H)+scale (word J H)*paddedReverse 1 0 at hR
  rw [reverse_zero,Nat.mul_zero,Nat.add_zero,←actual_reverse _ (word_bounded J H) (word_full J H)] at hR
  have hp:=word_pal J H
  unfold Palindrome at hp
  rw [hp] at hR
  unfold step
  rw [hR]
  omega

/-- Exact grouped numeric identity for the pal word. The middle
numerical terms are balanced; all blocks themselves are nonnegative. -/
theorem word_num_balance (J H:Nat) :
    num (word J H)+87152+7633*10^(J+9+H)=
      84822*10^(2*J+H+13)+7633*10^(J+5) := by
  let L:=12848+10^5*((10^J-1)+10^J*7632)
  let U:=2367+10^4*((10^J-1)+10^J*84821)
  have hJ:=pow_pos J
  have hL:L+87152=7633*10^(J+5):=by
    unfold L
    rw [Nat.pow_add]
    have hbal:=Nat.sub_add_cancel (show 1≤10^J by omega)
    simp only [Nat.mul_add] at *
    have hp:=congrArg (fun t=>100000*t) hbal
    simp only [Nat.mul_add,Nat.mul_one] at hp
    have he:10^5*(10^J*7632)=763200000*10^J:=by
      rw [show (763200000:Nat)=10^5*7632 by decide];ac_rfl
    rw [he,show 7633*(10^J*10^5)=763300000*10^J by rw [show (763300000:Nat)=7633*10^5 by decide];ac_rfl]
    omega
  have hU:U+7633=84822*10^(J+4):=by
    unfold U
    rw [Nat.pow_add]
    have hbal:=Nat.sub_add_cancel (show 1≤10^J by omega)
    simp only [Nat.mul_add] at *
    have hp:=congrArg (fun t=>10000*t) hbal
    simp only [Nat.mul_add,Nat.mul_one] at hp
    have he:10^4*(10^J*84821)=848210000*10^J:=by
      rw [show (848210000:Nat)=10^4*84821 by decide];ac_rfl
    rw [he,show 84822*(10^J*10^4)=848220000*10^J by rw [show (848220000:Nat)=84822*10^4 by decide];ac_rfl]
    omega
  have hn:num (word J H)=L+10^(J+9+H)*U:=by
    let low : List Block :=[(5,12848),(J,10^J-1),(4,7632)]
    let high : List Block :=[(4,2367),(J,10^J-1),(5,84821)]
    have hw:word J H=low++([(H,0)]++high):=rfl
    have hl:num low=L:=by unfold low L;simp only [num,Nat.mul_zero,Nat.add_zero]
    have hu:num high=U:=by unfold high U;simp only [num,Nat.mul_zero,Nat.add_zero]
    have hs:scale low=10^(J+9):=by rw [scale_eq];unfold low;congr 1;simp [width];omega
    rw [hw,num_append,hl,hs,num_append,hu]
    simp only [num,scale,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.one_mul,Nat.mul_one]
    rw [←Nat.mul_assoc,←Nat.pow_add]
  have hU2:=congrArg (fun t=>10^(J+9+H)*t) hU
  simp only [Nat.mul_add] at hU2
  rw [show 10^(J+9+H)*7633=7633*10^(J+9+H) by ac_rfl,
    show 10^(J+9+H)*(84822*10^(J+4))=84822*10^(2*J+H+13) by
      rw [show 2*J+H+13=(J+9+H)+(J+4) by omega];simp only [Nat.pow_add];ac_rfl] at hU2
  rw [hn]
  omega

def P8 (k j h:Nat) := num (word (j+k-5) (h-4))

theorem P8_pal (k j h:Nat) : Palindrome (P8 k j h):=word_pal _ _

theorem P8_balance (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    P8 k j h+87152+7633*T0 k*Z j h=84822*NegativePal8Relay.R k*10^(M j h) := by
  let J:=j+k-5
  let H:=h-4
  have he:=word_num_balance J H
  change P8 k j h+87152+7633*10^(J+9+H)=
    84822*10^(2*J+H+13)+7633*10^(J+5) at he
  have hp1:J+9+H=j+k+h:=by unfold J H;omega
  have hp2:J+5=j+k:=by unfold J;omega
  have hp3:2*J+H+13=M j h+(2*k-2):=by unfold J H M;omega
  rw [hp1,hp2,hp3,show 10^(M j h+(2*k-2))=NegativePal8Relay.R k*10^(M j h) by unfold NegativePal8Relay.R;rw [Nat.pow_add];ac_rfl] at he
  rw [←Nat.mul_assoc] at he
  have hZ:T0 k*Z j h+10^(j+k)=10^(j+k+h):=by
    unfold T0 Z
    have hmul:=congrArg (fun t=>10^(j+k)*t) (Nat.sub_add_cancel (show 1≤10^h from pow_pos _))
    simp only [Nat.mul_add,Nat.mul_one] at hmul
    have hx:10^k*(10^j*(10^h-1))=10^(j+k)*(10^h-1):=by
      rw [←Nat.mul_assoc,←Nat.pow_add,show k+j=j+k by omega]
    rw [hx]
    rw [←Nat.pow_add] at hmul
    exact hmul
  have hm:=congrArg (fun t=>7633*t) hZ
  simp only [Nat.mul_add] at hm
  rw [←Nat.mul_assoc] at hm
  omega

theorem P8_same_next (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    step (10*P8 k j h)=step (y4 k j h) := by
  have hs:step (10*P8 k j h)=11*P8 k j h:=word_step _ _
  have h5:step (y4 k j h)=y5 k j h:=(five_steps k j h hk hj hh).2.2.2.2
  rw [hs,h5]
  have he:=congrArg (fun t=>11*t) (P8_balance k j h hk hj hh)
  simp only [Nat.mul_add,←Nat.mul_assoc] at he
  change 11*P8 k j h+958672+83963*T0 k*Z j h=933042*NegativePal8Relay.R k*10^(M j h) at he
  unfold y5 V
  omega

theorem P8_alias_safe (k j h:Nat) : ¬Palindrome (10*P8 k j h) := by
  have hs:step (10*P8 k j h)=11*P8 k j h:=word_step _ _
  have hfull:Full (word (j+k-5) (h-4)):=word_full _ _
  have hpos:0<P8 k j h:=by
    have hp:=pow_pos (width (word (j+k-5) (h-4))-1)
    have hlow:=hfull.2.1
    unfold P8
    omega
  intro hp
  unfold Palindrome at hp
  unfold step at hs
  rw [hp] at hs
  omega


/-- The finite actual component packet: two original negative
sources of adjacent widths, four safe original forward clocks,
and the genuine pal quotient alias at the last row. -/
theorem pal8_component (k j h:Nat) (hk:2≤k) (hj:2*k+3≤j) (hh:k+5≤h) :
    SafeComponent.Connected step Palindrome (nS k j h) (nL k j h) ∧
    SafeComponent.Connected step Palindrome (nS k j h) (10*P8 k j h) := by
  obtain ⟨sS,sL,s0,s1,s2,s3,s4⟩:=safe_relay k j h hk hj hh
  obtain ⟨eS,eL⟩:=entry_steps k j h hk hj hh
  obtain ⟨e0,e1,e2,e3,e4⟩:=five_steps k j h hk hj hh
  have hY:step (nS k j h)=step (nL k j h):=eS.trans eL.symm
  have g0:SafeComponent.Connected step Palindrome (nS k j h) (y0 k j h):=by
    rw [←eS];exact SafeComponent.Connected.forward SafeComponent.Connected.refl sS
  have g1:SafeComponent.Connected step Palindrome (nS k j h) (y1 k j h):=by
    rw [←e0];exact SafeComponent.Connected.forward g0 s0
  have g2:SafeComponent.Connected step Palindrome (nS k j h) (y2 k j h):=by
    rw [←e1];exact SafeComponent.Connected.forward g1 s1
  have g3:SafeComponent.Connected step Palindrome (nS k j h) (y3 k j h):=by
    rw [←e2];exact SafeComponent.Connected.forward g2 s2
  have g4:SafeComponent.Connected step Palindrome (nS k j h) (y4 k j h):=by
    rw [←e3];exact SafeComponent.Connected.forward g3 s3
  have g5:SafeComponent.Connected step Palindrome (nS k j h) (step (y4 k j h)):=
    SafeComponent.Connected.forward g4 s4
  have gp:SafeComponent.Connected step Palindrome (nS k j h) (10*P8 k j h):=by
    apply SafeComponent.Connected.backward
    · rw [P8_same_next k j h hk hj hh]
      exact g5
    · exact P8_alias_safe k j h
  exact ⟨connected_of_same_next _ _ hY sS sL,gp⟩

#print axioms pal8_component
#print axioms word_pal
#print axioms P8_same_next
#print axioms P8_alias_safe
end Fusion196.NegativePal8Alias
