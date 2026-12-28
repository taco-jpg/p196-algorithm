import SeventeenOneU26OneReturn40FourRows42
import FifteenOneLowFutureSupport
namespace P196.Research.SeventeenOneU26OneReturn40Fifteen42
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40FourRows42 P196.Research.FifteenOneLowFutureSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h


private def FiveRows (u t r q a b c : Nat) : Prop :=
  (u=9 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=1 ∧ b=0 ∧ c=0) ∨
  (u=10 ∧ t=1 ∧ r=4 ∧ q=8 ∧ a=1 ∧ b=1 ∧ c=0) ∨
  (u=11 ∧ t=3 ∧ r=8 ∧ q=17 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (u=12 ∧ t=4 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0) ∨
  (u=14 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=1 ∧ b=0 ∧ c=0)

private theorem finite_five : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    9≤u.val → (u.val+a.val)/10=1 → (t+b.val)/10=0 → (r+c.val)/10=0 →
    (q=8 ∨ q=17 ∨ q=18) → FiveRows u.val t r q a.val b.val c.val := by
  unfold FiveRows
  dsimp only
  decide

private theorem five_rows (u t r q a b c : Nat)
    (hub : u≤18) (hab : a≤1) (hbb : b≤1) (hcb : c≤1) (hul : 9≤u)
    (eu : (u+a)/10=1) (et : (t+b)/10=0) (er : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10) (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10) (hs : q=8 ∨ q=17 ∨ q=18) : FiveRows u t r q a b c := by
  subst t r q
  exact finite_five ⟨u,Nat.lt_succ_of_le hub⟩ ⟨a,Nat.lt_succ_of_le hab⟩
    ⟨b,Nat.lt_succ_of_le hbb⟩ ⟨c,Nat.lt_succ_of_le hcb⟩ hul eu et er hs

private theorem incoming_port (p u : Nat) (hp : p≤9) (he : u=(p+1)%10+9) :
    (u=9 → p=9) ∧ (u=10 → p=0) ∧ (u=11 → p=1) ∧
    (u=12 → p=2) ∧ (u=14 → p=4) := by
  by_cases p9 : p=9
  · rw [p9] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  · rw [Nat.mod_eq_of_lt (show p+1<10 by omega)] at he
    omega

private theorem incoming_small_bound (old p low k u : Nat) (ho : old≤1) (hk : k≤1)
    (he : u=(p+low)%10+(old+k)%10) : u≤11 := by
  have hm := Nat.mod_lt (p+low) (by decide : 0<10)
  rw [Nat.mod_eq_of_lt (show old+k<10 by omega)] at he
  omega

private theorem incoming_two_lower (p low k u : Nat) (hk : k≤1)
    (he : u=(p+low)%10+(2+k)%10) : 2≤u := by
  rw [Nat.mod_eq_of_lt (show 2+k<10 by omega)] at he
  omega

private theorem small_high_high (u t a b : Nat) (hu : u≤11) (ha : a≤1) (hb : b≤1)
    (eu : (u+a)/10=1) (et : (t+b)/10=1)
    (ht : t=(u+1)%10+(u+a)%10) : False := by
  have cases : u=9 ∨ u=10 ∨ u=11 := by omega
  have ab : a=0 ∨ a=1 := by omega
  rcases cases with rfl | rfl | rfl <;> rcases ab with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at ht <;> subst t <;> omega

private theorem zero_cuts_lower_two (u t r a b c : Nat) (hu : 2≤u)
    (eu : (u+a)/10=0) (et : (t+b)/10=0) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10) (hr : r=t%10+(t+b)%10) : False := by
  have us : u<10 := by omega
  have uas : u+a<10 := by omega
  have ts : t<10 := by omega
  have tbs : t+b<10 := by omega
  by_cases u9 : u=9
  · have a0 : a=0 := by omega
    rw [u9,a0] at ht
    have t9 : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using ht
    have b0 : b=0 := by omega
    rw [t9,b0] at hr
    have r18 : r=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hr
    omega
  · rw [Nat.mod_eq_of_lt (show u+1<10 by omega),Nat.mod_eq_of_lt uas] at ht
    rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tbs] at hr
    omega

private theorem normal_large_transfer (base p a low alpha beta delta : Nat)
    (hbase : base≤3) (hp : 4≤p ∧ p≤9)
    (tr : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta := by
  rcases tr with normal | lower | upper
  · exact normal
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega

theorem same_u26_one_return40_fifteen42
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 → Q U L 40=1 →
    ((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ P 39=5 ∧ Q U L 39=17 ∧
    U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
    carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 ∧
    carry U 41=0 ∧ carry (T U L) 41=1 ∧ carry (R U L) 41=1 ∧
    carry (Q U L) 40=1 ∧
    nextColumns (Q U L) L 40=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q U L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q U L) 41=0 ∧
    nextColumns (Q U L) L 41=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q U L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-42)=1 ∧
    ((P 40=2 ∧ A 40=9 ∧ carry A (V-39)=1 ∧ carry A (V-40)=0 ∧
      carry A (V-41)=0 ∧ carry A 41=1) ∨
     (P 40=11 ∧ A 40=8+9*carry A (V-40) ∧ carry A 41=carry A (V-40))) ∧
    (P 41=6 ∨ P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((U 41=8 ∧ T U L 41=16 ∧ R U L 41=13 ∧ Q U L 41=8 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=0 ∧ carry (R U L) (L-42)=1) ∨
     (U 41=9 ∧ T U L 41=18 ∧ R U L 41=18 ∧ Q U L 41=17 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0))) ∧
    (P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((P 41=7 ∧ carry P 42=0 ∧ carry P (W-41)=0) ∨
     ((P 41=15 ∨ P 41=16) ∧ carry P 42=1 ∧ carry P (W-41)=1)) ∧
    (P 41=15 → U 41=8 ∧ Q U L 41=8) ∧
    (P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17) ∧
    ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ P 41=16 ∧ U 41=9 ∧ Q U L 41=17 ∧
    P 42=9 ∧ carry P 43=1 ∧ carry P (W-42)=0 ∧ carry P (W-43)=0 ∧
    U 42=6 ∧ T U L 42=13 ∧ carry U (L-43)=1 ∧
    carry U 43=0 ∧ carry (T U L) 43=1 ∧ carry (R U L) 43=0 ∧
    carry (Q U L) 42=1 ∧ carry (Q U L) 43=1 ∧
    carry (nextColumns (Q U L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 42=0 ∧
    nextColumns (Q U L) L 42+1=Q U L 42 ∧
    ((R U L 42=7 ∧ Q U L 42=15 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=7 ∧ Q U L 42=16 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=1) ∨
     (R U L 42=8 ∧ Q U L 42=17 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=8 ∧ Q U L 42=18 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=1)) ∧
    ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
     (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42)))) ∧
    (Q U L 42=15 →
    45≤V ∧ 47≤L ∧ T U L 43=9 ∧ R U L 43=9 ∧ Q U L 43=18 ∧
    carry U (L-44)=1 ∧ carry (T U L) (L-44)=0 ∧ carry (R U L) (L-44)=0 ∧
    carry (T U L) 44=1 ∧ carry (R U L) 44=0 ∧ carry (Q U L) 44=1 ∧
    nextColumns (Q U L) L 43=15 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 43=11+carry (nextColumns (Q U L) L) ((L+1)-44) ∧
    carry (nextColumns (Q U L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 42=9 ∧
    ((U 43=9 ∧ P 43=9 ∧ carry U 44=0) ∨ (U 43=14 ∧ P 43=4 ∧ carry U 44=1)) ∧
    ((P 40=2 ∧ A 43+3=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)) ∨
     (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)))) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  have previous := same_u26_one_return40_four_rows42 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  refine ⟨previous,?_⟩
  intro q42fifteen
  obtain ⟨older,v44,l46,_p41,_u41,_q41,p42,pl43,_ph42,ph43,_u42,_t42,uh43,
    ul43,tl43,rl43,ql42,ql43,bl42,cl42,bRel,four,anc42⟩ := previous
  clear older
  have h43V : 43<V := by omega
  have h43W : 43<W := by omega
  have h44W : 44<W := by omega
  have h43L : 43<L := by omega
  have h44L : 44<L := by omega
  have b42 : nextColumns (Q U L) L 42=14 := by omega
  obtain ⟨_ql43,bl43,c42,cl43,bh43,ch43,_bSupport,qSupport⟩ :=
    future_fifteen_one_low_next_support (Q U L) L 42 hQ hB hcQ hcB hcC hsmall
      h43L q42fifteen ql42 b42 bl42 cl42
  have cuts43 : carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0 := by
    rcases four with a | b | c | d
    · exact ⟨a.2.2.1,a.2.2.2⟩
    · have q16 := b.2.1
      omega
    · have q17 := c.2.1
      omega
    · have q18 := d.2.1
      omega
  have ep43 : U 43=(P 43+1)%10+9 := by
    have e := row_grow P W 42 hP h43W hGrowP
    rw [hPU 43 (by omega),p42,pl43,ph43] at e
    simpa only [Nat.reduceAdd,Nat.reduceMod] using e
  have p43bound : P 43≤9 := by
    have e := row_high P W 43 hP h43W
    rw [ph43] at e
    omega
  have lower : 9≤U 43 := by omega
  have ports := incoming_port (P 43) (U 43) p43bound ep43
  have eu : (U 43+carry U (L-44))/10=1 := by
    simpa only [uh43] using (row_high U L 43 hU h43L).symm
  have et : (T U L 43+carry (T U L) (L-44))/10=0 := by
    simpa only [cuts43.1] using (row_high (T U L) L 43 hT h43L).symm
  have er : (R U L 43+carry (R U L) (L-44))/10=0 := by
    simpa only [cuts43.2] using (row_high (R U L) L 43 hR h43L).symm
  have emitT : T U L 43=U 43%10+(U 43+carry U (L-44))%10 := by
    simpa only [T,ul43,Nat.add_zero] using row_ng U L 43 hU h43L hcU
  have emitR : R U L 43=(T U L 43+1)%10+(T U L 43+carry (T U L) (L-44))%10 := by
    simpa only [R,tl43] using row_ng (T U L) L 43 hT h43L hcT
  have emitQ : Q U L 43=R U L 43%10+(R U L 43+carry (R U L) (L-44))%10 := by
    simpa only [Q,rl43,Nat.add_zero] using row_ng (R U L) L 43 hR h43L hcR
  have five := five_rows (U 43) (T U L 43) (R U L 43) (Q U L 43)
    (carry U (L-44)) (carry (T U L) (L-44)) (carry (R U L) (L-44))
    (hU.2.2.1 43 h43L) (row_bit U L (L-44) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-44) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-44) hR (Nat.sub_le _ _)) lower eu et er emitT emitR emitQ qSupport
  have ep44 : U 44=(P 44+carry P 44)%10+(P 43+carry P (W-44))%10 := by
    have e := row_grow P W 43 hP h44W hGrowP
    rw [hPU 44 (by omega)] at e
    exact e
  have pBit := row_bit P W (W-44) hP (Nat.sub_le _ _)
  have exclude_tiny (hp : P 43≤1) (ul44 : carry U 44=1)
      (uh44 : carry U (L-44)=1) (th44 : carry (T U L) (L-44)=1) : False := by
    have upper := incoming_small_bound (P 43) (P 44) (carry P 44) (carry P (W-44)) (U 44) hp pBit ep44
    have eu44 : (U 44+carry U (L-45))/10=1 := by
      simpa only [uh44] using (row_high U L 44 hU h44L).symm
    have et44 : (T U L 44+carry (T U L) (L-45))/10=1 := by
      simpa only [th44] using (row_high (T U L) L 44 hT h44L).symm
    have ht44 : T U L 44=(U 44+1)%10+(U 44+carry U (L-45))%10 := by
      simpa only [T,ul44] using row_ng U L 44 hU h44L hcU
    exact small_high_high _ _ _ _ upper (row_bit U L (L-45) hU (Nat.sub_le _ _))
      (row_bit (T U L) L (L-45) hT (Nat.sub_le _ _)) eu44 et44 ht44
  have exclude_two (p43 : P 43=2) (ul44 : carry U 44=1) (tl44 : carry (T U L) 44=0)
      (uh44 : carry U (L-44)=0) (th44 : carry (T U L) (L-44)=0)
      (rh44 : carry (R U L) (L-44)=0) : False := by
    have lower44 := incoming_two_lower (P 44) (carry P 44) (carry P (W-44)) (U 44) pBit
      (by simpa only [p43] using ep44)
    have eu44 : (U 44+carry U (L-45))/10=0 := by
      simpa only [uh44] using (row_high U L 44 hU h44L).symm
    have et44 : (T U L 44+carry (T U L) (L-45))/10=0 := by
      simpa only [th44] using (row_high (T U L) L 44 hT h44L).symm
    have er44 : (R U L 44+carry (R U L) (L-45))/10=0 := by
      simpa only [rh44] using (row_high (R U L) L 44 hR h44L).symm
    have ht44 : T U L 44=(U 44+1)%10+(U 44+carry U (L-45))%10 := by
      simpa only [T,ul44] using row_ng U L 44 hU h44L hcU
    have hr44 : R U L 44=T U L 44%10+(T U L 44+carry (T U L) (L-45))%10 := by
      simpa only [R,tl44,Nat.add_zero] using row_ng (T U L) L 44 hT h44L hcT
    exact zero_cuts_lower_two _ _ _ _ _ _ lower44 eu44 et44 er44 ht44 hr44
  have good : (U 43=9 ∨ U 43=14) ∧ T U L 43=9 ∧ R U L 43=9 ∧ Q U L 43=18 ∧
      carry U (L-44)=1 ∧ carry (T U L) (L-44)=0 ∧ carry (R U L) (L-44)=0 := by
    rcases five with a | b | c | d | e
    · exact ⟨Or.inl a.1,a.2⟩
    · obtain ⟨u10,_t1,_r4,_q8,uh,th,_rh⟩ := b
      have p0 := ports.2.1 u10
      have ul44 : carry U 44=1 := by rw [row_low U 43,u10,ul43]
      exact (exclude_tiny (by omega) ul44 uh th).elim
    · obtain ⟨u11,_t3,_r8,_q17,uh,th,_rh⟩ := c
      have p1 := ports.2.2.1 u11
      have ul44 : carry U 44=1 := by rw [row_low U 43,u11,ul43]
      exact (exclude_tiny (by omega) ul44 uh th).elim
    · obtain ⟨u12,t4,_r9,_q18,uh,th,rh⟩ := d
      have p2 := ports.2.2.2.1 u12
      have ul44 : carry U 44=1 := by rw [row_low U 43,u12,ul43]
      have tl44 : carry (T U L) 44=0 := by rw [row_low (T U L) 43,t4,tl43]
      exact (exclude_two p2 ul44 tl44 uh th rh).elim
    · exact ⟨Or.inr e.1,e.2⟩
  obtain ⟨ucases,t43,r43,q43,uh44,th44,rh44⟩ := good
  have pcases : (U 43=9 ∧ P 43=9 ∧ carry U 44=0) ∨
      (U 43=14 ∧ P 43=4 ∧ carry U 44=1) := by
    rcases ucases with u9 | u14
    · exact Or.inl ⟨u9,ports.1 u9,by rw [row_low U 43,u9,ul43]⟩
    · exact Or.inr ⟨u14,ports.2.2.2.2 u14,by rw [row_low U 43,u14,ul43]⟩
  have pBounds : 4≤P 43 ∧ P 43≤9 := by
    rcases pcases with a | b
    · rw [a.2.1]; decide
    · rw [b.2.1]; decide
  have ancestors : 45≤V ∧
      ((P 40=2 ∧ A 43+3=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)) ∨
       (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43))) := by
    rcases anc42 with ⟨p2,a3,mat⟩ | ⟨p11,a1,mat⟩
    · have tr := same_matched_ancestor_transfer A P V 42 3 hA h43V hGrowA hAP (by decide) ⟨a3,mat⟩
      obtain ⟨bal,matched⟩ := normal_large_transfer 3 _ _ _ _ _ _ (by decide) pBounds tr
      change A 43+3=P 43+9*carry A (V-43) at bal
      change carry A 44=carry A (V-43) at matched
      have room := matched_successor_interior A V 43 h43V hA0 hGrowA matched
      exact ⟨by omega,Or.inl ⟨p2,bal,matched⟩⟩
    · have tr := same_matched_ancestor_transfer A P V 42 1 hA h43V hGrowA hAP (by decide) ⟨a1,mat⟩
      obtain ⟨bal,matched⟩ := normal_large_transfer 1 _ _ _ _ _ _ (by decide) pBounds tr
      change A 43+1=P 43+9*carry A (V-43) at bal
      change carry A 44=carry A (V-43) at matched
      have room := matched_successor_interior A V 43 h43V hA0 hGrowA matched
      exact ⟨by omega,Or.inr ⟨p11,bal,matched⟩⟩
  have tl44 : carry (T U L) 44=1 := by rw [row_low (T U L) 43,t43,tl43]
  have rl44 : carry (R U L) 44=0 := by rw [row_low (R U L) 43,r43,rl43]
  have ql44 : carry (Q U L) 44=1 := by rw [row_low (Q U L) 43,q43,ql43]
  have qh43 : carry (Q U L) (L-43)=1 := by
    have e := row_high (Q U L) L 43 hQ h43L
    have bit := row_bit (Q U L) L (L-44) hQ (Nat.sub_le _ _)
    rw [q43] at e
    simp only [Nat.reduceAdd] at e
    omega
  have b43 : nextColumns (Q U L) L 43=15 := by
    have e := row_grow (Q U L) L 42 hQ h43L hcQ
    simpa only [q43,ql43,q42fifteen,qh43,Nat.reduceAdd,Nat.reduceMod] using e
  have c43 : nextColumns (nextColumns (Q U L) L) (L+1) 43=
      11+carry (nextColumns (Q U L) L) ((L+1)-44) := by
    have e := row_ng (nextColumns (Q U L) L) (L+1) 43 hB (by omega) hcB
    have bit := row_bit (nextColumns (Q U L) L) (L+1) ((L+1)-44) hB (Nat.sub_le _ _)
    rw [b43,bl43] at e
    simp only [Nat.reduceAdd] at e
    omega
  exact ⟨ancestors.1,by omega,t43,r43,q43,uh44,th44,rh44,tl44,rl44,ql44,
    b43,c43,bl43,cl43,c42,pcases,ancestors.2⟩

#print axioms same_u26_one_return40_fifteen42
end P196.Research.SeventeenOneU26OneReturn40Fifteen42
