import SeventeenOneU26OneReturn40Sixteen44Exclusion
import EighteenFifteenSixteenExclusion
namespace P196.Research.SeventeenOneU26OneReturn40Fifteen44
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Sixteen44Exclusion P196.Research.EighteenFifteenSixteenExclusion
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


private theorem seven_growing_port (p x b : Nat)
    (hp : p≤18) (hx : x≤1) (hb : b≤1)
    (he : x=(p+b)/10) (hu : p%10+x=2) : p=2 ∨ p=11 := by
  by_cases hSmall : p<10
  · rw [Nat.mod_eq_of_lt hSmall] at hu
    have hx0 : x=0 := by rw [he]; exact Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hx1 : x=1 := by omega
    have hpDiv : p/10=1 := by omega
    have hm := Nat.mod_add_div p 10
    exact Or.inr (by omega)

private theorem transfer_bounds (base p a low alpha beta delta : Nat)
    (ha : a≤18) (hb : beta≤1) (hd : delta≤1)
    (he : beta=(a+delta)/10) (tr : CarryTransfer base a low alpha beta delta p) :
    base≤p+1 ∧ p≤base+10 := by
  rcases tr with normal | lower | upper
  · have balance := normal.1
    by_cases b0 : beta=0
    · have a9 : a≤9 := by omega
      omega
    · have b1 : beta=1 := by omega
      have a9 : 9≤a := by omega
      omega
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega

private theorem lower_seven_zero_zero (u t r q a b c : Nat)
    (hu : 7≤u) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=0)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10) (hq : q=r%10+(r+c)%10) :
    u=9 ∧ t=9 ∧ r=18 ∧ q=16+c ∧ a=0 ∧ b=0 := by
  have uUpper : u≤9 := by omega
  have u9 : u=9 := by
    by_cases yes : u=9
    · exact yes
    have uSmall : u≤8 := by omega
    rw [Nat.mod_eq_of_lt (show u+1<10 by omega),
      Nat.mod_eq_of_lt (show u+a<10 by omega)] at ht
    omega
  have a0 : a=0 := by omega
  rw [u9,a0] at ht
  have t9 : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using ht
  have b0 : b=0 := by omega
  rw [t9,b0] at hr
  have r18 : r=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hr
  have divc : (18+c)/10=1 := by omega
  have modc := Nat.mod_add_div (18+c) 10
  rw [r18] at hq
  simp only [Nat.reduceMod] at hq
  exact ⟨u9,t9,r18,by omega,a0,b0⟩

private theorem transfer_eleven (base a low alpha beta delta : Nat)
    (hbase : base=4 ∨ base=6)
    (tr : CarryTransfer base a low alpha beta delta 11) :
    a+base=11+9*beta ∧ low=beta := by
  rcases tr with normal | lower | upper
  · exact normal
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega

theorem same_u26_one_return40_fifteen44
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
    U 28=12 →
    U 29=9 →
    U 31=9 →
    P 31=16 →
    U 32=6 →
    Q U L 32=9 →
    U 33=9 →
    U 35=9 →
    Q U L 35=0 →
    Q U L 36=1 →
    Q U L 37=8 →
    Q U L 40=1 →
    ((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
     (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43))))) ∧
    (Q U L 42=15 →
    46≤V ∧ 48≤L ∧ U 43=14 ∧ P 43=4 ∧
    9≤U 44 ∧ U 44≤11 ∧ 5≤P 44 ∧ P 44≤7 ∧ P 44+4=U 44 ∧
    carry P (W-44)=0 ∧ carry P 44=0 ∧ carry P 45=0 ∧ carry U 44=1 ∧
    carry (nextColumns (Q U L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 44=1 ∧
    Q U L 44≠17 ∧ Q U L 44≠18 ∧
    ((P 40=2 ∧ A 44+1=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)) ∨
     (P 40=11 ∧ A 44+3=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44))))) ∧
    (Q U L 42=15 →
    carry U 45=1 ∧ carry (T U L) 45=0 ∧ carry (R U L) 45=0 ∧
    ((U 44=9 ∧ T U L 44=0 ∧ R U L 44=1 ∧ Q U L 44=2 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=9 ∧ T U L 44=0 ∧ R U L 44=2 ∧ Q U L 44=5 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=6 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=3 ∧ Q U L 44=7 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=1 ∧ R U L 44=4 ∧ Q U L 44=9 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=10 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=10 ∧ T U L 44=2 ∧ R U L 44=5 ∧ Q U L 44=11 ∧ carry U (L-45)=1 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=14 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=0) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=7 ∧ Q U L 44=15 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1) ∨
     (U 44=11 ∧ T U L 44=3 ∧ R U L 44=8 ∧ Q U L 44=16 ∧ carry U (L-45)=0 ∧ carry (T U L) (L-45)=1 ∧ carry (R U L) (L-45)=0)))) ∧
    (Q U L 42=15 → Q U L 44≠16)) ∧
    (Q U L 42=15 → Q U L 44=15 →
      47≤V ∧ 49≤L ∧ P 44=7 ∧ P 45=11 ∧ carry P 45=0 ∧ carry P 46=1 ∧
      carry P (W-45)=1 ∧ U 45=9 ∧ T U L 45=9 ∧ R U L 45=18 ∧ Q U L 45=17 ∧
      carry U 46=1 ∧ carry (T U L) 46=0 ∧ carry (R U L) 46=1 ∧
      carry U (L-46)=0 ∧ carry (T U L) (L-46)=0 ∧ carry (R U L) (L-46)=1 ∧
      ((P 40=2 ∧ A 45=5+9*carry A (V-45) ∧ carry A 46=carry A (V-45)) ∨
       (P 40=11 ∧ A 45=7+9*carry A (V-45) ∧ carry A 46=carry A (V-45)))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_sixteen44_exclusion A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415
  have newest := previous.1.2 q4215
  have older := previous.1.1.2 q4215
  have prior := previous.1.1.1.2 q4215
  clear previous
  obtain ⟨ul45,tl45,rl45,rows⟩ := newest
  obtain ⟨v46,l48,_u4314,_p434,_uLower,_uUpper,_pLower,_pUpper,port,_ph44,_pl44,pl45,
    _ul44,bl44,cl44,_qNot17,_qNot18,anc44⟩ := older
  obtain ⟨_v45,_l47,_t43,_r43,q43,_uh44,_th44,_rh44,_tl44,_rl44,_ql44,_b43,_c43,
    _bl43,_cl43,_c42,_pcases,_anc43⟩ := prior
  have selected : U 44=11 ∧ carry U (L-45)=0 ∧
      carry (T U L) (L-45)=0 ∧ carry (R U L) (L-45)=1 := by
    rcases rows with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · exact False.elim ((by decide : ¬ ((15 : Nat)=2)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=5)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=6)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=7)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=9)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=10)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=11)) (q4415.symm.trans hr.2.2.2.1))
    · exact False.elim ((by decide : ¬ ((15 : Nat)=14)) (q4415.symm.trans hr.2.2.2.1))
    · exact ⟨hr.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2⟩
    · exact False.elim ((by decide : ¬ ((15 : Nat)=16)) (q4415.symm.trans hr.2.2.2.1))
  clear rows
  obtain ⟨u44,uh45,th45,_rh45⟩ := selected
  have p447 : P 44=7 := Nat.add_right_cancel (show P 44+4=7+4 by simpa only [u44] using port)
  have h45V : 45<V := by omega
  have h45W : 45<W := by omega
  have h45L : 45<L := by omega
  have phBit := row_bit P W (W-45) hP (Nat.sub_le _ _)
  have ep : U 45=P 45%10+7+carry P (W-45) := by
    have e := row_grow P W 44 hP h45W hGrowP
    rw [hPU 45 (by omega),p447,pl45] at e
    simp only [Nat.reduceAdd,Nat.add_zero] at e
    rw [Nat.mod_eq_of_lt (show 7+carry P (W-45)<10 by omega)] at e
    omega
  have lower : 7≤U 45 := by omega
  have eu : (U 45+carry U (L-46))/10=0 := by
    simpa only [Nat.reduceAdd,uh45] using (row_high U L 45 hU h45L).symm
  have et : (T U L 45+carry (T U L) (L-46))/10=0 := by
    simpa only [Nat.reduceAdd,th45] using (row_high (T U L) L 45 hT h45L).symm
  have ht : T U L 45=(U 45+1)%10+(U 45+carry U (L-46))%10 := by
    simpa only [T,ul45,Nat.reduceAdd] using row_ng U L 45 hU h45L hcU
  have hr : R U L 45=T U L 45%10+(T U L 45+carry (T U L) (L-46))%10 := by
    simpa only [R,tl45,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 45 hT h45L hcT
  have hq45 : Q U L 45=R U L 45%10+(R U L 45+carry (R U L) (L-46))%10 := by
    simpa only [Q,rl45,Nat.add_zero,Nat.reduceAdd] using row_ng (R U L) L 45 hR h45L hcR
  have rBit := row_bit (R U L) L (L-46) hR (Nat.sub_le _ _)
  obtain ⟨u9,t9,r18,qbalance,a0,b0⟩ := lower_seven_zero_zero _ _ _ _ _ _ _ lower rBit eu et ht hr hq45
  have forbidden := future_eighteen_fifteen_sixteen_exclusion (Q U L) L 43 hQ hB hcQ hcB hcC
    hsmall h45L q43 q4415 bl44 cl44
  simp only [Nat.reduceAdd] at forbidden
  have c1 : carry (R U L) (L-46)=1 := by omega
  have q17 : Q U L 45=17 := by omega
  have ul46 : carry U 46=1 := by rw [row_low U 45,u9,ul45]
  have tl46 : carry (T U L) 46=0 := by rw [row_low (T U L) 45,t9,tl45]
  have rl46 : carry (R U L) 46=1 := by rw [row_low (R U L) 45,r18,rl45]
  have aBound := hA.2.2.1 45 h45V
  have aBit := row_bit A V (V-45) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-46) hA (Nat.sub_le _ _)
  have aBack : carry A (V-45)=(A 45+carry A (V-46))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 45 hA h45V
  have transfers :
      (P 40=2 ∧ CarryTransfer 6 (A 45) (carry A 46) (carry A (V-44))
        (carry A (V-45)) (carry A (V-46)) (P 45)) ∨
      (P 40=11 ∧ CarryTransfer 4 (A 45) (carry A 46) (carry A (V-44))
        (carry A (V-45)) (carry A (V-46)) (P 45)) := by
    rcases anc44 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · have a6 : A 44=6+9*carry A (V-44) := by omega
      exact Or.inl ⟨p2,same_matched_ancestor_transfer A P V 44 6 hA h45V hGrowA hAP (by decide) ⟨a6,matched⟩⟩
    · have a4 : A 44=4+9*carry A (V-44) := by omega
      exact Or.inr ⟨p11,same_matched_ancestor_transfer A P V 44 4 hA h45V hGrowA hAP (by decide) ⟨a4,matched⟩⟩
  have pLower : 3≤P 45 := by
    rcases transfers with ⟨_,tr⟩ | ⟨_,tr⟩
    · have bounds := transfer_bounds 6 _ _ _ _ _ _ aBound aBit dBit aBack tr
      omega
    · have bounds := transfer_bounds 4 _ _ _ _ _ _ aBound aBit dBit aBack tr
      omega
  have phNextBit := row_bit P W (W-46) hP (Nat.sub_le _ _)
  have pe : carry P (W-45)=(P 45+carry P (W-46))/10 := by
    simpa only [Nat.reduceAdd] using row_high P W 45 hP h45W
  have pmod : P 45%10+carry P (W-45)=2 := by omega
  have pcases := seven_growing_port _ _ _ (hP.2.2.1 45 h45W) phBit phNextBit pe pmod
  have p11 : P 45=11 := by omega
  have ph1 : carry P (W-45)=1 := by omega
  have pl46 : carry P 46=1 := by rw [row_low P 45,p11,pl45]
  have ancestors : 47≤V ∧
      ((P 40=2 ∧ A 45=5+9*carry A (V-45) ∧ carry A 46=carry A (V-45)) ∨
       (P 40=11 ∧ A 45=7+9*carry A (V-45) ∧ carry A 46=carry A (V-45))) := by
    rcases transfers with ⟨p2,tr⟩ | ⟨p40,tr⟩
    · rw [p11] at tr
      obtain ⟨balance,matched⟩ := transfer_eleven 6 _ _ _ _ _ (Or.inr rfl) tr
      have room := matched_successor_interior A V 45 h45V hA0 hGrowA matched
      exact ⟨by omega,Or.inl ⟨p2,by omega,matched⟩⟩
    · rw [p11] at tr
      obtain ⟨balance,matched⟩ := transfer_eleven 4 _ _ _ _ _ (Or.inl rfl) tr
      have room := matched_successor_interior A V 45 h45V hA0 hGrowA matched
      exact ⟨by omega,Or.inr ⟨p40,by omega,matched⟩⟩
  exact ⟨ancestors.1,by omega,p447,p11,pl45,pl46,ph1,u9,t9,r18,q17,
    ul46,tl46,rl46,a0,b0,c1,ancestors.2⟩

#print axioms same_u26_one_return40_fifteen44
end P196.Research.SeventeenOneU26OneReturn40Fifteen44
