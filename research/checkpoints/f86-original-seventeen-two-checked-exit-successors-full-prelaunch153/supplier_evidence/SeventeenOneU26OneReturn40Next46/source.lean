import SeventeenOneU26OneReturn40Fifteen44
import EighteenFifteenSeventeenFutureData
import SeventeenOneOneFutureSupport
namespace P196.Research.SeventeenOneU26OneReturn40Next46
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Fifteen44
open P196.Research.EighteenFifteenSeventeenFutureData P196.Research.SeventeenOneOneFutureSupport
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

private theorem support_not_zero_eighteen (q : Nat)
    (h : q=1 ∨ q=2 ∨ q=3 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=15 ∨ q=16 ∨ q=17) :
    q≠0 ∧ q≠18 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_zero_zero_one (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=0) (hth : (t+b)/10=0) (hrh : (r+c)/10=1)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10) (hn0 : q≠0) (hn18 : q≠18) :
    (u=2 ∨ u=3 ∨ u=4 ∨ u=9) ∧
    ((u=4 ∨ u=9) → t=9 ∧ r=18 ∧ q=17 ∧ a=0 ∧ b=0 ∧ c=0) := by
  have ua : u+a<10 := by omega
  have tb : t+b<10 := by omega
  have tSmall : t<10 := by omega
  have rr : r=2*t+b := by
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tb] at hr
    omega
  have cases : u=2 ∨ u=3 ∨ u=4 ∨ u=9 := by
    by_cases upper : u≤8
    · have tt : t=2*u+1+a := by
        rw [Nat.mod_eq_of_lt (show u+1<10 by omega),Nat.mod_eq_of_lt ua] at ht
        omega
      have ub : u≤4 := by omega
      have ul : 2≤u := by
        by_cases h : 2≤u
        · exact h
        · have u1 : u=1 := by omega
          have t4 : t=4 := by omega
          have r9 : r=9 := by omega
          have c1 : c=1 := by omega
          have q0 : q=0 := by simpa only [r9,c1,Nat.reduceAdd,Nat.reduceMod] using hq
          exact False.elim (hn0 q0)
      omega
    · have u9 : u=9 := by omega
      exact Or.inr (Or.inr (Or.inr u9))
  refine ⟨cases,?_⟩
  intro high
  have core : t=9 ∧ r=18 ∧ a=0 ∧ b=0 := by
    rcases high with h4 | h9
    · rw [h4] at ht ua
      rw [Nat.mod_eq_of_lt (show 4+a<10 by omega)] at ht
      simp only [Nat.reduceAdd,Nat.reduceMod] at ht
      omega
    · have a0 : a=0 := by omega
      have t9 : t=9 := by simpa only [h9,a0,Nat.reduceAdd,Nat.reduceMod] using ht
      omega
  obtain ⟨t9,r18,a0,b0⟩ := core
  have qe : q=17+c := by
    rw [r18] at hq
    have hrem : (18+c)%10=8+c := by omega
    rw [hrem] at hq
    simp only [Nat.reduceAdd,Nat.reduceMod] at hq
    omega
  have c0 : c=0 := by omega
  exact ⟨t9,r18,by omega,a0,b0,c0⟩

private theorem zero_reflected_bound (u t r a b c low : Nat)
    (hl : low≤1)
    (hu : (u+a)/10=0) (hth : (t+b)/10=0) (hrh : (r+c)/10=0)
    (ht : t=(u+low)%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10) : u≤2 ∧ (low=1 → u≤1) := by
  have ua : u+a<10 := by omega
  have tb : t+b<10 := by omega
  have tSmall : t<10 := by omega
  have rr : r=2*t+b := by
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tb] at hr
    omega
  by_cases upper : u≤8
  · rw [Nat.mod_eq_of_lt (show u+low<10 by omega),Nat.mod_eq_of_lt ua] at ht
    omega
  · have u9 : u=9 := by omega
    have a0 : a=0 := by omega
    have lo : low=0 ∨ low=1 := by omega
    rcases lo with l0 | l1
    · simp only [u9,a0,l0,Nat.reduceAdd,Nat.reduceMod] at ht
      omega
    · simp only [u9,a0,l1,Nat.reduceAdd,Nat.reduceMod] at ht
      omega

private theorem incoming_eleven_ports (p u b d : Nat)
    (hp : p≤18) (hlo : 4≤p) (hb : b≤1) (hd : d≤1)
    (he : b=(p+d)/10) (hu : u=(p+1)%10+(11+b)%10)
    (hs : u=2 ∨ u=3 ∨ u=4 ∨ u=9) :
    (u=2 ∧ p=9 ∧ b=1) ∨ (u=3 ∧ p=10 ∧ b=1) ∨
    (u=4 ∧ p=11 ∧ b=1) ∨ (u=9 ∧ (p=7 ∨ p=16)) := by
  have bCases : b=0 ∨ b=1 := by omega
  rcases bCases with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pUpper : p≤9 := by omega
    by_cases small : p≤8
    · rw [Nat.mod_eq_of_lt (show p+1<10 by omega)] at hu
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    · have p9 : p=9 := by omega
      simp only [p9,Nat.reduceAdd,Nat.reduceMod] at hu
      rcases hs with rfl | rfl | rfl | rfl <;> omega
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pLower : 9≤p := by omega
    have rem : (p+1)%10=p-9 := by omega
    rw [rem] at hu
    rcases hs with rfl | rfl | rfl | rfl <;> omega

private theorem regular_transfer (base a low alpha beta delta p : Nat)
    (hlo : p+1≠base) (hhi : p≠base+10)
    (h : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta := by
  rcases h with h | ⟨_,_,_,_,_,bad⟩ | ⟨_,_,_,_,_,bad⟩
  · exact h
  · exact False.elim (hlo bad)
  · exact False.elim (hhi bad)

private theorem lower_four (base p : Nat) (hb : base=5 ∨ base=7)
    (h : base≤p+1) : 4≤p := by omega

private theorem seven_sixteen_lower (p x b : Nat) (hp : p=7 ∨ p=16) (hb : b≤1) :
    6≤x%10+(p+b)%10 := by
  rcases hp with rfl | rfl <;> omega

private theorem regular_transfer_five_seven (base a low alpha beta delta p : Nat)
    (hb : base=5 ∨ base=7) (hp : 9≤p ∧ p≤11)
    (h : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta :=
  regular_transfer base a low alpha beta delta p (by omega) (by omega) h

private theorem width50 (V W L : Nat) (hw : W=V+1) (hl : L=W+1) (hv : 48≤V) :
    50≤L := by omega

theorem same_u26_one_return40_next46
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
    (((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
       (P 40=11 ∧ A 45=7+9*carry A (V-45) ∧ carry A 46=carry A (V-45))))) ∧
    (Q U L 42=15 → Q U L 44=15 →
      48≤V ∧ 50≤L ∧ (U 46=2 ∨ U 46=3 ∨ U 46=4) ∧
      (Q U L 46=1 ∨ Q U L 46=2 ∨ Q U L 46=3 ∨ Q U L 46=6 ∨ Q U L 46=7 ∨ Q U L 46=8 ∨ Q U L 46=10 ∨ Q U L 46=11 ∨ Q U L 46=12 ∨ Q U L 46=15 ∨ Q U L 46=16 ∨ Q U L 46=17) ∧
      nextColumns (Q U L) L 45=14 ∧
      (nextColumns (nextColumns (Q U L) L) (L+1) 45=9 ∨
        nextColumns (nextColumns (Q U L) L) (L+1) 45=10) ∧
      carry (nextColumns (Q U L) L) 46=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 46=1 ∧
      ((U 46=2 ∧ P 46=9) ∨ (U 46=3 ∧ P 46=10) ∨ (U 46=4 ∧ P 46=11)) ∧
      carry P 47=1 ∧ carry P (W-46)=1 ∧
      ((P 40=2 ∧ A 46+5=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46)) ∨
       (P 40=11 ∧ A 46+7=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46))) ∧
      (U 46=4 → T U L 46=9 ∧ R U L 46=18 ∧ Q U L 46=17 ∧
       carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
       carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0)) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_fifteen44 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415
  have current := previous.2 q4215 q4415
  have older := previous.1.1.1.2 q4215
  have prior := previous.1.1.1.1.2 q4215
  clear previous
  obtain ⟨v47,l49,_p447,p4511,_pl45,pl46,_ph45,_u459,_t459,_r4518,q4517,
    ul46,tl46,rl46,uh46,th46,rh46,anc45⟩ := current
  obtain ⟨_v46,_l48,_u4314,_p434,_uLower,_uUpper,_pLower,_pUpper,_port,_ph44,_pl44,_pl45,
    _ul44,bl44,cl44,_qNot17,_qNot18,_anc44⟩ := older
  obtain ⟨_v45,_l47,_t43,_r43,q43,_uh44,_th44,_rh44,_tl44,_rl44,_ql44,_b43,_c43,
    _bl43,_cl43,_c42,_pcases,_anc43⟩ := prior
  have h46V : 46<V := by omega
  have h46W : 46<W := by omega
  have h46L : 46<L := by omega
  have h47W : 47<W := by omega
  have h47L : 47<L := by omega
  have fdata := future_eighteen_fifteen_seventeen_data (Q U L) L 43 hQ hB hcQ hcB
    (by omega) q43 q4415 q4517 bl44 cl44
  simp only [Nat.reduceAdd] at fdata
  obtain ⟨b45,c45,bl46,cl46⟩ := fdata
  have qsupp := future_seventeen_one_one_next_support (Q U L) L 45 hQ hB hcQ hcB hcC
    hsmall h46L q4517 bl46 cl46
  simp only [Nat.reduceAdd] at qsupp
  have qnot := support_not_zero_eighteen _ qsupp
  have eu : (U 46+carry U (L-47))/10=0 := by
    simpa only [Nat.reduceAdd,uh46] using (row_high U L 46 hU h46L).symm
  have et : (T U L 46+carry (T U L) (L-47))/10=0 := by
    simpa only [Nat.reduceAdd,th46] using (row_high (T U L) L 46 hT h46L).symm
  have er : (R U L 46+carry (R U L) (L-47))/10=1 := by
    simpa only [Nat.reduceAdd,rh46] using (row_high (R U L) L 46 hR h46L).symm
  have ht : T U L 46=(U 46+1)%10+(U 46+carry U (L-47))%10 := by
    simpa only [T,ul46,Nat.reduceAdd] using row_ng U L 46 hU h46L hcU
  have hr : R U L 46=T U L 46%10+(T U L 46+carry (T U L) (L-47))%10 := by
    simpa only [R,tl46,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 46 hT h46L hcT
  have hq46 : Q U L 46=(R U L 46+1)%10+(R U L 46+carry (R U L) (L-47))%10 := by
    simpa only [Q,rl46,Nat.reduceAdd] using row_ng (R U L) L 46 hR h46L hcR
  obtain ⟨ucases,high46⟩ := small_zero_zero_one _ _ _ _ _ _ _
    (row_bit U L (L-47) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-47) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-47) hR (Nat.sub_le _ _)) eu et er ht hr hq46 qnot.1 qnot.2
  have aBound := hA.2.2.1 46 h46V
  have aBit := row_bit A V (V-46) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-47) hA (Nat.sub_le _ _)
  have aBack : carry A (V-46)=(A 46+carry A (V-47))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 46 hA h46V
  have transfers :
      (P 40=2 ∧ CarryTransfer 5 (A 46) (carry A 47) (carry A (V-45))
        (carry A (V-46)) (carry A (V-47)) (P 46)) ∨
      (P 40=11 ∧ CarryTransfer 7 (A 46) (carry A 47) (carry A (V-45))
        (carry A (V-46)) (carry A (V-47)) (P 46)) := by
    rcases anc45 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · exact Or.inl ⟨p2,same_matched_ancestor_transfer A P V 45 5 hA h46V hGrowA hAP (by decide) ⟨balance,matched⟩⟩
    · exact Or.inr ⟨p11,same_matched_ancestor_transfer A P V 45 7 hA h46V hGrowA hAP (by decide) ⟨balance,matched⟩⟩
  have pLower : 4≤P 46 := by
    rcases transfers with ⟨_,tr⟩ | ⟨_,tr⟩
    · exact lower_four 5 _ (Or.inl rfl) (transfer_bounds 5 _ _ _ _ _ _ aBound aBit dBit aBack tr).1
    · exact lower_four 7 _ (Or.inr rfl) (transfer_bounds 7 _ _ _ _ _ _ aBound aBit dBit aBack tr).1
  have phBit := row_bit P W (W-46) hP (Nat.sub_le _ _)
  have pnBit := row_bit P W (W-47) hP (Nat.sub_le _ _)
  have pe : carry P (W-46)=(P 46+carry P (W-47))/10 := by
    simpa only [Nat.reduceAdd] using row_high P W 46 hP h46W
  have ep : U 46=(P 46+1)%10+(11+carry P (W-46))%10 := by
    have e := row_grow P W 45 hP h46W hGrowP
    rw [hPU 46 (Nat.lt_trans h46W (Nat.lt_succ_self W)),p4511,pl46] at e
    simpa only [Nat.reduceAdd] using e
  have ports := incoming_eleven_ports _ _ _ _ (hP.2.2.1 46 h46W) pLower phBit pnBit pe ep ucases
  have notNine : U 46≠9 := by
    intro u9
    obtain ⟨t9,_r18,_q17,a0,b0,c0⟩ := high46 (Or.inr u9)
    have ps : P 46=7 ∨ P 46=16 := by
      rcases ports with ⟨u2,_,_⟩ | ⟨u3,_,_⟩ | ⟨u4,_,_⟩ | ⟨_,ps⟩
      · exact False.elim ((by decide : ¬ ((9 : Nat)=2)) (u9.symm.trans u2))
      · exact False.elim ((by decide : ¬ ((9 : Nat)=3)) (u9.symm.trans u3))
      · exact False.elim ((by decide : ¬ ((9 : Nat)=4)) (u9.symm.trans u4))
      · exact ps
    have ul47 : carry U 47=1 := by rw [row_low U 46,u9,ul46]
    have tl47 : carry (T U L) 47=0 := by rw [row_low (T U L) 46,t9,tl46]
    have eu47 : (U 47+carry U (L-48))/10=0 := by
      simpa only [Nat.reduceAdd,a0] using (row_high U L 47 hU h47L).symm
    have et47 : (T U L 47+carry (T U L) (L-48))/10=0 := by
      simpa only [Nat.reduceAdd,b0] using (row_high (T U L) L 47 hT h47L).symm
    have er47 : (R U L 47+carry (R U L) (L-48))/10=0 := by
      simpa only [Nat.reduceAdd,c0] using (row_high (R U L) L 47 hR h47L).symm
    have ht47 : T U L 47=(U 47+1)%10+(U 47+carry U (L-48))%10 := by
      simpa only [T,ul47,Nat.reduceAdd] using row_ng U L 47 hU h47L hcU
    have hr47 : R U L 47=T U L 47%10+(T U L 47+carry (T U L) (L-48))%10 := by
      simpa only [R,tl47,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 47 hT h47L hcT
    have upper := (zero_reflected_bound _ _ _ _ _ _ 1 (by decide) eu47 et47 er47 ht47 hr47).2 rfl
    have ep47 := row_grow P W 46 hP h47W hGrowP
    rw [hPU 47 (Nat.lt_trans h47W (Nat.lt_succ_self W))] at ep47
    have lower : 6≤U 47 := by
      rw [ep47]
      exact seven_sixteen_lower _ _ _ ps pnBit
    exact (by decide : ¬ ((6 : Nat)≤1)) (Nat.le_trans lower upper)
  have remaining :
      (U 46=2 ∧ P 46=9 ∧ carry P (W-46)=1) ∨
      (U 46=3 ∧ P 46=10 ∧ carry P (W-46)=1) ∨
      (U 46=4 ∧ P 46=11 ∧ carry P (W-46)=1) := by
    rcases ports with h | h | h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (notNine h)
  have smallU : U 46=2 ∨ U 46=3 ∨ U 46=4 := by
    rcases remaining with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have pBounds : 9≤P 46 ∧ P 46≤11 := by
    rcases remaining with ⟨_,p9,_⟩ | ⟨_,p10,_⟩ | ⟨_,p11,_⟩
    · simpa only [p9] using (show 9≤9 ∧ 9≤11 by decide)
    · simpa only [p10] using (show 9≤10 ∧ 10≤11 by decide)
    · simpa only [p11] using (show 9≤11 ∧ 11≤11 by decide)
  have ph1 : carry P (W-46)=1 := by
    rcases remaining with h | h | h <;> exact h.2.2
  have pl47 : carry P 47=1 := by
    rcases remaining with ⟨_,p9,_⟩ | ⟨_,p10,_⟩ | ⟨_,p11,_⟩
    · rw [row_low P 46,p9,pl46]
    · rw [row_low P 46,p10,pl46]
    · rw [row_low P 46,p11,pl46]
  have publicPorts : (U 46=2 ∧ P 46=9) ∨ (U 46=3 ∧ P 46=10) ∨ (U 46=4 ∧ P 46=11) := by
    rcases remaining with h | h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)
  have ancestors : 48≤V ∧
      ((P 40=2 ∧ A 46+5=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46)) ∨
       (P 40=11 ∧ A 46+7=P 46+9*carry A (V-46) ∧ carry A 47=carry A (V-46))) := by
    rcases transfers with ⟨p2,tr⟩ | ⟨p11,tr⟩
    · obtain ⟨balance,matched⟩ := regular_transfer_five_seven 5 _ _ _ _ _ _ (Or.inl rfl) pBounds tr
      have room := matched_successor_interior A V 46 h46V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inl ⟨p2,balance,matched⟩⟩
    · obtain ⟨balance,matched⟩ := regular_transfer_five_seven 7 _ _ _ _ _ _ (Or.inr rfl) pBounds tr
      have room := matched_successor_interior A V 46 h46V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inr ⟨p11,balance,matched⟩⟩
  refine ⟨ancestors.1,width50 V W L hWV hLW ancestors.1,smallU,qsupp,b45,c45,bl46,cl46,
    publicPorts,pl47,ph1,ancestors.2,?_⟩
  intro u4
  obtain ⟨t9,r18,q17,a0,b0,c0⟩ := high46 (Or.inl u4)
  have ul47 : carry U 47=0 := by rw [row_low U 46,u4,ul46]
  have tl47 : carry (T U L) 47=0 := by rw [row_low (T U L) 46,t9,tl46]
  have rl47 : carry (R U L) 47=1 := by rw [row_low (R U L) 46,r18,rl46]
  exact ⟨t9,r18,q17,ul47,tl47,rl47,a0,b0,c0⟩

#print axioms same_u26_one_return40_next46
end P196.Research.SeventeenOneU26OneReturn40Next46
