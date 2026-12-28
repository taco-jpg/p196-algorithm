import SeventeenOneU26OneReturn40Next46
import SeventeenOneOneFutureSupport
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut
namespace P196.Research.SeventeenOneU26OneReturn40Four46
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Next46 P196.Research.SeventeenOneOneFutureSupport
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

private theorem regular_transfer (base a low alpha beta delta p : Nat)
    (hlo : p+1≠base) (hhi : p≠base+10)
    (h : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta := by
  rcases h with h | ⟨_,_,_,_,_,bad⟩ | ⟨_,_,_,_,_,bad⟩
  · exact h
  · exact False.elim (hlo bad)
  · exact False.elim (hhi bad)

private theorem support_exclusions (q : Nat)
    (h : q=1 ∨ q=2 ∨ q=3 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=15 ∨ q=16 ∨ q=17) :
    q≠9 ∧ q≠13 ∧ q≠14 ∧ q≠18 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem incoming_eleven_small (p u b d : Nat)
    (hp : p≤18) (hlo : 3≤p) (hb : b≤1) (hd : d≤1)
    (he : b=(p+d)/10) (hu : u=(p+1)%10+(11+b)%10) (hs : u≤2) :
    p=9 ∧ ((u=1 ∧ b=0 ∧ d=0) ∨ (u=2 ∧ b=1 ∧ d=1)) := by
  have bCases : b=0 ∨ b=1 := by omega
  rcases bCases with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pUpper : p≤9 := by omega
    by_cases small : p≤8
    · rw [Nat.mod_eq_of_lt (show p+1<10 by omega)] at hu
      omega
    · have p9 : p=9 := by omega
      simp only [p9,Nat.reduceAdd,Nat.reduceMod] at hu
      have d0 : d=0 := by omega
      exact ⟨p9,Or.inl ⟨hu,rfl,d0⟩⟩
  · simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    have pLower : 9≤p := by omega
    have rem : (p+1)%10=p-9 := by omega
    rw [rem] at hu
    have p9 : p=9 := by omega
    have u2 : u=2 := by omega
    have d1 : d=1 := by omega
    exact ⟨p9,Or.inr ⟨u2,rfl,d1⟩⟩

private theorem three_rows_scalar (u t r q a b c : Nat)
    (hu : u=1 ∨ u=2) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hrh : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10)
    (mirror : u=1 → a=1)
    (hn9 : q≠9) (hn13 : q≠13) (hn14 : q≠14) (hn18 : q≠18) :
    (u=1 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=1 ∧ b=1 ∧ c=0) ∨
    (u=1 ∧ t=3 ∧ r=7 ∧ q=16 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=2 ∧ t=4 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=0 ∧ c=0) := by
  rcases hu with u1 | u2
  · have a1 := mirror u1
    have t3 : t=3 := by simpa only [u1,a1,Nat.reduceAdd,Nat.reduceMod] using ht
    have rr : r=6+b := by
      rw [t3] at hr
      rw [Nat.mod_eq_of_lt (show 3+b<10 by omega)] at hr
      simp only [Nat.reduceMod] at hr
      omega
    have qe : q=13+2*b+c := by
      rw [Nat.mod_eq_of_lt (show r+1<10 by omega),Nat.mod_eq_of_lt (show r+c<10 by omega)] at hq
      omega
    have b1 : b=1 := by omega
    have r7 : r=7 := by omega
    have cc : c=0 ∨ c=1 := by omega
    rcases cc with c0 | c1
    · exact Or.inl ⟨u1,t3,r7,by omega,a1,b1,c0⟩
    · exact Or.inr (Or.inl ⟨u1,t3,r7,by omega,a1,b1,c1⟩)
  · have tt : t=4+a := by
      rw [u2] at ht
      rw [Nat.mod_eq_of_lt (show 2+a<10 by omega)] at ht
      simp only [Nat.reduceMod] at ht
      omega
    have rr : r=2*t+b := by
      rw [Nat.mod_eq_of_lt (show t<10 by omega),Nat.mod_eq_of_lt (show t+b<10 by omega)] at hr
      omega
    have a0 : a=0 := by omega
    have t4 : t=4 := by omega
    have b0 : b=0 := by
      by_cases h : b=0
      · exact h
      · have b1 : b=1 := by omega
        have r9 : r=9 := by omega
        have c0 : c=0 := by omega
        have q9 : q=9 := by simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using hq
        exact False.elim (hn9 q9)
    have r8 : r=8 := by omega
    have qe : q=17+c := by
      rw [r8] at hq
      rw [Nat.mod_eq_of_lt (show 8+c<10 by omega)] at hq
      simp only [Nat.reduceAdd,Nat.reduceMod] at hq
      omega
    have c0 : c=0 := by omega
    exact Or.inr (Or.inr ⟨u2,t4,r8,by omega,a0,b0,c0⟩)

private theorem lower_three (base p : Nat) (hb : base=6 ∨ base=4)
    (h : base≤p+1) : 3≤p := by omega

private theorem regular_transfer_nine (base a low alpha beta delta : Nat)
    (hb : base=6 ∨ base=4)
    (h : CarryTransfer base a low alpha beta delta 9) :
    a+base=9+9*beta ∧ low=beta :=
  regular_transfer base a low alpha beta delta 9 (by omega) (by omega) h

private theorem width51 (V W L : Nat) (hw : W=V+1) (hl : L=W+1) (hv : 49≤V) :
    51≤L := by omega

theorem same_u26_one_return40_four46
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
    ((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
       carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 46=11 ∧ P 47=9 ∧ carry P 48=1 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧
      ((U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=15 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧ Q U L 47=16 ∧
        carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1 ∧
        carry P (W-47)=0 ∧ carry P (W-48)=0) ∨
       (U 47=2 ∧ T U L 47=4 ∧ R U L 47=8 ∧ Q U L 47=17 ∧
        carry U (L-48)=0 ∧ carry (T U L) (L-48)=0 ∧ carry (R U L) (L-48)=0 ∧
        carry P (W-47)=1 ∧ carry P (W-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47)))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_next46 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4
  have current := previous.2 q4215 q4415
  have prior := previous.1.2 q4215 q4415
  clear previous
  obtain ⟨v48,l50,_,_,_,_,bl46,cl46,pports,pl47,_,anc46,four⟩ := current
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q4517,_,_,_,_,_,_,_⟩ := prior
  obtain ⟨_,_,q4617,ul47,tl47,rl47,uh47,th47,rh47⟩ := four u4
  have p4611 : P 46=11 := by
    rcases pports with ⟨u2,_⟩ | ⟨u3,_⟩ | ⟨_,p11⟩
    · exact False.elim ((by decide : ¬ ((4 : Nat)=2)) (u4.symm.trans u2))
    · exact False.elim ((by decide : ¬ ((4 : Nat)=3)) (u4.symm.trans u3))
    · exact p11
  clear pports four
  have h47V : 47<V := by omega
  have h46L : 46<L := by omega
  have h47W : 47<W := by omega
  have h48W : 48<W := by omega
  have h47L : 47<L := by omega
  have p0 : P 0=10 := by
    have he := folded_emission_overflow A V 0 (by omega) hGrowA
    have al0 : carry A 0=0 := rfl
    rw [hAP 0 (by omega),hA0,al0,Nat.sub_zero] at he
    simpa [extended,hGrowA] using he
  have aBound := hA.2.2.1 47 h47V
  have aBit := row_bit A V (V-47) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-48) hA (Nat.sub_le _ _)
  have aBack : carry A (V-47)=(A 47+carry A (V-48))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 47 hA h47V
  have transfers :
      (P 40=2 ∧ CarryTransfer 6 (A 47) (carry A 48) (carry A (V-46))
        (carry A (V-47)) (carry A (V-48)) (P 47)) ∨
      (P 40=11 ∧ CarryTransfer 4 (A 47) (carry A 48) (carry A (V-46))
        (carry A (V-47)) (carry A (V-48)) (P 47)) := by
    rcases anc46 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · have a6 : A 46=6+9*carry A (V-46) := by omega
      exact Or.inl ⟨p2,same_matched_ancestor_transfer A P V 46 6 hA h47V hGrowA hAP (by decide) ⟨a6,matched⟩⟩
    · have a4 : A 46=4+9*carry A (V-46) := by omega
      exact Or.inr ⟨p11,same_matched_ancestor_transfer A P V 46 4 hA h47V hGrowA hAP (by decide) ⟨a4,matched⟩⟩
  have pLower : 3≤P 47 := by
    rcases transfers with ⟨_,tr⟩ | ⟨_,tr⟩
    · exact lower_three 6 _ (Or.inl rfl) (transfer_bounds 6 _ _ _ _ _ _ aBound aBit dBit aBack tr).1
    · exact lower_three 4 _ (Or.inr rfl) (transfer_bounds 4 _ _ _ _ _ _ aBound aBit dBit aBack tr).1
  have eu : (U 47+carry U (L-48))/10=0 := by
    simpa only [Nat.reduceAdd,uh47] using (row_high U L 47 hU h47L).symm
  have et : (T U L 47+carry (T U L) (L-48))/10=0 := by
    simpa only [Nat.reduceAdd,th47] using (row_high (T U L) L 47 hT h47L).symm
  have er : (R U L 47+carry (R U L) (L-48))/10=0 := by
    simpa only [Nat.reduceAdd,rh47] using (row_high (R U L) L 47 hR h47L).symm
  have ht : T U L 47=U 47%10+(U 47+carry U (L-48))%10 := by
    simpa only [T,ul47,Nat.add_zero,Nat.reduceAdd] using row_ng U L 47 hU h47L hcU
  have hr : R U L 47=T U L 47%10+(T U L 47+carry (T U L) (L-48))%10 := by
    simpa only [R,tl47,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 47 hT h47L hcT
  have upper := (zero_reflected_bound _ _ _ _ _ _ 0 (by decide) eu et er ht hr).1
  have phBit := row_bit P W (W-47) hP (Nat.sub_le _ _)
  have pnBit := row_bit P W (W-48) hP (Nat.sub_le _ _)
  have pe : carry P (W-47)=(P 47+carry P (W-48))/10 := by
    simpa only [Nat.reduceAdd] using row_high P W 47 hP h47W
  have ep : U 47=(P 47+1)%10+(11+carry P (W-47))%10 := by
    have e := row_grow P W 46 hP h47W hGrowP
    rw [hPU 47 (Nat.lt_trans h47W (Nat.lt_succ_self W)),p4611,pl47] at e
    simpa only [Nat.reduceAdd] using e
  obtain ⟨p479,ports⟩ := incoming_eleven_small _ _ _ _ (hP.2.2.1 47 h47W) pLower phBit pnBit pe ep upper
  have ucases : U 47=1 ∨ U 47=2 := by
    rcases ports with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have pl48 : carry P 48=1 := by rw [row_low P 47,p479,pl47]
  have backsOne : U 47=1 → carry P (W-47)=0 ∧ carry P (W-48)=0 := by
    intro u1
    rcases ports with ⟨_,b0,d0⟩ | ⟨u2,_,_⟩
    · exact ⟨b0,d0⟩
    · exact False.elim ((by decide : ¬ ((1 : Nat)=2)) (u1.symm.trans u2))
  have backsTwo : U 47=2 → carry P (W-47)=1 ∧ carry P (W-48)=1 := by
    intro u2
    rcases ports with ⟨u1,_,_⟩ | ⟨_,b1,d1⟩
    · exact False.elim ((by decide : ¬ ((2 : Nat)=1)) (u2.symm.trans u1))
    · exact ⟨b1,d1⟩
  have mirror : U 47=1 → carry U (L-48)=1 := by
    intro u1
    exact P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut.growing_nine_mirror_boundary_forces_high_output_cut
      P U W L 48 hP hU hGrowP hLW.symm
      (fun i hi => hPU i (by simpa only [hLW] using hi)) (by decide) (Nat.le_of_lt h48W)
      (fun h => (by decide : (10 : Nat)≠9) (p0.symm.trans h)) p479 pl48 (backsOne u1).2
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  have ql46 : carry (Q U L) 46=1 := by
    have bit := row_bit (Q U L) L 45 hQ (by omega)
    rw [row_low (Q U L) 45,q4517]
    omega
  have qh46 : carry (Q U L) (L-46)=1 := by
    have e := row_high (Q U L) L 46 hQ h46L
    have bit := row_bit (Q U L) L (L-47) hQ (Nat.sub_le _ _)
    simp only [Nat.reduceAdd,q4617] at e
    omega
  have b46 : B 46=16 := by
    simpa only [B,q4517,q4617,ql46,qh46,Nat.reduceAdd,Nat.reduceMod] using
      row_grow (Q U L) L 45 hQ h46L hcQ
  have bl47 : carry B 47=1 := by rw [row_low B 46,b46,bl46]
  have c46 : C 46=13 ∨ C 46=14 := by
    have e := row_ng B (L+1) 46 hB (by omega) hcB
    change C 46=(B 46+carry B 46)%10+(B 46+carry B ((L+1)-47))%10 at e
    rw [b46,bl46] at e
    have bit := row_bit B (L+1) ((L+1)-47) hB (Nat.sub_le _ _)
    have cases : carry B ((L+1)-47)=0 ∨ carry B ((L+1)-47)=1 := by omega
    rcases cases with b0 | b1
    · exact Or.inl (by simpa only [b0,Nat.reduceAdd,Nat.reduceMod] using e)
    · exact Or.inr (by simpa only [b1,Nat.reduceAdd,Nat.reduceMod] using e)
  have cl47 : carry C 47=1 := by
    rcases c46 with c13 | c14
    · rw [row_low C 46,c13,cl46]
    · rw [row_low C 46,c14,cl46]
  clear c46
  have qsupp := future_seventeen_one_one_next_support (Q U L) L 46 hQ hB hcQ hcB hcC
    hsmall h47L q4617 bl47 cl47
  simp only [Nat.reduceAdd] at qsupp
  have qnot := support_exclusions _ qsupp
  clear qsupp
  have eq : Q U L 47=(R U L 47+1)%10+(R U L 47+carry (R U L) (L-48))%10 := by
    simpa only [Q,rl47,Nat.reduceAdd] using row_ng (R U L) L 47 hR h47L hcR
  have rows := three_rows_scalar _ _ _ _ _ _ _ ucases
    (row_bit U L (L-48) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-48) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-48) hR (Nat.sub_le _ _)) er ht hr eq mirror
    qnot.1 qnot.2.1 qnot.2.2.1 qnot.2.2.2
  have ancestors : 49≤V ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))) := by
    clear rows
    rcases transfers with ⟨p2,tr⟩ | ⟨p11,tr⟩
    · rw [p479] at tr
      obtain ⟨balance,matched⟩ := regular_transfer_nine 6 _ _ _ _ _ (Or.inl rfl) tr
      have room := matched_successor_interior A V 47 h47V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inl ⟨p2,by omega,matched⟩⟩
    · rw [p479] at tr
      obtain ⟨balance,matched⟩ := regular_transfer_nine 4 _ _ _ _ _ (Or.inr rfl) tr
      have room := matched_successor_interior A V 47 h47V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inr ⟨p11,by omega,matched⟩⟩
  have lows : carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 := by
    rcases rows with h | h | h <;>
      exact ⟨by rw [row_low U 47,h.1,ul47],
        by rw [row_low (T U L) 47,h.2.1,tl47],
        by rw [row_low (R U L) 47,h.2.2.1,rl47]⟩
  refine ⟨ancestors.1,width51 V W L hWV hLW ancestors.1,p4611,p479,pl48,
    lows.1,lows.2.1,lows.2.2,?_,ancestors.2⟩
  rcases rows with ⟨u1,t3,r7,q15,a1,b1,c0⟩ | ⟨u1,t3,r7,q16,a1,b1,c1⟩ | ⟨u2,t4,r8,q17,a0,b0,c0⟩
  · exact Or.inl ⟨u1,t3,r7,q15,a1,b1,c0,(backsOne u1).1,(backsOne u1).2⟩
  · exact Or.inr (Or.inl ⟨u1,t3,r7,q16,a1,b1,c1,(backsOne u1).1,(backsOne u1).2⟩)
  · exact Or.inr (Or.inr ⟨u2,t4,r8,q17,a0,b0,c0,(backsTwo u2).1,(backsTwo u2).2⟩)

#print axioms same_u26_one_return40_four46
end P196.Research.SeventeenOneU26OneReturn40Four46
