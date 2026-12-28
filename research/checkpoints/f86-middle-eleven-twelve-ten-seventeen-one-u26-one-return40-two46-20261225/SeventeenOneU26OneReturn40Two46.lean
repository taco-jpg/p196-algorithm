import SeventeenOneU26OneReturn40Four46
namespace P196.Research.SeventeenOneU26OneReturn40Two46
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts P196.Research.SeventeenOneU26OneReturn40Four46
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

private theorem two46_width (V W L : Nat) (hv : 48≤V) (hw : W=V+1) (hl : L=W+1) :
    47<V ∧ 46<W ∧ 47<W ∧ 46<L ∧ 47<L := by omega

private theorem support_not_four (q : Nat)
    (h : q=1 ∨ q=2 ∨ q=3 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=15 ∨ q=16 ∨ q=17) :
    q≠4 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem nine_high_next (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega

private theorem incoming_nine_ports (p u d : Nat) (hp : p≤14) (hd : d≤1)
    (he : 1=(p+d)/10) (hu : u=(p+1)%10) :
    9≤p ∧ p=u+9 ∧ u≤5 ∧ (p+1)/10=1 := by omega

private theorem zero_cut_of_five (u d : Nat) (hu : u≤5) (hd : d≤1) :
    (u+d)/10=0 := by omega

private theorem two_rows_scalar (t r q b c : Nat) (hb : b≤1) (hc : c≤1)
    (ht : t=5) (hr : r=t%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10) (hn4 : q≠4) :
    (t=5 ∧ r=10 ∧ q=1 ∧ b=0 ∧ c=0) ∨
    (t=5 ∧ r=10 ∧ q=2 ∧ b=0 ∧ c=1) ∨
    (t=5 ∧ r=11 ∧ q=3 ∧ b=1 ∧ c=0) := by
  subst t
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hr <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hq <;> omega

theorem same_u26_one_return40_two46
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
    (((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=2 →
      48≤V ∧ 50≤L ∧ P 46=9 ∧ carry P (W-47)=1 ∧
      9≤P 47 ∧ P 47≤14 ∧ P 47=U 47+9 ∧ U 47≤5 ∧ carry P 48=1 ∧
      carry U 47=0 ∧ carry (T U L) 47=0 ∧ carry (R U L) 47=1 ∧
      ((U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=1 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=0) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=10 ∧ Q U L 46=2 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=0 ∧ carry (R U L) (L-47)=1) ∨
       (U 46=2 ∧ T U L 46=5 ∧ R U L 46=11 ∧ Q U L 46=3 ∧
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=1 ∧ carry (R U L) (L-47)=0))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_four46 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415 u2
  have current := previous.1.2 q4215 q4415
  have prior := previous.1.1.2 q4215 q4415
  clear previous
  obtain ⟨v48,l50,_,qsupp,_,_,_,_,pports,pl47,ph46,anc46,_⟩ := current
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ul46,tl46,rl46,_,_,_,_⟩ := prior
  have qnot4 := support_not_four _ qsupp
  clear qsupp
  have p469 : P 46=9 := by
    rcases pports with ⟨_,p9⟩ | ⟨u3,_⟩ | ⟨u4,_⟩
    · exact p9
    · exact False.elim ((by decide : ¬ ((2 : Nat)=3)) (u2.symm.trans u3))
    · exact False.elim ((by decide : ¬ ((2 : Nat)=4)) (u2.symm.trans u4))
  clear pports
  obtain ⟨h47V,h46W,h47W,h46L,h47L⟩ := two46_width V W L v48 hWV hLW
  have phBit := row_bit P W (W-47) hP (Nat.sub_le _ _)
  have pe46 : 1=(9+carry P (W-47))/10 := by
    simpa only [ph46,p469,Nat.reduceAdd] using row_high P W 46 hP h46W
  have ph47 := nine_high_next _ phBit pe46
  have aBound := hA.2.2.1 47 h47V
  have aBit := row_bit A V (V-47) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-48) hA (Nat.sub_le _ _)
  have aBack : carry A (V-47)=(A 47+carry A (V-48))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 47 hA h47V
  have pUpper : P 47≤14 := by
    rcases anc46 with ⟨_,balance,matched⟩ | ⟨_,balance,matched⟩
    · have a4 : A 46=4+9*carry A (V-46) := by omega
      have tr := same_matched_ancestor_transfer A P V 46 4 hA h47V hGrowA hAP (by decide) ⟨a4,matched⟩
      exact (transfer_bounds 4 _ _ _ _ _ _ aBound aBit dBit aBack tr).2
    · have a2 : A 46=2+9*carry A (V-46) := by omega
      have tr := same_matched_ancestor_transfer A P V 46 2 hA h47V hGrowA hAP (by decide) ⟨a2,matched⟩
      exact Nat.le_trans (transfer_bounds 2 _ _ _ _ _ _ aBound aBit dBit aBack tr).2 (by decide)
  clear anc46
  have pnBit := row_bit P W (W-48) hP (Nat.sub_le _ _)
  have pe47 : 1=(P 47+carry P (W-48))/10 := by
    simpa only [ph47,Nat.reduceAdd] using row_high P W 47 hP h47W
  have ep : U 47=(P 47+1)%10 := by
    have e := row_grow P W 46 hP h47W hGrowP
    rw [hPU 47 (Nat.lt_trans h47W (Nat.lt_succ_self W)),p469,pl47,ph47] at e
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e
  obtain ⟨pLower,pLink,uUpper,pl48eq⟩ := incoming_nine_ports _ _ _ pUpper pnBit pe47 ep
  have pl48 : carry P 48=1 := by rw [row_low P 47,pl47]; exact pl48eq
  have uh47 : carry U (L-47)=0 := by
    have e := row_high U L 47 hU h47L
    simpa only [Nat.reduceAdd,zero_cut_of_five _ _ uUpper (row_bit U L (L-48) hU (Nat.sub_le _ _))] using e
  have t465 : T U L 46=5 := by
    simpa only [T,u2,ul46,uh47,Nat.reduceAdd,Nat.reduceMod] using row_ng U L 46 hU h46L hcU
  have hr : R U L 46=T U L 46%10+(T U L 46+carry (T U L) (L-47))%10 := by
    simpa only [R,tl46,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 46 hT h46L hcT
  have hq46 : Q U L 46=(R U L 46+1)%10+(R U L 46+carry (R U L) (L-47))%10 := by
    simpa only [Q,rl46,Nat.reduceAdd] using row_ng (R U L) L 46 hR h46L hcR
  have rows := two_rows_scalar _ _ _ _ _
    (row_bit (T U L) L (L-47) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-47) hR (Nat.sub_le _ _)) t465 hr hq46 qnot4
  have ul47 : carry U 47=0 := by rw [row_low U 46,u2,ul46]
  have tl47 : carry (T U L) 47=0 := by rw [row_low (T U L) 46,t465,tl46]
  have rl47 : carry (R U L) 47=1 := by
    rcases rows with h | h | h <;> rw [row_low (R U L) 46,h.2.1,rl46]
  refine ⟨v48,l50,p469,ph47,pLower,pUpper,pLink,uUpper,pl48,ul47,tl47,rl47,?_⟩
  rcases rows with ⟨t5,r10,q1,b0,c0⟩ | ⟨t5,r10,q2,b0,c1⟩ | ⟨t5,r11,q3,b1,c0⟩
  · exact Or.inl ⟨u2,t5,r10,q1,uh47,b0,c0⟩
  · exact Or.inr (Or.inl ⟨u2,t5,r10,q2,uh47,b0,c1⟩)
  · exact Or.inr (Or.inr ⟨u2,t5,r11,q3,uh47,b1,c0⟩)

#print axioms same_u26_one_return40_two46
end P196.Research.SeventeenOneU26OneReturn40Two46
