import SeventeenOneU26OneReturn40FourFifteen48
import ThreeTwelveFutureFrame
namespace P196.Research.SeventeenOneU26OneReturn40SevenRows49
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40FourFifteen48 P196.Research.ThreeTwelveFutureFrame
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

private theorem widths49 (V W L : Nat) (hv : 50≤V) (hw : W=V+1) (hl : L=W+1) :
    49<V ∧ 49<W ∧ 49<L := by omega

private theorem four_rows (u t r q a b c : Nat)
    (ht : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) := by
  have r10 : 10≤r := by
    by_cases rr : r<10
    · have r9 : r=9 := by omega
      have c1 : c=1 := by omega
      simp only [r9,c1,Nat.reduceAdd,Nat.reduceMod] at eq
      omega
    · omega
  have rm : r%10=r-10 := by omega
  have rcm : (r+c)%10=r+c-10 := by omega
  rw [rm,rcm] at eq
  have t10 : 10≤t := by
    by_cases tt : t<10
    · have t9 : t=9 := by omega
      have b1 : b=1 := by omega
      simp only [t9,b1,Nat.reduceAdd,Nat.reduceMod] at er
      omega
    · omega
  have tm : (t+1)%10=t-9 := by omega
  have tbm : (t+b)%10=t+b-10 := by omega
  rw [tm,tbm] at er
  have u8 : u≤8 := by
    by_cases uu : u≤8
    · exact uu
    · have u9 : u=9 := by omega
      have a0 : a=0 := by omega
      simp only [u9,a0,Nat.reduceAdd,Nat.reduceMod] at et
      omega
  have um : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  have uam : (u+a)%10=u+a := Nat.mod_eq_of_lt (by omega)
  rw [um,uam] at et
  rcases qs with q1 | q6 | q10 | q15 <;> omega

private theorem three_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) := by
  have rm : r%10=r := Nat.mod_eq_of_lt (by omega)
  have rcm : (r+c)%10=r+c := Nat.mod_eq_of_lt (by omega)
  rw [rm,rcm] at eq
  have t8 : t≤8 := by
    by_cases tt : t≤8
    · exact tt
    · have t9 : t=9 := by omega
      have b0 : b=0 := by omega
      simp only [t9,b0,Nat.reduceAdd,Nat.reduceMod] at er
      omega
  have tm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have tbm : (t+b)%10=t+b := Nat.mod_eq_of_lt (by omega)
  rw [tm,tbm] at er
  have u10 : 10≤u := by
    by_cases uu : u<10
    · have u9 : u=9 := by omega
      have a1 : a=1 := by omega
      simp only [u9,a1,Nat.reduceAdd,Nat.reduceMod] at et
      omega
    · omega
  have um : (u+1)%10=u-9 := by omega
  have uam : (u+a)%10=u+a-10 := by omega
  rw [um,uam] at et
  rcases qs with q1 | q6 | q10 | q15 <;> omega

private theorem incoming_cases (p prev u k d : Nat)
    (hp : p≤13) (hprev : prev=5 ∨ prev=6) (hu : u≤11)
    (hd : d≤1) (ek : k=(p+d)/10) (eu : u=p%10+prev+k) :
    (p≤8 ∧ k=0 ∧ u=p+prev) ∨ (10≤p ∧ k=1 ∧ u+10=p+prev+1) := by
  have pcs : p≤8 ∨ p=9 ∨ 10≤p := by omega
  rcases pcs with p8 | p9 | p10
  · have pm : p%10=p := Nat.mod_eq_of_lt (by omega)
    have k0 : k=0 := by omega
    rw [pm,k0] at eu
    exact Or.inl ⟨p8,k0,by omega⟩
  · simp only [p9,Nat.reduceMod] at eu
    omega
  · have pm : p%10=p-10 := by omega
    have k1 : k=1 := by omega
    rw [pm,k1] at eu
    exact Or.inr ⟨p10,k1,by omega⟩

theorem same_u26_one_return40_sevenrows49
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
    (((((((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
        carry U (L-47)=0 ∧ carry (T U L) (L-47)=1 ∧ carry (R U L) (L-47)=0)))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 → U 47=2 →
      50≤V ∧ 52≤L ∧ P 47=9 ∧ P 48=U 48+9 ∧ carry P 49=1 ∧
      carry U 49=0 ∧ carry (T U L) 49=0 ∧ carry (R U L) 49=0 ∧
      ((U 48=0 ∧ T U L 48=0 ∧ R U L 48=0 ∧ Q U L 48=1 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=2 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=0 ∧ R U L 48=1 ∧ Q U L 48=3 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=0 ∧ T U L 48=1 ∧ R U L 48=3 ∧ Q U L 48=7 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=4 ∧ Q U L 48=8 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=10 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=2 ∧ R U L 48=5 ∧ Q U L 48=11 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=6 ∧ Q U L 48=12 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=1 ∧ T U L 48=3 ∧ R U L 48=7 ∧ Q U L 48=15 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=16 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0) ∨
       (U 48=2 ∧ T U L 48=4 ∧ R U L 48=8 ∧ Q U L 48=17 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=1)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      49≤V ∧ 51≤L ∧ P 47=9 ∧ U 47=1 ∧ T U L 47=3 ∧ R U L 47=7 ∧
      carry P 48=1 ∧ carry P (W-47)=0 ∧ carry P (W-48)=0 ∧
      carry U 48=0 ∧ carry (T U L) 48=0 ∧ carry (R U L) 48=0 ∧ 9≤U 48 ∧
      ((Q U L 47=15 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0) ∨
       (Q U L 47=16 ∧ carry U (L-48)=1 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=1)) ∧
      ((P 40=2 ∧ A 47=3+9*carry A (V-47) ∧ carry A 48=carry A (V-47)) ∨
       (P 40=11 ∧ A 47=5+9*carry A (V-47) ∧ carry A 48=carry A (V-47))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      50≤V ∧ 52≤L ∧ Q U L 47=15 ∧ carry P 49=0 ∧
      carry U 49=1 ∧ carry (T U L) 49=1 ∧ carry (R U L) 49=0 ∧
      nextColumns (Q U L) L 48=9 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 48=9 ∧
      carry (nextColumns (Q U L) L) 49=1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 49=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-49)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-49)=0 ∧
      ((U 48=15 ∧ T U L 48=10 ∧ R U L 48=1 ∧ Q U L 48=3 ∧ P 48=5 ∧
        carry U (L-49)=0 ∧ carry (T U L) (L-49)=1 ∧ carry (R U L) (L-49)=1) ∨
       (U 48=16 ∧ T U L 48=13 ∧ R U L 48=6 ∧ Q U L 48=12 ∧ P 48=6 ∧
        carry U (L-49)=1 ∧ carry (T U L) (L-49)=0 ∧ carry (R U L) (L-49)=0)) ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))))) ∧
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      P 49≤13 ∧
      nextColumns (nextColumns (Q U L) L) (L+1) 49=9 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 50=1 ∧
      carry (nextColumns (Q U L) L) ((L+1)-50)=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-50)=0 ∧
      ((Q U L 49=1 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=6 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1) ∨
       (Q U L 49=10 ∧ nextColumns (Q U L) L 49=4 ∧ carry (nextColumns (Q U L) L) 50=0) ∨
       (Q U L 49=15 ∧ nextColumns (Q U L) L 49=9 ∧ carry (nextColumns (Q U L) L) 50=1)) ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=6 ∧ T U L 49=14 ∧ R U L 49=10 ∧ Q U L 49=1 ∧ (P 49=1 ∨ P 49=10) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=1 ∧ carry (R U L) (L-50)=1) ∨
         (U 49=7 ∧ T U L 49=16 ∧ R U L 49=13 ∧ Q U L 49=6 ∧ (P 49=2 ∨ P 49=11) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))) ∧
      (∃ base, base≤3 ∧ A 48=base+9*carry A (V-48) ∧ carry A 49=carry A (V-48) ∧
        P 49≤base+10 ∧ ((A 49+base=P 49+9*carry A (V-49) ∧ carry A 50=carry A (V-49)) ∨
         (A 49=9 ∧ carry A (V-48)=1 ∧ carry A (V-49)=0 ∧ carry A (V-50)=0 ∧ carry A 50=1 ∧ P 49+1=base) ∨
         (A 49=9 ∧ carry A (V-48)=0 ∧ carry A (V-49)=1 ∧ carry A (V-50)=1 ∧ carry A 50=0 ∧ P 49=base+10)))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_four_fifteen48 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4
  have current := previous.2 q4215 q4415 u4
  clear previous
  obtain ⟨v50,_l52,_q4715,pl49,ul49,tl49,rl49,_b48,_c48,bl49,cl49,bh49,ch49,rows48,anc48⟩ := current
  obtain ⟨h49V,h49W,h49L⟩ := widths49 V W L v50 hWV hLW
  have qi : Q U L 48=3 ∨ Q U L 48=12 := by
    rcases rows48 with h | h
    · exact Or.inl h.2.2.2.1
    · exact Or.inr h.2.2.2.1
  have future := future_three_twelve_next_frame (Q U L) L 48 hQ hB hcQ hcB hcC hsmall
    h49L qi bl49 cl49 bh49 ch49
  simp only [Nat.reduceAdd] at future
  obtain ⟨c499,cl50,bh50,ch50,qfuture⟩ := future
  have qs : Q U L 49=1 ∨ Q U L 49=6 ∨ Q U L 49=10 ∨ Q U L 49=15 := by
    rcases qfuture with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have abase : ∃ base, base≤3 ∧ Matched A V 48 base := by
    rcases rows48 with ⟨_,_,_,_,p5,_,_,_⟩ | ⟨_,_,_,_,p6,_,_,_⟩
    · rcases anc48 with ⟨_,balance,matched⟩ | ⟨_,balance,matched⟩
      · exact ⟨2,by decide,⟨by omega,matched⟩⟩
      · exact ⟨0,by decide,⟨by omega,matched⟩⟩
    · rcases anc48 with ⟨_,balance,matched⟩ | ⟨_,balance,matched⟩
      · exact ⟨3,by decide,⟨by omega,matched⟩⟩
      · exact ⟨1,by decide,⟨by omega,matched⟩⟩
  obtain ⟨base,base3,matched48⟩ := abase
  have transfer := same_matched_ancestor_transfer A P V 48 base hA h49V hGrowA hAP (by omega) matched48
  simp only [Nat.reduceAdd] at transfer
  have aBack := row_high A V 49 hA h49V
  simp only [Nat.reduceAdd] at aBack
  have bounds := transfer_bounds base (P 49) (A 49) (carry A 50) (carry A (V-48))
    (carry A (V-49)) (carry A (V-50)) (hA.2.2.1 49 h49V)
    (row_bit A V (V-49) hA (Nat.sub_le _ _)) (row_bit A V (V-50) hA (Nat.sub_le _ _)) aBack transfer
  have p13 : P 49≤13 := by omega
  have et : T U L 49=(U 49+1)%10+(U 49+carry U (L-50))%10 := by
    simpa only [T,ul49,Nat.reduceAdd] using row_ng U L 49 hU h49L hcU
  have er : R U L 49=(T U L 49+1)%10+(T U L 49+carry (T U L) (L-50))%10 := by
    simpa only [R,tl49,Nat.reduceAdd] using row_ng (T U L) L 49 hT h49L hcT
  have eq : Q U L 49=R U L 49%10+(R U L 49+carry (R U L) (L-50))%10 := by
    simpa only [Q,rl49,Nat.reduceAdd,Nat.add_zero] using row_ng (R U L) L 49 hR h49L hcR
  have eu : carry U (L-49)=(U 49+carry U (L-50))/10 := by simpa only [Nat.reduceAdd] using row_high U L 49 hU h49L
  have eth : carry (T U L) (L-49)=(T U L 49+carry (T U L) (L-50))/10 := by simpa only [Nat.reduceAdd] using row_high (T U L) L 49 hT h49L
  have erh : carry (R U L) (L-49)=(R U L 49+carry (R U L) (L-50))/10 := by simpa only [Nat.reduceAdd] using row_high (R U L) L 49 hR h49L
  have ab := row_bit U L (L-50) hU (Nat.sub_le _ _)
  have bb := row_bit (T U L) L (L-50) hT (Nat.sub_le _ _)
  have cb := row_bit (R U L) L (L-50) hR (Nat.sub_le _ _)
  have pk := row_bit P W (W-49) hP (Nat.sub_le _ _)
  have pd := row_bit P W (W-50) hP (Nat.sub_le _ _)
  have epk : carry P (W-49)=(P 49+carry P (W-50))/10 := by simpa only [Nat.reduceAdd] using row_high P W 49 hP h49W
  have ep := row_grow P W 48 hP h49W hGrowP
  rw [hPU 49 (Nat.lt_trans h49W (Nat.lt_succ_self W)),pl49] at ep
  simp only [Nat.reduceAdd,Nat.add_zero] at ep
  refine ⟨p13,c499,cl50,bh50,ch50,qfuture,?_,base,base3,matched48.1,matched48.2,bounds.2,transfer⟩
  clear transfer matched48 bounds aBack anc48 qfuture
  rcases rows48 with ⟨_,_,_,q3,p5,a0,b1,c1⟩ | ⟨_,_,_,q12,p6,a1,b0,c0⟩
  · rw [a0] at eu
    rw [b1] at eth
    rw [c1] at erh
    have rows := four_rows _ _ _ _ _ _ _ (hT.2.2.1 49 h49L) ab bb cb eu.symm eth.symm erh.symm et er eq qs
    have ep5 : U 49=P 49%10+5+carry P (W-49) := by
      rw [p5,Nat.mod_eq_of_lt (by omega : 5+carry P (W-49)<10)] at ep
      omega
    have ub : U 49≤11 := by
      rcases rows with h | h | h | h <;> omega
    have pc := incoming_cases _ _ _ _ _ p13 (Or.inl rfl) ub pd epk ep5
    refine Or.inl ⟨q3,?_,?_,?_,?_⟩
    · rcases rows with h | h | h | h <;> rw [row_low U 49,h.1,ul49]
    · rcases rows with h | h | h | h <;> rw [row_low (T U L) 49,h.2.1,tl49]
    · rcases rows with h | h | h | h <;> rw [row_low (R U L) 49,h.2.2.1,rl49]
    · rcases rows with ⟨u,t,r,q,a,b,c⟩ | ⟨u,t,r,q,a,b,c⟩ | ⟨u,t,r,q,a,b,c⟩ | ⟨u,t,r,q,a,b,c⟩
      · exact Or.inl ⟨u,t,r,q,by omega,a,b,c⟩
      · exact Or.inr (Or.inl ⟨u,t,r,q,by omega,a,b,c⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u,t,r,q,by omega,a,b,c⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u,t,r,q,by omega,a,b,c⟩))
  · rw [a1] at eu
    rw [b0] at eth
    rw [c0] at erh
    have rows := three_rows _ _ _ _ _ _ _ (hU.2.2.1 49 h49L) ab bb cb eu.symm eth.symm erh.symm et er eq qs
    have ep6 : U 49=P 49%10+6+carry P (W-49) := by
      rw [p6,Nat.mod_eq_of_lt (by omega : 6+carry P (W-49)<10)] at ep
      omega
    have ub : U 49≤11 := by
      rcases rows with h | h | h <;> omega
    have pc := incoming_cases _ _ _ _ _ p13 (Or.inr rfl) ub pd epk ep6
    refine Or.inr ⟨q12,?_,?_,?_,?_⟩
    · rcases rows with h | h | h <;> rw [row_low U 49,h.1,ul49]
    · rcases rows with h | h | h <;> rw [row_low (T U L) 49,h.2.1,tl49]
    · rcases rows with h | h | h <;> rw [row_low (R U L) 49,h.2.2.1,rl49]
    · rcases rows with ⟨u,t,r,q,a,b,c⟩ | ⟨u,t,r,q,a,b,c⟩ | ⟨u,t,r,q,a,b,c⟩
      · exact Or.inl ⟨u,t,r,q,by omega,a,b,c⟩
      · exact Or.inr (Or.inl ⟨u,t,r,q,by omega,a,b,c⟩)
      · exact Or.inr (Or.inr ⟨u,t,r,q,by omega,a,b,c⟩)

#print axioms same_u26_one_return40_sevenrows49
end P196.Research.SeventeenOneU26OneReturn40SevenRows49
