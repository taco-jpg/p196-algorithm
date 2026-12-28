import SeventeenOneU26OneReturn40FourNotTwo47
import DoubleSeventeenFutureFrame
namespace P196.Research.SeventeenOneU26OneReturn40FourFifteen48
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40FourNotTwo47 P196.Research.DoubleSeventeenFutureFrame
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

private theorem regular_transfer (base a low alpha beta delta p : Nat)
    (hlo : p+1≠base) (hhi : p≠base+10)
    (h : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta := by
  rcases h with h | ⟨_,_,_,_,_,bad⟩ | ⟨_,_,_,_,_,bad⟩
  · exact h
  · exact False.elim (hlo bad)
  · exact False.elim (hhi bad)

private theorem widths (V W L : Nat) (hv : 49≤V) (hw : W=V+1) (hl : L=W+1) :
    48<V ∧ 48<W ∧ 48<L ∧ 47<L := by omega

private theorem width52 (V W L : Nat) (hv : 50≤V) (hw : W=V+1) (hl : L=W+1) : 52≤L := by omega

private theorem future_fifteen_ports (q k d x z b c : Nat)
    (hq : q≤18) (hk : k≤1) (hd : d≤1)
    (ek : k=(q+d)/10) (ex : x=(q+1)%10+(15+k)%10)
    (hx : (x+b)/10=0) (ez : z=(x+1)%10+(x+b)%10) (hz : (z+c)/10=0) :
    (q=3 ∨ q=12) ∧ x=9 ∧ z=9 ∧ b=0 ∧ c=0 := by
  have kcases : k=0 ∨ k=1 := by omega
  have xlo : 5≤x := by
    rcases kcases with k0 | k1
    · simp only [k0,Nat.reduceAdd,Nat.reduceMod] at ex
      omega
    · simp only [k1,Nat.reduceAdd,Nat.reduceMod] at ex
      omega
  have xhi : x≤9 := by omega
  have x9 : x=9 := by
    by_cases h8 : x≤8
    · have sx : x+b<10 := by omega
      have sp : x+1<10 := by omega
      rw [Nat.mod_eq_of_lt sp,Nat.mod_eq_of_lt sx] at ez
      omega
    · omega
  have b0 : b=0 := by omega
  have z9 : z=9 := by simpa only [x9,b0,Nat.reduceAdd,Nat.reduceMod] using ez
  have c0 : c=0 := by omega
  have qs : q=3 ∨ q=12 := by
    rcases kcases with k0 | k1
    · simp only [k0,x9,Nat.reduceAdd,Nat.reduceMod] at ex
      omega
    · simp only [k1,x9,Nat.reduceAdd,Nat.reduceMod] at ex
      omega
  exact ⟨qs,x9,z9,b0,c0⟩

private theorem r_ports (r q c : Nat) (hc : c≤1) (hrh : (r+c)/10=0)
    (eq : q=r%10+(r+c)%10) (qs : q=3 ∨ q=12) :
    (r=1 ∧ q=3 ∧ c=1) ∨ (r=6 ∧ q=12 ∧ c=0) := by
  have sr : r<10 := by omega
  have sc : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt sr,Nat.mod_eq_of_lt sc] at eq
  omega

private theorem t_ports (t r b : Nat) (ht : t≤18) (hb : b≤1)
    (hth : (t+b)/10=1) (er : r=t%10+(t+b)%10) (rs : r=1 ∨ r=6) :
    (r=1 ∧ t=10 ∧ b=1) ∨ (r=6 ∧ t=13 ∧ b=0) := by
  have t10 : 10≤t := by
    by_cases tt : t<10
    · have t9 : t=9 := by omega
      have b1 : b=1 := by omega
      simp only [t9,b1,Nat.reduceAdd,Nat.reduceMod] at er
      omega
    · omega
  have tm : t%10=t-10 := by omega
  have tbm : (t+b)%10=t+b-10 := by omega
  rw [tm,tbm] at er
  omega

private theorem two_large_rows (u t r q a b c : Nat)
    (ul : 9≤u) (uu : u≤18) (tu : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hth : (t+b)/10=1) (hrh : (r+c)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=t%10+(t+b)%10) (eq : q=r%10+(r+c)%10)
    (qs : q=3 ∨ q=12) :
    (u=15 ∧ t=10 ∧ r=1 ∧ q=3 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=16 ∧ t=13 ∧ r=6 ∧ q=12 ∧ a=1 ∧ b=0 ∧ c=0) := by
  have rp := r_ports r q c hc hrh eq qs
  have rs : r=1 ∨ r=6 := by
    rcases rp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have tp := t_ports t r b tu hb hth er rs
  have u10 : 10≤u := by
    by_cases u9 : u=9
    · have ac : a=0 ∨ a=1 := by omega
      rcases ac with a0 | a1
      · simp only [u9,a0,Nat.reduceAdd,Nat.reduceMod] at et
        omega
      · simp only [u9,a1,Nat.reduceAdd,Nat.reduceMod] at et
        omega
    · omega
  have um : u%10=u-10 := by omega
  have uam : (u+a)%10=u+a-10 := by omega
  rw [um,uam] at et
  omega

private theorem incoming_fifteen_sixteen (p u d : Nat)
    (he : (p+d)/10=0) (eu : u=(p+1)%10+9) (hu : u=15 ∨ u=16) :
    (u=15 ∧ p=5) ∨ (u=16 ∧ p=6) := by omega

private theorem regular_three_five_small (base a low alpha beta delta p : Nat)
    (hb : base=3 ∨ base=5) (hp : p=5 ∨ p=6)
    (tr : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta :=
  regular_transfer base a low alpha beta delta p (by omega) (by omega) tr

theorem same_u26_one_return40_four_fifteen48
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
    ((((((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_four_not_two47 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4
  have current := previous.2 q4215 q4415 u4
  have next46 := previous.1.1.1.1.2 q4215 q4415
  have fifteen := previous.1.1.1.1.1.2 q4215 q4415
  clear previous
  obtain ⟨v49,l51,p479,_,_,_,pl48,_,ph48,ul48,tl48,rl48,ulower,rows47,anc47⟩ := current
  obtain ⟨_,_,_,_,_,_,bl46,cl46,_,_,_,_,four46⟩ := next46
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q4517,_,_,_,_,_,_,_⟩ := fifteen
  have q4617 := (four46 u4).2.2.1
  clear four46
  have qnot16 : Q U L 47≠16 := by
    simpa only [Nat.reduceAdd] using
      future_double_seventeen_excludes_sixteen (Q U L) L 45 hQ hB hcQ hcB hcC hsmall
        (Nat.lt_of_lt_of_le (by decide) l51) q4517 q4617 bl46 cl46
  have data47 : Q U L 47=15 ∧ carry (T U L) (L-48)=1 ∧ carry (R U L) (L-48)=0 := by
    rcases rows47 with ⟨q15,_,b1,c0⟩ | ⟨q16,_,_,_⟩
    · exact ⟨q15,b1,c0⟩
    · exact False.elim (qnot16 q16)
  clear rows47
  obtain ⟨q4715,th48,rh48⟩ := data47
  obtain ⟨h48V,h48W,h48L,h47L⟩ := widths V W L v49 hWV hLW
  have future := future_double_seventeen_fifteen_frame (Q U L) L 45 hQ hB hcQ hcB hcC hsmall
    h47L q4517 q4617 q4715 bl46 cl46
  simp only [Nat.reduceAdd] at future
  obtain ⟨_b47,_c47,bl48,cl48,bh48,ch48⟩ := future
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hcB
  change carry C (L+1)=0 at hcC
  change carry B 48=1 at bl48
  change carry C 48=1 at cl48
  change carry B ((L+1)-48)=0 at bh48
  change carry C ((L+1)-48)=0 at ch48
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have h48N : 48<L+1 := Nat.lt_trans h48L (Nat.lt_succ_self L)
  have ebh : (B 48+carry B ((L+1)-49))/10=0 := by
    simpa only [Nat.reduceAdd,bh48] using (row_high B (L+1) 48 hB h48N).symm
  have ech : (C 48+carry C ((L+1)-49))/10=0 := by
    simpa only [Nat.reduceAdd,ch48] using (row_high C (L+1) 48 hC h48N).symm
  have ql48 : carry (Q U L) 48=1 := by
    have bit := row_bit (Q U L) L 47 hQ (Nat.le_of_lt h47L)
    rw [row_low (Q U L) 47,q4715]
    omega
  have eqback : carry (Q U L) (L-48)=(Q U L 48+carry (Q U L) (L-49))/10 := by
    simpa only [Nat.reduceAdd] using row_high (Q U L) L 48 hQ h48L
  have eb : B 48=(Q U L 48+1)%10+(15+carry (Q U L) (L-48))%10 := by
    simpa only [B,q4715,ql48,Nat.reduceAdd] using row_grow (Q U L) L 47 hQ h48L hcQ
  have ec : C 48=(B 48+1)%10+(B 48+carry B ((L+1)-49))%10 := by
    simpa only [C,bl48,Nat.reduceAdd] using row_ng B (L+1) 48 hB h48N hcB
  have fp := future_fifteen_ports _ _ _ _ _ _ _ (hQ.2.2.1 48 h48L)
    (row_bit (Q U L) L (L-48) hQ (Nat.sub_le _ _))
    (row_bit (Q U L) L (L-49) hQ (Nat.sub_le _ _)) eqback eb ebh ec ech
  obtain ⟨qsupp,b489,c489,bh49,ch49⟩ := fp
  have bl49 : carry B 49=1 := by rw [row_low B 48,b489,bl48]
  have cl49 : carry C 49=1 := by rw [row_low C 48,c489,cl48]
  have eth : (T U L 48+carry (T U L) (L-49))/10=1 := by
    simpa only [Nat.reduceAdd,th48] using (row_high (T U L) L 48 hT h48L).symm
  have erh : (R U L 48+carry (R U L) (L-49))/10=0 := by
    simpa only [Nat.reduceAdd,rh48] using (row_high (R U L) L 48 hR h48L).symm
  have et : T U L 48=U 48%10+(U 48+carry U (L-49))%10 := by
    simpa only [T,ul48,Nat.add_zero,Nat.reduceAdd] using row_ng U L 48 hU h48L hcU
  have er : R U L 48=T U L 48%10+(T U L 48+carry (T U L) (L-49))%10 := by
    simpa only [R,tl48,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 48 hT h48L hcT
  have eq : Q U L 48=R U L 48%10+(R U L 48+carry (R U L) (L-49))%10 := by
    simpa only [Q,rl48,Nat.add_zero,Nat.reduceAdd] using row_ng (R U L) L 48 hR h48L hcR
  have rows := two_large_rows _ _ _ _ _ _ _ ulower (hU.2.2.1 48 h48L) (hT.2.2.1 48 h48L)
    (row_bit U L (L-49) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-49) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-49) hR (Nat.sub_le _ _)) eth erh et er eq qsupp
  clear qsupp
  have ucases : U 48=15 ∨ U 48=16 := by
    rcases rows with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have pe : (P 48+carry P (W-49))/10=0 := by
    simpa only [Nat.reduceAdd,ph48] using (row_high P W 48 hP h48W).symm
  have ep : U 48=(P 48+1)%10+9 := by
    have e := row_grow P W 47 hP h48W hGrowP
    rw [hPU 48 (Nat.lt_trans h48W (Nat.lt_succ_self W)),p479,pl48,ph48] at e
    simpa only [Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] using e
  have ports := incoming_fifteen_sixteen _ _ _ pe ep ucases
  have pcases : P 48=5 ∨ P 48=6 := by
    rcases ports with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have pl49 : carry P 49=0 := by
    rcases pcases with p5 | p6
    · rw [row_low P 48,p5,pl48]
    · rw [row_low P 48,p6,pl48]
  have ancestors : 50≤V ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))) := by
    clear rows ports
    rcases anc47 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · have tr := same_matched_ancestor_transfer A P V 47 3 hA h48V hGrowA hAP (by decide) ⟨balance,matched⟩
      obtain ⟨balance,matched⟩ := regular_three_five_small 3 _ _ _ _ _ _ (Or.inl rfl) pcases tr
      have room := matched_successor_interior A V 48 h48V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inl ⟨p2,balance,matched⟩⟩
    · have tr := same_matched_ancestor_transfer A P V 47 5 hA h48V hGrowA hAP (by decide) ⟨balance,matched⟩
      obtain ⟨balance,matched⟩ := regular_three_five_small 5 _ _ _ _ _ _ (Or.inr rfl) pcases tr
      have room := matched_successor_interior A V 48 h48V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inr ⟨p11,balance,matched⟩⟩
  have lows : carry U 49=1 ∧ carry (T U L) 49=1 ∧ carry (R U L) 49=0 := by
    rcases rows with h | h <;>
      exact ⟨by rw [row_low U 48,h.1,ul48],
        by rw [row_low (T U L) 48,h.2.1,tl48],
        by rw [row_low (R U L) 48,h.2.2.1,rl48]⟩
  refine ⟨ancestors.1,width52 V W L ancestors.1 hWV hLW,q4715,pl49,lows.1,lows.2.1,lows.2.2,
    b489,c489,bl49,cl49,bh49,ch49,?_,ancestors.2⟩
  rcases rows with ⟨u15,t10,r1,q3,a0,b1,c1⟩ | ⟨u16,t13,r6,q12,a1,b0,c0⟩
  · have p5 : P 48=5 := by
      rcases ports with h | ⟨bad,_⟩
      · exact h.2
      · exact False.elim ((by decide : ¬ ((15 : Nat)=16)) (u15.symm.trans bad))
    exact Or.inl ⟨u15,t10,r1,q3,p5,a0,b1,c1⟩
  · have p6 : P 48=6 := by
      rcases ports with ⟨bad,_⟩ | h
      · exact False.elim ((by decide : ¬ ((16 : Nat)=15)) (u16.symm.trans bad))
      · exact h.2
    exact Or.inr ⟨u16,t13,r6,q12,p6,a1,b0,c0⟩

#print axioms same_u26_one_return40_four_fifteen48
end P196.Research.SeventeenOneU26OneReturn40FourFifteen48
