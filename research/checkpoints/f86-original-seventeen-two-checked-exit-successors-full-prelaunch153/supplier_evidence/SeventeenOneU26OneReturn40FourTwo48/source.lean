import SeventeenOneU26OneReturn40Two46
namespace P196.Research.SeventeenOneU26OneReturn40FourTwo48
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts P196.Research.SeventeenOneU26OneReturn40Two46
open P196.Research.SeventeenOneOneFutureSupport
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

private theorem four_two_width (V W L : Nat) (hv : 49≤V) (hw : W=V+1) (hl : L=W+1) :
    48<V ∧ 48<W ∧ 48<L ∧ 46<L ∧ 47<L := by omega

private theorem width52 (V W L : Nat) (hv : 50≤V) (hw : W=V+1) (hl : L=W+1) :
    52≤L := by omega

private theorem incoming_nine_small (p u d : Nat) (hp : p≤15) (hd : d≤1)
    (he : 1=(p+d)/10) (hu : u=(p+1)%10) (hs : u≤2) :
    p=u+9 ∧ 9≤p ∧ p≤11 ∧ (p+1)/10=1 := by omega

private theorem regular_three_five (base a low alpha beta delta p : Nat)
    (hb : base=3 ∨ base=5) (hp : 9≤p ∧ p≤11)
    (tr : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta :=
  regular_transfer base a low alpha beta delta p (by omega) (by omega) tr

private theorem seventeen_pair_data (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1) (hB0 : carry (nextColumns q L) (L+1)=0)
    (hi : i+1<L) (hqi : q i=17) (hqnext : q (i+1)=17)
    (hbl : carry (nextColumns q L) (i+1)=1)
    (hcl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    nextColumns q L (i+1)=16 ∧
    (nextColumns (nextColumns q L) (L+1) (i+1)=13 ∨
     nextColumns (nextColumns q L) (L+1) (i+1)=14) ∧
    carry (nextColumns q L) (i+2)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=1 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  have qlow : carry q (i+1)=1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hqi]
    omega
  have qhigh : carry q (L-(i+1))=1 := by
    have e := row_high q L (i+1) hq hi
    have bit := row_bit q L (L-(i+1+1)) hq (Nat.sub_le _ _)
    rw [hqnext] at e
    omega
  have bv : B (i+1)=16 := by
    simpa only [B,hqi,hqnext,qlow,qhigh,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi hg
  have cv : C (i+1)=13 ∨ C (i+1)=14 := by
    have e := row_ng B (L+1) (i+1) hB (by omega) hB0
    change C (i+1)=(B (i+1)+carry B (i+1))%10+(B (i+1)+carry B ((L+1)-(i+1+1)))%10 at e
    have bit := row_bit B (L+1) ((L+1)-(i+1+1)) hB (Nat.sub_le _ _)
    have cases : carry B ((L+1)-(i+1+1))=0 ∨ carry B ((L+1)-(i+1+1))=1 := by omega
    rw [bv,hbl] at e
    rcases cases with b0 | b1
    · exact Or.inl (by simpa only [b0,Nat.reduceAdd,Nat.reduceMod] using e)
    · exact Or.inr (by simpa only [b1,Nat.reduceAdd,Nat.reduceMod] using e)
  have bl0 : carry B (i+1)=1 := hbl
  have cl0 : carry C (i+1)=1 := hcl
  have bl : carry B (i+2)=1 := by
    simpa only [Nat.add_assoc,bv,bl0,Nat.reduceAdd,Nat.reduceDiv] using row_low B (i+1)
  have cl : carry C (i+2)=1 := by
    rcases cv with c13 | c14
    · simpa only [Nat.add_assoc,c13,cl0,Nat.reduceAdd,Nat.reduceDiv] using row_low C (i+1)
    · simpa only [Nat.add_assoc,c14,cl0,Nat.reduceAdd,Nat.reduceDiv] using row_low C (i+1)
  exact ⟨bv,cv,bl,cl⟩

private theorem twelve_rows_scalar (u t r q a b c : Nat)
    (hu : u≤2) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hrh : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10) (hr : r=t%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10)
    (hs : q=1 ∨ q=2 ∨ q=3 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=15 ∨ q=16 ∨ q=17) :
    (u=0 ∧ t=0 ∧ r=0 ∧ q=1 ∧ a=0 ∧ b=0 ∧ c=1) ∨
    (u=0 ∧ t=0 ∧ r=1 ∧ q=2 ∧ a=0 ∧ b=1 ∧ c=0) ∨
    (u=0 ∧ t=0 ∧ r=1 ∧ q=3 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=0 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=1 ∧ b=1 ∧ c=0) ∨
    (u=0 ∧ t=1 ∧ r=3 ∧ q=7 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=1 ∧ t=2 ∧ r=4 ∧ q=8 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=1 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=0 ∧ b=1 ∧ c=0) ∨
    (u=1 ∧ t=2 ∧ r=5 ∧ q=11 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=1 ∧ t=3 ∧ r=6 ∧ q=12 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=1 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=2 ∧ t=4 ∧ r=8 ∧ q=16 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=2 ∧ t=4 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=0 ∧ c=1) := by
  have us : u=0 ∨ u=1 ∨ u=2 := by omega
  have a : a=0 ∨ a=1 := by omega
  have b : b=0 ∨ b=1 := by omega
  have c : c=0 ∨ c=1 := by omega
  rcases us with rfl | rfl | rfl <;> rcases a with rfl | rfl <;>
    rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at ht <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hr <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hq <;> subst q <;>
    simp_all

theorem same_u26_one_return40_four_two48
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
    ((((((((((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)))) := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := same_u26_one_return40_two46 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4 u472
  have current := previous.1.2 q4215 q4415 u4
  have next46 := previous.1.1.2 q4215 q4415
  have fifteen := previous.1.1.1.2 q4215 q4415
  clear previous
  obtain ⟨v49,l51,_,p479,pl48,ul48,tl48,rl48,rows47,anc47⟩ := current
  obtain ⟨_,_,_,_,_,_,bl46,cl46,_,_,_,_,four46⟩ := next46
  obtain ⟨_,_,_,_,_,_,_,_,_,_,q4517,_,_,_,_,_,_,_⟩ := fifteen
  have q4617 := (four46 u4).2.2.1
  clear four46
  have data47 : Q U L 47=17 ∧ carry U (L-48)=0 ∧ carry (T U L) (L-48)=0 ∧
      carry (R U L) (L-48)=0 ∧ carry P (W-48)=1 := by
    rcases rows47 with ⟨u1,_,_,_,_,_,_,_,_⟩ | ⟨u1,_,_,_,_,_,_,_,_⟩ | ⟨_,_,_,q17,a0,b0,c0,_,p1⟩
    · exact False.elim ((by decide : ¬ ((2 : Nat)=1)) (u472.symm.trans u1))
    · exact False.elim ((by decide : ¬ ((2 : Nat)=1)) (u472.symm.trans u1))
    · exact ⟨q17,a0,b0,c0,p1⟩
  clear rows47
  obtain ⟨q4717,uh48,th48,rh48,ph48⟩ := data47
  obtain ⟨h48V,h48W,h48L,h46L,h47L⟩ := four_two_width V W L v49 hWV hLW
  have eu : (U 48+carry U (L-49))/10=0 := by
    simpa only [Nat.reduceAdd,uh48] using (row_high U L 48 hU h48L).symm
  have et : (T U L 48+carry (T U L) (L-49))/10=0 := by
    simpa only [Nat.reduceAdd,th48] using (row_high (T U L) L 48 hT h48L).symm
  have er : (R U L 48+carry (R U L) (L-49))/10=0 := by
    simpa only [Nat.reduceAdd,rh48] using (row_high (R U L) L 48 hR h48L).symm
  have ht : T U L 48=U 48%10+(U 48+carry U (L-49))%10 := by
    simpa only [T,ul48,Nat.add_zero,Nat.reduceAdd] using row_ng U L 48 hU h48L hcU
  have hr : R U L 48=T U L 48%10+(T U L 48+carry (T U L) (L-49))%10 := by
    simpa only [R,tl48,Nat.add_zero,Nat.reduceAdd] using row_ng (T U L) L 48 hT h48L hcT
  have upper := (zero_reflected_bound _ _ _ _ _ _ 0 (by decide) eu et er ht hr).1
  have d46 := seventeen_pair_data (Q U L) L 45 hQ hB hcQ hcB h46L q4517 q4617 bl46 cl46
  simp only [Nat.reduceAdd] at d46
  have d47 := seventeen_pair_data (Q U L) L 46 hQ hB hcQ hcB h47L q4617 q4717 d46.2.2.1 d46.2.2.2
  simp only [Nat.reduceAdd] at d47
  have qsupp := future_seventeen_one_one_next_support (Q U L) L 47 hQ hB hcQ hcB hcC
    hsmall h48L q4717 d47.2.2.1 d47.2.2.2
  simp only [Nat.reduceAdd] at qsupp
  clear d46 d47
  have eq : Q U L 48=R U L 48%10+(R U L 48+carry (R U L) (L-49))%10 := by
    simpa only [Q,rl48,Nat.add_zero,Nat.reduceAdd] using row_ng (R U L) L 48 hR h48L hcR
  have rows := twelve_rows_scalar _ _ _ _ _ _ _ upper
    (row_bit U L (L-49) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-49) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-49) hR (Nat.sub_le _ _)) er ht hr eq qsupp
  clear qsupp
  have aBound := hA.2.2.1 48 h48V
  have aBit := row_bit A V (V-48) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-49) hA (Nat.sub_le _ _)
  have aBack : carry A (V-48)=(A 48+carry A (V-49))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 48 hA h48V
  have transfers :
      (P 40=2 ∧ CarryTransfer 3 (A 48) (carry A 49) (carry A (V-47))
        (carry A (V-48)) (carry A (V-49)) (P 48)) ∨
      (P 40=11 ∧ CarryTransfer 5 (A 48) (carry A 49) (carry A (V-47))
        (carry A (V-48)) (carry A (V-49)) (P 48)) := by
    rcases anc47 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · exact Or.inl ⟨p2,same_matched_ancestor_transfer A P V 47 3 hA h48V hGrowA hAP (by decide) ⟨balance,matched⟩⟩
    · exact Or.inr ⟨p11,same_matched_ancestor_transfer A P V 47 5 hA h48V hGrowA hAP (by decide) ⟨balance,matched⟩⟩
  have pUpper : P 48≤15 := by
    rcases transfers with ⟨_,tr⟩ | ⟨_,tr⟩
    · exact Nat.le_trans (transfer_bounds 3 _ _ _ _ _ _ aBound aBit dBit aBack tr).2 (by decide)
    · exact (transfer_bounds 5 _ _ _ _ _ _ aBound aBit dBit aBack tr).2
  have pnBit := row_bit P W (W-49) hP (Nat.sub_le _ _)
  have pe48 : 1=(P 48+carry P (W-49))/10 := by
    simpa only [ph48,Nat.reduceAdd] using row_high P W 48 hP h48W
  have ep : U 48=(P 48+1)%10 := by
    have e := row_grow P W 47 hP h48W hGrowP
    rw [hPU 48 (Nat.lt_trans h48W (Nat.lt_succ_self W)),p479,pl48,ph48] at e
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e
  obtain ⟨pLink,pLower,pUpper11,pl49eq⟩ := incoming_nine_small _ _ _ pUpper pnBit pe48 ep upper
  have pl49 : carry P 49=1 := by rw [row_low P 48,pl48]; exact pl49eq
  have ancestors : 50≤V ∧
      ((P 40=2 ∧ A 48+3=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48)) ∨
       (P 40=11 ∧ A 48+5=P 48+9*carry A (V-48) ∧ carry A 49=carry A (V-48))) := by
    clear rows
    rcases transfers with ⟨p2,tr⟩ | ⟨p11,tr⟩
    · obtain ⟨balance,matched⟩ := regular_three_five 3 _ _ _ _ _ _ (Or.inl rfl) ⟨pLower,pUpper11⟩ tr
      have room := matched_successor_interior A V 48 h48V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inl ⟨p2,balance,matched⟩⟩
    · obtain ⟨balance,matched⟩ := regular_three_five 5 _ _ _ _ _ _ (Or.inr rfl) ⟨pLower,pUpper11⟩ tr
      have room := matched_successor_interior A V 48 h48V hA0 hGrowA matched
      exact ⟨Nat.succ_le_of_lt room,Or.inr ⟨p11,balance,matched⟩⟩
  have lows : carry U 49=0 ∧ carry (T U L) 49=0 ∧ carry (R U L) 49=0 := by
    rcases rows with h | h | h | h | h | h | h | h | h | h | h | h <;>
      exact ⟨by rw [row_low U 48,h.1,ul48],
        by rw [row_low (T U L) 48,h.2.1,tl48],
        by rw [row_low (R U L) 48,h.2.2.1,rl48]⟩
  exact ⟨ancestors.1,width52 V W L ancestors.1 hWV hLW,p479,pLink,pl49,lows.1,lows.2.1,lows.2.2,rows,ancestors.2⟩

#print axioms same_u26_one_return40_four_two48
end P196.Research.SeventeenOneU26OneReturn40FourTwo48
