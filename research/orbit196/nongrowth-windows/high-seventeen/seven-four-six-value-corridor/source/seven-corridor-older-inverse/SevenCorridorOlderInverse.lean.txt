import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. SAME four nongrowing maps with lower1011/reflected0110 and F in3..5 or12..14 force K7, exact J/C/B possibilities and all correlated outgoing ports. No palindrome guard or actual196 occurrence is assumed or claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenCorridorOlderInverse

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he


private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

private theorem narrow_b_corridor_inverse
    (b f bn bb : Nat)
    (_hB : b≤18) (_hBN : bn≤1) (_hBB : bb≤1)
    (_hLo : 10*bn≤b+1) (_hHi : b+1≤10*bn+9)
    (_hBack : b+bb≤9)
    (_hEq : f+10*bn=2*b+1+bb)
    (_hF : (3≤f ∧ f≤5) ∨ (12≤f ∧ f≤14)) :
    bn=0 ∧ (b=1 ∨ b=2 ∨ b=5 ∨ b=6) ∧ f=2*b+1+bb := by
  omega

private theorem narrow_c_corridor_inverse
    (c b cn cb : Nat)
    (_hC : c≤18) (_hCN : cn≤1) (_hCB : cb≤1)
    (_hLo : 10*cn≤c+1) (_hHi : c+1≤10*cn+9)
    (_hBack : 10≤c+cb)
    (_hEq : b+10*(cn+1)=2*c+1+cb)
    (_hB : b=1 ∨ b=2 ∨ b=5 ∨ b=6) :
    cn=1 ∧ (c=10 ∨ c=12) ∧ b+19=2*c+cb := by
  omega

private theorem narrow_j_corridor_inverse
    (j c jn jb : Nat)
    (_hJ : j≤18) (_hJN : jn≤1) (_hJB : jb≤1)
    (_hLo : 10*jn≤j) (_hHi : j≤10*jn+9)
    (_hBack : 10≤j+jb)
    (_hEq : c+10*(jn+1)=2*j+jb)
    (_hC : c=10 ∨ c=12) :
    jn=1 ∧ jb=0 ∧ (j=15 ∨ j=16) ∧ c+20=2*j := by
  omega

private theorem narrow_k_corridor_inverse
    (k j kn kb : Nat)
    (_hK : k≤18) (_hKN : kn≤1) (_hKB : kb≤1)
    (_hLo : 10*kn≤k+1) (_hHi : k+1≤10*kn+9)
    (_hBack : k+kb≤9)
    (_hEq : j+10*kn=2*k+1+kb)
    (_hJ : j=15 ∨ j=16) :
    k=7 ∧ kn=0 ∧ j=15+kb := by
  omega

theorem four_nongrowing_six_value_corridor_inverse
    (k j c b f : Nat → Nat) (N i : Nat)
    (hk : Admissible N k) (hj : Admissible N j)
    (hc : Admissible N c) (hb : Admissible N b)
    (hi : i<N)
    (hKNG : carry k N=0) (hJNG : carry j N=0)
    (hCNG : carry c N=0) (hBNG : carry b N=0)
    (hKJ : nextColumns k N i=j i)
    (hJC : nextColumns j N i=c i)
    (hCB : nextColumns c N i=b i)
    (hBF : nextColumns b N i=f i)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1)
    (hBack : backCarry k N i=0 ∧ backCarry j N i=1 ∧ backCarry c N i=1 ∧ backCarry b N i=0)
    (hF : (3≤f i ∧ f i≤5) ∨ (12≤f i ∧ f i≤14)) :
    k i=7 ∧ (j i=15 ∨ j i=16) ∧ (c i=10 ∨ c i=12) ∧
    (b i=1 ∨ b i=2 ∨ b i=5 ∨ b i=6) ∧
    carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
    carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    j i=15+backCarry k N (i+1) ∧ backCarry j N (i+1)=0 ∧
    c i+20=2*j i ∧ b i+19=2*c i+backCarry c N (i+1) ∧
    f i=2*b i+1+backCarry b N (i+1) := by
  rcases hLow with ⟨hKL,hJL,hCL,hBL⟩
  rcases hBack with ⟨hKB,hJB,hCBk,hBB⟩
  have hKCol := column_constraints k N i hk hi
  have hJCol := column_constraints j N i hj hi
  have hCCol := column_constraints c N i hc hi
  have hBCol := column_constraints b N i hb hi
  have eK := nongrowing_balance k N i hk hi hKNG
  have eJ := nongrowing_balance j N i hj hi hJNG
  have eC := nongrowing_balance c N i hc hi hCNG
  have eB := nongrowing_balance b N i hb hi hBNG
  rw [hKJ,hKL,hKB] at eK
  rw [hJC,hJL,hJB] at eJ
  rw [hCB,hCL,hCBk] at eC
  rw [hBF,hBL,hBB] at eB
  have bLo : 10*carry b (i+1)≤b i+1 := by
    simpa only [hBL] using hBCol.2.2.2.2.2.1
  have bHi : b i+1≤10*carry b (i+1)+9 := by
    simpa only [hBL] using hBCol.2.2.2.2.2.2.1
  have bBack : b i+backCarry b N (i+1)≤9 := by
    simpa only [hBB, Nat.mul_zero, Nat.zero_add] using hBCol.2.2.2.2.2.2.2.2
  have eB' : f i+10*carry b (i+1)=2*b i+1+backCarry b N (i+1) := by
    simpa only [Nat.add_zero] using eB
  have bRow := narrow_b_corridor_inverse
    (b i) (f i) (carry b (i+1)) (backCarry b N (i+1))
    hBCol.1 hBCol.2.2.1 hBCol.2.2.2.2.1 bLo bHi bBack eB' hF
  have cLo : 10*carry c (i+1)≤c i+1 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.1
  have cHi : c i+1≤10*carry c (i+1)+9 := by
    simpa only [hCL] using hCCol.2.2.2.2.2.2.1
  have cBack : 10≤c i+backCarry c N (i+1) := by
    simpa only [hCBk, Nat.mul_one] using hCCol.2.2.2.2.2.2.2.1
  have cRow := narrow_c_corridor_inverse
    (c i) (b i) (carry c (i+1)) (backCarry c N (i+1))
    hCCol.1 hCCol.2.2.1 hCCol.2.2.2.2.1 cLo cHi cBack eC bRow.2.1
  have jLo : 10*carry j (i+1)≤j i := by
    simpa only [hJL, Nat.add_zero] using hJCol.2.2.2.2.2.1
  have jHi : j i≤10*carry j (i+1)+9 := by
    simpa only [hJL, Nat.add_zero] using hJCol.2.2.2.2.2.2.1
  have jBack : 10≤j i+backCarry j N (i+1) := by
    simpa only [hJB, Nat.mul_one] using hJCol.2.2.2.2.2.2.2.1
  have eJ' : c i+10*(carry j (i+1)+1)=2*j i+backCarry j N (i+1) := by
    simpa only [Nat.add_zero] using eJ
  have jRow := narrow_j_corridor_inverse
    (j i) (c i) (carry j (i+1)) (backCarry j N (i+1))
    hJCol.1 hJCol.2.2.1 hJCol.2.2.2.2.1 jLo jHi jBack eJ' cRow.2.1
  have kLo : 10*carry k (i+1)≤k i+1 := by
    simpa only [hKL] using hKCol.2.2.2.2.2.1
  have kHi : k i+1≤10*carry k (i+1)+9 := by
    simpa only [hKL] using hKCol.2.2.2.2.2.2.1
  have kBack : k i+backCarry k N (i+1)≤9 := by
    simpa only [hKB, Nat.mul_zero, Nat.zero_add] using hKCol.2.2.2.2.2.2.2.2
  have eK' : j i+10*carry k (i+1)=2*k i+1+backCarry k N (i+1) := by
    simpa only [Nat.add_zero] using eK
  have kRow := narrow_k_corridor_inverse
    (k i) (j i) (carry k (i+1)) (backCarry k N (i+1))
    hKCol.1 hKCol.2.2.1 hKCol.2.2.2.2.1 kLo kHi kBack eK' jRow.2.2.1
  exact ⟨kRow.1,jRow.2.2.1,cRow.2.1,bRow.2.1,kRow.2.1,jRow.1,
    cRow.1,bRow.1,kRow.2.2,jRow.2.1,jRow.2.2.2,cRow.2.2,bRow.2.2⟩

#print axioms four_nongrowing_six_value_corridor_inverse
end P196.Direct196Nongrowth.SevenCorridorOlderInverse
