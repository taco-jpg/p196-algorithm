import SeventeenOneU26OneNineZeroFrame34
import MatchedNineZeroTwoStep
import OneZeroLowFutureExclusions
namespace P196.Research.SeventeenOneU26OneZero35Transitions36
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNineZeroFrame34
open P196.Research.MatchedNineZeroTwoStep
open P196.Research.OneZeroLowFutureExclusions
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

private theorem one_bit_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem three_bit_small (b : Nat) (hb : b≤1) : 3+b<10 := by omega
private theorem pair_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega
private theorem bit_small (b : Nat) (hb : b≤1) : b<10 := by omega
private def Rows8 (t r q a b c : Nat) :=
      (t=16 ∧ r=13 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
      (t=16 ∧ r=13 ∧ q=7 ∧ a=0 ∧ b=0 ∧ c=1) ∨
      (t=16 ∧ r=14 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (t=16 ∧ r=14 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (t=17 ∧ r=15 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
      (t=17 ∧ r=15 ∧ q=11 ∧ a=1 ∧ b=0 ∧ c=1) ∨
      (t=17 ∧ r=16 ∧ q=12 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (t=17 ∧ r=16 ∧ q=13 ∧ a=1 ∧ b=1 ∧ c=1)
private def Rows6 (t r q a b c : Nat) :=
      (t=16 ∧ r=13 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
      (t=16 ∧ r=14 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (t=16 ∧ r=14 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (t=17 ∧ r=15 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
      (t=17 ∧ r=16 ∧ q=12 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (t=17 ∧ r=16 ∧ q=13 ∧ a=1 ∧ b=1 ∧ c=1)
private theorem six_of_eight (t r q a b c : Nat)
    (h : Rows8 t r q a b c) (h7 : q≠7) (h11 : q≠11) : Rows6 t r q a b c := by
  rcases h with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨ht,hr,hq,ha,hb,hc⟩ <;> subst t r q a b c <;>
    first | exact False.elim (h7 rfl) | exact False.elim (h11 rfl) | (unfold Rows6; decide)

theorem same_u26_one_nine_zero_return_or_exit36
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
    37≤V ∧ 39≤L ∧ P 35=9 ∧ A 35=9+9*carry A (V-35) ∧
    carry A 36=carry A (V-35) ∧ T U L 35=9 ∧ R U L 35=0 ∧
    (Q U L 35=0 ∨ Q U L 35=1) ∧
    (Q U L 35=0 →
      38≤V ∧ 40≤L ∧ P 36=9 ∧ A 36=9*carry A (V-36) ∧
      carry A 37=carry A (V-36) ∧ carry P 37=1 ∧ carry P (W-37)=0 ∧
      U 36=9 ∧ T U L 36=9 ∧ R U L 36=0 ∧ Q U L 36=carry (R U L) (L-37) ∧ Q U L 36≤1 ∧
      carry U 37=0 ∧ carry (T U L) 37=1 ∧ carry (R U L) 37=0 ∧
      carry U (L-37)=1 ∧ carry (T U L) (L-37)=1 ∧
      carry (Q U L) 36=0 ∧ nextColumns (Q U L) L 36=Q U L 36 ∧
      carry (nextColumns (Q U L) L) 36=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 36=0 ∧
      (Q U L 36=1 → Q U L 37≠2 ∧ Q U L 37≠7 ∧ Q U L 37≠11 ∧ Q U L 37≠16)) ∧
    (Q U L 35=1 →
      P 36=8 ∧ A 36=9 ∧ carry A 37=1 ∧ carry A (V-36)=0 ∧ carry A (V-37)=0 ∧
      carry P 37=0 ∧ U 36=18 ∧ ((T U L 36=16 ∧ R U L 36=13 ∧ Q U L 36=6 ∧ carry U (L-37)=0 ∧ carry (T U L) (L-37)=0 ∧ carry (R U L) (L-37)=0) ∨
      (T U L 36=16 ∧ R U L 36=14 ∧ Q U L 36=8 ∧ carry U (L-37)=0 ∧ carry (T U L) (L-37)=1 ∧ carry (R U L) (L-37)=0) ∨
      (T U L 36=16 ∧ R U L 36=14 ∧ Q U L 36=9 ∧ carry U (L-37)=0 ∧ carry (T U L) (L-37)=1 ∧ carry (R U L) (L-37)=1) ∨
      (T U L 36=17 ∧ R U L 36=15 ∧ Q U L 36=10 ∧ carry U (L-37)=1 ∧ carry (T U L) (L-37)=0 ∧ carry (R U L) (L-37)=0) ∨
      (T U L 36=17 ∧ R U L 36=16 ∧ Q U L 36=12 ∧ carry U (L-37)=1 ∧ carry (T U L) (L-37)=1 ∧ carry (R U L) (L-37)=0) ∨
      (T U L 36=17 ∧ R U L 36=16 ∧ Q U L 36=13 ∧ carry U (L-37)=1 ∧ carry (T U L) (L-37)=1 ∧ carry (R U L) (L-37)=1))) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35
  obtain ⟨v36,l38,_q33,_p33,_a33,_al34,p34,a34,al35,pl35,ph35,
    _u34,_t34,_r34,q34,ul35,tl35,rl35,uh35,th35,rh35,ql34,_qh34,bn34,bl34,cl34⟩ :=
    same_u26_one_nine_zero_frame34 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33
  have hi34 : 34<V := by omega
  have gen := matched_nine_zero_return_or_exit A P U V W L 34 hA hP hU hT hR hWV hLW
    hi34 hGrowA hGrowP hAP hPU hA0 a34 al35 p34 pl35 ph35 hcU hcT hcR
    ul35 tl35 rl35 uh35 th35 rh35 u35
  obtain ⟨v37,p35,a35,al36,t35,r35,qcases,returns,exits⟩ := gen
  have l39 : 39≤L := by omega
  have h34L : 34<L := by omega
  have h35L : 35<L := by omega
  have h36L : 36<L := by omega
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  have bn34B : B 34=1 := bn34
  have bl34B : carry B 34=1 := bl34
  have cl34C : carry C 34=0 := cl34
  have ql35 : carry (Q U L) 35=0 := by rw [row_low (Q U L) 34,q34,ql34]
  have bl35 : carry B 35=0 := by rw [row_low B 34,bn34B,bl34B]
  have bbit35 := row_bit B (L+1) ((L+1)-35) hB (Nat.sub_le _ _)
  have cn34 : C 34=3+carry B ((L+1)-35) := by
    have he : C 34=(B 34+carry B 34)%10+(B 34+carry B ((L+1)-35))%10 :=
      row_ng B (L+1) 34 hB (Nat.lt.step h34L) hcB
    rw [bn34B,bl34B] at he
    rw [Nat.mod_eq_of_lt (one_bit_small _ bbit35)] at he
    simpa only [←Nat.add_assoc,Nat.reduceAdd,Nat.reduceMod] using he
  have cl35 : carry C 35=0 := by
    rw [row_low C 34,cn34,cl34C,Nat.add_zero]
    exact Nat.div_eq_of_lt (three_bit_small _ bbit35)
  refine ⟨v37,l39,p35,a35,al36,t35,r35,qcases,?_,?_⟩
  · intro qzero
    obtain ⟨v38,p36,a36,al37,pl37,ph37,u36,t36,r36,qeq36,qb36,
      ul37,tl37,rl37,uh37,th37⟩ := returns qzero
    have l40 : 40≤L := by omega
    have qbit36 := row_bit (Q U L) L (L-36) hQ (Nat.sub_le _ _)
    have qbit37 := row_bit (Q U L) L (L-37) hQ (Nat.sub_le _ _)
    have qh35 : carry (Q U L) (L-35)=0 := by
      have he : carry (Q U L) (L-35)=(Q U L 35+carry (Q U L) (L-36))/10 :=
        row_high (Q U L) L 35 hQ h35L
      rw [qzero,Nat.zero_add] at he
      exact he.trans (Nat.div_eq_of_lt (bit_small _ qbit36))
    have qh36 : carry (Q U L) (L-36)=0 := by
      have he : carry (Q U L) (L-36)=(Q U L 36+carry (Q U L) (L-37))/10 :=
        row_high (Q U L) L 36 hQ h36L
      exact he.trans (Nat.div_eq_of_lt (pair_small _ _ qb36 qbit37))
    have ql36 : carry (Q U L) 36=0 := by rw [row_low (Q U L) 35,qzero,ql35]
    have bn35 : B 35=0 := by
      simpa only [B,qzero,ql35,q34,qh35] using row_grow (Q U L) L 34 hQ h35L hcQ
    have bn36 : B 36=Q U L 36 := by
      have he := row_grow (Q U L) L 35 hQ h36L hcQ
      simp only [qzero,ql36,qh36,Nat.add_zero,Nat.reduceMod] at he
      rw [Nat.mod_eq_of_lt (bit_small _ qb36)] at he
      exact he
    have bl36 : carry B 36=0 := by rw [row_low B 35,bn35,bl35]
    have bh36 : carry B ((L+1)-36)=0 := by
      have he : carry B ((L+1)-36)=(B 36+carry B ((L+1)-37))/10 :=
        row_high B (L+1) 36 hB (Nat.lt.step h36L)
      rw [bn36] at he
      exact he.trans (Nat.div_eq_of_lt (pair_small _ _ qb36
        (row_bit B (L+1) ((L+1)-37) hB (Nat.sub_le _ _))))
    have cn35 : C 35=0 := by
      simpa only [C,bn35,bl35,bh36] using row_ng B (L+1) 35 hB (Nat.lt.step h35L) hcB
    have cl36 : carry C 36=0 := by rw [row_low C 35,cn35,cl35]
    have future37 : Q U L 36=1 → Q U L 37≠2 ∧ Q U L 37≠7 ∧ Q U L 37≠11 ∧ Q U L 37≠16 := by
      intro qone
      have b36one : B 36=1 := bn36.trans qone
      exact future_one_zero_low_exclusions (Q U L) L 36 hQ hB (by omega) hcQ hcB hcC hsmall
        qone ql36 b36one bl36 cl36
    exact ⟨v38,l40,p36,a36,al37,pl37,ph37,u36,t36,r36,qeq36,qb36,
      ul37,tl37,rl37,uh37,th37,ql36,bn36,bl36,cl36,future37⟩
  · intro qone
    obtain ⟨p36,a36,al37,ah36,ah37,pl37,_ph37,u36,rows⟩ := exits qone
    have qh35 : carry (Q U L) (L-35)=0 := by
      have he : carry (Q U L) (L-35)=(Q U L 35+carry (Q U L) (L-36))/10 :=
        row_high (Q U L) L 35 hQ h35L
      rw [qone] at he
      exact he.trans (Nat.div_eq_of_lt (one_bit_small _
        (row_bit (Q U L) L (L-36) hQ (Nat.sub_le _ _))))
    have bn35 : B 35=1 := by
      simpa only [B,qone,ql35,q34,qh35] using row_grow (Q U L) L 34 hQ h35L hcQ
    have future := future_one_zero_low_exclusions (Q U L) L 35 hQ hB h36L hcQ hcB hcC hsmall
      qone ql35 bn35 bl35 cl35
    have rs : Rows6 (T U L 36) (R U L 36) (Q U L 36)
        (carry U (L-37)) (carry (T U L) (L-37)) (carry (R U L) (L-37)) :=
      six_of_eight _ _ _ _ _ _ rows future.2.1 future.2.2.1
    exact ⟨p36,a36,al37,ah36,ah37,pl37,u36,rs⟩

#print axioms same_u26_one_nine_zero_return_or_exit36
end P196.Research.SeventeenOneU26OneZero35Transitions36
