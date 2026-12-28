import SeventeenOneU26OneComplementarySeven32
import SeventeenOneU26OneComplementaryThreeRows32

namespace P196.Research.SeventeenOneU26OneComplementaryConvergence34
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementarySeven32
open P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformNinePhaseTransitions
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

private theorem five_port (a low alpha beta delta p : Nat)
    (ha : a≤18) (hd : delta≤1) (hb : beta=(a+delta)/10)
    (ht : CarryTransfer 5 a low alpha beta delta p)
    (hp : p=2 ∨ p=11) : p=11 ∧ a=6+9*beta ∧ low=beta := by
  rcases ht with h | h | h
  · obtain ⟨eq,hl⟩ := h
    rcases hp with h2 | h11
    · rw [h2] at eq
      omega
    · exact ⟨h11,by omega,hl⟩
  · have eq := h.2.2.2.2.2
    rcases hp with hp | hp <;> omega
  · have eq := h.2.2.2.2.2
    rcases hp with hp | hp <;> omega

private theorem selected_nine (p t r q a b c : Nat)
    (h : (p,9,t,r,q,a,b,c) ∈ ThreeRows32) :
    p=11 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simpa [ThreeRows32,Prod.mk.injEq] using h

private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (h : 0=(9+a)/10) : a=0 := by omega

private theorem base_two_port (a beta delta p : Nat)
    (ha : a≤18) (hd : delta≤1) (hb : beta=(a+delta)/10)
    (he : a+2=p+9*beta) (hp : p=7 ∨ p=16) : p=7 ∧ a=5+9*beta := by
  rcases hp with h7 | h16
  · exact ⟨h7,by omega⟩
  · rw [h16] at he
    omega

theorem same_u26_one_sixteen_path_converges34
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
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=9 → U 33=9 →
      36≤V ∧ 38≤L ∧ P 33=7 ∧ A 33=5+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
      P 34=11 ∧ A 34=6+9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
      T U L 33=9 ∧ R U L 33=9 ∧ Q U L 33=9 ∧
      U 34=9 ∧ T U L 34=9 ∧ R U L 34=9 ∧ Q U L 34=9 ∧
      carry U 34=1 ∧ carry (T U L) 34=0 ∧ carry (R U L) 34=1 ∧
      carry U (L-35)=0 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
      carry (Q U L) 34=1 ∧ carry (Q U L) (L-34)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 34=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 34=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=1-carry (Q U L) (L-29) := by
  intro u28 u29 u31 p31 u32 u33
  obtain ⟨v34,l36,al33,rows,data,_nextLower,future32⟩ :=
    same_u26_one_complementary_three_rows32 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31
  have h33A : 33<V := Nat.lt_of_lt_of_le (by decide : 33<34) v34
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  have rs := rows
  rw [u32] at rs
  obtain ⟨p32,t32,r32,q32,uh33,th33,rh33⟩ := selected_nine _ _ _ _ _ _ _ rs
  have a32 : A 32=2+9*carry A (V-32) := by
    rcases data with h6 | h9
    · exact False.elim ((by decide : ¬9=6) (u32.symm.trans h6.1))
    · exact h9.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29
  obtain ⟨t31,r31,_q31,_,_,_,_,_,_,_,_,_,_,_⟩ := nine31 u31
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have ul33 : carry U 33=1 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=0 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=1 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh34 : carry U (L-34)=0 := by
    have he : 0=(9+carry U (L-34))/10 := by
      simpa only [uh33,u33] using row_high U L 33 hU h33L
    exact nine_high_zero _ ub34 he
  have t33 : T U L 33=9 := by
    simpa only [T,u33,ul33,uh34] using row_ng U L 33 hU h33L hcU
  have th34 : carry (T U L) (L-34)=1 := by
    have he : 1=(9+carry (T U L) (L-34))/10 := by
      simpa only [th33,t33] using row_high (T U L) L 33 hT h33L
    exact nine_high_one _ tb34 he
  have r33 : R U L 33=9 := by
    simpa only [R,t33,tl33,th34] using row_ng (T U L) L 33 hT h33L hcT
  have rh34 : carry (R U L) (L-34)=0 := by
    have he : 0=(9+carry (R U L) (L-34))/10 := by
      simpa only [rh33,r33] using row_high (R U L) L 33 hR h33L
    exact nine_high_zero _ rb34 he
  have q33 : Q U L 33=9 := by
    simpa only [Q,r33,rl33,rh34] using row_ng (R U L) L 33 hR h33L hcR
  have ports := same_eleven_nine_ancestor_port A P U V W 32 2 hA hP hWV h33A
    hGrowA hGrowP hAP hPU (by decide) a32 al33 p32 u33
  have normal : carry A 34=carry A (V-33) ∧ A 33+2=P 33+9*carry A (V-33) := by
    rcases ports.2 with normal | high | low
    · exact normal
    · exact False.elim ((by decide : ¬2=8) high.1)
    · exact False.elim ((by decide : ¬2=6) low.1)
  have back33 := row_high A V 33 hA h33A
  have bit34 := row_bit A V (V-34) hA (Nat.sub_le V 34)
  obtain ⟨p33,a33⟩ := base_two_port _ _ _ _ (hA.2.2.1 33 h33A) bit34 back33 normal.2
    (by rcases ports.1 with h | h; exact Or.inl h.1; exact Or.inr h.1)
  have al34 := normal.1
  have hi34A := matched_successor_interior A V 33 h33A hA0 hGrowA al34
  obtain ⟨u34,t34,r34,q34,ul34,tl34,rl34,uh35,th35,rh35,_pl34,pports34⟩ :=
    complementary_seven_column P U W L 33 hLW hP hU hT hR
      (by omega) hGrowP hPU hcU hcT hcR p33 u33 t33 r33 ul33 tl33 rl33 uh34 th34 rh34
  have match33 : Matched A V 33 5 := ⟨a33,al34⟩
  have transfer := same_matched_ancestor_transfer A P V 33 5 hA hi34A hGrowA hAP (by decide) match33
  have back34 := row_high A V 34 hA hi34A
  have bit35 := row_bit A V (V-35) hA (Nat.sub_le V 35)
  obtain ⟨p34,a34,al35⟩ := five_port (A 34) (carry A 35) (carry A (V-33))
    (carry A (V-34)) (carry A (V-35)) (P 34) (hA.2.2.1 34 hi34A) bit35 back34 transfer
    (by rcases pports34 with h | h; exact Or.inl h.1; exact Or.inr h.1)
  have hi35A := matched_successor_interior A V 34 hi34A hA0 hGrowA al35
  have v36 : 36≤V := hi35A
  have l38 : 38≤L := by omega
  have qb := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  obtain ⟨ql32,qh32,b32,bl32,cl32⟩ := future32 q32
  have f32 := future_nine_step_with_polarity (Q U L) L 32 (carry (Q U L) (L-29))
    hQ hB h33L hcQ hcB hcC hsmall qb q32 ql32 qh32 b32 bl32
    (by intro h; simpa only [h,Nat.sub_zero] using cl32)
  obtain ⟨ql33,qh33,b33,bl33,cl33⟩ := f32.2.2.2.2 q33
  have f33 := future_nine_step_with_polarity (Q U L) L 33 (carry (Q U L) (L-29))
    hQ hB h34L hcQ hcB hcC hsmall qb q33 ql33 qh33 b33 bl33
    (by intro h; simpa only [h,Nat.sub_zero] using cl33)
  obtain ⟨ql34,qh34,b34,bl34,cl34⟩ := f33.2.2.2.2 q34
  exact ⟨v36,l38,p33,a33,al34,p34,a34,al35,t33,r33,q33,u34,t34,r34,q34,
    ul34,tl34,rl34,uh35,th35,rh35,ql34,qh34,b34,bl34,cl34⟩

theorem same_u26_one_two_nines_converge34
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
    U 28=12 → U 29=9 → U 31=9 → U 32=9 → U 33=9 →
      36≤V ∧ 38≤L ∧ P 33=7 ∧ A 33=5+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
      P 34=11 ∧ A 34=6+9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
      T U L 33=9 ∧ R U L 33=9 ∧ Q U L 33=9 ∧
      U 34=9 ∧ T U L 34=9 ∧ R U L 34=9 ∧ Q U L 34=9 ∧
      carry U 34=1 ∧ carry (T U L) 34=0 ∧ carry (R U L) 34=1 ∧
      carry U (L-35)=0 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
      carry (Q U L) 34=1 ∧ carry (Q U L) (L-34)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 34=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 34=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=1-carry (Q U L) (L-29) := by
  intro u28 u29 u31 u32 u33
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29
  obtain ⟨_,_,_,_,_,_,ports31,_,_,_,_,_,_,_⟩ := nine31 u31
  rcases ports31 with ⟨p7,_⟩ | ⟨p16,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,later⟩ :=
      same_u26_one_complementary_seven32 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p7
    exact later u33
  · exact same_u26_one_sixteen_path_converges34 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p16 u32 u33

#print axioms same_u26_one_sixteen_path_converges34
#print axioms same_u26_one_two_nines_converge34
end P196.Research.SeventeenOneU26OneComplementaryConvergence34
