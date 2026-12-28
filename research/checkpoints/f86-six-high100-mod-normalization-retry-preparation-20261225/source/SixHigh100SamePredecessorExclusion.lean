import SixFifteenFutureReturn
import ThreeTwelveFutureFrame
import Return40TwelveRows50
import Return40SixPortScalars
namespace P196.Research.SixHigh100SamePredecessorExclusion
open DecimalDigits FoldedDecimal Lychrel196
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

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

private theorem zero_high_nine (d : Nat) (hd : d≤1) (e : (9+d)/10=0) : d=0 := by omega

theorem same_six_high100_excluded
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L ((nextColumns U L))) (hR : Admissible L ((nextColumns (nextColumns U L) L)))
    (hQ : Admissible L ((nextColumns (nextColumns (nextColumns U L) L) L)))
    (hB : Admissible (L+1) (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry ((nextColumns U L)) L=0)
    (hcR : carry ((nextColumns (nextColumns U L) L)) L=0) (hcQ : carry ((nextColumns (nextColumns (nextColumns U L) L) L)) L=1)
    (hcB : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1) j≤9)
    (hi : i+1<W) (hPi : P i=2 ∨ P i=11) (hPl : carry P i=0)
    (hQi : (nextColumns (nextColumns (nextColumns U L) L) L) i=6)
    (hUl : carry U (i+1)=0) (hTl : carry ((nextColumns U L)) (i+1)=1)
    (hRl : carry ((nextColumns (nextColumns U L) L)) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry ((nextColumns U L)) (L-(i+1))=0)
    (hRh : carry ((nextColumns (nextColumns U L) L)) (L-(i+1))=0)
    (hBl : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-(i+1))=0) :
    False := by
  have hiL : i+1<L := by omega
  have next := P196.Research.SixFifteenFutureReturn.future_six_fifteen_returns_three_twelve
    ((nextColumns (nextColumns (nextColumns U L) L) L)) L i hQ hB hcQ hcB hcC hsmall hiL (Or.inl hQi) hBl hCl hBh hCh
  obtain ⟨qs,_b1,_c1,bl2,cl2,bh2,ch2⟩ := next
  have et := row_ng U L (i+1) hU hiL hcU
  have er := row_ng ((nextColumns U L)) L (i+1) hT hiL hcT
  have eq := row_ng ((nextColumns (nextColumns U L) L)) L (i+1) hR hiL hcR
  have eu := row_high U L (i+1) hU hiL
  have eth := row_high ((nextColumns U L)) L (i+1) hT hiL
  have erh := row_high ((nextColumns (nextColumns U L) L)) L (i+1) hR hiL
  simp only [Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at et
  simp only [Nat.add_assoc,Nat.reduceAdd,hTl] at er
  simp only [Nat.add_assoc,Nat.reduceAdd,hRl] at eq
  simp only [Nat.add_assoc,Nat.reduceAdd,hUh] at eu
  simp only [Nat.add_assoc,Nat.reduceAdd,hTh] at eth
  simp only [Nat.add_assoc,Nat.reduceAdd,hRh] at erh
  have ab := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bb := row_bit ((nextColumns U L)) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cb := row_bit ((nextColumns (nextColumns U L) L)) L (L-(i+2)) hR (Nat.sub_le _ _)
  have rows := P196.Research.Return40TwelveRows50Scalars.six_next_two_rows
    (U (i+1)) ((nextColumns U L) (i+1)) ((nextColumns (nextColumns U L) L) (i+1)) ((nextColumns (nextColumns (nextColumns U L) L) L) (i+1))
    (carry U (L-(i+2))) (carry ((nextColumns U L)) (L-(i+2))) (carry ((nextColumns (nextColumns U L) L)) (L-(i+2)))
    ab bb cb eu.symm eth.symm erh.symm et er eq qs
  have us : U (i+1)=10 ∨ U (i+1)=11 := by
    rcases rows with a | b
    · exact Or.inl a.1
    · exact Or.inr b.1
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i+1) (by omega)] at ep
  have pl : carry P (i+1)=P i/10 := by
    simpa only [hPl,Nat.add_zero] using row_low P i
  have eh := row_high P W (i+1) hP hi
  simp only [Nat.add_assoc,Nat.reduceAdd] at eh
  have pk := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have pd := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
  have incoming := P196.Research.Return40SixPortScalars.incoming_two_eleven
    (P (i+1)) (P i) (carry P (i+1)) (carry P (W-(i+1)))
    (carry P (W-(i+2))) (U (i+1)) (hP.2.2.1 (i+1) hi) hPi pk pd pl eh us ep
  have pnot : P (i+1)≠10 := by
    rcases incoming with ⟨_,ps⟩ | ⟨_,ps⟩
    · rcases ps with p8 | p17
      · exact fun e => (by decide : (8 : Nat)≠10) (p8.symm.trans e)
      · exact fun e => (by decide : (17 : Nat)≠10) (p17.symm.trans e)
    · rcases ps with ⟨_,p9,_,_⟩ | p18
      · exact fun e => (by decide : (9 : Nat)≠10) (p9.symm.trans e)
      · exact fun e => (by decide : (18 : Nat)≠10) (p18.symm.trans e)
  have hi2W : i+2<W := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using room_after_nonhead P W (i+1) hP hi hP0 pnot
  have hi2L : i+2<L := by omega
  have ep2 := row_grow P W (i+1) hP (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hi2W) hGrowP
  simp only [Nat.add_assoc,Nat.reduceAdd] at ep2
  rw [hPU (i+2) (by omega)] at ep2
  have pk2 := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
  have et2 := row_ng U L (i+2) hU hi2L hcU
  have er2 := row_ng ((nextColumns U L)) L (i+2) hT hi2L hcT
  have eq2 := row_ng ((nextColumns (nextColumns U L) L)) L (i+2) hR hi2L hcR
  have eu2 := row_high U L (i+2) hU hi2L
  have eth2 := row_high ((nextColumns U L)) L (i+2) hT hi2L
  have erh2 := row_high ((nextColumns (nextColumns U L) L)) L (i+2) hR hi2L
  simp only [Nat.add_assoc,Nat.reduceAdd] at et2 er2 eq2 eu2 eth2 erh2
  have cb2 := row_bit ((nextColumns (nextColumns U L) L)) L (L-(i+3)) hR (Nat.sub_le _ _)
  rcases rows with ⟨u10,t0,_r1,_q3,a0,b0,c0⟩ | ⟨u11,t2,r5,q12,a0,b0,_c1⟩
  · have ul2 : carry U (i+2)=1 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,u10,hUl,Nat.reduceDiv] using row_low U (i+1)
    have tl2 : carry ((nextColumns U L)) (i+2)=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,t0,hTl,Nat.reduceDiv] using row_low ((nextColumns U L)) (i+1)
    rw [ul2] at et2
    rw [tl2,Nat.add_zero] at er2
    rw [a0] at eu2
    rw [b0] at eth2
    rw [c0] at erh2
    have small := P196.Research.Return40SixPortScalars.triple_000_small
      _ _ _ _ _ _ eu2.symm eth2.symm erh2.symm et2 er2
    have ps : P (i+1)=8 ∨ P (i+1)=17 := by
      rcases incoming with ⟨_,ps⟩ | ⟨une,_⟩
      · exact ps
      · exact False.elim ((by decide : (10 : Nat)≠11) (u10.symm.trans une))
    have ps' : P (i+1)=8 ∨ P (i+1)=17 ∨ P (i+1)=18 := by
      rcases ps with p8 | p17
      · exact Or.inl p8
      · exact Or.inr (Or.inl p17)
    have lower := P196.Research.Return40SixPortScalars.tail_eight_seventeen_eighteen_lower
      (P (i+2)) (carry P (i+2)) (P (i+1)) (carry P (W-(i+2))) (U (i+2)) ps' pk2 ep2
    exact (by decide : ¬ ((7 : Nat)≤1)) (Nat.le_trans lower small)
  · have ul2 : carry U (i+2)=1 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,u11,hUl,Nat.reduceDiv] using row_low U (i+1)
    have tl2 : carry ((nextColumns U L)) (i+2)=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,t2,hTl,Nat.reduceDiv] using row_low ((nextColumns U L)) (i+1)
    have rl2 : carry ((nextColumns (nextColumns U L) L)) (i+2)=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,r5,hRl,Nat.reduceDiv] using row_low ((nextColumns (nextColumns U L) L)) (i+1)
    rw [ul2] at et2
    rw [tl2,Nat.add_zero] at er2
    rw [rl2,Nat.add_zero] at eq2
    rw [a0] at eu2
    rw [b0] at eth2
    have future := P196.Research.ThreeTwelveFutureFrame.future_three_twelve_next_frame
      ((nextColumns (nextColumns (nextColumns U L) L) L)) L (i+1) hQ hB hcQ hcB hcC hsmall
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hi2L) (Or.inr q12)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bl2)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cl2)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bh2)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using ch2)
    have support : (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=1 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=6 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=10 ∨ (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=15 := by
      rcases future.2.2.2.2 with a | b | c | d
      · exact Or.inl (by simpa only [Nat.add_assoc,Nat.reduceAdd] using a.1)
      · exact Or.inr (Or.inl (by simpa only [Nat.add_assoc,Nat.reduceAdd] using b.1))
      · exact Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_assoc,Nat.reduceAdd] using c.1)))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_assoc,Nat.reduceAdd] using d.1)))
    clear future
    have small := P196.Research.Return40SixPortScalars.low_ut_future_support_bound
      _ _ _ _ _ _ _ cb2 eu2.symm eth2.symm et2 er2 eq2 support
    rcases incoming with ⟨une,_⟩ | ⟨_,⟨_p2,p9,l0,k0⟩|p18⟩
    · exact (by decide : (10 : Nat)≠11) (une.symm.trans u11)
    · have d0 := zero_high_nine (carry P (W-(i+2))) pd
        (by simpa only [p9,k0] using eh.symm)
      have lnext : carry P (i+2)=0 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd,p9,l0,Nat.reduceDiv] using row_low P (i+1)
      simp only [lnext,p9,d0,Nat.add_zero,Nat.reduceMod] at ep2
      have lower : 9≤U (i+2) := by omega
      exact (by decide : ¬ ((9 : Nat)≤7)) (Nat.le_trans lower small)
    · have lower := P196.Research.Return40SixPortScalars.eighteen_tail_eight
        (P (i+2)) (carry P (i+2)) (carry P (W-(i+2))) (U (i+2)) pk2
        (by simpa only [p18] using ep2)
      exact (by decide : ¬ ((8 : Nat)≤7)) (Nat.le_trans lower small)

#print axioms same_six_high100_excluded
theorem same_actual_head_six_high100_excluded
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L ((nextColumns U L))) (hR : Admissible L ((nextColumns (nextColumns U L) L)))
    (hQ : Admissible L ((nextColumns (nextColumns (nextColumns U L) L) L)))
    (hB : Admissible (L+1) (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L))
    (_hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hA0 : A 0=9) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hcU : carry U L=0) (hcT : carry ((nextColumns U L)) L=0)
    (hcR : carry ((nextColumns (nextColumns U L) L)) L=0) (hcQ : carry ((nextColumns (nextColumns (nextColumns U L) L) L)) L=1)
    (hcB : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1) j≤9)
    (hi : i+1<W) (hPi : P i=2 ∨ P i=11) (hPl : carry P i=0)
    (hQi : (nextColumns (nextColumns (nextColumns U L) L) L) i=6)
    (hUl : carry U (i+1)=0) (hTl : carry ((nextColumns U L)) (i+1)=1)
    (hRl : carry ((nextColumns (nextColumns U L) L)) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry ((nextColumns U L)) (L-(i+1))=0)
    (hRh : carry ((nextColumns (nextColumns U L) L)) (L-(i+1))=0)
    (hBl : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-(i+1))=0) :
    False := by
  have head := folded_emission_overflow A V 0 hA.1 hGrowA
  rw [hAP 0 (Nat.zero_lt_succ V)] at head
  have hP0 : P 0=10 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hGrowA,hA0,
      carry,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using head
  exact same_six_high100_excluded P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hi hPi hPl hQi hUl hTl hRl hUh hTh hRh hBl hCl hBh hCh

#print axioms same_actual_head_six_high100_excluded
end P196.Research.SixHigh100SamePredecessorExclusion
