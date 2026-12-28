import OneTenLow011High100NextPorts

namespace P196.Research.OneTenEightSeventeenNinePhase
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

def NineBoundary (P U : Nat → Nat) (W L i : Nat) : Prop :=
  i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0

def TripleNine (U : Nat → Nat) (L i : Nat) : Prop :=
  U i=9 ∧ nextColumns U L i=9 ∧
  nextColumns (nextColumns U L) L i=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L i=9

def PhaseSwap (p z : Nat) : Prop :=
  ((p=1 ∨ p=10) ∧ (z=8 ∨ z=17)) ∨
  ((p=8 ∨ p=17) ∧ (z=1 ∨ z=10))

private theorem terminal_four_port (p u : Nat)
    (hp : (p=1 ∨ p=10) ∨ (p=8 ∨ p=17))
    (e : u=(10+p/10)%10+(p+1)%10) : u≤9 := by
  rcases hp with (rfl | rfl) | (rfl | rfl) <;>
    simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] at e <;> omega

private theorem grow_ten_head_has_zero_first_carry
    (P U : Nat → Nat) (W : Nat)
    (hW : 0<W) (hg : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10) : carry U 1=0 := by
  have pl1 : carry P 1=1 := by
    simp only [carry,hP0,Nat.add_zero,Nat.reduceDiv]
  have outer := next_column_overflow_outer P W hW hg
  rw [hPU 0 (Nat.zero_lt_succ W),pl1,hP0] at outer
  have u0 : U 0=1 := by omega
  simp only [carry,u0,Nat.add_zero,Nat.reduceDiv]

private theorem boundary_has_successor_room
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10) (h : NineBoundary P U W L i) : i+2<W := by
  obtain ⟨hi,ps,pl,_ph,_ul,_tl,_rl,uh,_th,_rh⟩ := h
  by_cases room : i+2<W
  · exact room
  · have width : W=i+2 := by omega
    have atHead := hP.2.2.2.1 (i+1) hi
    have headIndex : W-1-(i+1)=0 := by omega
    rw [headIndex,hP0] at atHead
    have nextBit := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
    have ph := row_high P W (i+1) hP hi
    simp only [Nat.add_assoc,Nat.reduceAdd,atHead] at ph
    have backOne : carry P (W-(i+1))=1 := by omega
    have ep := row_grow P W i hP hi hGrowP
    rw [hPU (i+1) (by omega),atHead,pl,backOne] at ep
    have small := terminal_four_port (P i) (U (i+1)) ps ep
    have firstZero := grow_ten_head_has_zero_first_carry P U W hP.1 hGrowP hPU hP0
    have high := row_high U L (i+1) hU (by omega)
    have backIndex : L-(i+2)=1 := by omega
    simp only [Nat.add_assoc,Nat.reduceAdd,uh,backIndex,firstZero,Nat.add_zero] at high
    omega

private theorem eight_seventeen_nine_ports (p z low back after : Nat)
    (hp : p=8 ∨ p=17) (hz : z≤18) (hb : back≤1) (ha : after≤1)
    (hl : low=p/10) (eh : back=(z+after)/10)
    (e : 9=(z+low)%10+(p+back)%10) :
    (z=1 ∧ back=0 ∧ (z+low)/10=0) ∨
    (z=10 ∧ back=1 ∧ (z+low)/10=1) := by
  have bc : back=0 ∨ back=1 := by omega
  rcases hp with rfl | rfl <;> rcases bc with rfl | rfl
  · have low0 : low=0 := by omega
    have small : z<10 := by omega
    simp only [low0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at e
    rw [Nat.mod_eq_of_lt small] at e
    have z1 : z=1 := by omega
    exact Or.inl ⟨z1,rfl,by simp only [z1,low0,Nat.reduceAdd,Nat.reduceDiv]⟩
  · have low0 : low=0 := by omega
    have z10 : 10≤z := by
      by_cases enough : 10≤z
      · exact enough
      · have z9 : z=9 := by omega
        simp only [z9,low0,Nat.reduceAdd,Nat.reduceMod] at e
        omega
    have zmod : z%10=z-10 := by
      rw [Nat.mod_eq_sub_mod z10,Nat.mod_eq_of_lt (by omega : z-10<10)]
    simp only [low0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,zmod] at e
    have zval : z=10 := by omega
    exact Or.inr ⟨zval,rfl,by simp only [zval,low0,Nat.reduceAdd,Nat.reduceDiv]⟩
  · have low1 : low=1 := by omega
    have small : z+1<10 := by
      by_cases enough : z+1<10
      · exact enough
      · have z9 : z=9 := by omega
        simp only [z9,low1,Nat.reduceAdd,Nat.reduceMod] at e
        omega
    simp only [low1,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at e
    rw [Nat.mod_eq_of_lt small] at e
    have z1 : z=1 := by omega
    exact Or.inl ⟨z1,rfl,by simp only [z1,low1,Nat.reduceAdd,Nat.reduceDiv]⟩
  · have low1 : low=1 := by omega
    have z10 : 10≤z+1 := by omega
    have zmod : (z+1)%10=z+1-10 := by
      rw [Nat.mod_eq_sub_mod z10,Nat.mod_eq_of_lt (by omega : z+1-10<10)]
    simp only [low1,Nat.reduceAdd,Nat.reduceMod,zmod] at e
    have zval : z=10 := by omega
    exact Or.inr ⟨zval,rfl,by simp only [zval,low1,Nat.reduceAdd,Nat.reduceDiv]⟩

private theorem triple_nine_transport
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i+1<L)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (ul : carry U (i+1)=0)
    (tl : carry (nextColumns U L) (i+1)=1)
    (rl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (uh : carry U (L-(i+1))=1)
    (th : carry (nextColumns U L) (L-(i+1))=0)
    (rh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0)
    (u9 : U (i+1)=9) :
    TripleNine U L (i+1) ∧
    carry U (i+2)=0 ∧ carry (nextColumns U L) (i+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
    carry U (L-(i+2))=1 ∧
    carry (nextColumns U L) (L-(i+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 := by
  have a := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have b := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have c := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have eu := row_high U L (i+1) hU hi
  simp only [Nat.add_assoc,Nat.reduceAdd,uh,u9] at eu
  have a1 : carry U (L-(i+2))=1 := by omega
  have et := row_ng U L (i+1) hU hi hcU
  have t9 : nextColumns U L (i+1)=9 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u9,ul,a1,Nat.reduceMod] using et
  have etHigh := row_high (nextColumns U L) L (i+1) hT hi
  simp only [Nat.add_assoc,Nat.reduceAdd,th,t9] at etHigh
  have b0 : carry (nextColumns U L) (L-(i+2))=0 := by omega
  have er := row_ng (nextColumns U L) L (i+1) hT hi hcT
  have r9 : nextColumns (nextColumns U L) L (i+1)=9 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,t9,tl,b0,Nat.reduceMod] using er
  have erHigh := row_high (nextColumns (nextColumns U L) L) L (i+1) hR hi
  simp only [Nat.add_assoc,Nat.reduceAdd,rh,r9] at erHigh
  have c0 : carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 := by omega
  have eq := row_ng (nextColumns (nextColumns U L) L) L (i+1) hR hi hcR
  have q9 : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,r9,rl,c0,Nat.reduceMod] using eq
  have ulAfter : carry U (i+2)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u9,ul,Nat.reduceDiv] using row_low U (i+1)
  have tlAfter : carry (nextColumns U L) (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,t9,tl,Nat.reduceDiv] using row_low (nextColumns U L) (i+1)
  have rlAfter : carry (nextColumns (nextColumns U L) L) (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,r9,rl,Nat.reduceDiv] using row_low (nextColumns (nextColumns U L) L) (i+1)
  exact ⟨⟨u9,t9,r9,q9⟩,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩

theorem same_one_ten_eight_seventeen_phase_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (h : NineBoundary P U W L i) :
    i+2<W ∧
    (U (i+1)=9 →
      NineBoundary P U W L (i+1) ∧ TripleNine U L (i+1) ∧
      PhaseSwap (P i) (P (i+1))) := by
  have room := boundary_has_successor_room P U W L i hP hU hLW hGrowP hPU hP0 h
  refine ⟨room,?_⟩
  intro u9
  obtain ⟨hi,ps,pl,_ph,ul,tl,rl,uh,th,rh⟩ := h
  have triple := triple_nine_transport U L i hU hT hR (by omega)
    hcU hcT hcR ul tl rl uh th rh u9
  obtain ⟨nines,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩ := triple
  have plEquation := row_low P (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd,pl] at plEquation
  rcases ps with first | second
  · have result := P196.Research.OneTenLow011High100NextPorts.same_one_ten_low011_high100_next_ports
      P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      hi first pl ul tl rl uh th rh
    obtain ⟨_room,_lower,_upper,_a,_b,_c,_rows,ports,_ul,_tl,_rl,_pl⟩ := result
    rcases ports with ⟨_nine,⟨z8,back0⟩|⟨z17,back1⟩⟩ |
      ⟨u10,_ports10⟩ | ⟨u11,_ports11⟩
    · have lowAfter : carry P (i+2)=0 := by
        rcases first with p1 | p10
        · simpa only [z8,p1,Nat.reduceDiv,Nat.reduceAdd] using plEquation
        · simpa only [z8,p10,Nat.reduceDiv,Nat.reduceAdd] using plEquation
      have lowMatch : carry P (i+2)=P (i+1)/10 := by
        simpa only [z8,Nat.reduceDiv] using lowAfter
      have backMatch : carry P (W-(i+1))=P (i+1)/10 := by
        simpa only [z8,Nat.reduceDiv] using back0
      exact ⟨⟨room,Or.inr (Or.inl z8),lowMatch,backMatch,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩,
        nines,Or.inl ⟨first,Or.inl z8⟩⟩
    · have lowAfter : carry P (i+2)=1 := by
        rcases first with p1 | p10
        · simpa only [z17,p1,Nat.reduceDiv,Nat.reduceAdd] using plEquation
        · simpa only [z17,p10,Nat.reduceDiv,Nat.reduceAdd] using plEquation
      have lowMatch : carry P (i+2)=P (i+1)/10 := by
        simpa only [z17,Nat.reduceDiv] using lowAfter
      have backMatch : carry P (W-(i+1))=P (i+1)/10 := by
        simpa only [z17,Nat.reduceDiv] using back1
      exact ⟨⟨room,Or.inr (Or.inr z17),lowMatch,backMatch,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩,
        nines,Or.inl ⟨first,Or.inr z17⟩⟩
    · omega
    · omega
  · have backBit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
    have afterBit := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
    have high := row_high P W (i+1) hP hi
    simp only [Nat.add_assoc,Nat.reduceAdd] at high
    have ep := row_grow P W i hP hi hGrowP
    rw [hPU (i+1) (by omega),u9] at ep
    have ports := eight_seventeen_nine_ports (P i) (P (i+1)) (carry P (i+1))
      (carry P (W-(i+1))) (carry P (W-(i+2)))
      second (hP.2.2.1 (i+1) hi) backBit afterBit pl high ep
    rcases ports with ⟨z1,back0,low0⟩ | ⟨z10,back1,low1⟩
    · have lowAfter : carry P (i+2)=0 := by
        have pe := row_low P (i+1)
        exact pe.trans low0
      have lowMatch : carry P (i+2)=P (i+1)/10 := by
        simpa only [z1,Nat.reduceDiv] using lowAfter
      have backMatch : carry P (W-(i+1))=P (i+1)/10 := by
        simpa only [z1,Nat.reduceDiv] using back0
      exact ⟨⟨room,Or.inl (Or.inl z1),lowMatch,backMatch,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩,
        nines,Or.inr ⟨second,Or.inl z1⟩⟩
    · have lowAfter : carry P (i+2)=1 := by
        have pe := row_low P (i+1)
        exact pe.trans low1
      have lowMatch : carry P (i+2)=P (i+1)/10 := by
        simpa only [z10,Nat.reduceDiv] using lowAfter
      have backMatch : carry P (W-(i+1))=P (i+1)/10 := by
        simpa only [z10,Nat.reduceDiv] using back1
      exact ⟨⟨room,Or.inl (Or.inr z10),lowMatch,backMatch,ulAfter,tlAfter,rlAfter,a1,b0,c0⟩,
        nines,Or.inr ⟨second,Or.inr z10⟩⟩

theorem same_one_ten_eight_seventeen_first_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (h : NineBoundary P U W L i) :
    ∃ j, i≤j ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j → NineBoundary P U W L k) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) := by
  have descend : ∀ fuel j, W-j=fuel → NineBoundary P U W L j →
      ∃ exit, j≤exit ∧ exit+2<W ∧ U (exit+1)≠9 ∧
        (∀ k, j≤k → k≤exit → NineBoundary P U W L k) ∧
        (∀ k, j<k → k≤exit → TripleNine U L k) ∧
        (∀ k, j≤k → k<exit → PhaseSwap (P k) (P (k+1))) := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro j measured state
      have step := same_one_ten_eight_seventeen_phase_step P U W L j
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
      by_cases nine : U (j+1)=9
      · obtain ⟨nextState,nextTriple,swap⟩ := step.2 nine
        have smaller : W-(j+1)<fuel := by
          have room := state.1
          omega
        obtain ⟨exit,after,room,notNine,states,nines,swaps⟩ :=
          ih (W-(j+1)) smaller (j+1) rfl nextState
        refine ⟨exit,by omega,room,notNine,?_,?_,?_⟩
        · intro k lower upper
          by_cases atStart : k=j
          · simpa only [atStart] using state
          · exact states k (by omega) upper
        · intro k lower upper
          by_cases atNext : k=j+1
          · simpa only [atNext] using nextTriple
          · exact nines k (by omega) upper
        · intro k lower upper
          by_cases atStart : k=j
          · simpa only [atStart] using swap
          · exact swaps k (by omega) upper
      · refine ⟨j,Nat.le_refl j,step.1,nine,?_,?_,?_⟩
        · intro k lower upper
          have same : k=j := Nat.le_antisymm upper lower
          simpa only [same] using state
        · intro k lower upper
          omega
        · intro k lower upper
          omega
  exact descend (W-i) i rfl h

#print axioms same_one_ten_eight_seventeen_phase_step
#print axioms same_one_ten_eight_seventeen_first_exit
end P196.Research.OneTenEightSeventeenNinePhase
