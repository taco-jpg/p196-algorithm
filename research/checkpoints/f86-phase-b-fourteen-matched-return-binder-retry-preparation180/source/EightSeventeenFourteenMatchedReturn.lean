import EightSeventeenMatchedExitConnection

namespace P196.Research.EightSeventeenFourteenMatchedReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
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

private theorem low111_high000_ports (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (ehU : (u+a)/10=0) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    (u=0 ∨ u=1 ∨ u=4 ∨ u=9) ∧
    (u=9 → t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0) := by
  have upper : u≤9 := by omega
  have tUpper : t≤9 := by omega
  have rUpper : r≤9 := by omega
  have nine : u=9 → t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0 := by
    intro u9
    have a0 : a=0 := by omega
    have t9 : t=9 := by
      simpa only [u9,a0,Nat.reduceAdd,Nat.reduceMod] using et
    have b0 : b=0 := by omega
    have r9 : r=9 := by
      simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
    have c0 : c=0 := by omega
    have q9 : q=9 := by
      simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
    exact ⟨t9,r9,q9,a0,b0,c0⟩
  refine ⟨?_,nine⟩
  by_cases u9 : u=9
  · exact Or.inr (Or.inr (Or.inr u9))
  · have uSmall : u+1<10 := by omega
    have uaSmall : u+a<10 := by omega
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    have linear : t=2*u+1+a := by omega
    by_cases t9 : t=9
    · have u4 : u=4 := by omega
      exact Or.inr (Or.inr (Or.inl u4))
    · have tSmall : t+1<10 := by omega
      have tbSmall : t+b<10 := by omega
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      have low : u≤1 := by omega
      have cases : u=0 ∨ u=1 := by omega
      rcases cases with zero | one
      · exact Or.inl zero
      · exact Or.inr (Or.inl one)

private theorem matched_eight_not_head (p back : Nat)
    (_hb : back≤1) (hp : p=8+9*back) : p≠10 := by
  omega

private theorem base_eight_successor_is_nine (u next : Nat)
    (values : u=0 ∨ u=1 ∨ u=4 ∨ u=9)
    (ports : u=8+next ∨ u+1=8 ∨ u=18) : u=9 := by
  omega

private theorem strict_width_cases (i W : Nat)
    (room : i+1<W) : i+2<W ∨ W=i+2 := by
  omega

private theorem terminal_reflection_index (i W : Nat)
    (terminal : W=i+2) : W-1-(i+1)=0 := by
  omega

def FourteenSuccessorRows (u t r q a b c : Nat) : Prop :=
  (u=9 ∧ t=0 ∧ r=1+b ∧ q=3+2*b+c ∧ a=1) ∨
  (u=10 ∧ t=1+a ∧ r=3+2*a+b ∧ q=7+4*a+2*b+c) ∨
  (u=11 ∧ t=3 ∧ r=7+b ∧ q=15+2*b+c ∧ a=0) ∨
  (u=11 ∧ t=4 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0) ∨
  (u=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0)

private theorem low111_high100_ports (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hu : u≤16)
    (ehU : (u+a)/10=1) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    FourteenSuccessorRows u t r q a b c := by
  have lower : 9≤u := by omega
  have tUpper : t≤9 := by omega
  have rUpper : r≤9 := by omega
  by_cases u9 : u=9
  · have a1 : a=1 := by omega
    have t0 : t=0 := by
      simpa only [u9,a1,Nat.reduceAdd,Nat.reduceMod] using et
    have tbSmall : t+b<10 := by omega
    have tSmall : t+1<10 := by omega
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
    have rValue : r=1+b := by omega
    have rSmall : r+1<10 := by omega
    have rcSmall : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
    exact Or.inl ⟨u9,t0,rValue,by omega,a1⟩
  · have uLower : 10≤u := by omega
    have uMod : (u+1)%10=u-9 := by omega
    have uaMod : (u+a)%10=u+a-10 := by omega
    rw [uMod,uaMod] at et
    have linear : t+19=2*u+a := by omega
    by_cases t9 : t=9
    · have u14 : u=14 := by omega
      have a0 : a=0 := by omega
      have b0 : b=0 := by omega
      have r9 : r=9 := by
        simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
      have c0 : c=0 := by omega
      have q9 : q=9 := by
        simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u14,t9,r9,q9,a0,b0,c0⟩)))
    · have tSmall : t+1<10 := by omega
      have tbSmall : t+b<10 := by omega
      rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
      have rValue : r=2*t+1+b := by omega
      have tBound : t≤4 := by omega
      have values : u=10 ∨ u=11 := by omega
      rcases values with u10 | u11
      · have tValue : t=1+a := by omega
        have rValue : r=3+2*a+b := by omega
        have rSmall : r+1<10 := by omega
        have rcSmall : r+c<10 := by omega
        rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
        exact Or.inr (Or.inl ⟨u10,tValue,rValue,by omega⟩)
      · have tValue : t=3+a := by omega
        have aCases : a=0 ∨ a=1 := by omega
        rcases aCases with a0 | a1
        · have t3 : t=3 := by omega
          have rValue : r=7+b := by omega
          have rSmall : r+1<10 := by omega
          have rcSmall : r+c<10 := by omega
          rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
          exact Or.inr (Or.inr (Or.inl ⟨u11,t3,rValue,by omega,a0⟩))
        · have t4 : t=4 := by omega
          have b0 : b=0 := by omega
          have r9 : r=9 := by omega
          have c0 : c=0 := by omega
          have q9 : q=9 := by
            simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u11,t4,r9,q9,a1,b0,c0⟩)))

private theorem fourteen_successor_values (u t r q a b c : Nat)
    (h : FourteenSuccessorRows u t r q a b c) :
    u=9 ∨ u=10 ∨ u=11 ∨ u=14 := by
  rcases h with ⟨h,_,_,_,_⟩ | ⟨h,_,_,_⟩ | ⟨h,_,_,_,_⟩ |
    ⟨h,_,_,_,_,_,_⟩ | ⟨h,_,_,_,_,_,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem fourteen_from_exit_rows (u t r q a b c : Nat)
    (h : ExitRows u t r q a b c) (h14 : u=14) :
    t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0 := by
  rcases h with ⟨h10,_,_,_⟩ | ⟨h11,_,_,_⟩ |
    ⟨h12,_,_,_,_,_,_⟩ | ⟨_h14,t9,r9,q9,a1,b0,c0⟩
  · omega
  · omega
  · omega
  · exact ⟨t9,r9,q9,a1,b0,c0⟩

private theorem next_base_nonhead (p base back : Nat)
    (bases : base=3 ∨ base=4 ∨ base=5 ∨ base=8)
    (_bit : back≤1) (value : p=base+9*back) : p≠10 := by
  omega

private theorem fourteen_next_base (u base : Nat)
    (values : u=9 ∨ u=10 ∨ u=11 ∨ u=14) (sum : u=6+base) :
    base=3 ∨ base=4 ∨ base=5 ∨ base=8 := by
  omega

private theorem fourteen_successor_not_mismatch (u : Nat)
    (values : u=9 ∨ u=10 ∨ u=11 ∨ u=14) :
    u+1≠6 ∧ u≠16 := by
  omega

private theorem fourteen_successor_low (u : Nat)
    (values : u=9 ∨ u=10 ∨ u=11 ∨ u=14) : (u+1)/10=1 := by
  omega

private theorem fourteen_from_successor_rows (u t r q a b c : Nat)
    (h : FourteenSuccessorRows u t r q a b c) (h14 : u=14) :
    t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0 := by
  rcases h with ⟨h9,_,_,_,_⟩ | ⟨h10,_,_,_⟩ | ⟨h11,_,_,_,_⟩ |
    ⟨h11,_,_,_,_,_,_⟩ | ⟨_h14,t9,r9,q9,a0,b0,c0⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨t9,r9,q9,a0,b0,c0⟩

theorem same_eight_low111_high000_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i<W) (matched : Matched P W i 8)
    (ul : carry U (i+1)=1)
    (tl : carry (nextColumns U L) (i+1)=1)
    (rl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (uh : carry U (L-(i+1))=0)
    (th : carry (nextColumns U L) (L-(i+1))=0)
    (rh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+1<W ∧ U (i+1)=9 ∧
    nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    Matched P W (i+1) 1 ∧
    carry U (i+2)=1 ∧ carry (nextColumns U L) (i+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
    carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    (i+2<W ∨ W=i+2) ∧
    (W=i+2 → P (i+1)=10) := by
  have backBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have nonhead : P i≠10 := matched_eight_not_head (P i) (carry P (W-i)) backBit matched.1
  have room : i+1<W := room_after_nonhead P W i hP hi hP0 nonhead
  have roomL : i+1<L := by
    rw [hLW]
    exact Nat.lt_trans room (Nat.lt_succ_self W)
  have aBit := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cBit := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have highU := row_high U L (i+1) hU roomL
  have highT := row_high (nextColumns U L) L (i+1) hT roomL
  have highR := row_high (nextColumns (nextColumns U L) L) L (i+1) hR roomL
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at highU
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at highT
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at highR
  have emitU := row_ng U L (i+1) hU roomL hcU
  have emitT := row_ng (nextColumns U L) L (i+1) hT roomL hcT
  have emitR := row_ng (nextColumns (nextColumns U L) L) L (i+1) hR roomL hcR
  simp only [Nat.add_assoc,Nat.reduceAdd,ul] at emitU
  simp only [Nat.add_assoc,Nat.reduceAdd,tl] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,rl] at emitR
  have ports := low111_high000_ports
    (U (i+1)) (nextColumns U L (i+1))
    (nextColumns (nextColumns U L) L (i+1))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    aBit bBit cBit highU.symm highT.symm highR.symm emitU emitT emitR
  have ancestor := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W i 8 hP room hGrowP hPU (by decide) matched
  have u9 : U (i+1)=9 := by
    rcases ancestor.2 with ⟨nextBase,_bound,_match,sum⟩ |
      ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · exact base_eight_successor_is_nine _ nextBase ports.1 (Or.inl sum)
    · exact base_eight_successor_is_nine _ 0 ports.1 (Or.inr (Or.inl sum))
    · exact base_eight_successor_is_nine _ 0 ports.1 (Or.inr (Or.inr sum))
  have nextMatch : Matched P W (i+1) 1 := by
    rcases ancestor.2 with ⟨nextBase,_bound,nextMatch,sum⟩ |
      ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · have one : nextBase=1 := by
        have equality : 8+nextBase=8+1 := sum.symm.trans u9
        exact Nat.add_left_cancel equality
      simpa only [one] using nextMatch
    · have impossible : ¬((9:Nat)+1=8) := by decide
      exact False.elim (impossible (by simpa only [u9] using sum))
    · have impossible : ¬((9:Nat)=18) := by decide
      exact False.elim (impossible (by simpa only [u9] using sum))
  obtain ⟨t9,r9,q9,a0,b0,c0⟩ := ports.2 u9
  have ulAfter : carry U (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u9,ul,Nat.reduceDiv] using row_low U (i+1)
  have tlAfter : carry (nextColumns U L) (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,t9,tl,Nat.reduceDiv] using row_low (nextColumns U L) (i+1)
  have rlAfter : carry (nextColumns (nextColumns U L) L) (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,r9,rl,Nat.reduceDiv] using
      row_low (nextColumns (nextColumns U L) L) (i+1)
  refine ⟨room,u9,t9,r9,q9,nextMatch,ulAfter,tlAfter,rlAfter,a0,b0,c0,strict_width_cases i W room,?_⟩
  intro terminal
  have reflection := hP.2.2.2.1 (i+1) room
  have index := terminal_reflection_index i W terminal
  rw [index,hP0] at reflection
  exact reflection

theorem same_phase_b_fourteen_matched_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hBoundary : NineBoundary P U W L i)
    (hPhaseB : P i=8 ∨ P i=17) (notNine : U (i+1)≠9) :
    ((i+2<W ∧
    (U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14) ∧
    ((P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) ∧
    carry U (L-(i+2))≤1 ∧
    carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    ExitRows (U (i+1)) (nextColumns U L (i+1))
      (nextColumns (nextColumns U L) L (i+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
      (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∧
    carry U (i+2)=1 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10) ∧
    (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (i+1)=base+8 ∧ Matched P W (i+1) base ∧
      (CarryTransfer base (P ((i+1) + 1)) (carry P ((i+1) + 2)) (carry P (W - (i+1)))
      (carry P (W - ((i+1) + 1))) (carry P (W - ((i+1) + 2))) (U ((i+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((i+1) + 1) nextBase ∧ U ((i+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((i+1) + 1) ∧ U ((i+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((i+1) + 1) ∧ U ((i+1) + 1) = base + 10))) ∧
      U ((i+1)+1)≤base+10)) ∧
    (U (i+1)=14 → (nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    i+3<W ∧
    FourteenSuccessorRows (U (i+2)) (nextColumns U L (i+2))
      (nextColumns (nextColumns U L) L (i+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (i+2))
      (carry U (L-(i+3))) (carry (nextColumns U L) (L-(i+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(i+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (i+2) base ∧ U (i+2)=6+base) ∧
    carry U (L-(i+3))≤1 ∧
    carry (nextColumns U L) (L-(i+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+3))≤1 ∧
    carry U (i+3)=1 ∧
    carry (nextColumns U L) (i+3)=(nextColumns U L (i+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+3)=
      (nextColumns (nextColumns U L) L (i+2)+1)/10 ∧
    (U (i+2)=14 → ((i+2)+1<W ∧ U ((i+2)+1)=9 ∧
    nextColumns U L ((i+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((i+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((i+2)+1)=9 ∧
    Matched P W ((i+2)+1) 1 ∧
    carry U ((i+2)+2)=1 ∧ carry (nextColumns U L) ((i+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((i+2)+2)=1 ∧
    carry U (L-((i+2)+2))=0 ∧ carry (nextColumns U L) (L-((i+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((i+2)+2))=0 ∧
    ((i+2)+2<W ∨ W=(i+2)+2) ∧
    (W=(i+2)+2 → P ((i+2)+1)=10))))) := by
  have previous := P196.Research.EightSeventeenMatchedExitConnection.same_phase_b_exit_matched_successor
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hBoundary hPhaseB notNine
  refine ⟨previous,?_⟩
  intro exitFourteen
  obtain ⟨room,_values,_ports,_aBit,_bBit,_cBit,exitRows,ul,tl,rl⟩ := previous.1
  obtain ⟨tNine,rNine,qNine,uh,th,rh⟩ := fourteen_from_exit_rows
    (U (i+1)) (nextColumns U L (i+1))
    (nextColumns (nextColumns U L) L (i+1))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2))) exitRows exitFourteen
  have tlOne : carry (nextColumns U L) (i+2)=1 := by
    simpa only [tNine,Nat.reduceAdd,Nat.reduceDiv] using tl
  have rlOne : carry (nextColumns (nextColumns U L) L) (i+2)=1 := by
    simpa only [rNine,Nat.reduceAdd,Nat.reduceDiv] using rl
  obtain ⟨base,_bases,sum,_matched,step,bound⟩ := previous.2
  have baseSix : base=6 := by
    have equality : base+8=6+8 := sum.symm.trans exitFourteen
    exact Nat.add_right_cancel equality
  have upper : U (i+2)≤16 := by
    simpa only [baseSix,Nat.add_assoc,Nat.reduceAdd] using bound
  have roomL : i+2<L := by
    rw [hLW]
    exact Nat.lt_trans room (Nat.lt_succ_self W)
  have aBit := row_bit U L (L-(i+3)) hU (Nat.sub_le _ _)
  have bBit := row_bit (nextColumns U L) L (L-(i+3)) hT (Nat.sub_le _ _)
  have cBit := row_bit (nextColumns (nextColumns U L) L) L (L-(i+3)) hR (Nat.sub_le _ _)
  have highU := row_high U L (i+2) hU roomL
  have highT := row_high (nextColumns U L) L (i+2) hT roomL
  have highR := row_high (nextColumns (nextColumns U L) L) L (i+2) hR roomL
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at highU
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at highT
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at highR
  have emitU := row_ng U L (i+2) hU roomL hcU
  have emitT := row_ng (nextColumns U L) L (i+2) hT roomL hcT
  have emitR := row_ng (nextColumns (nextColumns U L) L) L (i+2) hR roomL hcR
  simp only [Nat.add_assoc,Nat.reduceAdd,ul] at emitU
  simp only [Nat.add_assoc,Nat.reduceAdd,tlOne] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,rlOne] at emitR
  have rows := low111_high100_ports
    (U (i+2)) (nextColumns U L (i+2))
    (nextColumns (nextColumns U L) L (i+2))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2))
    (carry U (L-(i+3))) (carry (nextColumns U L) (L-(i+3)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+3)))
    aBit bBit cBit upper highU.symm highT.symm highR.symm emitU emitT emitR
  have values := fourteen_successor_values _ _ _ _ _ _ _ rows
  have matchedNext : ∃ nextBase, (nextBase=3 ∨ nextBase=4 ∨ nextBase=5 ∨ nextBase=8) ∧
      Matched P W (i+2) nextBase ∧ U (i+2)=6+nextBase := by
    rcases step.2 with ⟨nextBase,_nextBound,nextMatch,nextSum⟩ |
      ⟨_lower,nextSum⟩ | ⟨_upper,nextSum⟩
    · have relation : U (i+2)=6+nextBase := by
        simpa only [baseSix,Nat.add_assoc,Nat.reduceAdd] using nextSum
      refine ⟨nextBase,fourteen_next_base _ _ values relation,?_,relation⟩
      simpa only [Nat.add_assoc,Nat.reduceAdd] using nextMatch
    · exact False.elim ((fourteen_successor_not_mismatch _ values).1
        (by simpa only [baseSix,Nat.add_assoc,Nat.reduceAdd] using nextSum))
    · exact False.elim ((fourteen_successor_not_mismatch _ values).2
        (by simpa only [baseSix,Nat.add_assoc,Nat.reduceAdd] using nextSum))
  have nextRoom : i+3<W := by
    obtain ⟨nextBase,nextBases,nextMatch,_relation⟩ := matchedNext
    have backBit := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
    have nonhead : P (i+2)≠10 :=
      next_base_nonhead _ _ _ nextBases backBit nextMatch.1
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      room_after_nonhead P W (i+2) hP room hP0 nonhead
  have ulAfter : carry U (i+3)=1 := by
    have low : carry U (i+3)=(U (i+2)+1)/10 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,ul] using row_low U (i+2)
    exact low.trans (fourteen_successor_low _ values)
  have tlAfter : carry (nextColumns U L) (i+3)=(nextColumns U L (i+2)+1)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,tlOne] using row_low (nextColumns U L) (i+2)
  have rlAfter : carry (nextColumns (nextColumns U L) L) (i+3)=
      (nextColumns (nextColumns U L) L (i+2)+1)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,rlOne] using
      row_low (nextColumns (nextColumns U L) L) (i+2)
  refine ⟨qNine,nextRoom,rows,matchedNext,aBit,bBit,cBit,ulAfter,tlAfter,rlAfter,?_⟩
  intro nextFourteen
  obtain ⟨tNineNext,rNineNext,_qNineNext,aZero,bZero,cZero⟩ := fourteen_from_successor_rows
    (U (i+2)) (nextColumns U L (i+2))
    (nextColumns (nextColumns U L) L (i+2))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2))
    (carry U (L-(i+3))) (carry (nextColumns U L) (L-(i+3)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+3))) rows nextFourteen
  obtain ⟨nextBase,_nextBases,nextMatch,relation⟩ := matchedNext
  have nextEight : nextBase=8 := by
    have equality : 6+nextBase=6+8 := relation.symm.trans nextFourteen
    exact Nat.add_left_cancel equality
  have matchedEight : Matched P W (i+2) 8 := by
    simpa only [nextEight] using nextMatch
  have tlNext : carry (nextColumns U L) (i+3)=1 := by
    simpa only [tNineNext,Nat.reduceAdd,Nat.reduceDiv] using tlAfter
  have rlNext : carry (nextColumns (nextColumns U L) L) (i+3)=1 := by
    simpa only [rNineNext,Nat.reduceAdd,Nat.reduceDiv] using rlAfter
  apply same_eight_low111_high000_nine
    P U W L (i+2) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR room matchedEight
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using ulAfter
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using tlNext
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using rlNext
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using aZero
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using bZero
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using cZero

theorem same_complete_phase_b_fourteen_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    (((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) := by
  have previous := P196.Research.EightSeventeenMatchedExitConnection.same_complete_phase_b_exit_connection
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous,?_⟩
  obtain ⟨j,witness⟩ := previous.2
  refine ⟨j,witness,?_⟩
  obtain ⟨after,_ancestorRoom,room,notNine,states,_nines,_swaps,
    _ancestorAfter,_qNotThree,_qNotEight,_qNotTwelve,_qNotSeventeen,_phaseA,_phaseBPorts,
    futurePorts,_matchedPorts⟩ := witness
  intro phaseB exitFourteen
  have concrete := (same_phase_b_fourteen_matched_return
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
    (states j after (Nat.le_refl j)).1 phaseB notNine).2 exitFourteen
  refine ⟨concrete,?_⟩
  have qExitNine := concrete.1
  obtain ⟨_nextQLow,_nextQHigh,bLowAfter,cLowAfter,_futureCases⟩ :=
    futurePorts.2.2.2.2.2 qExitNine
  have nextRoomL : (j+1)+1<L := by
    have roomL : j+2<L := by
      rw [hLW]
      exact Nat.lt_trans room (Nat.lt_succ_self W)
    simpa only [Nat.add_assoc,Nat.reduceAdd] using roomL
  exact P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)
    hQ hB nextRoomL hcQ hcB hcC hsmall qExitNine futurePorts.1
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLowAfter)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLowAfter)

#print axioms same_eight_low111_high000_nine
#print axioms same_phase_b_fourteen_matched_return
#print axioms same_complete_phase_b_fourteen_return
end P196.Research.EightSeventeenFourteenMatchedReturn
