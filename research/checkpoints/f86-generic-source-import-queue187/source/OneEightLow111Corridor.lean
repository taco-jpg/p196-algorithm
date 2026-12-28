import EightSeventeenFourteenInterior

namespace P196.Research.OneEightLow111Corridor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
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

def OneLow111Rows (u t r q a b c : Nat) : Prop :=
  (u=0 ∧ t=1+a ∧ r=3+2*a+b ∧ q=7+4*a+2*b+c) ∨
  (u=1 ∧ a=0 ∧ t=3 ∧ r=7+b ∧ q=15+2*b+c) ∨
  (u=1 ∧ a=1 ∧ b=0 ∧ c=0 ∧ t=4 ∧ r=9 ∧ q=9) ∨
  (u=4 ∧ a=0 ∧ b=0 ∧ c=0 ∧ t=9 ∧ r=9 ∧ q=9) ∨
  (u=9 ∧ a=0 ∧ b=0 ∧ c=0 ∧ t=9 ∧ r=9 ∧ q=9)

def OneLow111AncestorRows (P : Nat → Nat) (W k u : Nat) : Prop :=
  (u=0 ∧ LowerMismatch P W k) ∨
  (u=1 ∧ Matched P W k 0) ∨
  (u=4 ∧ Matched P W k 3) ∨
  (u=9 ∧ Matched P W k 8)

def OneEightLow111Boundary (P U : Nat → Nat) (W L i : Nat) : Prop :=
  i<W ∧ (Matched P W i 1 ∨ Matched P W i 8) ∧ TripleNine U L i ∧
  carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=0 ∧ carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0

def OneEightMatchedSwap (P : Nat → Nat) (W i : Nat) : Prop :=
  (Matched P W i 1 ∧ Matched P W (i+1) 8) ∨
  (Matched P W i 8 ∧ Matched P W (i+1) 1)

def OneEightLow111CompleteState (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  OneEightLow111Boundary P U W L i ∧ AncestorPhase A V i ∧
  FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i

def OneEightLow111ExitPorts (P U : Nat → Nat) (W L i : Nat) : Prop :=
  Matched P W i 1 ∧ U (i+1)≠9 ∧
  (i+2<W ∧
    OneLow111Rows (U (i+1)) (nextColumns U L (i+1)) (nextColumns (nextColumns U L) L (i+1)) (nextColumns (nextColumns (nextColumns U L) L) L (i+1)) (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2))) (carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∧
    OneLow111AncestorRows P W (i+1) (U (i+1)) ∧
    carry U (L-(i+2))≤1 ∧ carry (nextColumns U L) (L-(i+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    carry U (i+2)=(U (i+1)+1)/10 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=(nextColumns (nextColumns U L) L (i+1)+1)/10 ∧
    (U (i+1)=9 → Matched P W (i+1) 8 ∧ TripleNine U L (i+1) ∧
      carry U (i+2)=1 ∧ carry (nextColumns U L) (i+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
      carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))=0)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠3 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠8 ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠12 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠17 ∧
  (U (i+1)=0 ∨ U (i+1)=1 ∨ U (i+1)=4)

def OneEightLow111NineStep (P U : Nat → Nat) (W L i : Nat) : Prop :=
  OneEightMatchedSwap P W i ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))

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

private theorem low111_complete_rows (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (ehU : (u+a)/10=0) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    OneLow111Rows u t r q a b c := by
  have ports := low111_high000_ports u t r q a b c ha hb hc ehU ehT ehR et er eq
  rcases ports.1 with u0 | u1 | u4 | u9
  · have aSmall : a<10 := by omega
    have tValue : t=1+a := by
      simpa only [u0,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt aSmall] using et
    have tSmall : t+1<10 := by omega
    have tbSmall : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
    have rValue : r=3+2*a+b := by omega
    have rSmall : r+1<10 := by omega
    have rcSmall : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
    exact Or.inl ⟨u0,tValue,rValue,by omega⟩
  · have uaSmall : 1+a<10 := by omega
    have tEquation : t=2+(1+a) := by
      simpa only [u1,Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt uaSmall] using et
    have tValue : t=3+a := by omega
    have tSmall : t+1<10 := by omega
    have tbSmall : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at er
    have rValue : r=7+2*a+b := by omega
    have aCases : a=0 ∨ a=1 := by omega
    rcases aCases with a0 | a1
    · have t3 : t=3 := by omega
      have rSmall : r+1<10 := by omega
      have rcSmall : r+c<10 := by omega
      rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
      exact Or.inr (Or.inl ⟨u1,a0,t3,by omega,by omega⟩)
    · have b0 : b=0 := by omega
      have c0 : c=0 := by omega
      have t4 : t=4 := by omega
      have r9 : r=9 := by omega
      have q9 : q=9 := by
        simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
      exact Or.inr (Or.inr (Or.inl ⟨u1,a1,b0,c0,t4,r9,q9⟩))
  · have uaSmall : 4+a<10 := by omega
    have tEquation : t=5+(4+a) := by
      simpa only [u4,Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt uaSmall] using et
    have a0 : a=0 := by omega
    have b0 : b=0 := by omega
    have t9 : t=9 := by omega
    have r9 : r=9 := by
      simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
    have c0 : c=0 := by omega
    have q9 : q=9 := by
      simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u4,a0,b0,c0,t9,r9,q9⟩)))
  · obtain ⟨t9,r9,q9,a0,b0,c0⟩ := ports.2 u9
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u9,a0,b0,c0,t9,r9,q9⟩)))

private theorem one_normal_base (u base : Nat) (sum : u=1+base) :
    (u=0 → False) ∧ (u=1 → base=0) ∧ (u=4 → base=3) ∧ (u=9 → base=8) := by
  omega

private theorem one_lower_value (u : Nat) (sum : u+1=1) : u=0 := by
  omega

private theorem one_upper_impossible (u : Nat)
    (values : u=0 ∨ u=1 ∨ u=4 ∨ u=9) (sum : u=11) : False := by
  omega

private theorem one_next_nonhead (P : Nat → Nat) (W k u : Nat)
    (_bit : carry P (W-k)≤1) (rows : OneLow111AncestorRows P W k u) :
    P k≠10 := by
  rcases rows with ⟨_u,lower⟩ | ⟨_u,matched⟩ | ⟨_u,matched⟩ | ⟨_u,matched⟩
  · have value := lower.1
    omega
  · have value := matched.1
    omega
  · have value := matched.1
    omega
  · have value := matched.1
    omega

private theorem one_nine_matched (P : Nat → Nat) (W k u : Nat)
    (rows : OneLow111AncestorRows P W k u) (nine : u=9) :
    Matched P W k 8 := by
  rcases rows with ⟨u0,_lower⟩ | ⟨u1,_matched⟩ | ⟨u4,_matched⟩ | ⟨_u9,matched⟩
  · omega
  · omega
  · omega
  · exact matched

private theorem one_exit_values (u t r q a b c : Nat)
    (rows : OneLow111Rows u t r q a b c) (notNine : u≠9) :
    u=0 ∨ u=1 ∨ u=4 := by
  rcases rows with ⟨u0,_⟩ | ⟨u1,_⟩ | ⟨u1,_⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
  · exact Or.inl u0
  · exact Or.inr (Or.inl u1)
  · exact Or.inr (Or.inl u1)
  · exact Or.inr (Or.inr u4)
  · exact False.elim (notNine u9)

private theorem low111_entry_rooms (V W L j : Nat)
    (hWV : W=V+1) (hLW : L=W+1) (room : j+4<W) :
    (j+1)+1<V ∧ (j+2)+1<V ∧ (j+2)+1<L := by
  omega

theorem same_one_low111_high000_next
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : i+1<W) (matched : Matched P W i 1)
    (ul : carry U (i+1)=1)
    (tl : carry (nextColumns U L) (i+1)=1)
    (rl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (uh : carry U (L-(i+1))=0)
    (th : carry (nextColumns U L) (L-(i+1))=0)
    (rh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<W ∧
    OneLow111Rows (U (i+1)) (nextColumns U L (i+1)) (nextColumns (nextColumns U L) L (i+1)) (nextColumns (nextColumns (nextColumns U L) L) L (i+1)) (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2))) (carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∧
    OneLow111AncestorRows P W (i+1) (U (i+1)) ∧
    carry U (L-(i+2))≤1 ∧ carry (nextColumns U L) (L-(i+2))≤1 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    carry U (i+2)=(U (i+1)+1)/10 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=(nextColumns (nextColumns U L) L (i+1)+1)/10 ∧
    (U (i+1)=9 → Matched P W (i+1) 8 ∧ TripleNine U L (i+1) ∧
      carry U (i+2)=1 ∧ carry (nextColumns U L) (i+2)=1 ∧
      carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
      carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧ carry (nextColumns (nextColumns U L) L) (L-(i+2))=0) := by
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
  have rows := low111_complete_rows
    (U (i+1)) (nextColumns U L (i+1)) (nextColumns (nextColumns U L) L (i+1)) (nextColumns (nextColumns (nextColumns U L) L) L (i+1)) (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2))) (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    aBit bBit cBit highU.symm highT.symm highR.symm emitU emitT emitR
  have ancestor := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W i 1 hP room hGrowP hPU (by decide) matched
  have ancestorRows : OneLow111AncestorRows P W (i+1) (U (i+1)) := by
    rcases ancestor.2 with ⟨base,_baseBound,nextMatch,sum⟩ |
      ⟨lower,sum⟩ | ⟨_upper,sum⟩
    · have bases := one_normal_base (U (i+1)) base sum
      rcases ports.1 with u0 | u1 | u4 | u9
      · exact False.elim (bases.1 u0)
      · have base0 := bases.2.1 u1
        exact Or.inr (Or.inl ⟨u1,by simpa only [base0] using nextMatch⟩)
      · have base3 := bases.2.2.1 u4
        exact Or.inr (Or.inr (Or.inl ⟨u4,by simpa only [base3] using nextMatch⟩))
      · have base8 := bases.2.2.2 u9
        exact Or.inr (Or.inr (Or.inr ⟨u9,by simpa only [base8] using nextMatch⟩))
    · exact Or.inl ⟨one_lower_value (U (i+1)) sum,lower⟩
    · exact False.elim
        (one_upper_impossible (U (i+1)) ports.1 (by simpa only [Nat.reduceAdd] using sum))
  have nextBit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have nonhead := one_next_nonhead P W (i+1) (U (i+1)) nextBit ancestorRows
  have nextRoom : i+2<W := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      room_after_nonhead P W (i+1) hP room hP0 nonhead
  have ulAfter : carry U (i+2)=(U (i+1)+1)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,ul] using row_low U (i+1)
  have tlAfter : carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,tl] using row_low (nextColumns U L) (i+1)
  have rlAfter : carry (nextColumns (nextColumns U L) L) (i+2)=(nextColumns (nextColumns U L) L (i+1)+1)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,rl] using
      row_low (nextColumns (nextColumns U L) L) (i+1)
  refine ⟨nextRoom,rows,ancestorRows,aBit,bBit,cBit,ulAfter,tlAfter,rlAfter,?_⟩
  intro nine
  have nextMatched := one_nine_matched P W (i+1) (U (i+1)) ancestorRows nine
  obtain ⟨t9,r9,q9,a0,b0,c0⟩ := ports.2 nine
  refine ⟨nextMatched,⟨nine,t9,r9,q9⟩,?_,?_,?_,a0,b0,c0⟩
  · simpa only [nine,Nat.reduceAdd,Nat.reduceDiv] using ulAfter
  · simpa only [t9,Nat.reduceAdd,Nat.reduceDiv] using tlAfter
  · simpa only [r9,Nat.reduceAdd,Nat.reduceDiv] using rlAfter

theorem same_one_eight_low111_complete_step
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
    (hBoundary : OneEightLow111Boundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    i+1<V ∧ i+2<W ∧ AncestorPhase A V (i+1) ∧
    (U (i+1)=9 →
      OneEightLow111Boundary P U W L (i+1) ∧
      FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L (i+1) ∧
      OneEightLow111NineStep P U W L i) ∧
    (U (i+1)≠9 → OneEightLow111ExitPorts P U W L i) := by
  obtain ⟨hi,matchedCases,_currentTriple,ul,tl,rl,uh,th,rh⟩ := hBoundary
  have room := P196.Research.EightSeventeenFourteenInterior.same_low111_width_extension
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0
    hcU hcT hcR hcQ hcB hcC hi ul tl rl
  have roomL : i+1<L := by omega
  obtain ⟨qi,ql,bl,cl⟩ := hFuture
  have futurePorts := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    (nextColumns (nextColumns (nextColumns U L) L) L) L i hQ hB roomL hcQ hcB hcC hsmall qi ql bl cl
  obtain ⟨qLowNext,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,qNineNext⟩ := futurePorts
  rcases matchedCases with matchedOne | matchedEight
  · have concrete := same_one_low111_high000_next
      P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      room matchedOne ul tl rl uh th rh
    have nextRoom := concrete.1
    have ancestorRoom : i+1<V := by omega
    have ancestorNext := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
      A P V i hA ancestorRoom hGrowA hAP hPhase
    refine ⟨ancestorRoom,nextRoom,ancestorNext,?_,?_⟩
    · intro nine
      obtain ⟨_room,_rows,_ancestorRows,_aBit,_bBit,_cBit,
        _ulEquation,_tlEquation,_rlEquation,ninePorts⟩ := concrete
      obtain ⟨nextMatched,nextTriple,ulAfter,tlAfter,rlAfter,uhAfter,thAfter,rhAfter⟩ :=
        ninePorts nine
      have nextBoundary : OneEightLow111Boundary P U W L (i+1) := by
        refine ⟨room,Or.inr nextMatched,nextTriple,?_,?_,?_,?_,?_,?_⟩
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using ulAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using tlAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using rlAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using uhAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using thAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using rhAfter
      have futureAfter := qNineNext nextTriple.2.2.2
      obtain ⟨_qLowAfter,qHighAfter,bLowAfter,cLowAfter,_futureCases⟩ := futureAfter
      have nextFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L (i+1) := by
        refine ⟨nextTriple.2.2.2,qLowNext,?_,?_⟩
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using bLowAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using cLowAfter
      exact ⟨nextBoundary,nextFuture,⟨Or.inl ⟨matchedOne,nextMatched⟩,qHighAfter⟩⟩
    · intro notNine
      refine ⟨matchedOne,notNine,concrete,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,?_⟩
      exact one_exit_values
        (U (i+1)) (nextColumns U L (i+1))
        (nextColumns (nextColumns U L) L (i+1))
        (nextColumns (nextColumns (nextColumns U L) L) L (i+1)) (carry U (L-(i+2)))
        (carry (nextColumns U L) (L-(i+2)))
        (carry (nextColumns (nextColumns U L) L) (L-(i+2))) concrete.2.1 notNine
  · have concrete := P196.Research.EightSeventeenFourteenMatchedReturn.same_eight_low111_high000_nine
      P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      hi matchedEight ul tl rl uh th rh
    obtain ⟨_firstRoom,uNine,tNine,rNine,qNine,nextMatched,
      ulAfter,tlAfter,rlAfter,uhAfter,thAfter,rhAfter,_oldWidth,_oldTerminal⟩ := concrete
    have nextRoom : i+2<W := by
      have extended := P196.Research.EightSeventeenFourteenInterior.same_low111_width_extension
        P U W L (i+1) hP hU hT hR hQ hB hLW hGrowP hPU hP0
        hcU hcT hcR hcQ hcB hcC room
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using ulAfter)
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using tlAfter)
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using rlAfter)
      simpa only [Nat.add_assoc,Nat.reduceAdd] using extended
    have ancestorRoom : i+1<V := by omega
    have ancestorNext := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
      A P V i hA ancestorRoom hGrowA hAP hPhase
    refine ⟨ancestorRoom,nextRoom,ancestorNext,?_,?_⟩
    · intro _nine
      have nextTriple : TripleNine U L (i+1) := ⟨uNine,tNine,rNine,qNine⟩
      have nextBoundary : OneEightLow111Boundary P U W L (i+1) := by
        refine ⟨room,Or.inl nextMatched,nextTriple,?_,?_,?_,?_,?_,?_⟩
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using ulAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using tlAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using rlAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using uhAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using thAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using rhAfter
      have futureAfter := qNineNext nextTriple.2.2.2
      obtain ⟨_qLowAfter,qHighAfter,bLowAfter,cLowAfter,_futureCases⟩ := futureAfter
      have nextFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L (i+1) := by
        refine ⟨nextTriple.2.2.2,qLowNext,?_,?_⟩
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using bLowAfter
        · simpa only [Nat.add_assoc,Nat.reduceAdd] using cLowAfter
      exact ⟨nextBoundary,nextFuture,⟨Or.inr ⟨matchedEight,nextMatched⟩,qHighAfter⟩⟩
    · intro notNine
      exact False.elim (notNine uNine)

theorem same_one_eight_low111_first_exit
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
    (hBoundary : OneEightLow111Boundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    ∃ exit, i≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, i≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i≤k → k<exit → OneEightLow111NineStep P U W L k) := by
  have descend : ∀ fuel j, W-j=fuel →
      OneEightLow111CompleteState A P U V W L j →
      ∃ exit, j≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))) ∧
      (∀ k, j≤k → k<exit → OneEightLow111NineStep P U W L k) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j measured state
      have step := same_one_eight_low111_complete_step
        A P U V W L j hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
        hcU hcT hcR hcQ hcB hcC hsmall state.2.1 state.1 state.2.2
      by_cases nine : U (j+1)=9
      · obtain ⟨nextBoundary,nextFuture,nineStep⟩ := step.2.2.2.1 nine
        have nextState : OneEightLow111CompleteState A P U V W L (j+1) :=
          ⟨nextBoundary,step.2.2.1,nextFuture⟩
        have smaller : W-(j+1)<fuel := by
          have room := state.1.1
          omega
        obtain ⟨exit,after,ancestorRoom,room,notNine,exitPorts,ancestorAfter,states,steps⟩ :=
          ih (W-(j+1)) smaller (j+1) rfl nextState
        refine ⟨exit,by omega,ancestorRoom,room,notNine,exitPorts,ancestorAfter,?_,?_⟩
        · intro k lower upper
          by_cases atStart : k=j
          · subst k
            exact ⟨state,rfl⟩
          · have kept := states k (by omega) upper
            refine ⟨kept.1,kept.2.trans ?_⟩
            simpa only [Nat.add_assoc,Nat.reduceAdd] using nineStep.2
        · intro k lower upper
          by_cases atStart : k=j
          · simpa only [atStart] using nineStep
          · exact steps k (by omega) upper
      · refine ⟨j,Nat.le_refl j,step.1,step.2.1,nine,
          step.2.2.2.2 nine,step.2.2.1,?_,?_⟩
        · intro k lower upper
          have same : k=j := Nat.le_antisymm upper lower
          subst k
          exact ⟨state,rfl⟩
        · intro k lower upper
          omega
  exact descend (W-i) i rfl ⟨hBoundary,hPhase,hFuture⟩

theorem same_complete_phase_b_one_eight_first_exit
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
    (((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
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
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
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
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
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
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) := by
  have previous := P196.Research.EightSeventeenFourteenInterior.same_complete_phase_b_fourteen_interior
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous,?_⟩
  obtain ⟨j,witness⟩ := previous.2
  refine ⟨j,witness,?_⟩
  intro phaseB exitFourteen nextFourteen
  have interior := witness.2 phaseB exitFourteen nextFourteen
  have returnData := witness.1.2 phaseB exitFourteen
  obtain ⟨_qNine,_room,rows,_matched,_aBit,_bBit,_cBit,
    _uLow,_tLow,_rLow,nineReturn⟩ := returnData.1
  obtain ⟨nextRoom,uNine,tNine,rNine,qNextNine,nextMatch,
    uLow,tLow,rLow,uHigh,tHigh,rHigh,_width,_terminal⟩ := nineReturn nextFourteen
  have entryBoundaryRaw : OneEightLow111Boundary P U W L ((j+2)+1) := by
    refine ⟨nextRoom,Or.inl nextMatch,⟨uNine,tNine,rNine,qNextNine⟩,?_,?_,?_,?_,?_,?_⟩
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using uLow
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using tLow
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using rLow
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using uHigh
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using tHigh
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using rHigh
  have entryBoundary : OneEightLow111Boundary P U W L (j+3) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using entryBoundaryRaw
  obtain ⟨_tAtTwo,_rAtTwo,qAtTwo,_aZero,_bZero,_cZero⟩ :=
    fourteen_from_successor_rows
      (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) rows nextFourteen
  have secondSupport := returnData.2
  obtain ⟨_lowAtThree,_highAtThree,bLowThree,cLowThree,_secondCases⟩ :=
    secondSupport.2.2.2.2.2 (by simpa only [Nat.add_assoc,Nat.reduceAdd] using qAtTwo)
  have rooms := low111_entry_rooms V W L j hWV hLW interior
  have thirdSupport := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    (nextColumns (nextColumns (nextColumns U L) L) L) L (j+2)
    hQ hB rooms.2.2 hcQ hcB hcC hsmall qAtTwo
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using secondSupport.1)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLowThree)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLowThree)
  obtain ⟨_lowAtFour,_highAtFour,bLowFour,cLowFour,_thirdCases⟩ :=
    thirdSupport.2.2.2.2.2 qNextNine
  have entryFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L (j+3) := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using qNextNine
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using thirdSupport.1
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using bLowFour
    · simpa only [Nat.add_assoc,Nat.reduceAdd] using cLowFour
  obtain ⟨_after,_ancestorRoom,_exitRoom,_notNine,_states,_nines,_swaps,
    ancestorAfter,_qNotThree,_qNotEight,_qNotTwelve,_qNotSeventeen,_phaseA,
    _phaseBPorts,_futurePorts,_matchedPorts⟩ := witness.1.1
  have phaseAtTwo := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
    A P V (j+1) hA rooms.1 hGrowA hAP ancestorAfter
  have phaseAtThree := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
    A P V (j+2) hA rooms.2.1 hGrowA hAP
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using phaseAtTwo)
  exact same_one_eight_low111_first_exit
    A P U V W L (j+3) hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using phaseAtThree) entryBoundary entryFuture

end P196.Research.OneEightLow111Corridor
