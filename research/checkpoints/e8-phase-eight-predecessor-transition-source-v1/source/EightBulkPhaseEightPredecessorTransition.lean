import P196.NeutralNineCap.EightBulkPhaseEightSeventhPredecessor

/-! SOURCE ONLY; uncompiled. All physical columns belong to the SAME
positive304*k return. The relation is a necessary interior projection,
not an Accept witness or an occurrence supplier. The all18 loop supplies
no physical return; it obstructs only a strict rank on this relation. -/
namespace NeutralNineCap.EightBulkPhaseEightPredecessorTransition

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
open NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction
open NeutralNineCap.EightBulkPhaseEightSeventhPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

structure StripColumn where
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  l8 : Nat
  l9 : Nat
  l10 : Nat
  l11 : Nat
  h8 : Nat
  h9 : Nat
  h10 : Nat

structure ColumnBounded (C : StripColumn) : Prop where
  a8_le : C.a8≤18
  a9_le : C.a9≤18
  a10_le : C.a10≤18
  a11_le : C.a11≤18
  l8_le : C.l8≤1
  l9_le : C.l9≤1
  l10_le : C.l10≤1
  l11_le : C.l11≤1
  h8_le : C.h8≤1
  h9_le : C.h9≤1
  h10_le : C.h10≤1

/-- X is immediately LEFT of Y. Odd9 updates X; even8/even10 update Y. -/
structure PredecessorStep (X Y : StripColumn) : Prop where
  left_bounds : ColumnBounded X
  right_bounds : ColumnBounded Y
  low8 : Y.l8=(X.a8+X.l8)/10
  high8 : X.h8=(X.a8+Y.h8)/10
  even8 : Y.a9=(Y.a8+Y.l8)%10+(X.a8+Y.h8)%10
  low9 : Y.l9=(X.a9+X.l9)/10
  high9 : X.h9=(X.a9+Y.h9)/10
  odd9 : X.a10=(X.a9+X.l9)%10+(X.a9+Y.h9)%10
  low10 : Y.l10=(X.a10+X.l10)/10
  high10 : X.h10=(X.a10+Y.h10)/10
  even10 : Y.a11=(Y.a10+Y.l10)%10+(X.a10+Y.h10)%10
  low11 : Y.l11=(X.a11+X.l11)/10

def actualStripColumn (k : Nat) (R : Nat → List Nat) (j : Nat) : StripColumn :=
  { a8 := cell (fullRow k R 8) j
    a9 := cell (fullRow k R 9) j
    a10 := cell (fullRow k R 10) j
    a11 := cell (fullRow k R 11) j
    l8 := lowAt (fullRow k R 8) (rightFrameAt 8).lowIn j
    l9 := lowAt (fullRow k R 9) (rightFrameAt 9).lowIn j
    l10 := lowAt (fullRow k R 10) (rightFrameAt 10).lowIn j
    l11 := lowAt (fullRow k R 11) (rightFrameAt 11).lowIn j
    h8 := highAt (fullRow k R 8) (rightFrameAt 8).highIn j
    h9 := highAt (fullRow k R 9) (rightFrameAt 9).highIn j
    h10 := highAt (fullRow k R 10) (rightFrameAt 10).highIn j }

private theorem actual_column_bounded
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (j : Nat) :
    ColumnBounded (actualStripColumn k R j) := by
  exact {
    a8_le := existingFifthCellBound (fullRow k R 8)
      (existingFifthEdge k R hk h 8).1 j
    a9_le := existingFifthCellBound (fullRow k R 9)
      (existingFifthEdge k R hk h 9).1 j
    a10_le := existingFifthCellBound (fullRow k R 10)
      (existingFifthEdge k R hk h 10).1 j
    a11_le := existingFifthCellBound (fullRow k R 11)
      (existingFifthEdge k R hk h 11).1 j
    l8_le := existingFifthLowBound (fullRow k R 8)
      (existingFifthEdge k R hk h 8).1 (rightFrameAt 8).lowIn j (low_in_le 8)
    l9_le := existingFifthLowBound (fullRow k R 9)
      (existingFifthEdge k R hk h 9).1 (rightFrameAt 9).lowIn j (low_in_le 9)
    l10_le := existingFifthLowBound (fullRow k R 10)
      (existingFifthEdge k R hk h 10).1 (rightFrameAt 10).lowIn j (low_in_le 10)
    l11_le := existingFifthLowBound (fullRow k R 11)
      (existingFifthEdge k R hk h 11).1 (rightFrameAt 11).lowIn j (low_in_le 11)
    h8_le := existingSeventhHighBound (fullRow k R 8)
      (existingFifthEdge k R hk h 8).1 (rightFrameAt 8).highIn j
      ((table_shape (8%76) (Nat.mod_lt _ (by decide))).highIn)
    h9_le := existingSeventhHighBound (fullRow k R 9)
      (existingFifthEdge k R hk h 9).1 (rightFrameAt 9).highIn j
      ((table_shape (9%76) (Nat.mod_lt _ (by decide))).highIn)
    h10_le := existingSeventhHighBound (fullRow k R 10)
      (existingFifthEdge k R hk h 10).1 (rightFrameAt 10).highIn j
      ((table_shape (10%76) (Nat.mod_lt _ (by decide))).highIn) }

/-- The SAME history supplies this relation at every positive interior
complete-row coordinate. All three outgoing edges have actual crop0. -/
theorem returning_adjacent_predecessor_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j : Nat) (hj : 0<j) (hmargin : j+1<8+(R 0).length) :
    PredecessorStep (actualStripColumn k R j)
      (actualStripColumn k R (j+1)) := by
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw := (existingFifthPorts u).1
    have hr := existingFifthWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have hlow (u : Nat) :
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (j+1)=
        (cell (fullRow k R u) j+
          lowAt (fullRow k R u) (rightFrameAt u).lowIn j)/10 :=
    existingFifthLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [hlen]; omega)
  have hhigh (u : Nat) :
      highAt (fullRow k R u) (rightFrameAt u).highIn j=
        (cell (fullRow k R u) j+
          highAt (fullRow k R u) (rightFrameAt u).highIn (j+1))/10 :=
    existingFifthHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [hlen]; omega)
  have crop8 : (rightFrameAt 8).targetLeft.length=0 := rfl
  have crop9 : (rightFrameAt 9).targetLeft.length=0 := rfl
  have crop10 : (rightFrameAt 10).targetLeft.length=0 := rfl
  have parity8 : 8%2=0 := by decide
  have parity9 : ¬9%2=0 := by decide
  have parity10 : 10%2=0 := by decide
  have sub : j+1-1=j := by omega
  have step8 := right_cap_interior_step 8 (j+1)
    (fullRow k R 8) (fullRow k R 9) (existingFifthEdge k R hk h 8)
    (by omega) (by rw [hlen]; omega)
    (by rw [crop8]; omega) (by rw [crop8,Nat.sub_zero,hlen]; omega)
  have step9 := right_cap_interior_step 9 j
    (fullRow k R 9) (fullRow k R 10) (existingFifthEdge k R hk h 9)
    hj (by rw [hlen]; omega)
    (by rw [crop9]; omega) (by rw [crop9,Nat.sub_zero,hlen]; omega)
  have step10 := right_cap_interior_step 10 (j+1)
    (fullRow k R 10) (fullRow k R 11) (existingFifthEdge k R hk h 10)
    (by omega) (by rw [hlen]; omega)
    (by rw [crop10]; omega) (by rw [crop10,Nat.sub_zero,hlen]; omega)
  refine {
    left_bounds := actual_column_bounded k R hk h j
    right_bounds := actual_column_bounded k R hk h (j+1)
    low8 := hlow 8
    high8 := hhigh 8
    even8 := ?_
    low9 := hlow 9
    high9 := hhigh 9
    odd9 := ?_
    low10 := hlow 10
    high10 := hhigh 10
    even10 := ?_
    low11 := hlow 11 }
  · simpa only [actualStripColumn,cell,crop8,Nat.sub_zero,parity8,ite_true,sub]
      using step8
  · simpa only [actualStripColumn,cell,crop9,Nat.sub_zero,parity9,ite_false]
      using step9
  · simpa only [actualStripColumn,cell,crop10,Nat.sub_zero,parity10,ite_true,sub]
      using step10

/-- Iteration keeps one actual row family, rather than independently
choosing columns that satisfy the projected relation. -/
theorem returning_predecessor_chain
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j n : Nat) (hj : 0<j) (hmargin : j+n<8+(R 0).length) :
    ∀ i, i<n → PredecessorStep (actualStripColumn k R (j+i))
      (actualStripColumn k R (j+i+1)) := by
  intro i hi
  exact returning_adjacent_predecessor_step k R hk h (j+i)
    (by omega) (by omega)

def eighteenColumn : StripColumn :=
  { a8 := 18, a9 := 18, a10 := 18, a11 := 18,
    l8 := 1, l9 := 1, l10 := 1, l11 := 1,
    h8 := 1, h9 := 1, h10 := 1 }

/-- Only the finite necessary relation is asserted to have this loop. -/
theorem eighteen_local_fixed_point :
    PredecessorStep eighteenColumn eighteenColumn := by
  exact {
    left_bounds := by constructor <;> decide
    right_bounds := by constructor <;> decide
    low8 := by rfl
    high8 := by rfl
    even8 := by rfl
    low9 := by rfl
    high9 := by rfl
    odd9 := by rfl
    low10 := by rfl
    high10 := by rfl
    even10 := by rfl
    low11 := by rfl }

/-- A stronger physical invariant or restricted reachable relation is
needed for a strict-ranking argument. This is not a return example. -/
theorem no_strict_rank_for_all_projected_steps (rank : StripColumn → Nat) :
    ¬(∀ X Y, PredecessorStep X Y → rank X<rank Y) := by
  intro hr
  have hh := hr eighteenColumn eighteenColumn eighteen_local_fixed_point
  omega

/-- This column is only the projected fifth-cell data in the z10 branch. -/
def fifthAnchorColumn : StripColumn :=
  { a8 := 10, a9 := 10, a10 := 1, a11 := 10,
    l8 := 1, l9 := 1, l10 := 1, l11 := 1,
    h8 := 1, h9 := 1, h10 := 0 }

/-- The local all18 loop can feed the branch's projected fifth column.
Neither this edge nor the loop supplies a complete physical history. -/
theorem eighteen_feeds_fifth_anchor :
    PredecessorStep eighteenColumn fifthAnchorColumn := by
  exact {
    left_bounds := by constructor <;> decide
    right_bounds := by constructor <;> decide
    low8 := by rfl
    high8 := by rfl
    even8 := by rfl
    low9 := by rfl
    high9 := by rfl
    odd9 := by rfl
    low10 := by rfl
    high10 := by rfl
    even10 := by rfl
    low11 := by rfl }

/-- Arbitrarily many projected predecessor steps can reach this anchor.
No actual row, fixed bulk prefix, later phase, or Accept is constructed. -/
theorem arbitrary_projected_chain_to_fifth_anchor (n : Nat) :
    ∃ C : Nat → StripColumn,
      C (n+1)=fifthAnchorColumn ∧
      (∀ i, i≤n → C i=eighteenColumn) ∧
      (∀ i, i≤n → PredecessorStep (C i) (C (i+1))) := by
  refine ⟨fun i => if i≤n then eighteenColumn else fifthAnchorColumn,?_,?_,?_⟩
  · simp
  · intro i hi
    simp only [hi,ite_true]
  · intro i hi
    by_cases last : i=n
    · subst i
      have hnot : ¬n+1≤n := by omega
      simpa only [Nat.le_refl,hnot,ite_true,ite_false] using
        eighteen_feeds_fifth_anchor
    · have hn : i+1≤n := by omega
      simpa only [hi,hn,ite_true] using eighteen_local_fixed_point

def SixFifthsProfile (z d e v f t s : Nat) : Prop :=
  d≤1 ∧ f≤1 ∧ e=z/10 ∧ t=11 ∧ s=0 ∧
  (((z=1 ∨ z=10) ∧ v=7 ∧ f=1) ∨
   ((z=2 ∨ z=11) ∧ v=8) ∨
   ((z=3 ∨ z=12) ∧ v=9 ∧ f=0))

private theorem six_fifths_scalar
    (a b z d e v f t s : Nat)
    (ha : a=6 ∨ a=15) (hb : b=5 ∨ b=14)
    (hd : d≤1) (hf : f≤1)
    (hp : FifthProfile a b z d e v f t s) :
    SixFifthsProfile z d e v f t s := by
  rcases hp with ⟨four,inlet,image,low9,late,cover⟩
  unfold FourthProfile at four
  unfold LateFiber at late
  unfold FifthCover at cover
  unfold SixFifthsProfile
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- Three fifth-cell pairs remain. Only the first pair feeds the
separately pending ExceptionalSixth predecessor theorem. -/
theorem returning_six_fifths_partition
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    SixFifthsProfile (capCell k R 8 5)
      (capLow k R 8 5) (capLow k R 8 4)
      (capCell k R 9 4) (capLow k R 9 4)
      (capCell k R 9 3) (capLow k R 9 3) := by
  have hd : capLow k R 8 5≤1 :=
    existingFifthLowBound (fullRow k R 8) (existingFifthEdge k R hk h 8).1
      (rightFrameAt 8).lowIn (8+(R 0).length-5) (low_in_le 8)
  have hf : capLow k R 9 4≤1 :=
    existingFifthLowBound (fullRow k R 9) (existingFifthEdge k R hk h 9).1
      (rightFrameAt 9).lowIn (8+(R 0).length-4) (low_in_le 9)
  exact six_fifths_scalar _ _ _ _ _ _ _ _ _ ha hb hd hf
    (returning_phase_eight_third_family_fifth_profile k R hk h hw hb hc)

/-- These are witnesses only of the stated scalar predicate. -/
private theorem other_pairs_are_not_removed_from_fifth_profile :
    FifthProfile 6 5 2 0 0 8 0 11 0 ∧
    FifthProfile 6 5 3 0 0 9 0 11 0 := by
  decide

def EighthValueCover (p r : Nat) : Prop :=
  (p=4 ∧ (r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18)) ∨
  (p=13 ∧ (r=6 ∨ r=7 ∨ r=8 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18)) ∨
  (p=5 ∧ (r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13)) ∨
  (p=14 ∧ (r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13)) ∨
  (p=18 ∧ r≤18)

def EighthPredecessorProfile
    (p r kappa nu epsilon V s t eta : Nat) : Prop :=
  EighthValueCover p r ∧
  (p=18 →
    (nu=0 ↔ r=9 ∧ kappa=0) ∧
    (nu=0 → epsilon=0 ∧ V=8 ∧ s=1 ∧ t=1) ∧
    ((r=0 ∨ (r=9 ∧ kappa=1)) → eta=1 ∧ s=0))

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

private theorem eighth_scalar_profile
    (p epsilon delta u nu U s J Y t r kappa V eta W mu X lambda : Nat)
    (prior : SeventhPredecessorProfile p epsilon delta u nu U s J Y t)
    (hr : r≤18) (hkappa : kappa≤1) (heta : eta≤1)
    (hmu : mu≤1) (hlambda : lambda≤1)
    (hepsilon : epsilon=(r+kappa)/10)
    (hV : V=(p+epsilon)%10+(r+(p+1)/10)%10)
    (hnu : nu=(V+eta)/10)
    (hW : W=(V+eta)%10+(V+1)%10)
    (hs : s=(W+mu)/10)
    (hX : X=(U+s)%10+(W+U/10)%10)
    (ht : t=(X+lambda)/10) :
    EighthPredecessorProfile p r kappa nu epsilon V s t eta := by
  have cover : EighthValueCover p r := by
    rcases prior with ⟨he,hn,hsbit,htbit,hd,hcases⟩
    unfold EighthValueCover
    rcases hcases with hsmall | hmid | hlarge
    · rcases hsmall with ⟨hp,hu,hn,hU,hJ,hY,ht1⟩
      rcases hp with hp | hp <;>
        rcases bit_cases kappa hkappa with hk | hk <;>
        rcases bit_cases eta heta with he' | he' <;>
        rcases bit_cases mu hmu with hm | hm <;>
        rcases bit_cases lambda hlambda with hl | hl <;> omega
    · rcases hmid with ⟨hp,hu,hn,hU,hJ,hY⟩
      clear hW hs hX ht hmu hlambda
      rcases hp with hp | hp <;>
        rcases bit_cases kappa hkappa with hk | hk <;>
        rcases bit_cases eta heta with he' | he' <;> omega
    · rcases hlarge with ⟨hp,hu,hJ,rest⟩
      omega
  refine ⟨cover,?_⟩
  intro hp18
  have branch : u=18 ∧ J=1 ∧
      ((nu=0 ∧ U=17 ∧ Y=9 ∧ t=1) ∨ (nu=1 ∧ U=18 ∧ Y=10)) := by
    rcases prior with ⟨he,hn,hsbit,htbit,hd,hcases⟩
    omega
  have he : epsilon≤1 := prior.1
  have hsbit : s≤1 := prior.2.2.1
  have htbit : t≤1 := prior.2.2.2.1
  rcases branch with ⟨hu,hJ,hcases⟩
  rcases hcases with hzero | hone <;>
    rcases bit_cases kappa hkappa with hk | hk <;>
    rcases bit_cases eta heta with he' | he' <;>
    rcases bit_cases mu hmu with hm | hm <;>
    rcases bit_cases lambda hlambda with hl | hl <;> omega

/-- The next predecessor on the SAME exceptional z10 branch. Every
coefficient and inlet in this profile has its displayed actual coordinate. -/
theorem returning_exceptional_ten_eighth_predecessor_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    EighthPredecessorProfile
      (capCell k R 8 7) (capCell k R 8 8) (capLow k R 8 8)
      (capLow k R 9 6) (capLow k R 8 7) (capCell k R 9 7)
      (capLow k R 10 6) (capLow k R 11 5) (capLow k R 9 7) := by
  let w := (R 0).length
  let C := fun i => actualStripColumn k R (w+i)
  have rel (i : Nat) (hi : i≤6) : PredecessorStep (C i) (C (i+1)) := by
    have hh := returning_adjacent_predecessor_step k R hk h (w+i)
      (by dsimp [w]; omega) (by dsimp [w]; omega)
    simpa only [C,Nat.add_assoc] using hh
  have cb (i : Nat) : ColumnBounded (C i) :=
    actual_column_bounded k R hk h (w+i)
  have cap (u i : Nat) (hi : i≤7) :
      cell (fullRow k R u) (w+i)=capCell k R u (8-i) := by
    have hb := (existingFifthPorts u).1
    have hj : w+i=(word u).length+((R 0).length-(8-i)) := by
      dsimp [w]
      omega
    change (word u++periodicRow (304*k) R u).getD (w+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(8-i)) 0
    rw [hj]
    exact existingFifthAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(8-i))
  have low (u i : Nat) (hi : i≤7) :
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (w+i)=
        capLow k R u (8-i) := by
    have hj : w+i=8+(R 0).length-(8-i) := by dsimp [w]; omega
    change lowAt (fullRow k R u) (rightFrameAt u).lowIn (w+i)=
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+(R 0).length-(8-i))
    exact congrArg (fun n => lowAt (fullRow k R u) (rightFrameAt u).lowIn n) hj
  have c80 : (C 0).a8=capCell k R 8 8 := cap 8 0 (by omega)
  have c81 : (C 1).a8=capCell k R 8 7 := cap 8 1 (by omega)
  have c82 : (C 2).a8=capCell k R 8 6 := cap 8 2 (by omega)
  have c91 : (C 1).a9=capCell k R 9 7 := cap 9 1 (by omega)
  have c92 : (C 2).a9=capCell k R 9 6 := cap 9 2 (by omega)
  have c93 : (C 3).a9=capCell k R 9 5 := cap 9 3 (by omega)
  have c94 : (C 4).a9=capCell k R 9 4 := cap 9 4 (by omega)
  have c102 : (C 2).a10=capCell k R 10 6 := cap 10 2 (by omega)
  have c113 : (C 3).a11=capCell k R 11 5 := cap 11 3 (by omega)
  have l80 : (C 0).l8=capLow k R 8 8 := low 8 0 (by omega)
  have l81 : (C 1).l8=capLow k R 8 7 := low 8 1 (by omega)
  have l82 : (C 2).l8=capLow k R 8 6 := low 8 2 (by omega)
  have l91 : (C 1).l9=capLow k R 9 7 := low 9 1 (by omega)
  have l92 : (C 2).l9=capLow k R 9 6 := low 9 2 (by omega)
  have l93 : (C 3).l9=capLow k R 9 5 := low 9 3 (by omega)
  have l102 : (C 2).l10=capLow k R 10 6 := low 10 2 (by omega)
  have l103 : (C 3).l10=capLow k R 10 5 := low 10 3 (by omega)
  have l113 : (C 3).l11=capLow k R 11 5 := low 11 3 (by omega)
  have prior : SeventhPredecessorProfile
      (C 1).a8 (C 1).l8 (C 2).l8 (C 2).a9 (C 2).l9
      (C 2).a10 (C 2).l10 (C 3).l10 (C 3).a11 (C 3).l11 := by
    simpa only [c81,l81,l82,c92,l92,c102,l102,l103,c113,l113] using
      returning_exceptional_ten_seventh_predecessor k R hk h (by omega) hz ha hb hc
  have ex := returning_phase_eight_exceptional_fifth_ten_predecessor
    k R hk h (by omega) hz ha hb hc
  have q18 : (C 2).a8=18 := c82.trans ex.1
  have y10 : (C 3).a9=10 := c93.trans ex.2.1
  have g1 : (C 3).l9=1 := l93.trans ex.2.2
  have fprofile := returning_phase_eight_third_family_fifth_profile
    k R hk h (by omega) hb hc
  have dBound : capLow k R 8 5≤1 :=
    existingFifthLowBound (fullRow k R 8) (existingFifthEdge k R hk h 8).1
      (rightFrameAt 8).lowIn (8+(R 0).length-5) (low_in_le 8)
  have v7 : capCell k R 9 4=7 := by
    rcases fprofile with ⟨four,inlet,image,low9,late,cover⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  have a94 : (C 4).a9=7 := c94.trans v7
  have h82 : (C 2).h8=1 := by
    have he := (rel 2 (by omega)).high8
    have hb := (cb 3).h8_le
    omega
  have h81 : (C 1).h8=((C 1).a8+1)/10 := by
    simpa only [h82] using (rel 1 (by omega)).high8
  have ucase : (C 2).a9=13 ∨ (C 2).a9=14 ∨ (C 2).a9=18 := by
    rcases prior with ⟨he,hn,hs,ht,hd,hcases⟩
    omega
  have h92 : (C 2).h9=1 := by
    have he := (rel 2 (by omega)).high9
    have hb := (cb 3).h9_le
    omega
  have h94 : (C 4).h9=0 := by
    have he := (rel 4 (by omega)).high9
    have hb := (cb 5).h9_le
    omega
  have a103 : (C 3).a10=1 := by
    have he := (rel 3 (by omega)).odd9
    omega
  have h103 : (C 3).h10=0 := by
    have he := (rel 3 (by omega)).high10
    have hb := (cb 4).h10_le
    omega
  have h102 : (C 2).h10=(C 2).a10/10 := by
    simpa only [h103,Nat.add_zero] using (rel 2 (by omega)).high10
  have hV : (C 1).a9=
      ((C 1).a8+(C 1).l8)%10+
      ((C 0).a8+((C 1).a8+1)/10)%10 := by
    simpa only [h81] using (rel 0 (by omega)).even8
  have hW : (C 1).a10=
      ((C 1).a9+(C 1).l9)%10+((C 1).a9+1)%10 := by
    simpa only [h92] using (rel 1 (by omega)).odd9
  have hX : (C 2).a11=
      ((C 2).a10+(C 2).l10)%10+
      ((C 1).a10+(C 2).a10/10)%10 := by
    simpa only [h102] using (rel 1 (by omega)).even10
  have result := eighth_scalar_profile
    (C 1).a8 (C 1).l8 (C 2).l8 (C 2).a9 (C 2).l9
    (C 2).a10 (C 2).l10 (C 3).l10 (C 3).a11 (C 3).l11
    (C 0).a8 (C 0).l8 (C 1).a9 (C 1).l9 (C 1).a10 (C 1).l10
    (C 2).a11 (C 2).l11
    prior (cb 0).a8_le (cb 0).l8_le (cb 1).l9_le (cb 1).l10_le (cb 2).l11_le
    (rel 0 (by omega)).low8 hV (rel 1 (by omega)).low9 hW
    (rel 1 (by omega)).low10 hX (rel 2 (by omega)).low11
  simpa only [c81,c80,l80,l92,l81,c91,l102,l113,l91] using result

#print axioms returning_adjacent_predecessor_step
#print axioms returning_predecessor_chain
#print axioms eighteen_local_fixed_point
#print axioms no_strict_rank_for_all_projected_steps
#print axioms eighteen_feeds_fifth_anchor
#print axioms arbitrary_projected_chain_to_fifth_anchor
#print axioms returning_six_fifths_partition
#print axioms returning_exceptional_ten_eighth_predecessor_profile

end NeutralNineCap.EightBulkPhaseEightPredecessorTransition
