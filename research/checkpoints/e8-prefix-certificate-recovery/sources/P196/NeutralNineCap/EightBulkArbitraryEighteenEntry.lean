import P196.NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability

/-!
# An actual arbitrary-leading five-cell boundary obstruction

This source uses one positive returning history throughout. The explicit
Phase8 prefix is an assumption, not an occurrence theorem. The established
literal10 exclusion is reused. The additional arms use the same actual
Phase8--15 cells and scans, together with the accepted paired Crop profile.

Source-only draft: no compiler, replay or axiom-audit result is claimed.
-/

namespace NeutralNineCap.EightBulkArbitraryEighteenEntry

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightPredecessorTransition
open NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem small_scan (a b q : Nat)
    (ha : a<=8) (hb : b<=1) (hq : q=(a+b)/10) : q=0 := by
  omega

private theorem large_scan (a b q : Nat)
    (ha : 10<=a) (hA : a<=18) (hb : b<=1)
    (hq : q=(a+b)/10) : q=1 := by
  omega

private theorem eighteen_scan (b q : Nat)
    (hb : b<=1) (hq : q=(18+b)/10) : q=1 := by
  omega

private theorem first_eight_pair (a g x y : Nat)
    (ha : a<=7 ∨ (10<=a ∧ a<=16))
    (hg : g=(a+1)/10)
    (hx : x=a%10+g)
    (hy : y=(18+a/10)%10+(a+1)%10) :
    x<=7 ∧ y=x+9 := by
  rcases ha with ha | ha <;> omega

private theorem next_nine_scan (x q : Nat)
    (hx : x<=7) (hq : q=(x+9+1)/10) : q=1 := by
  omega

private theorem four_to_seven_cases (x : Nat)
    (hlo : 4<=x) (hhi : x<=7) :
    x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by
  omega

private theorem nine_to_ten_fiber
    (x l2 l3 l4 a b c d : Nat)
    (hx0 : 4<=x) (hx1 : x<=7)
    (hl2 : l2=(x+1)/10)
    (hl3 : l3=(x+9+l2)/10)
    (hl4 : l4=(18+l3)/10)
    (ha : a=(x+1)%10+(x+1)%10)
    (hb : b=(x+9+l2)%10+(x+9+1)%10)
    (hc : c=(18+l3)%10+(18+1)%10)
    (hd : d=(18+l4)%10+(18+1)%10) :
    a=2*x+2 ∧ b=2*x-1 ∧ c=18 ∧ d=18 := by
  omega

private theorem ten_to_eleven_fiber
    (x h1 h2 l2 l3 a b c d : Nat)
    (hx : x=4 ∨ x=5 ∨ x=6 ∨ x=7)
    (hh2 : h2=(2*x-1+1)/10)
    (hh1 : h1=(2*x+2+h2)/10)
    (hl2 : l2=(2*x+2)/10)
    (hl3 : l3=(2*x-1+l2)/10)
    (ha : a=(2*x+2)%10+h1)
    (hb : b=(2*x-1+l2)%10+(2*x+2+h2)%10)
    (hc : c=(18+l3)%10+(2*x-1+1)%10)
    (hd : d=18) :
    (a=1 ∧ b=8 ∧ c=16 ∧ d=18) ∨
    (a=3 ∧ b=3 ∧ c=9 ∧ d=18) ∨
    (a=5 ∧ b=7 ∧ c=11 ∧ d=18) ∨
    (a=7 ∧ b=11 ∧ c=13 ∧ d=18) := by
  rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- Necessary projection of the supplied actual prefix. Both Phase9
paired alternatives remain premises until their same reverse scan
eliminates the small-first-value alternative. -/
private theorem prefix_four_rows
    (C : Nat → StripColumn)
    (s : ∀ i, i<=5 → PredecessorStep (C i) (C (i+1)))
    (h0 : C 0=bulkBoundaryColumn)
    (a81 : (C 1).a8<=7 ∨ (10<=(C 1).a8 ∧ (C 1).a8<=16))
    (a82 : (C 2).a8=18) (a83 : (C 3).a8=18)
    (a84 : (C 4).a8=18) (a85 : (C 5).a8=18)
    (h9clock :
      ((C 1).a9<=3 ∧ (C 2).h9=0) ∨
      (4<=(C 1).a9 ∧ (C 1).a9<=7 ∧ (C 2).h9=1)) :
    ((C 1).a11=1 ∧ (C 2).a11=8 ∧ (C 3).a11=16 ∧ (C 4).a11=18) ∨
    ((C 1).a11=3 ∧ (C 2).a11=3 ∧ (C 3).a11=9 ∧ (C 4).a11=18) ∨
    ((C 1).a11=5 ∧ (C 2).a11=7 ∧ (C 3).a11=11 ∧ (C 4).a11=18) ∨
    ((C 1).a11=7 ∧ (C 2).a11=11 ∧ (C 3).a11=13 ∧ (C 4).a11=18) := by
  have s0 := s 0 (by decide)
  have s1 := s 1 (by decide)
  have s2 := s 2 (by decide)
  have s3 := s 3 (by decide)
  have s4 := s 4 (by decide)
  have s5 := s 5 (by decide)
  have h82 : (C 2).h8=1 :=
    eighteen_scan (C 3).h8 (C 2).h8 s2.right_bounds.h8_le
      (by simpa only [a82] using s2.high8)
  have h83 : (C 3).h8=1 :=
    eighteen_scan (C 4).h8 (C 3).h8 s3.right_bounds.h8_le
      (by simpa only [a83] using s3.high8)
  have h84 : (C 4).h8=1 :=
    eighteen_scan (C 5).h8 (C 4).h8 s4.right_bounds.h8_le
      (by simpa only [a84] using s4.high8)
  have h85 : (C 5).h8=1 :=
    eighteen_scan (C 6).h8 (C 5).h8 s5.right_bounds.h8_le
      (by simpa only [a85] using s5.high8)
  have l81 : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have h81 : (C 1).h8=((C 1).a8+1)/10 := by
    simpa only [h82] using s1.high8
  have a91 : (C 1).a9=(C 1).a8%10+(C 1).h8 := by
    have hb : (C 1).h8<10 :=
      Nat.lt_of_le_of_lt s1.left_bounds.h8_le (by decide)
    simpa only [h0,bulkBoundaryColumn,l81,Nat.add_zero,Nat.zero_add,
      Nat.mod_eq_of_lt hb] using s0.even8
  have l82 : (C 2).l8=(C 1).a8/10 := by
    simpa only [l81,Nat.add_zero] using s1.low8
  have a92raw :
      (C 2).a9=(18+(C 1).a8/10)%10+((C 1).a8+1)%10 := by
    simpa only [a82,l82,h82] using s1.even8
  obtain ⟨xbound,a92⟩ :=
    first_eight_pair (C 1).a8 (C 1).h8 (C 1).a9 (C 2).a9
      a81 h81 a91 a92raw
  have l83 : (C 3).l8=1 :=
    eighteen_scan (C 2).l8 (C 3).l8 s2.left_bounds.l8_le
      (by simpa only [a82] using s2.low8)
  have a93 : (C 3).a9=18 := by
    simpa only [a83,l83,a82,h83] using s2.even8
  have l84 : (C 4).l8=1 := by
    simpa only [a83,l83] using s3.low8
  have a94 : (C 4).a9=18 := by
    simpa only [a84,l84,a83,h84] using s3.even8
  have l85 : (C 5).l8=1 := by
    simpa only [a84,l84] using s4.low8
  have a95 : (C 5).a9=18 := by
    simpa only [a85,l85,a84,h85] using s4.even8
  have h93 : (C 3).h9=1 :=
    eighteen_scan (C 4).h9 (C 3).h9 s3.right_bounds.h9_le
      (by simpa only [a93] using s3.high9)
  have h94 : (C 4).h9=1 :=
    eighteen_scan (C 5).h9 (C 4).h9 s4.right_bounds.h9_le
      (by simpa only [a94] using s4.high9)
  have h95 : (C 5).h9=1 :=
    eighteen_scan (C 6).h9 (C 5).h9 s5.right_bounds.h9_le
      (by simpa only [a95] using s5.high9)
  have h92 : (C 2).h9=1 :=
    next_nine_scan (C 1).a9 (C 2).h9 xbound
      (by simpa only [a92,h93] using s2.high9)
  have xlower : 4<=(C 1).a9 := by
    rcases h9clock with hz | ho
    · have hn : (0 : Nat)=1 := hz.2.symm.trans h92
      omega
    · exact ho.1
  have xvalues : (C 1).a9=4 ∨ (C 1).a9=5 ∨ (C 1).a9=6 ∨ (C 1).a9=7 :=
    four_to_seven_cases (C 1).a9 xlower xbound
  have l91 : (C 1).l9=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low9
  obtain ⟨a101,a102,a103,a104⟩ :=
    nine_to_ten_fiber (C 1).a9 (C 2).l9 (C 3).l9 (C 4).l9
      (C 1).a10 (C 2).a10 (C 3).a10 (C 4).a10
      xlower xbound
      (by simpa only [l91] using s1.low9)
      (by simpa only [a92] using s2.low9)
      (by simpa only [a93] using s3.low9)
      (by simpa only [l91,h92] using s1.odd9)
      (by simpa only [a92,h93] using s2.odd9)
      (by simpa only [a93,h94] using s3.odd9)
      (by simpa only [a94,h95] using s4.odd9)
  have h103 : (C 3).h10=1 :=
    eighteen_scan (C 4).h10 (C 3).h10 s3.right_bounds.h10_le
      (by simpa only [a103] using s3.high10)
  have h104 : (C 4).h10=1 :=
    eighteen_scan (C 5).h10 (C 4).h10 s4.right_bounds.h10_le
      (by simpa only [a104] using s4.high10)
  have l101 : (C 1).l10=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low10
  have l104 : (C 4).l10=1 :=
    eighteen_scan (C 3).l10 (C 4).l10 s3.left_bounds.l10_le
      (by simpa only [a103] using s3.low10)
  have a114 : (C 4).a11=18 := by
    simpa only [a104,l104,a103,h104] using s3.even10
  exact ten_to_eleven_fiber (C 1).a9 (C 1).h10 (C 2).h10
    (C 2).l10 (C 3).l10 (C 1).a11 (C 2).a11 (C 3).a11 (C 4).a11
    xvalues
    (by simpa only [a102,h103] using s2.high10)
    (by simpa only [a101] using s1.high10)
    (by simpa only [a101,l101,Nat.add_zero] using s1.low10)
    (by simpa only [a102] using s2.low10)
    (by
      have hb : (C 1).h10<10 :=
        Nat.lt_of_le_of_lt s1.left_bounds.h10_le (by decide)
      simpa only [h0,bulkBoundaryColumn,a101,l101,Nat.add_zero,Nat.zero_add,
        Nat.mod_eq_of_lt hb] using s0.even10)
    (by simpa only [a101,a102] using s1.even10)
    (by simpa only [a103,a102,h103] using s2.even10)
    a114

/-- These equations retain the same scans at every shared edge. The first
four cap cells are indices8 through11; the following actual scan is not
chosen. Every outgoing edge used here has crop0. -/
private structure BoundaryTrace
    (A L H : Nat → Nat → Nat) : Prop where
  cell_bound : ∀ u i, A u i<=18
  low_bound : ∀ u i, L u i<=1
  high_bound : ∀ u i, H u i<=1
  low_step : ∀ u i, i<=3 → L u (i+1)=(A u i+L u i)/10
  high_step : ∀ u i, i<=3 → H u i=(A u i+H u (i+1))/10
  low11 : L 11 0=1
  low12 : L 12 0=0
  low13 : L 13 0=1
  low14 : L 14 0=0
  odd11 : ∀ i, i<=3 →
    A 12 i=(A 11 i+L 11 i)%10+(A 11 i+H 11 (i+1))%10
  even12first : A 13 0=A 12 0%10+H 12 0
  even12 : ∀ i, i<=2 →
    A 13 (i+1)=(A 12 (i+1)+L 12 (i+1))%10+
      (A 12 i+H 12 (i+1))%10
  odd13 : ∀ i, i<=3 →
    A 14 i=(A 13 i+L 13 i)%10+(A 13 i+H 13 (i+1))%10
  even14first : A 15 0=A 14 0%10+H 14 0
  even14 : ∀ i, i<=2 →
    A 15 (i+1)=(A 14 (i+1)+L 14 (i+1))%10+
      (A 14 i+H 14 (i+1))%10

private theorem actual_boundary_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length) :
    BoundaryTrace
      (fun u i => cell (fullRow k R u) (8+i))
      (fun u i => lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+i))
      (fun u i => highAt (fullRow k R u) (rightFrameAt u).highIn (8+i)) := by
  let Q := fun u => fullRow k R u
  let A := fun u i => cell (Q u) (8+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (8+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (8+i)
  change BoundaryTrace A L H
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hp := (existingPredecessorCorePorts u).1
    have hr := existingPredecessorCoreWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hp,hr]
  have hA (u i : Nat) : A u i<=18 :=
    existingPredecessorCoreCellBound (Q u) (hedge u).1 (8+i)
  have hL (u i : Nat) : L u i<=1 :=
    existingPredecessorCoreLowBound (Q u) (hedge u).1
      (rightFrameAt u).lowIn (8+i) (low_in_le u)
  have hH (u i : Nat) : H u i<=1 :=
    existingPredecessorCoreHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn (8+i)
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hl (u i : Nat) (hi : i<=3) :
      L u (i+1)=(A u i+L u i)/10 := by
    simpa only [L,A,Nat.add_assoc] using
      existingPredecessorCoreLowSucc (Q u) (rightFrameAt u).lowIn (8+i)
        (by rw [hlen]; omega)
  have hh (u i : Nat) (hi : i<=3) :
      H u i=(A u i+H u (i+1))/10 := by
    simpa only [H,A,Nat.add_assoc] using
      existingPredecessorCoreHighSucc (Q u) (rightFrameAt u).highIn (8+i)
        (by rw [hlen]; omega)
  have ho (u : Nat) (hu : u=11 ∨ u=13) (i : Nat) (hi : i<=3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl <;> decide
    have hs := right_cap_interior_step u (8+i) (Q u) (Q (u+1))
      (hedge u) (by omega) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc]
      using hs
  have he (u : Nat) (hu : u=12 ∨ u=14) (i : Nat) (hi : i<=2) :
      A (u+1) (i+1)=(A u (i+1)+L u (i+1))%10+
        (A u i+H u (i+1))%10 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : u%2=0 := by
      rcases hu with rfl | rfl <;> decide
    have hj : 8+(i+1)-1=8+i := by omega
    have hs := right_cap_interior_step u (8+(i+1)) (Q u) (Q (u+1))
      (hedge u) (by omega) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have he0 (u : Nat) (hu : u=12 ∨ u=14) :
      A (u+1) 0=A u 0%10+H u 0 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : u%2=0 := by
      rcases hu with rfl | rfl <;> decide
    have hl0 : L u 0=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hb0 : cell (Q u) 7=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hs := right_cap_interior_step u 8 (Q u) (Q (u+1))
      (hedge u) (by decide) (by rw [hlen]; omega)
      (by rw [hc]; omega)
      (by rw [hc,Nat.sub_zero,hlen]; omega)
    have hn :
        A (u+1) 0=(A u 0+L u 0)%10+(cell (Q u) 7+H u 0)%10 := by
      simpa only [A,L,H,cell,Nat.add_zero,hc,Nat.sub_zero,hp,ite_true]
        using hs
    have hb : H u 0<10 := Nat.lt_of_le_of_lt (hH u 0) (by decide)
    simpa only [hl0,hb0,Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt hb] using hn
  exact {
    cell_bound := hA
    low_bound := hL
    high_bound := hH
    low_step := hl
    high_step := hh
    low11 := rfl
    low12 := rfl
    low13 := rfl
    low14 := rfl
    odd11 := ho 11 (Or.inl rfl)
    even12first := he0 12 (Or.inl rfl)
    even12 := he 12 (Or.inl rfl)
    odd13 := ho 13 (Or.inr rfl)
    even14first := he0 14 (Or.inr rfl)
    even14 := he 14 (Or.inr rfl) }

private theorem odd_eighteen_zero (b y : Nat)
    (hb : b<=1)
    (hy : y=(18+0)%10+(18+b)%10) :
    16<=y ∧ y<=17 := by
  omega

private theorem one_eight_sixteen_impossible
    (A L H : Nat → Nat → Nat) (tr : BoundaryTrace A L H)
    (a0 : A 11 0=1) (a1 : A 11 1=8) (a2 : A 11 2=16)
    (h13 : (A 13 0=3 ∧ H 13 1=0) ∨ (A 13 0=7 ∧ H 13 1=1)) :
    False := by
  have h112 : H 11 2=1 :=
    large_scan 16 (H 11 3) (H 11 2) (by decide) (by decide)
      (tr.high_bound 11 3)
      (by simpa only [a2] using tr.high_step 11 2 (by decide))
  have h111 : H 11 1=0 :=
    small_scan 8 (H 11 2) (H 11 1) (by decide) (tr.high_bound 11 2)
      (by simpa only [a1] using tr.high_step 11 1 (by decide))
  have l111 : L 11 1=0 := by
    simpa only [a0,tr.low11] using tr.low_step 11 0 (by decide)
  have a120 : A 12 0=3 := by
    simpa only [a0,tr.low11,h111] using tr.odd11 0 (by decide)
  have a121 : A 12 1=17 := by
    simpa only [a1,l111,h112] using tr.odd11 1 (by decide)
  have h121 : H 12 1=1 :=
    large_scan 17 (H 12 2) (H 12 1) (by decide) (by decide)
      (tr.high_bound 12 2)
      (by simpa only [a121] using tr.high_step 12 1 (by decide))
  have h120 : H 12 0=0 :=
    small_scan 3 (H 12 1) (H 12 0) (by decide) (tr.high_bound 12 1)
      (by simpa only [a120] using tr.high_step 12 0 (by decide))
  have l121 : L 12 1=0 := by
    simpa only [a120,tr.low12] using tr.low_step 12 0 (by decide)
  have a130 : A 13 0=3 := by
    simpa only [a120,h120] using tr.even12first
  have a131 : A 13 1=11 := by
    simpa only [a121,l121,a120,h121] using tr.even12 0 (by decide)
  have h131 : H 13 1=1 :=
    large_scan 11 (H 13 2) (H 13 1) (by decide) (by decide)
      (tr.high_bound 13 2)
      (by simpa only [a131] using tr.high_step 13 1 (by decide))
  rcases h13 with hz | ho
  · have hb := hz.2
    omega
  · have hb := ho.1
    omega

private theorem five_seven_impossible
    (A L H : Nat → Nat → Nat) (tr : BoundaryTrace A L H)
    (a0 : A 11 0=5) (a1 : A 11 1=7)
    (h11 :
      (A 11 0=1 ∧ H 11 1=0) ∨
      (A 11 0=3 ∧ H 11 1=0) ∨
      (A 11 0=5 ∧ H 11 1=1) ∨
      (A 11 0=7 ∧ H 11 1=1)) :
    False := by
  have h111 : H 11 1=0 :=
    small_scan 7 (H 11 2) (H 11 1) (by decide) (tr.high_bound 11 2)
      (by simpa only [a1] using tr.high_step 11 1 (by decide))
  rcases h11 with h1 | h3 | h5 | h7 <;> omega

private theorem fifteen_nine_bound (b y : Nat)
    (hb : b<=1)
    (hy : y=(9+1)%10+(16+b)%10) :
    y<=7 := by
  omega

private theorem three_three_nine_eighteen_impossible
    (A L H : Nat → Nat → Nat) (tr : BoundaryTrace A L H)
    (a0 : A 11 0=3) (a1 : A 11 1=3)
    (a2 : A 11 2=9) (a3 : A 11 3=18)
    (h15 : H 15 1=1) :
    False := by
  have h113 : H 11 3=1 :=
    eighteen_scan (H 11 4) (H 11 3) (tr.high_bound 11 4)
      (by simpa only [a3] using tr.high_step 11 3 (by decide))
  have h112 : H 11 2=1 := by
    simpa only [a2,h113] using tr.high_step 11 2 (by decide)
  have h111 : H 11 1=0 :=
    small_scan 3 (H 11 2) (H 11 1) (by decide) (tr.high_bound 11 2)
      (by simpa only [a1] using tr.high_step 11 1 (by decide))
  have l111 : L 11 1=0 := by
    simpa only [a0,tr.low11] using tr.low_step 11 0 (by decide)
  have l112 : L 11 2=0 := by
    simpa only [a1,l111] using tr.low_step 11 1 (by decide)
  have l113 : L 11 3=0 := by
    simpa only [a2,l112] using tr.low_step 11 2 (by decide)
  have a120 : A 12 0=7 := by
    simpa only [a0,tr.low11,h111] using tr.odd11 0 (by decide)
  have a121 : A 12 1=7 := by
    simpa only [a1,l111,h112] using tr.odd11 1 (by decide)
  have a122 : A 12 2=9 := by
    simpa only [a2,l112,h113] using tr.odd11 2 (by decide)
  have a123 : 16<=A 12 3 ∧ A 12 3<=17 :=
    odd_eighteen_zero (H 11 4) (A 12 3) (tr.high_bound 11 4)
      (by simpa only [a3,l113] using tr.odd11 3 (by decide))
  have h123 : H 12 3=1 :=
    large_scan (A 12 3) (H 12 4) (H 12 3)
      (by omega) (by omega) (tr.high_bound 12 4)
      (tr.high_step 12 3 (by decide))
  have h122 : H 12 2=1 := by
    simpa only [a122,h123] using tr.high_step 12 2 (by decide)
  have h121 : H 12 1=0 :=
    small_scan 7 (H 12 2) (H 12 1) (by decide) (tr.high_bound 12 2)
      (by simpa only [a121] using tr.high_step 12 1 (by decide))
  have h120 : H 12 0=0 :=
    small_scan 7 (H 12 1) (H 12 0) (by decide) (tr.high_bound 12 1)
      (by simpa only [a120] using tr.high_step 12 0 (by decide))
  have l121 : L 12 1=0 := by
    simpa only [a120,tr.low12] using tr.low_step 12 0 (by decide)
  have l122 : L 12 2=0 := by
    simpa only [a121,l121] using tr.low_step 12 1 (by decide)
  have a130 : A 13 0=7 := by
    simpa only [a120,h120] using tr.even12first
  have a131 : A 13 1=14 := by
    simpa only [a121,l121,a120,h121] using tr.even12 0 (by decide)
  have a132 : A 13 2=17 := by
    simpa only [a122,l122,a121,h122] using tr.even12 1 (by decide)
  have h132 : H 13 2=1 :=
    large_scan 17 (H 13 3) (H 13 2) (by decide) (by decide)
      (tr.high_bound 13 3)
      (by simpa only [a132] using tr.high_step 13 2 (by decide))
  have h131 : H 13 1=1 :=
    large_scan 14 (H 13 2) (H 13 1) (by decide) (by decide)
      (tr.high_bound 13 2)
      (by simpa only [a131] using tr.high_step 13 1 (by decide))
  have l131 : L 13 1=0 := by
    simpa only [a130,tr.low13] using tr.low_step 13 0 (by decide)
  have a140 : A 14 0=16 := by
    simpa only [a130,tr.low13,h131] using tr.odd13 0 (by decide)
  have a141 : A 14 1=9 := by
    simpa only [a131,l131,h132] using tr.odd13 1 (by decide)
  have l141 : L 14 1=1 := by
    simpa only [a140,tr.low14] using tr.low_step 14 0 (by decide)
  have a151 : A 15 1<=7 :=
    fifteen_nine_bound (H 14 1) (A 15 1) (tr.high_bound 14 1)
      (by simpa only [a141,l141,a140] using tr.even14 0 (by decide))
  have h151 : H 15 1=0 :=
    small_scan (A 15 1) (H 15 2) (H 15 1)
      (by omega) (tr.high_bound 15 2) (tr.high_step 15 1 (by decide))
  omega

private theorem seven_eleven_thirteen_eighteen_impossible
    (A L H : Nat → Nat → Nat) (tr : BoundaryTrace A L H)
    (a0 : A 11 0=7) (a1 : A 11 1=11)
    (a2 : A 11 2=13) (a3 : A 11 3=18)
    (h15 : H 15 1=1) :
    False := by
  have h113 : H 11 3=1 :=
    eighteen_scan (H 11 4) (H 11 3) (tr.high_bound 11 4)
      (by simpa only [a3] using tr.high_step 11 3 (by decide))
  have h112 : H 11 2=1 :=
    large_scan 13 (H 11 3) (H 11 2) (by decide) (by decide)
      (tr.high_bound 11 3)
      (by simpa only [a2] using tr.high_step 11 2 (by decide))
  have h111 : H 11 1=1 :=
    large_scan 11 (H 11 2) (H 11 1) (by decide) (by decide)
      (tr.high_bound 11 2)
      (by simpa only [a1] using tr.high_step 11 1 (by decide))
  have l111 : L 11 1=0 := by
    simpa only [a0,tr.low11] using tr.low_step 11 0 (by decide)
  have l112 : L 11 2=1 := by
    simpa only [a1,l111] using tr.low_step 11 1 (by decide)
  have a120 : A 12 0=16 := by
    simpa only [a0,tr.low11,h111] using tr.odd11 0 (by decide)
  have a121 : A 12 1=3 := by
    simpa only [a1,l111,h112] using tr.odd11 1 (by decide)
  have a122 : A 12 2=8 := by
    simpa only [a2,l112,h113] using tr.odd11 2 (by decide)
  have h122 : H 12 2=0 :=
    small_scan 8 (H 12 3) (H 12 2) (by decide) (tr.high_bound 12 3)
      (by simpa only [a122] using tr.high_step 12 2 (by decide))
  have h121 : H 12 1=0 :=
    small_scan 3 (H 12 2) (H 12 1) (by decide) (tr.high_bound 12 2)
      (by simpa only [a121] using tr.high_step 12 1 (by decide))
  have h120 : H 12 0=1 :=
    large_scan 16 (H 12 1) (H 12 0) (by decide) (by decide)
      (tr.high_bound 12 1)
      (by simpa only [a120] using tr.high_step 12 0 (by decide))
  have l121 : L 12 1=1 := by
    simpa only [a120,tr.low12] using tr.low_step 12 0 (by decide)
  have l122 : L 12 2=0 := by
    simpa only [a121,l121] using tr.low_step 12 1 (by decide)
  have a130 : A 13 0=7 := by
    simpa only [a120,h120] using tr.even12first
  have a131 : A 13 1=10 := by
    simpa only [a121,l121,a120,h121] using tr.even12 0 (by decide)
  have a132 : A 13 2=11 := by
    simpa only [a122,l122,a121,h122] using tr.even12 1 (by decide)
  have h132 : H 13 2=1 :=
    large_scan 11 (H 13 3) (H 13 2) (by decide) (by decide)
      (tr.high_bound 13 3)
      (by simpa only [a132] using tr.high_step 13 2 (by decide))
  have h131 : H 13 1=1 :=
    large_scan 10 (H 13 2) (H 13 1) (by decide) (by decide)
      (tr.high_bound 13 2)
      (by simpa only [a131] using tr.high_step 13 1 (by decide))
  have l131 : L 13 1=0 := by
    simpa only [a130,tr.low13] using tr.low_step 13 0 (by decide)
  have a140 : A 14 0=16 := by
    simpa only [a130,tr.low13,h131] using tr.odd13 0 (by decide)
  have a141 : A 14 1=1 := by
    simpa only [a131,l131,h132] using tr.odd13 1 (by decide)
  have h141 : H 14 1=0 :=
    small_scan 1 (H 14 2) (H 14 1) (by decide) (tr.high_bound 14 2)
      (by simpa only [a141] using tr.high_step 14 1 (by decide))
  have l141 : L 14 1=1 := by
    simpa only [a140,tr.low14] using tr.low_step 14 0 (by decide)
  have a151 : A 15 1=8 := by
    simpa only [a141,l141,a140,h141] using tr.even14 0 (by decide)
  have h151 : H 15 1=0 :=
    small_scan 8 (H 15 2) (H 15 1) (by decide) (tr.high_bound 15 2)
      (by simpa only [a151] using tr.high_step 15 1 (by decide))
  omega

/-- A supplied five-cell prefix beginning at the actual cap boundary is
impossible at width at least6, for every leading coefficient. This
extends the existing literal10 exclusion; it does not assert occurrence
of an eighteen interval or exclude a freely chosen projected path. -/
theorem returning_arbitrary_eighteen_entry_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length) :
    ¬∃ (a : Nat) (T : List Nat), R 8=[a,18,18,18,18]++T := by
  rintro ⟨a,T,hprefix⟩
  by_cases ha : a=10
  · subst a
    apply returning_phase_eight_ten_eighteen_prefix_impossible k R hk h
    exact ⟨[18,18,18]++T,hprefix⟩
  · clear ha
    have htime : 8<304*k := by omega
    have hp : periodicRow (304*k) R 8=[a,18,18,18,18]++T := by
      simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
    let C := fun i => actualStripColumn k R (7+i)
    have s (i : Nat) (hi : i<=5) :
        PredecessorStep (C i) (C (i+1)) := by
      simpa only [C,Nat.add_assoc] using
        returning_adjacent_predecessor_step k R hk h (7+i)
          (by omega) (by omega)
    have h0 : C 0=bulkBoundaryColumn :=
      returning_bulk_boundary_column k R hk h
    have a82 : (C 2).a8=18 := by
      change (word 8++periodicRow (304*k) R 8).getD 9 0=18
      rw [hp] <;> rfl
    have a83 : (C 3).a8=18 := by
      change (word 8++periodicRow (304*k) R 8).getD 10 0=18
      rw [hp] <;> rfl
    have a84 : (C 4).a8=18 := by
      change (word 8++periodicRow (304*k) R 8).getD 11 0=18
      rw [hp] <;> rfl
    have a85 : (C 5).a8=18 := by
      change (word 8++periodicRow (304*k) R 8).getD 12 0=18
      rw [hp] <;> rfl
    have early := returning_phase_eight_first_cap_range k R hk h (by omega)
    have arange :
        (C 1).a8<=7 ∨ (10<=(C 1).a8 ∧ (C 1).a8<=16) := by
      simpa only [C,actualStripColumn] using early.1
    have ninth :
        ((C 1).a9<=3 ∧ (C 2).h9=0) ∨
        (4<=(C 1).a9 ∧ (C 1).a9<=7 ∧ (C 2).h9=1) := by
      simpa only [C,actualStripColumn] using early.2
    have four := prefix_four_rows C s h0 arange a82 a83 a84 a85 ninth
    let A := fun u i => cell (fullRow k R u) (8+i)
    let L := fun u i => lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+i)
    let H := fun u i => highAt (fullRow k R u) (rightFrameAt u).highIn (8+i)
    have tr : BoundaryTrace A L H := actual_boundary_trace k R hk h hw
    have later := returning_first_cap_before_crop_profile k R hk h (by omega)
    have h15 : H 15 1=1 := later.2.1
    have h13 :
        (A 13 0=3 ∧ H 13 1=0) ∨
        (A 13 0=7 ∧ H 13 1=1) := later.2.2.2.1
    have h11 :
        (A 11 0=1 ∧ H 11 1=0) ∨
        (A 11 0=3 ∧ H 11 1=0) ∨
        (A 11 0=5 ∧ H 11 1=1) ∨
        (A 11 0=7 ∧ H 11 1=1) := later.2.2.2.2.2
    have patterns :
        (A 11 0=1 ∧ A 11 1=8 ∧ A 11 2=16 ∧ A 11 3=18) ∨
        (A 11 0=3 ∧ A 11 1=3 ∧ A 11 2=9 ∧ A 11 3=18) ∨
        (A 11 0=5 ∧ A 11 1=7 ∧ A 11 2=11 ∧ A 11 3=18) ∨
        (A 11 0=7 ∧ A 11 1=11 ∧ A 11 2=13 ∧ A 11 3=18) := by
      simpa only [C,actualStripColumn,A] using four
    rcases patterns with h1 | h3 | h5 | h7
    · exact one_eight_sixteen_impossible A L H tr
        h1.1 h1.2.1 h1.2.2.1 h13
    · exact three_three_nine_eighteen_impossible A L H tr
        h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 h15
    · exact five_seven_impossible A L H tr h5.1 h5.2.1 h11
    · exact seven_eleven_thirteen_eighteen_impossible A L H tr
        h7.1 h7.2.1 h7.2.2.1 h7.2.2.2 h15

#print axioms returning_arbitrary_eighteen_entry_prefix_impossible

end NeutralNineCap.EightBulkArbitraryEighteenEntry
