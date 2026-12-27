import P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneZero73Cut
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147160Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original71 fourth-one branch with actual drop4 exits1 at71/73/75
has actual drop5 exits1 at73 and75. Its row76 prefix is[14,7,16,1].
This thin application reuses both frozen fifth-strip branches, the new zero73
exclusion and the separate original76 fourth-zero cut, with no repeated credit.
-/
namespace N76RightPhaseSeventyOneFourthOneTripleOneOne75
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

theorem right228_phase71_fourth_one_triple_one_drop5_seventyfive_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1 ∧
      exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=1 ∧
      coeff (R 74) 4=8 ∧ coeff (R 75) 4=10 ∧
      coeff (R 76) 0=14 ∧ coeff (R 76) 1=7 ∧
      coeff (R 76) 2=16 ∧ coeff (R 76) 3=1 := by
  have one73 :=
    N76RightPhaseSeventyOneFourthOneTripleOneZero73Cut.right228_phase71_fourth_one_triple_one_drop5_seventythree_one
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75
  have strip :=
    N76RightPhaseSeventyOneFourthOneTripleOneFifth.right228_phase71_fourth_one_triple_one_fifth_refinement
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75
  rcases strip with ⟨_,_,_,_,_,_,_,branches⟩
  obtain ⟨f74,f75,d76g⟩ :
      coeff (R 74) 4=8 ∧ coeff (R 75) 4=10 ∧
      coeff (R 76) 3=
        exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn := by
    rcases branches with ⟨zero,_,_,_,_⟩|⟨_,hf74,hf75,hd76⟩
    · change exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=0 at zero
      omega
    · exact ⟨hf74,hf75,hd76⟩
  have first_three :=
    N76RightPhaseSeventyOnePrefix101217FourthOneOneRefinement.right228_phase71_prefix101217_fourth_one_one71_late_carries
      R h hw a71 b71 c71 d71 oneE71
  have a76 : coeff (R 76) 0=14 := first_three.1
  have b76 : coeff (R 76) 1=7 := first_three.2.1
  have c76formula := first_three.2.2.1
  change coeff (R 76) 2=
    13+2*exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn+
      exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn at c76formula
  have c76 : coeff (R 76) 2=16 := by
    simpa only [oneE73,oneE75,Nat.reduceMul,Nat.reduceAdd] using c76formula
  have bound :
      exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn≤1 :=
    actual_suffix_bound R h (75 : Fin 228) 5
  have cases75 :
      exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0 ∨
      exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=1 := by omega
  have one75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=1 := by
    rcases cases75 with zero|one
    · have d76zero : coeff (R 76) 3=0 := d76g.trans zero
      exact False.elim
        (N76RightPhaseSeventySixPrefix147160Cut.right228_phase76_prefix147160_impossible
          R h hw a76 b76 c76 d76zero)
    · exact one
  exact ⟨one73,one75,f74,f75,a76,b76,c76,d76g.trans one75⟩

#print axioms right228_phase71_fourth_one_triple_one_drop5_seventyfive_one
end N76RightPhaseSeventyOneFourthOneTripleOneOne75
