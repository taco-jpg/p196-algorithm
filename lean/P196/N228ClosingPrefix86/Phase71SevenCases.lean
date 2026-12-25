import P196.N228ClosingPrefix86.Phase72SixCases
import P196.N228ClosingPrefix86.LowBranchPhase71
import P196.N228ClosingPrefix86.MiddleBranchPhase71
import P196.N228ClosingPrefix85.Phase71Source

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The accepted local third-cell inverse applies to the same actual
phase71 edge at each independent First228 lap. -/
theorem first228_phase224_prefix145_or1414_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (c : Nat) (E : List Nat)
    (hc : c=5 ∨ c=14)
    (ht : Q ((76*k.val+224)%228)=1::4::c::E) :
    ∃ F, bounded F ∧
      ((c=5 ∧ Q ((76*k.val+223)%228)=10::11::12::F ∧
          exitCarry F.reverse 0=0) ∨
       (c=14 ∧ Q ((76*k.val+223)%228)=10::11::16::F ∧
          exitCarry F.reverse 0=1)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+223)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hn : s+1<228 := by dsimp [s]; omega
  have hm : s%76=71 := by dsimp [s]; omega
  have hi : s+1=(76*k.val+224)%228 := by dsimp [s]; omega
  have he := hl s hs
  have he' : Accept closing71 (Q s) (Q (s+1)) := by
    simpa only [hm,table71,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hn] using he
  have h71 : Accept closing71 (Q ((76*k.val+223)%228)) (1::4::c::E) := by
    simpa only [hi,ht] using he'
  exact N228ClosingPrefix85.phase71_prefix145_or1414_preimage
    (Q ((76*k.val+223)%228)) E c hc h71

/-- Seven correlated necessary families retain the actual three words,
their physical remainders, and every carry supplied by the prior cuts.
The three roots are independent; no width or equal-root premise is used. -/
theorem first228_prefix86_phase71_seven_cases (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ A B C,
      ((Q ((76*k.val+225)%228)=10::1::0::B ∧
        exitCarry B.reverse 0=0 ∧
        ((Q ((76*k.val+224)%228)=1::0::0::A ∧
          Q ((76*k.val+223)%228)=10::9::9::C ∧ exitCarry C.reverse 0=1) ∨
         (Q ((76*k.val+224)%228)=10::9::9::A ∧ exitCarry A.reverse 1=1 ∧
          (Q ((76*k.val+223)%228)=15::9::4::C ∨
           Q ((76*k.val+223)%228)=15::9::9::C) ∧ exitCarry C.reverse 0=0))) ∨
       (Q ((76*k.val+225)%228)=10::5::10::B ∧
        exitCarry B.reverse 0=0 ∧
        ((Q ((76*k.val+224)%228)=1::4::6::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=1) ∨
         (Q ((76*k.val+224)%228)=1::4::15::A ∧
          Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0))) ∨
       (Q ((76*k.val+225)%228)=10::5::9::B ∧
        exitCarry B.reverse 0=1 ∧
        ((Q ((76*k.val+224)%228)=1::4::5::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=0) ∨
         (Q ((76*k.val+224)%228)=1::4::14::A ∧
          Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1)))) := by
  obtain ⟨A,B,hcases⟩ := first228_prefix86_phase72_six_cases Q h k T hroot
  rcases hcases with ⟨h73,hB,h72⟩ | ⟨h73,hB,h72⟩ | ⟨h73,hB,h72⟩
  · obtain ⟨A',C,hparts⟩ :=
      first228_phase225_prefix1010_phase71_source Q h k B h73
    refine ⟨A',B,C,Or.inl ⟨h73,hB,?_⟩⟩
    rcases hparts with ⟨h72',h71,hC⟩ | ⟨h72',hA,c,hc,h71,hC⟩
    · exact Or.inl ⟨h72',h71,hC⟩
    · refine Or.inr ⟨h72',hA,?_,hC⟩
      rcases hc with rfl | rfl
      · exact Or.inl h71
      · exact Or.inr h71
  · rcases h72 with hp | hp
    · obtain ⟨C,bC,hparts⟩ :=
        first228_phase224_prefix146_or1415_source Q h k 6 A (Or.inl rfl) hp
      rcases hparts with ⟨_,h71,hC⟩ | ⟨bad,_,_⟩
      · exact ⟨A,B,C,Or.inr (Or.inl ⟨h73,hB,Or.inl ⟨hp,h71,hC⟩⟩)⟩
      · omega
    · obtain ⟨C,bC,hparts⟩ :=
        first228_phase224_prefix146_or1415_source Q h k 15 A (Or.inr rfl) hp
      rcases hparts with ⟨bad,_,_⟩ | ⟨_,h71,hC⟩
      · omega
      · exact ⟨A,B,C,Or.inr (Or.inl ⟨h73,hB,Or.inr ⟨hp,h71,hC⟩⟩)⟩
  · rcases h72 with hp | hp
    · obtain ⟨C,bC,hparts⟩ :=
        first228_phase224_prefix145_or1414_source Q h k 5 A (Or.inl rfl) hp
      rcases hparts with ⟨_,h71,hC⟩ | ⟨bad,_,_⟩
      · exact ⟨A,B,C,Or.inr (Or.inr ⟨h73,hB,Or.inl ⟨hp,h71,hC⟩⟩)⟩
      · omega
    · obtain ⟨C,bC,hparts⟩ :=
        first228_phase224_prefix145_or1414_source Q h k 14 A (Or.inr rfl) hp
      rcases hparts with ⟨bad,_,_⟩ | ⟨_,h71,hC⟩
      · omega
      · exact ⟨A,B,C,Or.inr (Or.inr ⟨h73,hB,Or.inr ⟨hp,h71,hC⟩⟩)⟩

#print axioms first228_phase224_prefix145_or1414_source
#print axioms first228_prefix86_phase71_seven_cases
end N228ClosingPrefix86
