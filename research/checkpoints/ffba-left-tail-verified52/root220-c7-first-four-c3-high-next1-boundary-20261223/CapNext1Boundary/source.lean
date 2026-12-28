import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyNineSevenOneAlignedFollowing

/-! The same actual next1 ten arm reaches the complete phase40 word.
The existing aligned following bound is retained in full. The same small
head v of W forces its reverse-one exit to zero, so the actual phase40
prefix is 2,14,1,7,15,2. Its next cell is 2*v plus the reverse-one exit
of the same remaining word. No new physical premise is imposed.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyNinePrefixFilters
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyNineSevenOneAlignedFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyNineFortySevenOneFollowing

theorem small_word_reflected_exit_and_aligned
    (v : Nat) (Z : List Nat) (hv : v≤8) (hZ : bounded Z) :
    exitCarry (v::Z).reverse 1=0 ∧
    aligned (v::Z) 0 1=
      (2*v+exitCarry Z.reverse 1)::aligned Z 0 1 ∧
    exitCarry Z.reverse 1≤1 ∧
    2*v+exitCarry Z.reverse 1≤17 := by
  have hr : exitCarry Z.reverse 1≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hZero : (v+exitCarry Z.reverse 1)/10=0 := by omega
  have hReverse : exitCarry (v::Z).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hZero
  have hHead : (v+0)%10+(v+exitCarry Z.reverse 1)%10=
      2*v+exitCarry Z.reverse 1 := by omega
  have hDiv : (v+0)/10=0 := by omega
  have hAligned : aligned (v::Z) 0 1=
      (2*v+exitCarry Z.reverse 1)::aligned Z 0 1 := by
    simpa only [hHead,hDiv] using aligned_cons v Z 0 1
  exact ⟨hReverse,hAligned,hr,by omega⟩

abbrev SevenOneFortyFollowingBounds (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenOneAlignedFollowingBounds Q W ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      ∃ (v : Nat) (Z : List Nat),
        W=v::Z ∧ bounded Z ∧ v≤8 ∧
        exitCarry W 0=1 ∧ exitCarry Z 0=1 ∧ Z≠[] ∧
        exitCarry W.reverse 1=0 ∧ exitCarry Z.reverse 1≤1 ∧
        Q 39=11::6::10::13::7::1::W ∧
        Q 40=2::14::1::7::15::2::
          (2*v+exitCarry Z.reverse 1)::aligned Z 0 1 ∧
        (Q 38).tail.tail.tail.tail.tail.tail.headD 0=v ∧
        (Q 39).tail.tail.tail.tail.tail.tail.headD 0=v ∧
        (Q 40).tail.tail.tail.tail.tail.headD 0=2 ∧
        (Q 40).tail.tail.tail.tail.tail.tail.headD 0=
          2*v+exitCarry Z.reverse 1 ∧
        (Q 40).tail.tail.tail.tail.tail.tail.headD 0≤17)

theorem phase39_seven_one_following_forty_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneFortyFollowingBounds Q W := by
  have hPrior := phase39_seven_one_following_aligned_bounds Q W hKeep
  refine ⟨hPrior,?_⟩
  intro hTen
  obtain ⟨D,R,e,v,A,B,hD,hR,h37,h38,h39,hDr,hDf,hRword,hWword,
    hDshape,hA,hB,heLow,heHigh,hAf,hStep,hReverse,hBword,hvword,hExact,hv,
    hRshape,hRr,hWshape,h38cell,h39cell⟩ := hPrior.2.2 hTen
  let Z := phase38Scan B 0 (v+exitCarry B.reverse 0)
  have hWcut : W=v::Z := hWshape
  have hTerminal : PhaseThirtySevenFortyTerminalTrace Q := hKeep.1.2.2.1
  obtain ⟨T,S,L,hOld37,hT,hTne,hTf,hTr,hSword,hS,hOld38,hLword,hL,
    hOld39,hLf,hLr,h40,hRest⟩ := hTerminal
  have hLprefix : L=11::6::10::13::7::1::W := hOld39.symm.trans h39
  have hW : bounded W := by
    intro x hx
    apply hL x
    rw [hLprefix]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 6
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 13
        (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 1 hx)))))
  have hZ : bounded Z := by
    intro x hx
    exact hW x (by rw [hWcut]; exact List.mem_cons_of_mem v hx)
  obtain ⟨hWrCut,hAligned,hZr,hNext⟩ :=
    small_word_reflected_exit_and_aligned v Z hv hZ
  have hWr : exitCarry W.reverse 1=0 := by
    simpa only [hWcut] using hWrCut
  have hWf : exitCarry W 0=1 := by
    simpa [hLprefix,exitCarry] using hLf
  have hvDiv : v/10=0 := by omega
  have hZf : exitCarry Z 0=1 := by
    simpa only [hWcut,exitCarry,Nat.add_zero,hvDiv] using hWf
  have hZne : Z≠[] := by
    intro hnil
    have hBad : (0:Nat)=1 := by simpa only [hnil,exitCarry] using hZf
    omega
  have h40full : Q 40=2::14::1::7::15::2::aligned W 0 1 := by
    simpa [hLprefix,aligned_cons,List.reverse_cons,exit_append,exitCarry,hWr]
      using h40
  have h40tail : aligned W 0 1=
      (2*v+exitCarry Z.reverse 1)::aligned Z 0 1 := by
    simpa only [hWcut] using hAligned
  have h40cut : Q 40=2::14::1::7::15::2::
      (2*v+exitCarry Z.reverse 1)::aligned Z 0 1 := by
    simpa only [h40tail] using h40full
  have h40six : (Q 40).tail.tail.tail.tail.tail.headD 0=2 := by
    simp only [h40cut,List.tail_cons,List.headD_cons]
  have h40seven : (Q 40).tail.tail.tail.tail.tail.tail.headD 0=
      2*v+exitCarry Z.reverse 1 := by
    simp only [h40cut,List.tail_cons,List.headD_cons]
  exact ⟨v,Z,hWcut,hZ,hv,hWf,hZf,hZne,hWr,hZr,h39,h40cut,h38cell,
    h39cell,h40six,h40seven,by simpa only [h40seven] using hNext⟩

theorem returning_phase39_seven_one_following_forty_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneFortyFollowingBounds Q W := by
  exact phase39_seven_one_following_forty_bounds Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix)

#print axioms small_word_reflected_exit_and_aligned
#print axioms phase39_seven_one_following_forty_bounds
#print axioms returning_phase39_seven_one_following_forty_bounds

end PhaseThirtyNineFortySevenOneFollowing
end UniformCapLeftTailDynamics
