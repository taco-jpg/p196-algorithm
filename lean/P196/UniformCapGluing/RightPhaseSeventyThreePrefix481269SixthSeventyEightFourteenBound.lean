import P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269SixthSeventyEightBound
import P196.UniformCapGluing.RightPhaseSeventySixPrefix14591179ZeroLatch

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
This thin consequence keeps the exact original73 premises and all
same-row suffix exits. The previous bound X78<=15 is sharpened to14:
its large branch forces original76[14,5,9,11,7,9] and I76=1,
while the original76 whole-word latch excludes I77=1.
No width7 claim follows from original76 high inlet1.
Earlier physical transports, corrected C3 and the accepted finite latch
are reused with zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_zero_under_fifteen
    (x i : Nat) (upper : x≤15) (eqn : x=14+i) (not_one : i≠1) : i=0 := by
  omega

private theorem bound_of_large_equal_fourteen
    (x : Nat) (large : 14≤x → x=14) : x≤14 := by
  by_cases hx : 14≤x
  · have he := large hx
    omega
  · omega

theorem right228_phase73_prefix481269_sixth78_le_fourteen
    (R : Nat → List Nat) (h : Right228 R 0)
    (a73 : coeff (R 73) 0=4) (b73 : coeff (R 73) 1=8)
    (c73 : coeff (R 73) 2=12) (d73 : coeff (R 73) 3=6)
    (f73 : coeff (R 73) 4=9)
    (oneG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1)
    (oneG74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=1)
    (zeroG75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0) :
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤14 ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (14≤X 78 →
      X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
      F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
      X 78=14 ∧ I 77=0) := by
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤14 ∧
    G 78=1 ∧ G 79=0 ∧ G 81=1 ∧ E 83=1 ∧
    coeff (R 84) 0=2 ∧ coeff (R 84) 1=2 ∧ coeff (R 84) 2=4 ∧
    coeff (R 84) 3=5+G 83 ∧
    (14≤X 78 →
      X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
      F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
      X 78=14 ∧ I 77=0)
  obtain ⟨hw6,bound77,lower78,upper78,g78,g79,g81,e83,a84,b84,c84,d84,large78⟩ :=
    N76RightPhaseSeventyThreePrefix481269SixthSeventyEightBound.right228_phase73_prefix481269_sixth78_bound
      R h a73 b73 c73 d73 f73 oneG73 oneG74 zeroG75
  change X 77≤17 at bound77
  change 9≤X 78 at lower78
  change X 78≤15 at upper78
  change 14≤X 78 →
    X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
    F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
    X 78=14+I 77 at large78
  obtain ⟨_hwAgain,a76,b76,c76,d76,_e77,_f77,_g77,_previousCases⟩ :=
    N76RightPhaseSeventyThreePrefix481269OneFifthNine.right228_phase73_prefix481269_one_fifth_nine
      R h a73 b73 c73 d73 f73 oneG73 oneG74 zeroG75
  have refined :
      14≤X 78 →
        X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
        F 76=7 ∧ E 76=0 ∧ X 76=9 ∧ I 76=1 ∧ X 77=17 ∧
        X 78=14 ∧ I 77=0 := by
    intro hlarge
    obtain ⟨x73,i73,x74,x75,i75,f76,e76,x76,i76,x77,eq78⟩ := large78 hlarge
    have not_one : I 77≠1 := by
      intro i77
      exact N76RightPhaseSeventySixPrefix14591179ZeroLatch.right228_phase76_prefix14591179_no_double_one
        R h hw6 a76 b76 c76 d76 f76 x76 i76 i77
    have zero77 : I 77=0 :=
      carry_zero_under_fifteen (X 78) (I 77) upper78 eq78 not_one
    have exact78 : X 78=14 := by
      simpa only [zero77,Nat.add_zero] using eq78
    exact ⟨x73,i73,x74,x75,i75,f76,e76,x76,i76,x77,exact78,zero77⟩
  have upper14 : X 78≤14 := by
    apply bound_of_large_equal_fourteen (X 78)
    intro hlarge
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq78,_⟩ := refined hlarge
    exact eq78
  exact ⟨hw6,bound77,lower78,upper14,g78,g79,g81,e83,a84,b84,c84,d84,refined⟩

end N76RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound
#print axioms N76RightPhaseSeventyThreePrefix481269SixthSeventyEightFourteenBound.right228_phase73_prefix481269_sixth78_le_fourteen
