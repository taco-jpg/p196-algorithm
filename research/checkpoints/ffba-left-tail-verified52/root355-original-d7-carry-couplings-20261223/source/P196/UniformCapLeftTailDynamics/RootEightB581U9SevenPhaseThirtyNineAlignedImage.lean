import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.SevenFrameLiteralBridge

/-! Exact raw phase39 five-cell alignment.
The arbitrary suffix S is preserved. Its reflected inlet1 carry mu and
the distinct forward/reflected quotients k,c remain explicit.
No lower bound on d or original-orbit premise is required.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtyNineAlignedImage

theorem phase39_five_prefix_aligned_image
    (S : List Nat) (sigma d : Nat)
    (hS : bounded S) (hSigma : sigma≤1) (hd : d≤18) :
    let mu := exitCarry S.reverse 1
    let c := (d+mu)/10
    let k := (d+1)/10
    let a := (d+1)%10+(d+mu)%10
    mu≤1 ∧ c≤1 ∧ k≤1 ∧
      aligned ([11,6,10,14+sigma,d]++S) 0 1=
        [2,14,1,9+2*sigma+c,a]++aligned S k 1 := by
  dsimp only
  have hMu : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
  have hC : (d+exitCarry S.reverse 1)/10≤1 := by omega
  have hK : (d+1)/10≤1 := by omega
  refine ⟨hMu,hC,hK,?_⟩

  have hReverseD :
      exitCarry (d::S).reverse 1=(d+exitCarry S.reverse 1)/10 := by
    simp only [List.reverse_cons, exit_append, exitCarry]
  have hReverseFourth :
      exitCarry ((14+sigma)::d::S).reverse 1=1 := by
    rw [List.reverse_cons, exit_append]
    change (14+sigma+exitCarry (d::S).reverse 1)/10=1
    rw [hReverseD]
    omega
  have hReverseThird :
      exitCarry (10::(14+sigma)::d::S).reverse 1=1 := by
    rw [List.reverse_cons, exit_append]
    change (10+exitCarry ((14+sigma)::d::S).reverse 1)/10=1
    simp only [hReverseFourth, Nat.reduceAdd, Nat.reduceDiv]
  have hReverseSecond :
      exitCarry (6::10::(14+sigma)::d::S).reverse 1=0 := by
    rw [List.reverse_cons, exit_append]
    change (6+exitCarry (10::(14+sigma)::d::S).reverse 1)/10=0
    simp only [hReverseThird, Nat.reduceAdd, Nat.reduceDiv]

  have hFourthLow : (14+sigma+1)/10=1 := by omega
  have hFourthHead :
      (14+sigma+1)%10+
        (14+sigma+(d+exitCarry S.reverse 1)/10)%10=
        9+2*sigma+(d+exitCarry S.reverse 1)/10 := by omega

  have hCut1 :
      aligned (11::6::10::(14+sigma)::d::S) 0 1=
        2::aligned (6::10::(14+sigma)::d::S) 1 1 := by
    simpa only [hReverseSecond, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 11 (6::10::(14+sigma)::d::S) 0 1)
  have hCut2 :
      aligned (6::10::(14+sigma)::d::S) 1 1=
        14::aligned (10::(14+sigma)::d::S) 0 1 := by
    simpa only [hReverseThird, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 6 (10::(14+sigma)::d::S) 1 1)
  have hCut3 :
      aligned (10::(14+sigma)::d::S) 0 1=
        1::aligned ((14+sigma)::d::S) 1 1 := by
    simpa only [hReverseFourth, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 10 ((14+sigma)::d::S) 0 1)
  have hCut4 :
      aligned ((14+sigma)::d::S) 1 1=
        (9+2*sigma+(d+exitCarry S.reverse 1)/10)::
          aligned (d::S) 1 1 := by
    simpa only [hReverseD, hFourthHead, hFourthLow] using
      (aligned_cons (14+sigma) (d::S) 1 1)

  change aligned (11::6::10::(14+sigma)::d::S) 0 1=
    2::14::1::(9+2*sigma+(d+exitCarry S.reverse 1)/10)::
      ((d+1)%10+(d+exitCarry S.reverse 1)%10)::
        aligned S ((d+1)/10) 1
  simp only [hCut1, hCut2, hCut3, hCut4, aligned_cons]

#print axioms phase39_five_prefix_aligned_image
end B581U9SevenPhaseThirtyNineAlignedImage
end UniformCapLeftTailDynamics
