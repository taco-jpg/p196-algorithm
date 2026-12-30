import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Same-word first-cell transport for both remaining B537 Q11 rows.
Every reflected source/image carry and every complete residual map is
retained. The scalar supplier is a separate new theorem, not an axiom.
No finite inverse, graph filter, or terminal checker is rerun.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourB537ForwardSources TerminalSixteenExcessZero
open B537Q11ZeroHeadScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11ZeroResidualSources

abbrev B537ZeroResidualHeads (R C T E : List Nat) : Prop :=
  R≠[] ∧ C≠[] ∧ T≠[] ∧ E≠[] ∧
    B537ZeroThreeMapHeadCase
      (R.headD 0) (exitCarry R.tail.reverse 1)
      (C.headD 0) (exitCarry C.tail.reverse 0)
      (T.headD 0) (exitCarry T.tail.reverse 1) (E.headD 0)
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)

theorem b537_zero_three_map_heads
    (R C T E : List Nat)
    (hR : bounded R) (hC : bounded C) (hT : bounded T)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 0))
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hRr : exitCarry R.reverse 1=0)
    (hHr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1).reverse 0=1)
    (hCr : exitCarry C.reverse 0=0)
    (hKr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0).reverse 0=1)
    (hTr : exitCarry T.reverse 1=0)
    (hEr : exitCarry E.reverse 1=0)
    (h12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0 0 2=C++[4])
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0) 0 0 0 8=T++[16])
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=E) :
    B537ZeroResidualHeads R C T E := by
  have hRne : R≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hRr
  have hCne : C≠[] := by
    intro hn
    simp only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left,exitCarry] at hKr
  have hTne : T≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hTr
  have hEne : E≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hEr
  obtain ⟨x,A,hRshape⟩ : ∃ x A, R=x::A := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨y,D,hCshape⟩ : ∃ y D, C=y::D := by
    cases C with
    | nil => exact False.elim (hCne rfl)
    | cons y D => exact ⟨y,D,rfl⟩
  obtain ⟨b,F,hTshape⟩ : ∃ b F, T=b::F := by
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons b F => exact ⟨b,F,rfl⟩
  obtain ⟨e,V,hEshape⟩ : ∃ e V, E=e::V := by
    cases E with
    | nil => exact False.elim (hEne rfl)
    | cons e V => exact ⟨e,V,rfl⟩
  subst R
  subst C
  subst T
  subst E
  have hA : bounded A := fun a ha => hR a (List.mem_cons_of_mem x ha)
  have hD : bounded D := fun a ha => hC a (List.mem_cons_of_mem y ha)
  have hF : bounded F := fun a ha => hT a (List.mem_cons_of_mem b ha)
  let s := exitCarry A.reverse 1
  let v := exitCarry D.reverse 0
  let z := exitCarry F.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hv : v≤1 := exit_bound D.reverse 0 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  have hz : z≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  let g := (x+1)%10+(x+s)%10
  let k := (y+1)%10+(y+v)%10
  let j := (b+1)%10+(b+z)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
  let K := N152CarrySeparation.NeutralRunInverse.aligned D ((y+1)/10) 0
  let J := N152CarrySeparation.NeutralRunInverse.aligned F ((b+1)/10) 1
  have hHform : N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::H := by
    simpa only [g,H,s] using
      (N152CarrySeparation.NeutralRunInverse.aligned_cons x A 1 1)
  have hKform : N152CarrySeparation.NeutralRunInverse.aligned (y::D) 1 0=k::K := by
    simpa only [k,K,v] using
      (N152CarrySeparation.NeutralRunInverse.aligned_cons y D 1 0)
  have hJform : N152CarrySeparation.NeutralRunInverse.aligned (b::F) 1 1=j::J := by
    simpa only [j,J,z] using
      (N152CarrySeparation.NeutralRunInverse.aligned_cons b F 1 1)
  have hHtail : bounded H := by
    intro a ha
    apply hH a
    rw [hHform]
    exact List.mem_cons_of_mem g ha
  have hKtail : bounded K := by
    intro a ha
    apply hK a
    rw [hKform]
    exact List.mem_cons_of_mem k ha
  have hJtail : bounded J := by
    intro a ha
    apply hJ a
    rw [hJform]
    exact List.mem_cons_of_mem j ha
  let u := exitCarry H.reverse 0
  let t := exitCarry K.reverse 0
  let n := exitCarry J.reverse 1
  have hu : u≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hHtail a (List.mem_reverse.mp ha))
  have ht : t≤1 := exit_bound K.reverse 0 (by decide)
    (fun a ha => hKtail a (List.mem_reverse.mp ha))
  have hn : n≤1 := exit_bound J.reverse 1 (by decide)
    (fun a ha => hJtail a (List.mem_reverse.mp ha))
  have hRcell : (x+s)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,s] using hRr
  have hCcell : (y+v)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,v] using hCr
  have hTcell : (b+z)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,z] using hTr
  have hHcell : (g+u)/10=1 := by
    simpa only [hHform,List.reverse_cons,exit_append,exitCarry,u] using hHr
  have hKcell : (k+t)/10=1 := by
    simpa only [hKform,List.reverse_cons,exit_append,exitCarry,t] using hKr
  have hWholeJ :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (b::F) 1 1).reverse 1=
        (j+n)/10 := by
    simp only [hJform,List.reverse_cons,exit_append,exitCarry,n]
  have hy : y=g%10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h12
    have hcell : g%10=y := by
      simpa only [hHform,padded_scan_cons,Nat.add_zero,
        List.cons_append,List.headD_cons] using hh
    exact hcell.symm
  have hb : b=k%10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h14
    have hcell : k%10=b := by
      simpa only [hKform,padded_scan_cons,Nat.add_zero,
        List.cons_append,List.headD_cons] using hh
    exact hcell.symm
  have he : e=j%10+(5+(j+n)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h16
    have hcell : j%10+(5+(j+n)/10)=e := by
      simpa only [hWholeJ,hJform,padded_scan_cons,Nat.add_zero,
        List.headD_cons] using hh
    exact hcell.symm
  have hEcell : (e+exitCarry V.reverse 1)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
  have hCases := b537_zero_three_map_heads_scalar
    x s g u y v k t b z j n e ((j+n)/10)
    hs hu hv ht hz hn (by omega) (by omega) (by omega)
    rfl (by omega) hy rfl (by omega) hb rfl rfl he (by omega)
  refine ⟨hRne,hCne,hTne,hEne,?_⟩
  simpa only [List.headD_cons,List.tail_cons,hWholeJ,s,v,z] using hCases

#print axioms b537_zero_three_map_heads
end B537Q11ZeroResidualSources
end UniformCapLeftTailDynamics
