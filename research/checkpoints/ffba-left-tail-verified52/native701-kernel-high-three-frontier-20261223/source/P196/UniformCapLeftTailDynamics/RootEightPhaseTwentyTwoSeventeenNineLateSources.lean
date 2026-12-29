import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenLateHeadSources

/-! The SAME source17 row forces the following source9 and the next
late9. The reflected-one, inlet-one/pad-nine obstruction is proved on
the original finite source word. Every earlier state and scan is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenNineLateSources

theorem padded_one_nine_reflected_one_reverse_zero_impossible (A : List Nat) :
    exitCarry A.reverse 1=0 →
    exitCarry (paddedScan A 1 1 9 4).reverse 1=0 → False := by
  induction A with
  | nil =>
    intro hIn hOut
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hIn
    exact (by decide : (1:Nat)≠0) hbad
  | cons a A ih =>
    intro hIn hOut
    let q := exitCarry A.reverse 1
    have hSource : (a+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hIn
    have ha : a≤9 := by omega
    let K := paddedScan A ((a+1)/10) 1 ((a+q)%10) 4
    have hword : paddedScan (a::A) 1 1 9 4=((a+1)%10+9)::K :=
      padded_scan_cons a A 1 1 9 4
    have hImage : ((a+1)%10+9+exitCarry K.reverse 1)/10=0 := by
      simpa only [hword,List.reverse_cons,exit_append,exitCarry] using hOut
    have ha9 : a=9 := by omega
    have hq0 : q=0 := by omega
    have hKr : exitCarry K.reverse 1=0 := by
      have hmod : (a+1)%10=0 := by
        simp only [ha9,Nat.reduceAdd,Nat.reduceMod]
      rw [hmod] at hImage
      omega
    have hKcut : K=paddedScan A 1 1 9 4 := by
      simp only [K,ha9,hq0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hTail : exitCarry (paddedScan A 1 1 9 4).reverse 1=0 := by
      simpa only [hKcut] using hKr
    exact ih hq0 hTail

private theorem seventeen_following_scalar
    (e q n k : Nat) (hlo : 8≤e) (hhi : e≤9)
    (hq : q≤1) (hn : n≤1) (hk : k≤1)
    (hSource : (e+q)/10=0)
    (hImage :
      (((e+1)%10+(e+q)%10+1)%10+
        (4+((e+1)%10+(e+q)%10+n)/10)+k)/10=0) :
    e=9 ∧ q=0 := by
  have heCases : e=8 ∨ e=9 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases heCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hSource hImage <;>
    omega

theorem phase20_phase22_phase24_seventeen_nine_late_sources
    (E J D G Z : List Nat)
    (hE : bounded E) (hJ : bounded J) (hD : bounded D)
    (hG : bounded G) (hZ : bounded Z)
    (hEr : exitCarry E.reverse 1=0) (hState : Terminal16State E 9)
    (hJword : J=aligned E 1 1)
    (hDmap : D=paddedScan J 1 1 ((14+exitCarry J.reverse 1)%10) 4)
    (hDr : exitCarry D.reverse 1=0)
    (hGword : G=aligned D 0 1) (hGr : exitCarry G.reverse 0=0)
    (hZmap : Z++[4]=paddedScan G 1 0 9 2)
    (hZr : exitCarry Z.reverse 0=1) :
    exitCarry E.reverse 1=0 ∧ Terminal16State E 9 ∧
    J=aligned E 1 1 ∧
    D=paddedScan J 1 1 ((14+exitCarry J.reverse 1)%10) 4 ∧
    exitCarry D.reverse 1=0 ∧ G=aligned D 0 1 ∧
    exitCarry G.reverse 0=0 ∧ Z++[4]=paddedScan G 1 0 9 2 ∧
    exitCarry Z.reverse 0=1 ∧
    ∃ C N K O V, bounded C ∧ bounded N ∧ bounded K ∧
      bounded O ∧ bounded V ∧
      E=9::C ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 0 ∧
      J=9::N ∧ N=aligned C 1 1 ∧ exitCarry N.reverse 1=0 ∧
      D=4::K ∧ exitCarry K.reverse 1=1 ∧
      K=paddedScan N 1 1 9 4 ∧
      G=9::O ∧ O=aligned K 0 1 ∧ exitCarry O.reverse 0=0 ∧
      Z=9::V ∧ exitCarry V.reverse 0=1 ∧
      V++[4]=paddedScan O 1 0 9 2 := by
  refine ⟨hEr,hState,hJword,hDmap,hDr,hGword,hGr,hZmap,hZr,?_⟩
  have hj : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hPad : (14+exitCarry J.reverse 1)%10=4+exitCarry J.reverse 1 := by omega
  have hDnorm : D=paddedScan J 1 1 (4+exitCarry J.reverse 1) 4 := by
    simpa only [hPad] using hDmap
  cases E with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hEr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons e C =>
    have hC : bounded C := fun x hx => hE x (List.mem_cons_of_mem e hx)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSource : (e+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hEr
    have hBounds := terminal16_head_bounds (e::C) 9 hState
    have hlo : 8≤e := by
      simp only [List.cons_append,List.headD_cons] at hBounds
      omega
    have hhi : e≤9 := by omega
    let j := (e+1)%10+(e+q)%10
    let N := aligned C ((e+1)/10) 1
    have hJshape : J=j::N := by
      simpa only [aligned_cons,j,N,q] using hJword
    have hN : bounded N := by
      intro x hx
      apply hJ x
      rw [hJshape]
      exact List.mem_cons_of_mem j hx
    let n := exitCarry N.reverse 1
    have hn : n≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    let t := (j+1)%10+(4+(j+n)/10)
    let K := paddedScan N ((j+1)/10) 1 ((j+n)%10) 4
    have hDshape : D=t::K := by
      simpa only [hJshape,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,t,K,n] using hDnorm
    have hK : bounded K := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem t hx
    let k := exitCarry K.reverse 1
    have hk : k≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hImage : (t+k)/10=0 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,k] using hDr
    obtain ⟨he9,hq0⟩ := seventeen_following_scalar e q n k hlo hhi hq hn hk
      hSource (by simpa only [t,j] using hImage)
    have hj9 : j=9 := by
      simp only [j,he9,hq0,Nat.reduceAdd,Nat.reduceMod]
    have hNword : N=aligned C 1 1 := by
      simp only [N,he9,Nat.reduceAdd,Nat.reduceDiv]
    have hJ9 : J=9::N := by simpa only [hj9] using hJshape
    have ht : t=4+n := by
      have hqn : (9+n)/10=n := by omega
      simp only [t,hj9,Nat.reduceAdd,Nat.reduceMod,hqn,Nat.zero_add]
    let g := (4+n)%10+(4+n+k)%10
    let O := aligned K ((4+n)/10) 1
    have hGshape : G=g::O := by
      simpa only [hDshape,ht,aligned_cons,g,O,k] using hGword
    have hO : bounded O := by
      intro x hx
      apply hG x
      rw [hGshape]
      exact List.mem_cons_of_mem g hx
    have hGport : (g+exitCarry O.reverse 0)/10=0 := by
      simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hGr
    have hg : g=8+2*n+k := by
      have hm1 : (4+n)%10=4+n := Nat.mod_eq_of_lt (by omega)
      have hm2 : (4+n+k)%10=4+n+k := Nat.mod_eq_of_lt (by omega)
      simp only [g,hm1,hm2]
      omega
    have hn0 : n=0 := by omega
    have hKcut : K=paddedScan N 1 1 9 4 := by
      simp only [K,hj9,hn0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hk1 : k=1 := by
      have hkCases : k=0 ∨ k=1 := by omega
      rcases hkCases with hk0|hkOne
      · have hKr0 : exitCarry K.reverse 1=0 := hk0
        have hOut : exitCarry (paddedScan N 1 1 9 4).reverse 1=0 := by
          simpa only [hKcut] using hKr0
        exact False.elim (padded_one_nine_reflected_one_reverse_zero_impossible N hn0 hOut)
      · exact hkOne
    have ht4 : t=4 := by simpa only [hn0,Nat.add_zero] using ht
    have hg9 : g=9 := by simpa only [hn0,hk1,Nat.reduceMul,Nat.reduceAdd] using hg
    have hD4 : D=4::K := by simpa only [ht4] using hDshape
    have hG9 : G=9::O := by simpa only [hg9] using hGshape
    have hOword : O=aligned K 0 1 := by
      simp only [O,hn0,Nat.reduceAdd,Nat.reduceDiv]
    have hOr : exitCarry O.reverse 0=0 := by omega
    have hCstate : Terminal16State C 0 := by
      have h9state : Terminal16State (9::C) 9 := by simpa only [he9] using hState
      have hs := terminal16_normal_step C 9 9 h9state (by decide) (by decide)
      simpa only [Nat.reduceSub] using hs
    have hZcells : Z++[4]=9::paddedScan O 1 0 9 2 := by
      simpa only [hG9,padded_scan_cons,hOr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using hZmap
    cases Z with
    | nil =>
      have hbad : (4:Nat)=9 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hZcells
      exact False.elim ((by decide : (4:Nat)≠9) hbad)
    | cons z V =>
      have hV : bounded V := fun x hx => hZ x (List.mem_cons_of_mem z hx)
      have hParts : z=9 ∧ V++[4]=paddedScan O 1 0 9 2 :=
        List.cons.inj (by simpa only [List.cons_append] using hZcells)
      have hv : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have hZport : (9+exitCarry V.reverse 0)/10=1 := by
        simpa only [hParts.1,List.reverse_cons,exit_append,exitCarry] using hZr
      have hVr : exitCarry V.reverse 0=1 := by omega
      exact ⟨C,N,K,O,V,hC,hN,hK,hO,hV,by simpa only [he9],
        hq0,hCstate,hJ9,hNword,hn0,hD4,hk1,hKcut,hG9,hOword,hOr,
        by simpa only [hParts.1],hVr,hParts.2⟩

#print axioms padded_one_nine_reflected_one_reverse_zero_impossible
#print axioms seventeen_following_scalar
#print axioms phase20_phase22_phase24_seventeen_nine_late_sources
end PhaseTwentyTwoSeventeenNineLateSources
end UniformCapLeftTailDynamics
