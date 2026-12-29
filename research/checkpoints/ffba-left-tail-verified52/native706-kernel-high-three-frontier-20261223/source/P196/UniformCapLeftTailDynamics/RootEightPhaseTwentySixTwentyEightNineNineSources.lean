import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightOneNineReverseZeroObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Two SAME leading nines are transported through the complete phase26
and phase28 residual maps. The source words, ports and terminal pads
remain explicit. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyEightOneNineReverseZeroObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightNineNineSources

theorem phase26_nine_nine_complete_sources
    (W V Y : List Nat) (hW : bounded W) (hY : bounded Y)
    (hNW : bounded (aligned W 0 0))
    (hWword : W=9::9::V) (hVr : exitCarry V.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=0)
    (hmap : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) :
    W=9::9::V ∧ exitCarry V.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
    (Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) ∧
    ∃ N U s, bounded V ∧ bounded N ∧ bounded U ∧
      N=aligned V 0 0 ∧ s=exitCarry N.reverse 0 ∧ s≤1 ∧
      aligned W 0 0=9::9::N ∧
      Y=(6+s)::((9+s)%10)::U ∧
      U++[16]=phase38Scan N 1 ((9+s)%10) ∧
      ((s=0 ∧ exitCarry U.reverse 1=1) ∨ s=1) := by
  have hV : bounded V := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 hx)
  let N := aligned V 0 0
  have hNineV : exitCarry (9::V).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hVr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hNword : aligned W 0 0=9::9::N := by
    simp only [hWword,aligned_cons,Nat.add_zero,hNineV,hVr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N]
  have hN : bounded N := by
    intro x hx
    apply hNW x
    rw [hNword]
    exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 hx)
  let s := exitCarry N.reverse 0
  have hs : s≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hquot : (9+s)/10=s := by omega
  have hOneReverse : exitCarry (9::N).reverse 0=s := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hquot
  have hTwoReverse : exitCarry (9::9::N).reverse 0=s := by
    have hstep : (9+exitCarry (9::N).reverse 0)/10=s := by
      simpa only [hOneReverse] using hquot
    simpa only [List.reverse_cons,exit_append,exitCarry] using hstep
  have hCells : Y++[16]=(6+s)::((9+s)%10)::
      phase38Scan N 1 ((9+s)%10) := by
    simpa only [hNword,hTwoReverse,phase38_scan_cons,hOneReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] using hmap
  cases Y with
  | nil =>
    have hbad : (16:Nat)=6+s := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hCells
    omega
  | cons y T =>
    have hParts : y=6+s ∧
        T++[16]=((9+s)%10)::phase38Scan N 1 ((9+s)%10) :=
      List.cons.inj (by simpa only [List.cons_append] using hCells)
    cases T with
    | nil =>
      have hbad : (16:Nat)=(9+s)%10 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hParts.2
      have hlt : (9+s)%10<10 := Nat.mod_lt _ (by decide)
      omega
    | cons z U =>
      have hU : bounded U := fun x hx =>
        hY x (List.mem_cons_of_mem y (List.mem_cons_of_mem z hx))
      have hTail : z=(9+s)%10 ∧
          U++[16]=phase38Scan N 1 ((9+s)%10) :=
        List.cons.inj (by simpa only [List.cons_append] using hParts.2)
      have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
        (fun x hx => hU x (List.mem_reverse.mp hx))
      have hRows : (s=0 ∧ exitCarry U.reverse 1=1) ∨ s=1 := by
        have hsCases : s=0 ∨ s=1 := by omega
        rcases hsCases with hs0|hs1
        · have hUrCases : exitCarry U.reverse 1=0 ∨
              exitCarry U.reverse 1=1 := by omega
          rcases hUrCases with hUr0|hUr1
          · have hNr0 : exitCarry N.reverse 0=0 := hs0
            have hCut9 : U++[16]=phase38Scan N 1 9 := by
              simpa only [hs0,Nat.reduceAdd,Nat.reduceMod] using hTail.2
            exact False.elim
              (phase38_one_nine_terminal_sixteen_reverse_zero_impossible
                N U hN hNr0 hUr0 hCut9)
          · exact Or.inl ⟨hs0,hUr1⟩
        · exact Or.inr hs1
      refine ⟨hWword,hVr,hYr,hmap,N,U,s,hV,hN,hU,rfl,rfl,hs,
        hNword,?_,hTail.2,hRows⟩
      simp only [hParts.1,hTail.1]

theorem phase26_phase28_nine_nine_thirteen_fourteen_sources
    (W V Y R : List Nat) (hW : bounded W) (hY : bounded Y)
    (hR : bounded R) (hNW : bounded (aligned W 0 0))
    (hKY : bounded (aligned Y 0 1))
    (hWword : W=9::9::V) (hVr : exitCarry V.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=0)
    (h26 : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0))
    (h28 : R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) :
    W=9::9::V ∧ exitCarry V.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
    (Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) ∧
    (R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) ∧
    R≠[] ∧ exitCarry R.reverse 1=1 ∧
    (R.headD 0=13 ∨ R.headD 0=14) ∧
    ∃ N U s L E, bounded V ∧ bounded N ∧ bounded U ∧
      bounded L ∧ bounded E ∧
      N=aligned V 0 0 ∧ s=exitCarry N.reverse 0 ∧ s≤1 ∧
      aligned W 0 0=9::9::N ∧
      Y=(6+s)::((9+s)%10)::U ∧
      U++[16]=phase38Scan N 1 ((9+s)%10) ∧
      ((s=0 ∧ exitCarry U.reverse 1=1) ∨ s=1) ∧
      L=aligned (((9+s)%10)::U) 0 1 ∧
      aligned Y 0 1=(13+s)::L ∧ R=(13+s)::E ∧
      E++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 := by
  obtain ⟨_,_,_,_,N,U,s,hV,hN,hU,hNdef,hsDef,hs,hNword,hYword,hCut,hRows⟩ :=
    phase26_nine_nine_complete_sources W V Y hW hY hNW
      hWword hVr hYr h26
  let L := aligned (((9+s)%10)::U) 0 1
  have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hKword : aligned Y 0 1=(13+s)::L := by
    rcases hRows with ⟨hs0,hUr1⟩|hs1
    · simp only [hYword,hs0,aligned_cons,List.reverse_cons,exit_append,
        exitCarry,hUr1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,L]
    · have hUrDiv : exitCarry U.reverse 1/10=0 :=
        Nat.div_eq_of_lt (by omega)
      simp only [hYword,hs1,aligned_cons,List.reverse_cons,exit_append,
        exitCarry,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,
        hUrDiv,L]
  have hL : bounded L := by
    intro x hx
    apply hKY x
    rw [hKword]
    exact List.mem_cons_of_mem (13+s) hx
  have hl : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hqr : (13+s+exitCarry L.reverse 1)/10=1 := by omega
  have hmr : (13+s+exitCarry L.reverse 1)%10=3+s+exitCarry L.reverse 1 := by omega
  have hqf : (13+s+1)/10=1 := by omega
  have hmf : (13+s+1)%10=4+s := by omega
  have hout : (4+s)+9=13+s := by omega
  have hCells : R++[10]=(13+s)::
      paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 := by
    simpa only [hKword,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,hqr,hmr,hqf,hmf,Nat.reduceAdd,hout] using h28
  cases R with
  | nil =>
    have hbad : (10:Nat)=13+s := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hCells
    omega
  | cons a E =>
    have hE : bounded E := fun x hx => hR x (List.mem_cons_of_mem a hx)
    have hParts : a=13+s ∧
        E++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 :=
      List.cons.inj (by simpa only [List.cons_append] using hCells)
    have he : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hRr : exitCarry (a::E).reverse 1=1 := by
      have hdiv : (a+exitCarry E.reverse 1)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
    have hHead : a=13 ∨ a=14 := by
      rcases hRows with ⟨hs0,_⟩|hs1
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ⟨hWword,hVr,hYr,h26,h28,by intro hn; cases hn,hRr,
      by simpa only [List.headD_cons] using hHead,
      N,U,s,L,E,hV,hN,hU,hL,hE,hNdef,hsDef,hs,hNword,
      hYword,hCut,hRows,rfl,hKword,?_,hParts.2⟩
    simpa only [hParts.1]

#print axioms phase26_nine_nine_complete_sources
#print axioms phase26_phase28_nine_nine_thirteen_fourteen_sources
end PhaseTwentySixTwentyEightNineNineSources
end UniformCapLeftTailDynamics
