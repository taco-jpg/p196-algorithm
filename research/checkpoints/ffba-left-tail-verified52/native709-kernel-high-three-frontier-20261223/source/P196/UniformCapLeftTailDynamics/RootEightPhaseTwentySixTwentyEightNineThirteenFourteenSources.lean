import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightOneNineReverseZeroObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! A SAME late source9 has phase28 image head13 or14. The complete
phase26 and phase28 maps and all true residual ports are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyEightOneNineReverseZeroObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightNineThirteenFourteenSources

private theorem aligned_zero_zero_reverse_one_head_upper
    (Z : List Nat) (hZ : bounded Z) (hZr : exitCarry Z.reverse 0=1) :
    (aligned Z 0 0).headD 0≤17 := by
  cases Z with
  | nil =>
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hZr
    exact False.elim ((by decide : (0:Nat)≠1) hbad)
  | cons z T =>
    have hz : z≤18 := hZ z List.mem_cons_self
    have hT : bounded T := fun x hx => hZ x (List.mem_cons_of_mem z hx)
    let r := exitCarry T.reverse 0
    have hr : r≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hquot : (z+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hZr
    have hHead : (aligned (z::T) 0 0).headD 0=z%10+(z+r)%10 := by
      simp only [aligned_cons,Nat.add_zero,List.headD_cons,r]
    have hz9 : 9≤z := by omega
    by_cases hzEq : z=9
    · have hr1 : r=1 := by omega
      have hsmall : (9:Nat)≤17 := by decide
      simpa only [hHead,hzEq,hr1,Nat.reduceAdd,Nat.reduceMod] using hsmall
    · have hz10 : 10≤z := by omega
      have hm0 : z%10=z-10 := by omega
      have hm1 : (z+r)%10=z+r-10 := by omega
      rw [hHead,hm0,hm1]
      omega

theorem phase38_zero_pad_head_below_eighteen_reverse_zero
    (N U : List Nat) (hN : bounded N) (hU : bounded U)
    (hNr : exitCarry N.reverse 0=1) (hHead : N.headD 0≤17)
    (hmap : U++[16]=phase38Scan N 1 0) :
    (U++[16]=phase38Scan N 1 0) ∧ exitCarry U.reverse 1=0 := by
  refine ⟨hmap,?_⟩
  cases N with
  | nil =>
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hNr
    exact False.elim ((by decide : (0:Nat)≠1) hbad)
  | cons n A =>
    have hA : bounded A := fun x hx => hN x (List.mem_cons_of_mem n hx)
    have hn17 : n≤17 := by simpa only [List.headD_cons] using hHead
    have ha : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hquot : (n+exitCarry A.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    have hn9 : 9≤n := by omega
    have hmod : (n+1)%10=n-9 := by omega
    have hdiv : (n+1)/10=1 := by omega
    have hCells : U++[16]=(n-9)::
        phase38Scan A 1 ((n+exitCarry A.reverse 0)%10) := by
      simpa only [phase38_scan_cons,hmod,hdiv,Nat.add_zero] using hmap
    cases U with
    | nil =>
      have hbad : (16:Nat)=n-9 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hCells
      omega
    | cons u T =>
      have hT : bounded T := fun x hx => hU x (List.mem_cons_of_mem u hx)
      have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hu : u=n-9 := (List.cons.inj
        (by simpa only [List.cons_append] using hCells)).1
      have hOut : (u+exitCarry T.reverse 1)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      simpa only [List.reverse_cons,exit_append,exitCarry] using hOut

theorem phase26_phase28_nine_thirteen_fourteen_sources
    (W Z Y R : List Nat) (hW : bounded W) (hY : bounded Y)
    (hR : bounded R) (hNW : bounded (aligned W 0 0))
    (hKY : bounded (aligned Y 0 1))
    (hWword : W=9::Z) (hWr : exitCarry W.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=0)
    (h26 : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0))
    (h28 : R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) :
    W=9::Z ∧ exitCarry W.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
    (Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) ∧
    (R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4) ∧
    exitCarry Z.reverse 0=1 ∧
    R≠[] ∧ exitCarry R.reverse 1=1 ∧
    (R.headD 0=13 ∨ R.headD 0=14) ∧
    ∃ N U s L E, bounded Z ∧ bounded N ∧ bounded U ∧
      bounded L ∧ bounded E ∧
      N=aligned Z 0 0 ∧ N.headD 0≤17 ∧
      s=exitCarry N.reverse 0 ∧ s≤1 ∧ aligned W 0 0=9::N ∧
      Y=(6+s)::U ∧ U++[16]=phase38Scan N 1 ((9+s)%10) ∧
      ((s=0 ∧ exitCarry U.reverse 1=1) ∨
       (s=1 ∧ exitCarry U.reverse 1=0)) ∧
      L=aligned U 0 1 ∧ aligned Y 0 1=(13+s)::L ∧
      R=(13+s)::E ∧
      E++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 := by
  have hZ : bounded Z := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 9 hx
  have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hZr : exitCarry Z.reverse 0=1 := by
    have hquot : (9+exitCarry Z.reverse 0)/10=1 := by
      simpa only [hWword,List.reverse_cons,exit_append,exitCarry] using hWr
    omega
  let N := aligned Z 0 0
  have hNword : aligned W 0 0=9::N := by
    simp only [hWword,aligned_cons,Nat.add_zero,hZr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,N]
  have hN : bounded N := by
    intro x hx
    apply hNW x
    rw [hNword]
    exact List.mem_cons_of_mem 9 hx
  have hNhead : N.headD 0≤17 :=
    aligned_zero_zero_reverse_one_head_upper Z hZ hZr
  let s := exitCarry N.reverse 0
  have hs : s≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hquot : (9+s)/10=s := by omega
  have hNWr : exitCarry (9::N).reverse 0=s := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hquot
  have hCells : Y++[16]=(6+s)::phase38Scan N 1 ((9+s)%10) := by
    simpa only [hNword,hNWr,phase38_scan_cons,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.zero_add] using h26
  cases Y with
  | nil =>
    have hbad : (16:Nat)=6+s := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hCells
    omega
  | cons y U =>
    have hU : bounded U := fun x hx => hY x (List.mem_cons_of_mem y hx)
    have hParts : y=6+s ∧ U++[16]=phase38Scan N 1 ((9+s)%10) :=
      List.cons.inj (by simpa only [List.cons_append] using hCells)
    have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hRows : (s=0 ∧ exitCarry U.reverse 1=1) ∨
        (s=1 ∧ exitCarry U.reverse 1=0) := by
      have hsCases : s=0 ∨ s=1 := by omega
      rcases hsCases with hs0|hs1
      · have hUCases : exitCarry U.reverse 1=0 ∨
            exitCarry U.reverse 1=1 := by omega
        rcases hUCases with hu0|hu1
        · have hNr0 : exitCarry N.reverse 0=0 := hs0
          have hCut9 : U++[16]=phase38Scan N 1 9 := by
            simpa only [hs0,Nat.reduceAdd,Nat.reduceMod] using hParts.2
          exact False.elim
            (phase38_one_nine_terminal_sixteen_reverse_zero_impossible
              N U hN hNr0 hu0 hCut9)
        · exact Or.inl ⟨hs0,hu1⟩
      · have hNr1 : exitCarry N.reverse 0=1 := hs1
        have hCut0 : U++[16]=phase38Scan N 1 0 := by
          simpa only [hs1,Nat.reduceAdd,Nat.reduceMod] using hParts.2
        have hu0 := (phase38_zero_pad_head_below_eighteen_reverse_zero
          N U hN hU hNr1 hNhead hCut0).2
        exact Or.inr ⟨hs1,hu0⟩
    let L := aligned U 0 1
    have hKword : aligned (y::U) 0 1=(13+s)::L := by
      rcases hRows with ⟨hs0,hu1⟩|⟨hs1,hu0⟩
      · simp only [aligned_cons,hParts.1,hs0,hu1,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,L]
      · simp only [aligned_cons,hParts.1,hs1,hu0,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,L]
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
    have hRcells : R++[10]=(13+s)::
        paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 := by
      simpa only [hKword,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,hqr,hmr,hqf,hmf,Nat.reduceAdd,hout] using h28
    cases R with
    | nil =>
      have hbad : (10:Nat)=13+s := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hRcells
      omega
    | cons k E =>
      have hE : bounded E := fun x hx => hR x (List.mem_cons_of_mem k hx)
      have hRparts : k=13+s ∧
          E++[10]=paddedScan L 1 1 (3+s+exitCarry L.reverse 1) 4 :=
        List.cons.inj (by simpa only [List.cons_append] using hRcells)
      have he : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
      have hRr : exitCarry (k::E).reverse 1=1 := by
        have hdiv : (k+exitCarry E.reverse 1)/10=1 := by omega
        simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
      have hRhead : k=13 ∨ k=14 := by
        rcases hRows with ⟨hs0,_⟩|⟨hs1,_⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      refine ⟨hWword,hWr,hYr,h26,h28,hZr,by intro hn; cases hn,hRr,
        by simpa only [List.headD_cons] using hRhead,
        N,U,s,L,E,hZ,hN,hU,hL,hE,rfl,hNhead,rfl,hs,hNword,
        ?_,hParts.2,hRows,rfl,hKword,?_,hRparts.2⟩
      · simpa only [hParts.1]
      · simpa only [hRparts.1]

#print axioms aligned_zero_zero_reverse_one_head_upper
#print axioms phase38_zero_pad_head_below_eighteen_reverse_zero
#print axioms phase26_phase28_nine_thirteen_fourteen_sources
end PhaseTwentySixTwentyEightNineThirteenFourteenSources
end UniformCapLeftTailDynamics
