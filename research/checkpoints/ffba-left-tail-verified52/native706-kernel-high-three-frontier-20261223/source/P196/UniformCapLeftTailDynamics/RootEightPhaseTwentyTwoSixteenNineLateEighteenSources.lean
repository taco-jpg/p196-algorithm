import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenNineLateSources

/-! The SAME source16/following9 row has a late suffix head10,11 or12.
The reflected-one one/nine obstruction removes the only lower head.
All complete scans and their exact words remain in the result.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwoSeventeenNineLateSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSixteenNineLateEighteenSources

theorem sixteen_nine_late_reverse_one_sources
    (N K D G Z : List Nat) (r : Nat)
    (hN : bounded N) (hK : bounded K) (hD : bounded D)
    (hG : bounded G) (hZ : bounded Z)
    (hr : r=exitCarry N.reverse 1) (hrBound : r≤1)
    (hDword : D=(2+r)::K)
    (hKmap : K=paddedScan N 1 1 ((9+r)%10) 4)
    (hGword : G=aligned D 0 1)
    (hZmap : Z++[4]=paddedScan G 0 0 ((5+exitCarry G.reverse 0)%10) 2) :
    r=exitCarry N.reverse 1 ∧ r≤1 ∧ D=(2+r)::K ∧
    K=paddedScan N 1 1 ((9+r)%10) 4 ∧ G=aligned D 0 1 ∧
    Z++[4]=paddedScan G 0 0 ((5+exitCarry G.reverse 0)%10) 2 ∧
    exitCarry G.reverse 0=0 ∧ exitCarry Z.reverse 0=1 ∧
    (Z.headD 0=10 ∨ Z.headD 0=11 ∨ Z.headD 0=12) ∧
    ∃ g O z V, bounded O ∧ bounded V ∧
      G=g::O ∧ O=aligned K 0 1 ∧
      g=4+2*r+exitCarry K.reverse 1 ∧ (g=5 ∨ g=6 ∨ g=7) ∧
      Z=z::V ∧ z=g+5 ∧ (z=10 ∨ z=11 ∨ z=12) ∧
      V++[4]=paddedScan O 0 0 (g+exitCarry O.reverse 0) 2 := by
  let k := exitCarry K.reverse 1
  have hk : k≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hLow : r=0 → k=1 := by
    intro hr0
    have hkCases : k=0 ∨ k=1 := by omega
    rcases hkCases with hk0|hk1
    · have hNr : exitCarry N.reverse 1=0 := hr.symm.trans hr0
      have hK9 : K=paddedScan N 1 1 9 4 := by
        simpa only [hr0,Nat.reduceAdd,Nat.reduceMod] using hKmap
      have hKr : exitCarry K.reverse 1=0 := hk0
      have hOut : exitCarry (paddedScan N 1 1 9 4).reverse 1=0 := by
        simpa only [hK9] using hKr
      exact False.elim (padded_one_nine_reflected_one_reverse_zero_impossible N hNr hOut)
    · exact hk1
  let g := (2+r)%10+(2+r+k)%10
  let O := aligned K ((2+r)/10) 1
  have hGshape : G=g::O := by
    simpa only [hDword,aligned_cons,Nat.add_zero,g,O,k] using hGword
  have hO : bounded O := by
    intro x hx
    apply hG x
    rw [hGshape]
    exact List.mem_cons_of_mem g hx
  have ho : exitCarry O.reverse 0≤1 := exit_bound O.reverse 0 (by decide)
    (fun x hx => hO x (List.mem_reverse.mp hx))
  have hg : g=4+2*r+k := by
    have hm1 : (2+r)%10=2+r := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2+r+k)%10=2+r+k := Nat.mod_eq_of_lt (by omega)
    simp only [g,hm1,hm2]
    omega
  have hgRows : g=5 ∨ g=6 ∨ g=7 := by
    have hrCases : r=0 ∨ r=1 := by omega
    rcases hrCases with hr0|hr1
    · have hk1 := hLow hr0
      exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hglo : 5≤g := by rcases hgRows with h5|h6|h7 <;> omega
  have hghi : g≤7 := by rcases hgRows with h5|h6|h7 <;> omega
  have hOword : O=aligned K 0 1 := by
    have hdiv : (2+r)/10=0 := Nat.div_eq_of_lt (by omega)
    simp only [O,hdiv]
  have hGr : exitCarry G.reverse 0=0 := by
    have hdiv : (g+exitCarry O.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hdiv
  have hZcells : Z++[4]=(g+5)::paddedScan O 0 0 (g+exitCarry O.reverse 0) 2 := by
    have hmod : g%10=g := Nat.mod_eq_of_lt (by omega)
    have hdiv : g/10=0 := Nat.div_eq_of_lt (by omega)
    have htail : (g+exitCarry O.reverse 0)%10=g+exitCarry O.reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [hGr,Nat.reduceAdd,Nat.reduceMod,hGshape,padded_scan_cons,
      Nat.add_zero,hmod,hdiv,htail] using hZmap
  cases Z with
  | nil =>
    have hbad : (4:Nat)=g+5 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hZcells
    omega
  | cons z V =>
    have hV : bounded V := fun x hx => hZ x (List.mem_cons_of_mem z hx)
    have hParts : z=g+5 ∧
        V++[4]=paddedScan O 0 0 (g+exitCarry O.reverse 0) 2 :=
      List.cons.inj (by simpa only [List.cons_append] using hZcells)
    have hzRows : z=10 ∨ z=11 ∨ z=12 := by
      rcases hgRows with h5|h6|h7
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    have hv : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
    have hZr : exitCarry (z::V).reverse 0=1 := by
      have hdiv : (z+exitCarry V.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hdiv
    refine ⟨hr,hrBound,hDword,hKmap,hGword,hZmap,hGr,hZr,?_,?_⟩
    · simpa only [List.headD_cons] using hzRows
    · exact ⟨g,O,z,V,hO,hV,hGshape,hOword,hg,hgRows,rfl,hParts.1,hzRows,hParts.2⟩

#print axioms sixteen_nine_late_reverse_one_sources
end PhaseTwentyTwoSixteenNineLateEighteenSources
end UniformCapLeftTailDynamics
