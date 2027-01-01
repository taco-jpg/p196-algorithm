import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate
import Lean.PrivateName

/-! The same phase52 terminal10 word and the accepted phase53 last-cell
domain constrain the preceding source cell. No prefix is assumed nonempty. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeLaterRows
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeThreeHeadSeven
open PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeFiveFollowing
open PhaseFortyThreeThreeTrailingSources PhaseFortyThreeThreeTrailingPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeTargetPairs

macro "ffba_three_target_pairs_penultimate" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingPairs.residual_penultimate_cell))

/-- Reuse the existing all-phase domain certificate at the actual phase53. -/
private theorem phase53_last_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    9≤(Q 53).getLastD 0 ∧ (Q 53).getLastD 0≤15 := by
  have hd := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨53,by decide⟩ : Fin 228)
  change (Q 53).getLastD 0∈[9,10,11,12,13,14,15] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with h9|h10|h11|h12|h13|h14|h15
  all_goals omega

abbrev TargetPrecedingRows (j g c : Nat) : Prop :=
  (j=12 ∧ ((g=1 ∧ c=1) ∨ g=2 ∨ g=3 ∨ (g=4 ∧ c=0) ∨
    g=6 ∨ g=7 ∨ g=8 ∨ (g=9 ∧ c=0))) ∨
  (j=16 ∧ ((g=11 ∧ c=1) ∨ g=12 ∨ g=13 ∨ g=16 ∨ g=17 ∨ g=18))

private theorem preceding_source_rows
    (j g c a y t e s : Nat)
    (hg : g≤18) (hc : c≤1) (ha : a≤18) (ht : t≤1)
    (haeq : a=(g+c)%10+(g+1)%10) (he : e=(a+t)/10)
    (hsource : (j=12 ∧ (g+c)/10=0 ∧ y=5) ∨
      (j=16 ∧ (g+c)/10=1 ∧ y=14))
    (hcell : s=(y+e)%10+(a+(y+1)/10)%10) (hs : 9≤s) :
    TargetPrecedingRows j g c := by
  have he1 : e≤1 := by omega
  rcases hsource with ⟨rfl,hq,rfl⟩|⟨rfl,hq,rfl⟩
  · have hg9 : g≤9 := by omega
    by_cases hgexact : g=9
    · have hc0 : c=0 := by
        clear haeq he hcell
        omega
      exact Or.inl ⟨rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hgexact,hc0⟩))))))⟩
    · have hg8 : g≤8 := by omega
      have hgm : (g+c)%10=g+c := Nat.mod_eq_of_lt (by omega)
      have hgp : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hlin : a=2*g+c+1 := by
        rw [hgm,hgp] at haeq
        omega
      have hm5 : (5+e)%10=5+e := Nat.mod_eq_of_lt (by omega)
      have hs' : s=5+e+a%10 := by
        simpa only [hm5,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hcell
      by_cases ha10 : a<10
      · have ham : a%10=a := Nat.mod_eq_of_lt ha10
        rw [ham] at hs'
        have ha4 : 4≤a := by omega
        clear haeq he hq hcell hgm hgp hm5 hs' ham
        by_cases hg1 : g=1
        · have hc1 : c=1 := by omega
          exact Or.inl ⟨rfl,Or.inl ⟨hg1,hc1⟩⟩
        · by_cases hg2 : g=2
          · exact Or.inl ⟨rfl,Or.inr (Or.inl hg2)⟩
          · by_cases hg3 : g=3
            · exact Or.inl ⟨rfl,Or.inr (Or.inr (Or.inl hg3))⟩
            · have hg4 : g=4 := by omega
              have hc0 : c=0 := by omega
              exact Or.inl ⟨rfl,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨hg4,hc0⟩)))⟩
      · have heq : e=1 := by omega
        have ham : a%10=a-10 := by omega
        rw [heq,ham] at hs'
        have ha13 : 13≤a := by omega
        clear haeq he hq hcell hgm hgp hm5 hs' ham
        by_cases hg6 : g=6
        · exact Or.inl ⟨rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg6))))⟩
        · by_cases hg7 : g=7
          · exact Or.inl ⟨rfl,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg7)))))⟩
          · have hg8eq : g=8 := by omega
            exact Or.inl ⟨rfl,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl hg8eq))))))⟩
  · have hg9 : 9≤g := by omega
    by_cases hgexact : g=9
    · have hc1 : c=1 := by omega
      have ha0 : a=0 := by
        simpa only [hgexact,hc1,Nat.reduceAdd,Nat.reduceMod] using haeq
      have he0 : e=0 := by omega
      have hs5 : s=5 := by
        simpa only [ha0,he0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hcell
      omega
    · have hg10 : 10≤g := by omega
      have hgm : (g+c)%10=g+c-10 := by omega
      have hgp : (g+1)%10=g+1-10 := by omega
      have hlin : a+19=2*g+c := by
        rw [hgm,hgp] at haeq
        omega
      have hm14 : (14+e)%10=4+e := by omega
      have hs' : s=4+e+(a+1)%10 := by
        simpa only [hm14,Nat.reduceAdd,Nat.reduceDiv] using hcell
      by_cases ha8 : a≤8
      · have he0 : e=0 := by omega
        have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        rw [he0,ham] at hs'
        have ha4 : 4≤a := by omega
        clear haeq he hq hcell hgm hgp hm14 hs' ham
        by_cases hg11 : g=11
        · have hc1 : c=1 := by omega
          exact Or.inr ⟨rfl,Or.inl ⟨hg11,hc1⟩⟩
        · by_cases hg12 : g=12
          · exact Or.inr ⟨rfl,Or.inr (Or.inl hg12)⟩
          · have hg13 : g=13 := by omega
            exact Or.inr ⟨rfl,Or.inr (Or.inr (Or.inl hg13))⟩
      · by_cases ha9 : a=9
        · rw [ha9] at hs'
          simp only [Nat.reduceAdd,Nat.reduceMod] at hs'
          omega
        · have ha10 : 10≤a := by omega
          have heq : e=1 := by omega
          have ham : (a+1)%10=a-9 := by omega
          rw [heq,ham] at hs'
          have ha13 : 13≤a := by omega
          clear haeq he hq hcell hgm hgp hm14 hs' ham
          by_cases hg16 : g=16
          · exact Or.inr ⟨rfl,
              Or.inr (Or.inr (Or.inr (Or.inl hg16)))⟩
          · by_cases hg17 : g=17
            · exact Or.inr ⟨rfl,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg17))))⟩
            · have hg18 : g=18 := by omega
              exact Or.inr ⟨rfl,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hg18))))⟩

abbrev Phase52TargetPairs (J Y S : List Nat) : Prop :=
  ∃ (H B Z : List Nat) (g j a y s : Nat),
    J=H++[g,j] ∧ Y=B++[a,y] ∧ S=Z++[s] ∧
    bounded H ∧ bounded B ∧ bounded Z ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned H 0 ((g+1)/10) ∧
    a=(g+exitCarry H 0)%10+(g+1)%10 ∧
    s=(y+(a+exitCarry B 1)/10)%10+(a+(y+1)/10)%10 ∧
    ((j=12 ∧ (g+exitCarry H 0)/10=0 ∧ y=5 ∧ exitCarry Y 1=0) ∨
      (j=16 ∧ (g+exitCarry H 0)/10=1 ∧ y=14 ∧ exitCarry Y 1=1)) ∧
    TargetPrecedingRows j g (exitCarry H 0) ∧
    9≤s ∧ s≤15 ∧ Z≠[] ∧ exitCarry Z.reverse 1=0

/-- Both complete input data are returned. The source preceding the last
cell is derived nonempty; the earlier H and B may still be empty. -/
theorem phase52_complete_target_pairs
    (J Y S : List Nat) (hJ : bounded J) (hY : bounded Y) (hS : bounded S)
    (hcut : Phase52TrailingSources J Y)
    (hmap : phase52FifteenResidual Y=S++[10])
    (hSr : exitCarry S.reverse 1=0)
    (hSlo : 9≤S.getLastD 0) (hShi : S.getLastD 0≤15) :
    Phase52TrailingSources J Y ∧ phase52FifteenResidual Y=S++[10] ∧
      Phase52TargetPairs J Y S := by
  have hcutsave := hcut
  obtain ⟨G,A,j,y,hJshape,hYshape,hAword,hrows⟩ := hcut
  have hjdiv : (j+1)/10=1 := by
    rcases hrows with ⟨hj,hg,hy,hf⟩|⟨hj,hg,hy,hf⟩
    all_goals omega
  have hAword1 : A=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 := by
    simpa only [hjdiv] using hAword
  have hGne : G≠[] := by
    intro hnil
    have hAnil : A=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hAword1
    rcases hrows with ⟨hj,hg,hy,hf⟩|⟨hj,hg,hy,hf⟩
    · have hYsingle : Y=[5] := by
        simpa only [hAnil,hy,List.nil_append] using hYshape
      have hmap' : [11,10]=S++[10] := by
        simpa only [hYsingle,phase52FifteenResidual,digits,exitCarry,
          List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
      have hSsingle : S=[11] :=
        (List.append_inj_left' (show [11]++[10]=S++[10] from hmap') rfl).symm
      have hbad : (1:Nat)=0 := by
        simpa only [hSsingle,List.reverse_cons,List.reverse_nil,List.nil_append,
          exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSr
      omega
    · have hbad : (0:Nat)=1 := by
        simpa only [hnil,exitCarry] using hg
      omega
  obtain ⟨H,g,hGshape⟩ := ffba_three_trailing_pairs_snoc G hGne
  let c := exitCarry H 0
  let B := N152CarrySeparation.NeutralRunInverse.aligned H 0 ((g+1)/10)
  let a := (g+c)%10+(g+1)%10
  have hAshape : A=B++[a] := by
    have hh := hAword1
    rw [hGshape] at hh
    have hs : N152CarrySeparation.NeutralRunInverse.aligned (H++[g]) 0 1=
        B++[a] := by
      simpa only [B,a,c] using (ffba_three_trailing_pairs_aligned_snoc H g 0 1)
    exact hh.trans hs
  have hJtwo : J=H++[g,j] := by
    simpa only [hGshape,List.append_assoc,List.cons_append,List.nil_append]
      using hJshape
  have hYtwo : Y=B++[a,y] := by
    simpa only [hAshape,List.append_assoc,List.cons_append,List.nil_append]
      using hYshape
  have hH : bounded H := by
    intro x hx
    apply hJ x
    rw [hJtwo]
    exact List.mem_append_left _ hx
  have hg : g≤18 := by
    apply hJ g
    rw [hJtwo]
    exact List.mem_append_right H List.mem_cons_self
  have hB : bounded B := by
    intro x hx
    apply hY x
    rw [hYtwo]
    exact List.mem_append_left _ hx
  have ha : a≤18 := by
    apply hY a
    rw [hYtwo]
    exact List.mem_append_right B List.mem_cons_self
  have hSne : S≠[] := by
    intro hnil
    have hh := hSlo
    rw [hnil] at hh
    change 9≤0 at hh
    omega
  obtain ⟨Z,s,hSshape⟩ := ffba_three_trailing_pairs_snoc S hSne
  have hZ : bounded Z := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_append_left _ hx
  have hslo : 9≤s := by
    simpa only [hSshape,List.getLastD_concat] using hSlo
  have hshi : s≤15 := by
    simpa only [hSshape,List.getLastD_concat] using hShi
  let t := exitCarry B 1
  let e := exitCarry A 1
  have hc : c≤1 := exit_bound H 0 (by decide) hH
  have ht : t≤1 := exit_bound B 1 (by decide) hB
  have he : e=(a+t)/10 := by
    simp only [e,hAshape,exit_append,exitCarry,t]
  have hterminal :
      (y+exitCarry (B++[a]) 1)%10+(a+(y+1)/10)%10=s := by
    apply ffba_three_target_pairs_penultimate B Z a y 1 1
      (4+exitCarry Y 1) (5+exitCarry Y.reverse 1) s 10
    simpa only [phase52FifteenResidual,hYtwo,hSshape] using hmap
  have hAexit : exitCarry (B++[a]) 1=e := by
    simp only [e,hAshape]
  have hcell : s=(y+e)%10+(a+(y+1)/10)%10 := by
    simpa only [hAexit] using hterminal.symm
  have hquot : exitCarry G 0=(g+c)/10 := by
    simp only [hGshape,exit_append,exitCarry,c]
  have hsource :
      (j=12 ∧ (g+c)/10=0 ∧ y=5 ∧ exitCarry Y 1=0) ∨
      (j=16 ∧ (g+c)/10=1 ∧ y=14 ∧ exitCarry Y 1=1) := by
    rcases hrows with ⟨hj,hg0,hy,hf⟩|⟨hj,hg1,hy,hf⟩
    · exact Or.inl ⟨hj,hquot.symm.trans hg0,hy,hf⟩
    · exact Or.inr ⟨hj,hquot.symm.trans hg1,hy,hf⟩
  have hsourceShort :
      (j=12 ∧ (g+c)/10=0 ∧ y=5) ∨
      (j=16 ∧ (g+c)/10=1 ∧ y=14) := by
    rcases hsource with ⟨hj,hq,hy,_⟩|⟨hj,hq,hy,_⟩
    · exact Or.inl ⟨hj,hq,hy⟩
    · exact Or.inr ⟨hj,hq,hy⟩
  have hfamily := preceding_source_rows j g c a y t e s
    hg hc ha ht rfl he hsourceShort hcell hslo
  have hsdiv : (s+1)/10=1 := by omega
  have hZr : exitCarry Z.reverse 1=0 := by
    simpa only [hSshape,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,hsdiv] using hSr
  have hZne : Z≠[] := by
    intro hnil
    have hh : (1:Nat)=0 := by
      simpa only [hnil,List.reverse_nil,exitCarry] using hZr
    omega
  have hcellActual :
      s=(y+(a+exitCarry B 1)/10)%10+(a+(y+1)/10)%10 := by
    simpa only [he,t] using hcell
  exact ⟨hcutsave,hmap,H,B,Z,g,j,a,y,s,hJtwo,hYtwo,hSshape,hH,hB,hZ,
    rfl,rfl,hcellActual,hsource,hfamily,hslo,hshi,hZne,hZr⟩

abbrev ThreeTargetPairsTrace (Q : Nat → List Nat) : Prop :=
  Phase52TargetPairs (Q 51).tail (Q 52).tail (Q 53).tail

theorem returning_phase43_three_target_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q ∧ ThreeSameJTrace Q ∧
      ((Q 53).tail.headD 0=5 →
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q ∧ ThreeTrailingPairsTrace Q ∧ ThreeTargetPairsTrace Q := by
  have hprior := returning_phase43_three_trailing_pairs Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs⟩ := hprior
  have hnew : ThreeTargetPairsTrace Q := by
    obtain ⟨z,R,X,J,Y,S,h49,h50word,h51,h52,h53,hR,hRne,hX,hJ,hJne,
      hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
      hrows52,hrows50,hS9⟩ := hSame
    have hcuts : Phase50TrailingSources (z::R) X ∧
        Phase52TrailingSources J Y := by
      simpa only [ThreeTrailingTrace,h49,h50word,h51,h52,List.tail_cons]
        using hTrailing
    have hbounds := phase53_last_bounds Q h
    obtain ⟨Z0,s0,hSsnoc⟩ := ffba_three_trailing_pairs_snoc S hSne
    have hlastQ : (Q 53).getLastD 0=s0 := by
      rw [h53,hSsnoc]
      change ((9::Z0)++[s0]).getLastD 0=s0
      simp only [List.getLastD_concat]
    have hlastS : S.getLastD 0=s0 := by
      rw [hSsnoc]
      simp only [List.getLastD_concat]
    have hSlo : 9≤S.getLastD 0 := by omega
    have hShi : S.getLastD 0≤15 := by omega
    have hraw := phase52_complete_target_pairs J Y S hJ hY hS
      hcuts.2 hmap52 hSr hSlo hShi
    simpa only [ThreeTargetPairsTrace,h51,h52,h53,List.tail_cons]
      using hraw.2.2
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hnew⟩

#print axioms phase52_complete_target_pairs
#print axioms returning_phase43_three_target_pairs
end PhaseFortyThreeThreeTargetPairs
end UniformCapLeftTailDynamics
