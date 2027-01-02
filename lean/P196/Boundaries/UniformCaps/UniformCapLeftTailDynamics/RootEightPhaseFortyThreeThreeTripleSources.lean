import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTargetPairs

/-! Pull the SAME preceding-J cell back through the complete phase50 word.
All terminal16/10 equations and actual quotient inlets remain explicit. -/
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
open PhaseFortyThreeThreeTargetPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeTripleSources

private theorem residual_remove_last
    (P T : List Nat) (x low high pad headpad terminal : Nat)
    (hmap :
      List.zipWith (·+·) (digits (P++[x]) low++[pad])
        (headpad::(digits (P++[x]).reverse high).reverse)=T++[terminal]) :
    List.zipWith (·+·) (digits P low++[(x+exitCarry P low)%10])
      (headpad::(digits P.reverse ((x+high)/10)).reverse)=T := by
  let q := (x+high)/10
  let d := (x+exitCarry P low)%10
  let R := List.zipWith (fun a b : Nat => a+b) (digits P low++[d])
    (headpad::(digits P.reverse q).reverse)
  have hlo : digits (P++[x]) low=digits P low++[d] := by
    simpa only [d,digits,List.nil_append] using digits_append P [x] low
  have hhi : (digits (P++[x]).reverse high).reverse=
      (digits P.reverse q).reverse++[(x+high)%10] := by
    simp only [q,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,digits]
  have hlen : (digits P low++[d]).length=
      (headpad::(digits P.reverse q).reverse).length := by
    simp [digits_length]
  have hfactor :
      List.zipWith (·+·) (digits (P++[x]) low++[pad])
        (headpad::(digits (P++[x]).reverse high).reverse)=
      R++[pad+(x+high)%10] := by
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [pad]) (l₂' := [(x+high)%10]) hlen
    simpa only [R,List.cons_append,List.append_assoc,
      List.zipWith_cons_cons,List.zipWith_nil_left] using hz
  have hh := congrArg (fun A : List Nat => A.reverse.tail.reverse)
    (hfactor.symm.trans hmap)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.tail_cons,List.reverse_reverse,R,q,d]
      using hh

private theorem paired_source_small
    (p d c a x j : Nat) (hrows : TrailingPairRows d p c a x j) :
    ((a=4 ∧ j=12) ∨ (a=8 ∧ j=16) ∨
      (a=13 ∧ j=12) ∨ (a=17 ∧ j=16)) ∧ (x=8 ∨ x=17) := by
  simp only [TrailingPairRows] at hrows
  omega

abbrev EarlierAlignedCells (a b : Nat) : Prop :=
  (a=4 ∧ (b=0 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14)) ∨
  (a=13 ∧ (b=0 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=9 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14)) ∨
  (a=8 ∧ (b=3 ∨ b=4 ∨ b=5 ∨ b=8 ∨ b=9 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=17 ∨ b=18)) ∨
  (a=17 ∧ (b=3 ∨ b=4 ∨ b=5 ∨ b=8 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=17 ∨ b=18))

private theorem preceding_aligned_scalar
    (a b g j c t e k q : Nat) (hb : b≤18) (ht : t≤1)
    (he : e=(b+t)/10)
    (hrows : (a=4 ∧ j=12 ∧ k=4 ∧ q=0) ∨
      (a=13 ∧ j=12 ∧ k=3 ∧ q=1) ∨
      (a=8 ∧ j=16 ∧ k=8 ∧ q=0) ∨
      (a=17 ∧ j=16 ∧ k=7 ∧ q=1))
    (hcell : g=k+e+(b+q)%10) (hfamily : TargetPrecedingRows j g c) :
    EarlierAlignedCells a b := by
  rcases hrows with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals
    first
    | refine Or.inl ⟨rfl,?_⟩
    | refine Or.inr (Or.inl ⟨rfl,?_⟩)
    | refine Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))
    | refine Or.inr (Or.inr (Or.inr ⟨rfl,?_⟩))
  all_goals
    by_cases hb8 : b≤8
    · have he0 : e=0 := by omega
      simp only [he0,Nat.add_zero] at hcell
      have hm0 : b%10=b := Nat.mod_eq_of_lt (by omega)
      have hm1 : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm0,hm1] at hcell
      rcases hfamily with ⟨hj,hfamily⟩|⟨hj,hfamily⟩
      all_goals omega
    · by_cases hb9 : b=9
      · have he1 : e≤1 := by omega
        simp only [hb9,Nat.reduceAdd,Nat.reduceMod] at hcell
        rcases hfamily with ⟨hj,hfamily⟩|⟨hj,hfamily⟩
        all_goals omega
      · have hb10 : 10≤b := by omega
        have he1 : e=1 := by omega
        have hm0 : b%10=b-10 := by omega
        have hm1 : (b+1)%10=b-9 := by omega
        simp only [he1,Nat.add_zero,hm0,hm1] at hcell
        rcases hfamily with ⟨hj,hfamily⟩|⟨hj,hfamily⟩
        all_goals omega

private theorem preceding_aligned_rows
    (a b x g j c t e : Nat) (hb : b≤18) (ht : t≤1)
    (he : e=(b+t)/10)
    (ha : (a=4 ∧ j=12) ∨ (a=8 ∧ j=16) ∨
      (a=13 ∧ j=12) ∨ (a=17 ∧ j=16))
    (hx : x=8 ∨ x=17)
    (hcell : g=(a+e)%10+(b+(a+x/10)/10)%10)
    (hfamily : TargetPrecedingRows j g c) :
    EarlierAlignedCells a b := by
  let k := a%10
  let q := (a+x/10)/10
  have he1 : e≤1 := by omega
  have hm : (a+e)%10=a%10+e := by
    rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals
      simp only [Nat.reduceMod]
      omega
  have hrows :
      (a=4 ∧ j=12 ∧ k=4 ∧ q=0) ∨
      (a=13 ∧ j=12 ∧ k=3 ∧ q=1) ∨
      (a=8 ∧ j=16 ∧ k=8 ∧ q=0) ∨
      (a=17 ∧ j=16 ∧ k=7 ∧ q=1) := by
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      rcases hx with rfl|rfl
      all_goals decide
  have hcell' : g=k+e+(b+q)%10 := by
    simpa only [k,q,hm] using hcell
  exact preceding_aligned_scalar a b g j c t e k q
    hb ht he hrows hcell' hfamily

private theorem preceding_prefix_nonempty
    (P B H J X : List Nat) (p d a x g j c : Nat)
    (hB : B=N152CarrySeparation.NeutralRunInverse.aligned P 0 (p/10))
    (hX : X=B++[a,x]) (hJ : J=H++[g,j])
    (hmap : phase50SevenResidual X 15=J++[16])
    (hrows : TrailingPairRows d p (exitCarry P 0) a x j)
    (hfamily : TargetPrecedingRows j g c) : P≠[] := by
  intro hnil
  have hBnil : B=[] := by
    simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hB
  have hXtwo : X=[a,x] := by
    simpa only [hBnil,List.nil_append] using hX
  have hJlen : J.length=2 := by
    have hh := congrArg List.length hmap
    simp only [phase50SevenResidual,hXtwo,digits,exitCarry,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append,Nat.reduceAdd] at hh
    omega
  have hHlen : H.length=0 := by
    have hh := congrArg List.length hJ
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hHnil : H=[] := by
    cases H with
    | nil => rfl
    | cons h T =>
      simp only [List.length_cons] at hHlen
      omega
  have hsmall : (a=4 ∧ x=8) ∨ (a=8 ∧ x=8) ∨
      (a=4 ∧ x=17) ∨ (a=8 ∧ x=17) := by
    have hr := hrows
    simp only [TrailingPairRows,hnil,exitCarry] at hr
    omega
  have hgbad : g=10 ∨ g=14 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hmap
    rcases hsmall with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      simp only [phase50SevenResidual,hXtwo,hJ,hHnil,digits,exitCarry,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hh
      omega
  simp only [TargetPrecedingRows] at hfamily
  omega

abbrev Phase50TripleSources (D X J Y S : List Nat) : Prop :=
  Phase50TrailingPairs D X J ∧ Phase52TargetPairs J Y S ∧
    phase50SevenResidual X 15=J++[16] ∧
    phase52FifteenResidual Y=S++[10] ∧
    ∃ (E C H : List Nat) (q p d b a x g j : Nat),
      D=E++[q,p,d] ∧ X=C++[b,a,x] ∧ J=H++[g,j] ∧
      bounded E ∧ bounded C ∧ bounded H ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned E 0 ((q+p/10)/10) ∧
      b=(q+exitCarry E 0)%10+(q+p/10)%10 ∧
      g=(a+(b+exitCarry C 1)/10)%10+(b+(a+x/10)/10)%10 ∧
      TrailingPairRows d p ((q+exitCarry E 0)/10) a x j ∧
      TargetPrecedingRows j g (exitCarry H 0) ∧ EarlierAlignedCells a b ∧
      List.zipWith (·+·)
        (digits (C++[b,a]) 1++[(x+exitCarry (C++[b,a]) 1)%10])
        (((15+exitCarry X.reverse 0)%10)::
          (digits (C++[b,a]).reverse (x/10)).reverse)=J


theorem phase50_complete_triple_sources
    (D X J Y S : List Nat) (hD : bounded D) (hX : bounded X)
    (h50 : Phase50TrailingPairs D X J)
    (h52 : Phase52TargetPairs J Y S)
    (hmap50 : phase50SevenResidual X 15=J++[16])
    (hmap52 : phase52FifteenResidual Y=S++[10]) :
    Phase50TripleSources D X J Y S := by
  have h50save := h50
  have h52save := h52
  obtain ⟨P,B,G,p,d,a,x,j,hDtwo,hXtwo,hJshape,hBword,hRows,hGrow⟩ := h50
  obtain ⟨H,A,Z,g,j2,a2,y,s,hJtwo,hYtwo,hSshape,hH,hA,hZ,hAword,ha2,
    hScell,hsource52,hfamily,hslo,hshi,hZne,hZr⟩ := h52
  have hj2 : j2=j := by
    have hh := congrArg (fun V : List Nat => V.reverse.headD 0)
      (hJtwo.symm.trans hJshape)
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons] using hh
  rw [hj2] at hJtwo hfamily
  have hPne : P≠[] := preceding_prefix_nonempty P B H J X p d a x g j
    (exitCarry H 0) hBword hXtwo hJtwo hmap50 hRows hfamily
  obtain ⟨E,q,hPshape⟩ := ffba_three_trailing_pairs_snoc P hPne
  let C := N152CarrySeparation.NeutralRunInverse.aligned E 0 ((q+p/10)/10)
  let b := (q+exitCarry E 0)%10+(q+p/10)%10
  have hBshape : B=C++[b] := by
    have hh := hBword
    rw [hPshape] at hh
    have hs : N152CarrySeparation.NeutralRunInverse.aligned (E++[q]) 0 (p/10)=
        C++[b] := by
      simpa only [C,b] using (ffba_three_trailing_pairs_aligned_snoc E q 0 (p/10))
    exact hh.trans hs
  have hDthree : D=E++[q,p,d] := by
    simpa only [hPshape,List.append_assoc,List.cons_append,List.nil_append]
      using hDtwo
  have hXthree : X=C++[b,a,x] := by
    simpa only [hBshape,List.append_assoc,List.cons_append,List.nil_append]
      using hXtwo
  have hE : bounded E := by
    intro n hn
    apply hD n
    rw [hDthree]
    exact List.mem_append_left _ hn
  have hC : bounded C := by
    intro n hn
    apply hX n
    rw [hXthree]
    exact List.mem_append_left _ hn
  have hb : b≤18 := by
    apply hX b
    rw [hXthree]
    exact List.mem_append_right C List.mem_cons_self
  let t := exitCarry C 1
  let e := exitCarry B 1
  have ht : t≤1 := exit_bound C 1 (by decide) hC
  have he : e=(b+t)/10 := by
    simp only [e,hBshape,exit_append,exitCarry,t]
  have hXcut : X=(C++[b,a])++[x] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hXthree
  have hfull :
      List.zipWith (·+·) (digits ((C++[b,a])++[x]) 1++[8+exitCarry X 1])
        (((15+exitCarry X.reverse 0)%10)::
          (digits ((C++[b,a])++[x]).reverse 0).reverse)=J++[16] := by
    simpa only [phase50SevenResidual,hXcut] using hmap50
  have hcut0 := residual_remove_last (C++[b,a]) J x 1 0
    (8+exitCarry X 1) ((15+exitCarry X.reverse 0)%10) 16 hfull
  have hcut :
      List.zipWith (·+·)
        (digits (C++[b,a]) 1++[(x+exitCarry (C++[b,a]) 1)%10])
        (((15+exitCarry X.reverse 0)%10)::
          (digits (C++[b,a]).reverse (x/10)).reverse)=J := by
    simpa only [Nat.add_zero] using hcut0
  have hterminal :
      (a+exitCarry (C++[b]) 1)%10+(b+(a+x/10)/10)%10=g := by
    apply ffba_three_target_pairs_penultimate C H b a 1 (x/10)
      ((x+exitCarry (C++[b,a]) 1)%10) ((15+exitCarry X.reverse 0)%10) g j
    simpa only [hJtwo,List.append_assoc,List.cons_append,List.nil_append] using hcut
  have hCexit : exitCarry (C++[b]) 1=e := by
    simp only [e,hBshape]
  have hcell : g=(a+e)%10+(b+(a+x/10)/10)%10 := by
    simpa only [hCexit] using hterminal.symm
  have hsmall := paired_source_small p d (exitCarry P 0) a x j hRows
  have hnewrows := preceding_aligned_rows a b x g j (exitCarry H 0) t e
    hb ht he hsmall.1 hsmall.2 hcell hfamily
  have hcellActual :
      g=(a+(b+exitCarry C 1)/10)%10+(b+(a+x/10)/10)%10 := by
    simpa only [he,t] using hcell
  have hquot : exitCarry P 0=(q+exitCarry E 0)/10 := by
    simp only [hPshape,exit_append,exitCarry]
  have hRowsActual : TrailingPairRows d p ((q+exitCarry E 0)/10) a x j := by
    simpa only [hquot] using hRows
  exact ⟨h50save,h52save,hmap50,hmap52,E,C,H,q,p,d,b,a,x,g,j,
    hDthree,hXthree,hJtwo,hE,hC,hH,rfl,rfl,hcellActual,
    hRowsActual,hfamily,hnewrows,hcut⟩

abbrev ThreeTripleSourcesTrace (Q : Nat → List Nat) : Prop :=
  Phase50TripleSources (Q 49).tail (Q 50).tail (Q 51).tail
    (Q 52).tail (Q 53).tail

theorem returning_phase43_three_triple_sources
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
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q ∧ ThreeTrailingPairsTrace Q ∧ ThreeTargetPairsTrace Q ∧ ThreeTripleSourcesTrace Q := by
  have hprior := returning_phase43_three_target_pairs Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets⟩ := hprior
  have hnew : ThreeTripleSourcesTrace Q := by
    obtain ⟨z,R,X,J,Y,S,h49,h50word,h51,h52,h53,hR,hRne,hX,hJ,hJne,
      hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
      hrows52,hrows50,hS9⟩ := hSame
    have hlate : FortySixFiftyTrace Q := hHead12.2.2.2.2.2.1
    obtain ⟨hEdges,U0,h45old,hUold,hUneold,hUrold,h45rold,h46old,
      h46bounded,h47bounded,h48bounded,h49bounded,h50bounded,hm46old,
      h47fold,h47rold,h48old,hm48old,h49fold,h49rold,h50old,hm50old⟩ := hlate
    have hD : bounded (z::R) := by
      intro a ha
      apply h49bounded a
      rw [h49]
      exact List.mem_cons_of_mem 7 ha
    have hpairCut : Phase50TrailingPairs (z::R) X J := by
      simpa only [ThreeTrailingPairsTrace,h49,h50word,h51,List.tail_cons] using hPairs
    have htargetCut : Phase52TargetPairs J Y S := by
      simpa only [ThreeTargetPairsTrace,h51,h52,h53,List.tail_cons] using hTargets
    have hraw := phase50_complete_triple_sources (z::R) X J Y S
      hD hX hpairCut htargetCut hmap50 hmap52
    simpa only [ThreeTripleSourcesTrace,h49,h50word,h51,h52,h53,List.tail_cons]
      using hraw
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hnew⟩

#print axioms phase50_complete_triple_sources
#print axioms returning_phase43_three_triple_sources
end PhaseFortyThreeThreeTripleSources
end UniformCapLeftTailDynamics
