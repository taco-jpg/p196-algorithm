import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
import Lean.PrivateName

/-! Actual right-boundary pairs through the SAME phase50/52 J.
The complete terminal16/10 maps and preceding trace fields remain. -/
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
open PhaseFortyThreeThreeTrailingSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeTrailingPairs

macro "ffba_three_trailing_pairs_snoc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.nonempty_snoc))

macro "ffba_three_trailing_pairs_aligned_snoc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.aligned_snoc))

private theorem residual_penultimate_cell
    (P T : List Nat) (a x low high pad headpad j terminal : Nat)
    (hmap :
      List.zipWith (·+·) (digits (P++[a,x]) low++[pad])
        (headpad::(digits (P++[a,x]).reverse high).reverse)=
          (T++[j])++[terminal]) :
    (x+exitCarry (P++[a]) low)%10+(a+(x+high)/10)%10=j := by
  let c := exitCarry P low
  let q := (x+high)/10
  let F := List.zipWith (fun a b : Nat => a+b)
    (digits P low++[(a+c)%10])
    (headpad::(digits P.reverse ((a+q)/10)).reverse)
  have hlo : digits (P++[a,x]) low=
      (digits P low++[(a+c)%10])++[(x+(a+c)/10)%10] := by
    simpa only [c,digits,List.nil_append,List.cons_append,List.append_assoc]
      using digits_append P [a,x] low
  have hhi : (digits (P++[a,x]).reverse high).reverse=
      ((digits P.reverse ((a+q)/10)).reverse++[(a+q)%10])++
        [(x+high)%10] := by
    simp only [q,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc,digits]
  have hlen : (digits P low++[(a+c)%10]).length=
      (headpad::(digits P.reverse ((a+q)/10)).reverse).length := by
    simp [digits_length]
  have hfactor :
      List.zipWith (·+·) (digits (P++[a,x]) low++[pad])
        (headpad::(digits (P++[a,x]).reverse high).reverse)=
      F++[(x+exitCarry (P++[a]) low)%10+(a+q)%10,
        pad+(x+high)%10] := by
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [(x+(a+c)/10)%10,pad])
      (l₂' := [(a+q)%10,(x+high)%10]) hlen
    simpa only [F,exit_append,exitCarry,c,List.nil_append,List.cons_append,List.append_assoc,
      List.zipWith_cons_cons,List.zipWith_nil_left] using hz
  have hh := congrArg (fun A : List Nat => A.reverse.tail.headD 0)
    (hfactor.symm.trans hmap)
  simpa only [q,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.tail_cons,List.headD_cons] using hh



private theorem trailing_aligned_rows
    (a t x j e : Nat) (ha : a≤18) (ht : t≤1)
    (hx : x=8 ∨ x=17) (hj : j=12 ∨ j=16)
    (he : e=(a+t)/10)
    (hcell : j=(x+e)%10+(a+x/10)%10) :
    (a=4 ∧ e=0 ∧ j=12) ∨ (a=8 ∧ e=0 ∧ j=16) ∨
      (a=13 ∧ e=1 ∧ j=12) ∨ (a=17 ∧ e=1 ∧ j=16) := by
  have he1 : e≤1 := by
    clear hx hj hcell
    omega
  have hecases : e=0 ∨ e=1 := by
    clear ha ht hx hj he hcell
    omega
  rcases hx with hx8|hx17
  · rw [hx8] at hcell
    simp only [Nat.reduceDiv] at hcell
    rcases hj with hj12|hj16
    · rw [hj12] at hcell
      rcases hecases with he0|heOne
      · simp only [he0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inl ⟨by omega,he0,hj12⟩
      · simp only [heOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inr (Or.inl ⟨by omega,heOne,hj12⟩))
    · rw [hj16] at hcell
      rcases hecases with he0|heOne
      · simp only [he0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inl ⟨by omega,he0,hj16⟩)
      · simp only [heOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inr (Or.inr ⟨by omega,heOne,hj16⟩))
  · rw [hx17] at hcell
    simp only [Nat.reduceDiv] at hcell
    rcases hj with hj12|hj16
    · rw [hj12] at hcell
      rcases hecases with he0|heOne
      · simp only [he0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inl ⟨by omega,he0,hj12⟩
      · simp only [heOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inr (Or.inl ⟨by omega,heOne,hj12⟩))
    · rw [hj16] at hcell
      rcases hecases with he0|heOne
      · simp only [he0,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inl ⟨by omega,he0,hj16⟩)
      · simp only [heOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hcell
        exact Or.inr (Or.inr (Or.inr ⟨by omega,heOne,hj16⟩))

abbrev TrailingPairRows (d p c a x j : Nat) : Prop :=
  (d=4 ∧ p=2 ∧ c=0 ∧ a=4 ∧ x=8 ∧ j=12) ∨
  (d=4 ∧ p=4 ∧ c=0 ∧ a=8 ∧ x=8 ∧ j=16) ∨
  (d=4 ∧ p=6 ∧ c=1 ∧ a=13 ∧ x=8 ∧ j=12) ∨
  (d=4 ∧ p=8 ∧ c=1 ∧ a=17 ∧ x=8 ∧ j=16) ∨
  (d=8 ∧ p=12 ∧ c=0 ∧ a=4 ∧ x=17 ∧ j=12) ∨
  (d=8 ∧ p=14 ∧ c=0 ∧ a=8 ∧ x=17 ∧ j=16) ∨
  (d=8 ∧ p=16 ∧ c=1 ∧ a=13 ∧ x=17 ∧ j=12) ∨
  (d=8 ∧ p=18 ∧ c=1 ∧ a=17 ∧ x=17 ∧ j=16)

private theorem trailing_source_rows
    (p c a d x j e : Nat) (hp : p≤18) (hc : c≤1)
    (ha : a=(p+c)%10+p%10)
    (hsource : (d=4 ∧ (p+c)/10=0 ∧ x=8) ∨
      (d=8 ∧ (p+c)/10=1 ∧ x=17))
    (hmid : (a=4 ∧ e=0 ∧ j=12) ∨ (a=8 ∧ e=0 ∧ j=16) ∨
      (a=13 ∧ e=1 ∧ j=12) ∨ (a=17 ∧ e=1 ∧ j=16)) :
    TrailingPairRows d p c a x j := by
  rcases hsource with ⟨hd,hq,hx⟩|⟨hd,hq,hx⟩
  · have hp10 : p<10 := by
      clear hmid ha
      omega
    have hpc10 : p+c<10 := by
      clear hmid ha
      omega
    have hlin : a=2*p+c := by
      clear hmid
      rw [Nat.mod_eq_of_lt hpc10,Nat.mod_eq_of_lt hp10] at ha
      omega
    clear ha hq
    rcases hmid with ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩|
      ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩
    · refine Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩ <;> omega
    · refine Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩) <;> omega
    · refine Or.inr (Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩)) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩))) <;> omega
  · have hp10 : 10≤p := by
      rcases hmid with ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩|
        ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩
      all_goals omega
    have hpm : p%10=p-10 := by
      clear hmid ha hq
      omega
    have hpcm : (p+c)%10=p+c-10 := by
      clear hmid ha hq
      omega
    have hlin : a+20=2*p+c := by
      clear hmid
      rw [hpm,hpcm] at ha
      omega
    clear ha hq hpm hpcm
    rcases hmid with ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩|
      ⟨ha0,he,hj⟩|⟨ha0,he,hj⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩)))) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩))))) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd,?_,?_,ha0,hx,hj⟩)))))) <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd,?_,?_,ha0,hx,hj⟩))))))) <;> omega

abbrev Phase50TrailingPairs (D X J : List Nat) : Prop :=
  ∃ P B G p d a x j,
    D=P++[p,d] ∧ X=B++[a,x] ∧ J=G++[j] ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned P 0 (p/10) ∧
    TrailingPairRows d p (exitCarry P 0) a x j ∧
    ((j=12 ∧ exitCarry G 0=0) ∨ (j=16 ∧ exitCarry G 0=1))

/-- The penultimate phase50 cell is the last cell of the same J supplied
to phase52. Both complete maps are kept, including their terminal cells. -/
theorem phase50_complete_trailing_pairs
    (D X J Y : List Nat) (hD : bounded D) (hX : bounded X)
    (h50 : Phase50TrailingSources D X)
    (h52 : Phase52TrailingSources J Y)
    (hmap : phase50SevenResidual X 15=J++[16]) :
    Phase50TrailingSources D X ∧ Phase52TrailingSources J Y ∧
      phase50SevenResidual X 15=J++[16] ∧
      Phase50TrailingPairs D X J := by
  have h50save := h50
  have h52save := h52
  obtain ⟨Q0,A0,d,x,hDshape,hXshape,hAword,hsource0⟩ := h50
  obtain ⟨G,B0,j,y,hJshape,hYshape,hB0word,hjrows⟩ := h52
  have hddiv : d/10=0 := by
    rcases hsource0 with ⟨hd,hq,hx,hf⟩|⟨hd,hq,hx,hf⟩
    · simpa only [hd] using (show (4:Nat)/10=0 from rfl)
    · simpa only [hd] using (show (8:Nat)/10=0 from rfl)
  have hxrows : x=8 ∨ x=17 := by
    rcases hsource0 with ⟨hd,hq,hx,hf⟩|⟨hd,hq,hx,hf⟩
    · exact Or.inl hx
    · exact Or.inr hx
  have hjcases : j=12 ∨ j=16 := by
    rcases hjrows with ⟨hj,hg,hy,hf⟩|⟨hj,hg,hy,hf⟩
    · exact Or.inl hj
    · exact Or.inr hj
  have hAword0 : A0=N152CarrySeparation.NeutralRunInverse.aligned Q0 0 0 := by
    simpa only [hddiv] using hAword
  have hQne : Q0≠[] := by
    intro hnil
    have hAnil : A0=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hAword0
    have hXsingle : X=[x] := by
      simpa only [hAnil,List.nil_append] using hXshape
    have hh := congrArg (fun A : List Nat => A.reverse.tail.headD 0) hmap
    have hj14 : (14:Nat)=j := by
      rcases hxrows with hx8|hx17
      · simpa only [hXsingle,hx8,hJshape,phase50SevenResidual,digits,exitCarry,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.append_assoc,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
      · simpa only [hXsingle,hx17,hJshape,phase50SevenResidual,digits,exitCarry,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.append_assoc,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    rcases hjcases with hj12|hj16
    · exact (by decide : (14:Nat)≠12) (hj14.trans hj12)
    · exact (by decide : (14:Nat)≠16) (hj14.trans hj16)
  obtain ⟨P,p,hQshape⟩ := ffba_three_trailing_pairs_snoc Q0 hQne
  let c := exitCarry P 0
  let B := N152CarrySeparation.NeutralRunInverse.aligned P 0 (p/10)
  let a := (p+c)%10+p%10
  have hAshape : A0=B++[a] := by
    have hh := hAword0
    rw [hQshape] at hh
    have hs : N152CarrySeparation.NeutralRunInverse.aligned (P++[p]) 0 0=
        B++[a] := by
      simpa only [B,a,c,Nat.add_zero] using
        (ffba_three_trailing_pairs_aligned_snoc P p 0 0)
    exact hh.trans hs
  have hDtwo : D=P++[p,d] := by
    simpa only [hQshape,List.append_assoc,List.cons_append,List.nil_append]
      using hDshape
  have hXtwo : X=B++[a,x] := by
    simpa only [hAshape,List.append_assoc,List.cons_append,List.nil_append]
      using hXshape
  have hP : bounded P := by
    intro n hn
    apply hD n
    rw [hDtwo]
    exact List.mem_append_left _ hn
  have hp : p≤18 := by
    apply hD p
    rw [hDtwo]
    exact List.mem_append_right P List.mem_cons_self
  have hB : bounded B := by
    intro n hn
    apply hX n
    rw [hXtwo]
    exact List.mem_append_left _ hn
  have ha : a≤18 := by
    apply hX a
    rw [hXtwo]
    exact List.mem_append_right B List.mem_cons_self
  let t := exitCarry B 1
  let e := exitCarry A0 1
  have hc : c≤1 := exit_bound P 0 (by decide) hP
  have ht : t≤1 := exit_bound B 1 (by decide) hB
  have he : e=(a+t)/10 := by
    simp only [e,hAshape,exit_append,exitCarry,t]
  have hterminal :
      (x+exitCarry (B++[a]) 1)%10+(a+(x+0)/10)%10=j := by
    apply residual_penultimate_cell B G a x 1 0
      (8+exitCarry X 1) ((15+exitCarry X.reverse 0)%10) j 16
    simpa only [phase50SevenResidual,hXtwo,hJshape] using hmap
  have hAexit : exitCarry (B++[a]) 1=e := by
    simp only [e,hAshape]
  have hcell : j=(x+e)%10+(a+x/10)%10 := by
    simpa only [hAexit,Nat.add_zero] using hterminal.symm
  have hmid := trailing_aligned_rows a t x j e ha ht hxrows hjcases he hcell
  have hquot : exitCarry Q0 0=(p+c)/10 := by
    simp only [hQshape,exit_append,exitCarry,c]
  have hsource :
      (d=4 ∧ (p+c)/10=0 ∧ x=8) ∨
      (d=8 ∧ (p+c)/10=1 ∧ x=17) := by
    rcases hsource0 with ⟨hd,hq,hx,hf⟩|⟨hd,hq,hx,hf⟩
    · exact Or.inl ⟨hd,hquot.symm.trans hq,hx⟩
    · exact Or.inr ⟨hd,hquot.symm.trans hq,hx⟩
  have hrows := trailing_source_rows p c a d x j e hp hc rfl hsource hmid
  have hGrows : (j=12 ∧ exitCarry G 0=0) ∨
      (j=16 ∧ exitCarry G 0=1) := by
    rcases hjrows with ⟨hj,hg,hy,hf⟩|⟨hj,hg,hy,hf⟩
    · exact Or.inl ⟨hj,hg⟩
    · exact Or.inr ⟨hj,hg⟩
  exact ⟨h50save,h52save,hmap,P,B,G,p,d,a,x,j,
    hDtwo,hXtwo,hJshape,rfl,hrows,hGrows⟩

abbrev ThreeTrailingPairsTrace (Q : Nat → List Nat) : Prop :=
  Phase50TrailingPairs (Q 49).tail (Q 50).tail (Q 51).tail

theorem returning_phase43_three_trailing_pairs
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
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q ∧ ThreeTrailingPairsTrace Q := by
  have hprior := returning_phase43_three_trailing_sources Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing⟩ := hprior
  have hnew : ThreeTrailingPairsTrace Q := by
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
    have hcuts : Phase50TrailingSources (z::R) X ∧
        Phase52TrailingSources J Y := by
      simpa only [ThreeTrailingTrace,h49,h50word,h51,h52,List.tail_cons]
        using hTrailing
    have hraw := phase50_complete_trailing_pairs (z::R) X J Y
      hD hX hcuts.1 hcuts.2 hmap50
    simpa only [ThreeTrailingPairsTrace,h49,h50word,h51,List.tail_cons]
      using hraw.2.2.2
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hnew⟩

#print axioms phase50_complete_trailing_pairs
#print axioms returning_phase43_three_trailing_pairs
end PhaseFortyThreeThreeTrailingPairs
end UniformCapLeftTailDynamics
