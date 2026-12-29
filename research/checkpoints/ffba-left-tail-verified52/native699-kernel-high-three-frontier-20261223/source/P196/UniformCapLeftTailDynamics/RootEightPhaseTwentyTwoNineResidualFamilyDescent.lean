import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoNineNineResidualSources

/-! Exact raw-family descent boundary. A head9 peels two SAME nines
from all five words; other heads remain14/15/16/17. No shorter physical
ReturningLeftCap parent, countermodel, or full exclusion is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseTwentyTwoNineNineResidualSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoNineResidualFamilyDescent

abbrev NineResidualFamily (S F T A W : List Nat) : Prop :=
  bounded S ∧ bounded F ∧ bounded T ∧ bounded A ∧ bounded W ∧
    exitCarry S.reverse 1=1 ∧ Terminal16State S 8 ∧
    F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
    T=paddedScan F 0 1 0 4 ∧ exitCarry T.reverse 1=0 ∧
    A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
    W++[4]=paddedScan A 1 0 9 2 ∧ exitCarry W.reverse 0=1

private theorem raw_family_head_scalar
    (s c f n t k a o : Nat)
    (hs : s≤18) (hc : c≤1) (hn : n≤1) (hk : k≤1) (ho : o≤1)
    (hS : (s+c)/10=1) (hF : f=s%10+(s+c)%10)
    (hFr : (f+n)/10=1) (hT : t=f%10)
    (hA : a=(t+1)%10+(t+k)%10) (hAr : (a+o)/10=0) :
    s=9 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 := by
  have hs9 : 9≤s := by omega
  by_cases h9 : s=9
  · exact Or.inl h9
  · have hs10 : 10≤s := by omega
    have hm0 : s%10=s-10 := by omega
    have hm1 : (s+c)%10=s+c-10 := by omega
    have hlin : f+20=2*s+c := by
      rw [hm0,hm1] at hF
      omega
    have hs14 : 14≤s := by
      by_cases hh : 14≤s
      · exact hh
      · have hf7 : f≤7 := by omega
        omega
    have hs17 : s≤17 := by
      by_cases hh : s≤17
      · exact hh
      · have hs18 : s=18 := by omega
        have hflo : 16≤f := by omega
        have hfhi : f≤17 := by omega
        have hfm : f%10=f-10 := by omega
        have htlo : 6≤t := by omega
        have hthi : t≤7 := by omega
        have hmt : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
        have hmk : (t+k)%10=t+k := Nat.mod_eq_of_lt (by omega)
        rw [hmt,hmk] at hA
        omega
    exact Or.inr (by omega)

theorem nine_residual_family_head_cover
    (S F T A W : List Nat) (hFamily : NineResidualFamily S F T A W) :
    NineResidualFamily S F T A W ∧ S≠[] ∧
    (S.headD 0=9 ∨ S.headD 0=14 ∨ S.headD 0=15 ∨
      S.headD 0=16 ∨ S.headD 0=17) := by
  refine ⟨hFamily,?_⟩
  obtain ⟨hS,hF,hT,hA,hW,hSr,hState,hFword,hFr,hTmap,hTr,
    hAword,hAr,hWmap,hWr⟩ := hFamily
  cases S with
  | nil =>
    have hF0 : F=[] := hFword
    have hT4 : T=[4] := by simpa only [hF0] using hTmap
    have hA10 : A=[10] := by simpa only [hT4] using hAword
    have hbad : (1:Nat)=0 := by
      simpa only [hA10,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons s C =>
    have hs : s≤18 := hS s List.mem_cons_self
    have hC : bounded C := fun x hx => hS x (List.mem_cons_of_mem s hx)
    let c := exitCarry C.reverse 1
    have hc : c≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSquot : (s+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hSr
    let f := s%10+(s+c)%10
    let J := aligned C (s/10) 1
    have hFshape : F=f::J := by
      simpa only [aligned_cons,Nat.add_zero,f,c,J] using hFword
    have hJ : bounded J := by
      intro x hx
      apply hF x
      rw [hFshape]
      exact List.mem_cons_of_mem f hx
    let n := exitCarry J.reverse 1
    have hn : n≤1 := exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hFquot : (f+n)/10=1 := by
      simpa only [hFshape,List.reverse_cons,exit_append,exitCarry,n] using hFr
    let t := f%10
    let D := paddedScan J (f/10) 1 ((f+n)%10) 4
    have hTshape : T=t::D := by
      simpa only [hFshape,padded_scan_cons,Nat.add_zero,t,D,n] using hTmap
    have hD : bounded D := by
      intro x hx
      apply hT x
      rw [hTshape]
      exact List.mem_cons_of_mem t hx
    let k := exitCarry D.reverse 1
    have hk : k≤1 := exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    let a := (t+1)%10+(t+k)%10
    let G := aligned D ((t+1)/10) 1
    have hAshape : A=a::G := by
      simpa only [hTshape,aligned_cons,a,k,G] using hAword
    have hG : bounded G := by
      intro x hx
      apply hA x
      rw [hAshape]
      exact List.mem_cons_of_mem a hx
    let o := exitCarry G.reverse 0
    have ho : o≤1 := exit_bound G.reverse 0 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hAquot : (a+o)/10=0 := by
      simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,o] using hAr
    have hChoices := raw_family_head_scalar s c f n t k a o
      hs hc hn hk ho hSquot rfl hFquot rfl rfl hAquot
    exact ⟨by intro he; cases he,by simpa only [List.headD_cons] using hChoices⟩

theorem nine_residual_family_two_nine_peel
    (S F T A W : List Nat) (hFamily : NineResidualFamily S F T A W)
    (hHead : S.headD 0=9) :
    NineResidualFamily S F T A W ∧
    ∃ C N K O V, NineResidualFamily C N K O V ∧
      S=9::9::C ∧ F=9::9::N ∧ T=9::9::K ∧
      A=9::9::O ∧ W=9::9::V ∧ C.length<S.length := by
  refine ⟨hFamily,?_⟩
  obtain ⟨hS,hF,hT,hA,hW,hSr,hState,hFword,hFr,hTmap,hTr,
    hAword,hAr,hWmap,hWr⟩ := hFamily
  obtain ⟨E,hS9⟩ : ∃ E,S=9::E := by
    cases S with
    | nil =>
      have hbad : (0:Nat)=9 := hHead
      exact False.elim ((by decide : (0:Nat)≠9) hbad)
    | cons s E =>
      have hs9 : s=9 := by simpa only [List.headD_cons] using hHead
      exact ⟨E,by simpa only [hs9]⟩
  have hE : bounded E := by
    intro x hx
    apply hS x
    rw [hS9]
    exact List.mem_cons_of_mem 9 hx
  have he : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hEr : exitCarry E.reverse 1=1 := by
    have hquot : (9+exitCarry E.reverse 1)/10=1 := by
      simpa only [hS9,List.reverse_cons,exit_append,exitCarry] using hSr
    omega
  have hEState : Terminal16State E 1 := by
    have hSState : Terminal16State (9::E) 8 := by
      simpa only [hS9] using hState
    exact terminal16_normal_step E 8 9 hSState (by decide) (by decide)
  let J := aligned E 0 1
  have hF9 : F=9::J := by
    simpa only [hS9,aligned_cons,Nat.add_zero,hEr,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,J] using hFword
  have hJ : bounded J := by
    intro x hx
    apply hF x
    rw [hF9]
    exact List.mem_cons_of_mem 9 hx
  have hj : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hJr : exitCarry J.reverse 1=1 := by
    have hquot : (9+exitCarry J.reverse 1)/10=1 := by
      simpa only [hF9,List.reverse_cons,exit_append,exitCarry] using hFr
    omega
  let D := paddedScan J 0 1 0 4
  have hT9 : T=9::D := by
    simpa only [hF9,padded_scan_cons,hJr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,D] using hTmap
  have hD : bounded D := by
    intro x hx
    apply hT x
    rw [hT9]
    exact List.mem_cons_of_mem 9 hx
  have hd : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hDr : exitCarry D.reverse 1=0 := by
    have hquot : (9+exitCarry D.reverse 1)/10=0 := by
      simpa only [hT9,List.reverse_cons,exit_append,exitCarry] using hTr
    omega
  let G := aligned D 1 1
  have hA9 : A=9::G := by
    simpa only [hT9,aligned_cons,hDr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,G] using hAword
  have hG : bounded G := by
    intro x hx
    apply hA x
    rw [hA9]
    exact List.mem_cons_of_mem 9 hx
  have hg : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hGr : exitCarry G.reverse 0=0 := by
    have hquot : (9+exitCarry G.reverse 0)/10=0 := by
      simpa only [hA9,List.reverse_cons,exit_append,exitCarry] using hAr
    omega
  have hWcells : W++[4]=9::paddedScan G 1 0 9 2 := by
    simpa only [hA9,padded_scan_cons,hGr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add] using hWmap
  cases W with
  | nil =>
    have hbad : (4:Nat)=9 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hWcells
    exact False.elim ((by decide : (4:Nat)≠9) hbad)
  | cons w Z =>
    have hZ : bounded Z := fun x hx => hW x (List.mem_cons_of_mem w hx)
    have hWparts : w=9 ∧ Z++[4]=paddedScan G 1 0 9 2 :=
      List.cons.inj (by simpa only [List.cons_append] using hWcells)
    have hz : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
    have hZr : exitCarry Z.reverse 0=1 := by
      have hquot : (9+exitCarry Z.reverse 0)/10=1 := by
        simpa only [hWparts.1,List.reverse_cons,exit_append,exitCarry] using hWr
      omega
    obtain ⟨_,_,_,_,_,_,_,_,_,_,C,N,K,O,V,hC,hN,hK,hO,hV,
      hE9,hCr,hCstate,hJ9,hNword,hNr,hD9,hKr,hKmap,hG9,hOword,hOr,
      hZ9,hVr,hVmap⟩ :=
      phase20_phase22_phase24_nine_nine_residual_sources E J D G Z
        hE hJ hD hG hZ hEr hEState rfl hJr rfl hDr rfl hGr hWparts.2 hZr
    have hSmall : NineResidualFamily C N K O V :=
      ⟨hC,hN,hK,hO,hV,hCr,hCstate,hNword,hNr,hKmap,hKr,
        hOword,hOr,hVmap,hVr⟩
    have hS2 : S=9::9::C := by simpa only [hE9] using hS9
    have hLength : C.length<S.length := by
      have hEq : S.length=C.length+2 := by
        simp only [hS2,List.length_cons,Nat.add_assoc,Nat.reduceAdd]
      omega
    exact ⟨C,N,K,O,V,hSmall,hS2,
      by simpa only [hJ9] using hF9,
      by simpa only [hD9] using hT9,
      by simpa only [hG9] using hA9,
      by simpa only [hWparts.1,hZ9],hLength⟩

theorem nine_residual_family_descent_or_non_nine
    (S F T A W : List Nat) (hFamily : NineResidualFamily S F T A W) :
    NineResidualFamily S F T A W ∧
    ((∃ C N K O V, NineResidualFamily C N K O V ∧
       S=9::9::C ∧ F=9::9::N ∧ T=9::9::K ∧
       A=9::9::O ∧ W=9::9::V ∧ C.length<S.length) ∨
     S.headD 0=14 ∨ S.headD 0=15 ∨ S.headD 0=16 ∨ S.headD 0=17) := by
  refine ⟨hFamily,?_⟩
  have hCover := (nine_residual_family_head_cover S F T A W hFamily).2.2
  rcases hCover with h9|h14|h15|h16|h17
  · exact Or.inl (nine_residual_family_two_nine_peel S F T A W hFamily h9).2
  · exact Or.inr (Or.inl h14)
  · exact Or.inr (Or.inr (Or.inl h15))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h16)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h17)))

#print axioms raw_family_head_scalar
#print axioms nine_residual_family_head_cover
#print axioms nine_residual_family_two_nine_peel
#print axioms nine_residual_family_descent_or_non_nine
end PhaseTwentyTwoNineResidualFamilyDescent
end UniformCapLeftTailDynamics
