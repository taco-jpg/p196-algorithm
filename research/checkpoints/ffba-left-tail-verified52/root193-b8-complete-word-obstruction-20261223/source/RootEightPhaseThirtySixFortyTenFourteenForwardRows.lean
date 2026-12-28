import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateTenFourteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenFourteenPrefixes

/-! Forward phase40 constraints on the same phase36/38 source.
The two excluded rows are necessary-prefix alternatives, not separately chosen
words. Both full terminal maps remain premises. The short source border is
evaluated as a complete word, before applying a longer prefix cover. -/
namespace UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtySixThirtyEightTenFourteenPrefixes
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseFortyThreeSevenEightSixteenLateTenFourteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem bit_mem (r : Nat) (hr : r≤1) :
    r∈([0,1] : List Nat) := by
  have h : r=0 ∨ r=1 := by omega
  rcases h with rfl|rfl <;> decide

private theorem four_nine_mem (f : Nat) (hl : 4≤f) (hu : f≤9) :
    f∈([4,5,6,7,8,9] : List Nat) := by
  have h : f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem nine_zero_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=0) : r=0 := by omega

private theorem nine_one_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=1) : r=1 := by omega

theorem phase40_nine_complete_factor (K : List Nat)
    (hKr : exitCarry K.reverse 1=1) :
    elevenFollowingPhase40 9 (9::K)=9::elevenFollowingPhase40 9 K := by
  simp only [elevenFollowingPhase40,digits,exitCarry,List.reverse_cons,
    N152CarrySeparation.NeutralRunInverse.digits_append,exit_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
    List.cons_append,List.zipWith_cons_cons,hKr,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- Peeling an actual leading9 preserves the complete phase40 terminal10 cut.
The source and target tails are identified from the same full word equality. -/
theorem phase40_nine_complete_peel
    (D H C : List Nat)
    (hB : bounded (9::D)) (hH : bounded H) (hC : bounded C)
    (hDne : D≠[]) (hCne : C≠[])
    (hBr : exitCarry (9::D).reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned (9::D) 1 1)
    (hCr : exitCarry C.reverse 1=0)
    (h40 : elevenFollowingPhase40 9 H=C++[10]) :
    ∃ K J : List Nat,
      H=9::K ∧ C=9::J ∧
      bounded D ∧ bounded K ∧ bounded J ∧ J≠[] ∧
      exitCarry D.reverse 1=0 ∧ exitCarry K.reverse 1=1 ∧
      exitCarry J.reverse 1=0 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      elevenFollowingPhase40 9 K=J++[10] ∧
      4≤D.headD 0 ∧ D.headD 0≤9 := by
  have hD : bounded D := fun x hx => hB x (List.mem_cons_of_mem 9 hx)
  have hDb := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hDr : exitCarry D.reverse 1=0 := nine_zero_port _ hDb (by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hBr)
  let K := N152CarrySeparation.NeutralRunInverse.aligned D 1 1
  have hHshape : H=9::K := by
    simpa only [aligned_cons,hDr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,K] using hHword
  have hK : bounded K := fun x hx => hH x (by
    rw [hHshape]; exact List.mem_cons_of_mem 9 hx)
  have hHigh := late_fourteen_phase40_high_port (9::D) H C hB hH hC
    (by intro hn; cases hn) hCne hBr hHword hCr h40
  have hKb := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hKr : exitCarry K.reverse 1=1 := nine_one_port _ hKb (by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hHigh.1)
  obtain ⟨c,J,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hCut : 9::elevenFollowingPhase40 9 K=c::(J++[10]) := by
    simpa only [hHshape,phase40_nine_complete_factor K hKr,
      hCshape,List.cons_append] using h40
  have hc : c=9 := (List.cons.inj hCut).1.symm
  have hCword : C=9::J := by simpa only [hc] using hCshape
  have hTail : elevenFollowingPhase40 9 K=J++[10] := (List.cons.inj hCut).2
  have hJ : bounded J := fun x hx => hC x (by
    rw [hCword]; exact List.mem_cons_of_mem 9 hx)
  have hJb := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hJr : exitCarry J.reverse 1=0 := nine_zero_port _ hJb (by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr)
  have hJne : J≠[] := by
    intro hn
    have hlen := congrArg List.length hTail
    simp only [thirteen_ten_phase40_length,K,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      hn,List.nil_append,List.length_cons,List.length_nil] at hlen
    have hDlen : D.length=0 := by omega
    exact hDne (List.length_eq_zero.mp hDlen)
  have hNext := late_fourteen_phase40_high_port D K J hD hK hJ
    hDne hJne hDr rfl hJr hTail
  exact ⟨K,J,hHshape,hCword,hD,hK,hJ,hJne,hDr,hKr,hJr,rfl,hTail,
    hNext.2.1,hNext.2.2⟩

/-- Both covers start from the supplied complete maps on the same T and V.
Only a lower length bound is used; the remaining suffix is unrestricted. -/
theorem complete_phase36_phase38_prefix_cover
    (T V target Z : List Nat) (n : Nat)
    (hT : bounded T) (hV : bounded V)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hlen : n≤T.length) (htarget : target.length=n)
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hVseed : ∃ A, V=[7,5,2,11,18]++A)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =target++Z)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4]) :
    T.take n∈runPrefix tenFourteenPhase38Config target ∧
      V.take (n+1)∈runPrefix tenFourteenPhase36Config (8::T.take n) := by
  have hRp : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0
      ∈([0,1] : List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx)))
  have hlen38 : (tenFourteenPhase38Config.prepend++target).length≤T.length := by
    simpa only [tenFourteenPhase38Config,List.nil_append,htarget] using hlen
  have h38cover := run_prefix_cover tenFourteenPhase38Config
    T [6,6,8,12] target Z 0 0 8 hT hR
    (by decide) (by decide) (by decide) (by decide)
    hlen38 hTseed (by decide) hTr hRp h38
  have h38result : T.take n∈runPrefix tenFourteenPhase38Config target := by
    simpa only [tenFourteenPhase38Config,List.nil_append,htarget] using h38cover
  have hVlen : n+1≤V.length := by
    have hn := congrArg List.length h36
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hcut36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T.take n)++(T.drop n++[4]) := by
    calc
      _=(8::T)++[4] := h36
      _=(8::(T.take n++T.drop n))++[4] :=
        congrArg (fun A : List Nat => (8::A)++[4])
          (List.take_append_drop n T).symm
      _=(8::T.take n)++(T.drop n++[4]) := by
        simp only [List.cons_append,List.append_assoc]
  have hUp : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0
      ∈([0,1] : List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx)))
  have hlen36 :
      (tenFourteenPhase36Config.prepend++(8::T.take n)).length≤V.length := by
    simpa only [tenFourteenPhase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hlen] using hVlen
  have h36cover := run_prefix_cover tenFourteenPhase36Config
    V [7,5,2,11,18] (8::T.take n) (T.drop n++[4]) 1 0 2 hV hU
    (by decide) (by decide) (by decide) (by decide)
    hlen36 hVseed (by decide) hVr hUp hcut36
  have h36result :
      V.take (n+1)∈runPrefix tenFourteenPhase36Config (8::T.take n) := by
    simpa only [tenFourteenPhase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hlen] using h36cover
  exact ⟨h38result,h36result⟩

private theorem eight_following_lower_certificate :
    ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat).all (fun f =>
      (runPrefix tenFourteenPhase38Config [11,6,11,13,10,14,8,f]).all (fun P =>
        (runPrefix tenFourteenPhase36Config (8::P)).all (fun _ =>
          decide (9≤f))))=true := by
  decide

/-- The actual b8 following coefficient has lower9 under the two complete
maps. No forward phase40 port is assumed or substituted. -/
theorem complete_eight_following_lower
    (T V G : List Nat) (f : Nat)
    (hT : bounded T) (hV : bounded V)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hTlen : 8≤T.length) (hf : f≤18)
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hVseed : ∃ A, V=[7,5,2,11,18]++A)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,8,f]++G)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4]) :
    9≤f := by
  have hfmem : f∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have hc : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨
        f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hCover := complete_phase36_phase38_prefix_cover
    T V [11,6,11,13,10,14,8,f] G 8 hT hV hR hU
    hTlen rfl hTseed hVseed hTr hVr h38 h36
  exact of_decide_eq_true
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp eight_following_lower_certificate f hfmem)
        (T.take 8) hCover.1) (V.take 9) hCover.2)

private theorem eight_cell_forward_certificate :
    ([4,5,6,7,8,9] : List Nat).all (fun f =>
      (runPrefix tenFourteenPhase38Config [11,6,11,13,10,14,9,f]).all (fun P =>
        (runPrefix tenFourteenPhase36Config (8::P)).all (fun _ =>
          decide (P.take 7≠[6,6,8,12,12,8,9] ∧
            (P.take 7=[6,6,8,12,12,4,0] →
              f=9 ∧ P=[6,6,8,12,12,4,0,9])))))=true := by
  decide

private theorem nine_cell_forward_certificate :
    ([4,5,6,7,8,9] : List Nat).all (fun k =>
      (runPrefix tenFourteenPhase38Config [11,6,11,13,10,14,9,9,k]).all (fun P =>
        (runPrefix tenFourteenPhase36Config (8::P)).all (fun _ =>
          decide (P.take 7≠[6,6,8,12,12,4,0]))))=true := by
  decide

/-- For actual late head9, the forward phase40 recurrence removes exactly
two of the previously retained phase37-prefix alternatives. -/
theorem complete_nine_forward_prefix_exclusions
    (T V F H C : List Nat)
    (hT : bounded T) (hV : bounded V)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hB : bounded (9::F)) (hH : bounded H) (hC : bounded C)
    (hFlen : 2≤F.length) (hCne : C≠[])
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hVseed : ∃ A, V=[7,5,2,11,18]++A)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hBr : exitCarry (9::F).reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned (9::F) 1 1)
    (hCr : exitCarry C.reverse 1=0)
    (h40 : elevenFollowingPhase40 9 H=C++[10])
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,9]++F)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4]) :
    T.take 7≠[6,6,8,12,12,8,9] ∧
      T.take 7≠[6,6,8,12,12,4,0] := by
  have hFne : F≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hFlen
    omega
  obtain ⟨K,J,hHshape,hCshape,hF,hK,hJ,hJne,hFr,hKr,hJr,
    hKword,h40tail,hFlo,hFhi⟩ :=
    phase40_nine_complete_peel F H C hB hH hC hFne hCne hBr hHword hCr h40
  obtain ⟨f,G,hFword⟩ := List.exists_cons_of_ne_nil hFne
  have hflo : 4≤f := by simpa only [hFword,List.headD_cons] using hFlo
  have hfhi : f≤9 := by simpa only [hFword,List.headD_cons] using hFhi
  have hGne : G≠[] := by
    intro hn
    have hh := hFlen
    simp only [hFword,hn,List.length_cons,List.length_nil] at hh
    omega
  have hTlen8 : 8≤T.length := by
    have hn := congrArg List.length h38
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have h38eight : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,9,f]++G := by
    simpa only [hFword,List.cons_append,List.nil_append] using h38
  have hCover8 := complete_phase36_phase38_prefix_cover
    T V [11,6,11,13,10,14,9,f] G 8 hT hV hR hU
    hTlen8 rfl hTseed hVseed hTr hVr h38eight h36
  have hCert8 := of_decide_eq_true
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp eight_cell_forward_certificate f
          (four_nine_mem f hflo hfhi)) (T.take 8) hCover8.1)
      (V.take 9) hCover8.2)
  have hNoNine : T.take 7≠[6,6,8,12,12,8,9] := by
    simpa only [List.take_take] using hCert8.1
  refine ⟨hNoNine,?_⟩
  intro hBadZero
  have hBad8 : (T.take 8).take 7=[6,6,8,12,12,4,0] := by
    simpa only [List.take_take] using hBadZero
  obtain ⟨hf9,hTake8⟩ := hCert8.2 hBad8
  have hF9 : F=9::G := by simpa only [hf9] using hFword
  have hFbound : bounded (9::G) := by simpa only [hF9] using hF
  have hFr9 : exitCarry (9::G).reverse 1=0 := by simpa only [hF9] using hFr
  have hK9 : K=N152CarrySeparation.NeutralRunInverse.aligned (9::G) 1 1 := by
    simpa only [hF9] using hKword
  obtain ⟨K2,J2,hKshape,hJshape,hG,hK2,hJ2,hJ2ne,hGr,hK2r,hJ2r,
    hK2word,h40twice,hGlo,hGhi⟩ :=
    phase40_nine_complete_peel G K J hFbound hK hJ hGne hJne hFr9 hK9 hJr h40tail
  obtain ⟨k,A,hGword⟩ := List.exists_cons_of_ne_nil hGne
  have hklo : 4≤k := by simpa only [hGword,List.headD_cons] using hGlo
  have hkhi : k≤9 := by simpa only [hGword,List.headD_cons] using hGhi
  by_cases hTlen9 : 9≤T.length
  · have h38nine : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
        (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
          =[11,6,11,13,10,14,9,9,k]++A := by
      simpa only [hF9,hGword,List.cons_append,List.nil_append] using h38
    have hCover9 := complete_phase36_phase38_prefix_cover
      T V [11,6,11,13,10,14,9,9,k] A 9 hT hV hR hU
      hTlen9 rfl hTseed hVseed hTr hVr h38nine h36
    have hCert9 := of_decide_eq_true
      (List.all_eq_true.mp
        (List.all_eq_true.mp
          (List.all_eq_true.mp nine_cell_forward_certificate k
            (four_nine_mem k hklo hkhi)) (T.take 9) hCover9.1)
        (V.take 10) hCover9.2)
    have hNoZero : T.take 7≠[6,6,8,12,12,4,0] := by
      simpa only [List.take_take] using hCert9
    exact hNoZero hBadZero
  · have hlen8 : T.length=8 := by omega
    have hTakeAll : T.take 8=T := by
      simpa only [hlen8] using (List.take_length (l := T))
    have hTword : T=[6,6,8,12,12,4,0,9] := hTakeAll.symm.trans hTake8
    have hFullBorder : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
        (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
          =[11,6,11,13,10,14,9,9,17] := by
      rw [hTword] <;> rfl
    have hRead := congrArg
      (fun X : List Nat => X.tail.tail.tail.tail.tail.tail.tail.tail.headD 0)
      (hFullBorder.symm.trans h38)
    have h17 : (17:Nat)=k := by
      simpa only [hF9,hGword,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons] using hRead
    omega

abbrev TenFourteenForwardPrefixRows (b : Nat) (P : List Nat) : Prop :=
  (b=8 ∧ (P=[6,6,8,12,12,8,9] ∨ P=[6,6,8,12,12,8,14])) ∨
  (b=9 ∧ (P=[6,6,8,12,12,8,10] ∨ P=[6,6,8,12,12,8,14]))

theorem retain_four_prefix_rows (b : Nat) (P : List Nat)
    (hRows : TenFourteenPrefixRows b P)
    (hNoNine : b=9 → P≠[6,6,8,12,12,8,9])
    (hNoZero : b=9 → P≠[6,6,8,12,12,4,0]) :
    TenFourteenForwardPrefixRows b P := by
  rcases hRows with ⟨hb,hP⟩|⟨hb,hP⟩
  · exact Or.inl ⟨hb,hP⟩
  · refine Or.inr ⟨hb,?_⟩
    rcases hP with h0|h9|h10|h14
    · exact False.elim (hNoZero hb h0)
    · exact False.elim (hNoNine hb h9)
    · exact Or.inl h10
    · exact Or.inr h14

#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.phase40_nine_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.phase40_nine_complete_peel
#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.complete_phase36_phase38_prefix_cover
#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.complete_eight_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.complete_nine_forward_prefix_exclusions
#print axioms UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows.retain_four_prefix_rows
end UniformCapLeftTailDynamics.PhaseThirtySixFortyTenFourteenForwardRows
