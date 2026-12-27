import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen

/-! The complete phase34 output prefix11,18 selects the actual m2 source
arm of the common phase34/36 producer. The actual aligned suffix, both
terminal maps and the whole previous physical producer are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseThirtyFiveOnePullback
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourFifthEighteenPreimages

macro "fifth18_first_eleven_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.first_eleven_source)
macro "fifth18_phase34_cell_cons" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.phase34_cell_cons)

private theorem aligned_eighteen_scalar (a r i : Nat)
    (ha : a≤18) (hr : r≤1) (hi : i≤1)
    (hhead : (a+i)%10+(a+r)%10=18) :
    (a=8 ∧ r=1 ∧ i=1) ∨ (a=9 ∧ r=0 ∧ i=0) ∨
      (a=18 ∧ r=1 ∧ i=1) := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have his : i=0 ∨ i=1 := by omega
  rcases hrs with rfl | rfl <;> rcases his with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hhead
  all_goals first | decide | omega

private theorem aligned_eighteen_source_zero (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hsource : (a+r)/10=0)
    (hhead : (a+1)%10+(a+r)%10=18) : a=8 ∧ r=1 := by
  have hrows := aligned_eighteen_scalar a r 1 ha hr (by decide) hhead
  rcases hrows with h8 | h9 | h18
  · exact ⟨h8.1,h8.2.1⟩
  · exact False.elim ((by decide : ¬(1:Nat)=0) h9.2.2)
  · rcases h18 with ⟨rfl,rfl,_⟩
    exact False.elim ((by decide : ¬((18+1)/10=0)) hsource)

private theorem aligned_zero_eighteen_source_one_impossible (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hsource : (a+r)/10=1)
    (hhead : a%10+(a+r)%10=18) : False := by
  have hrows := aligned_eighteen_scalar a r 0 ha hr (by decide)
    (by simpa only [Nat.add_zero] using hhead)
  rcases hrows with h8 | h9 | h18
  · exact False.elim ((by decide : ¬(0:Nat)=1) h8.2.2)
  · rcases h9 with ⟨rfl,rfl,_⟩
    exact (by decide : ¬((9+0)/10=1)) hsource
  · exact False.elim ((by decide : ¬(0:Nat)=1) h18.2.2)

private theorem phase34_eighteen_eighteen_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hhead : (a+1)%10+(18+(a+r)/10)%10=18) : a=18 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead
  all_goals first | decide | omega

theorem phase34_eighteen_low_zero_impossible
    (C T : List Nat) (hC : bounded C)
    (hH : bounded (aligned C 0 1))
    (hCr : exitCarry C.reverse 1=1)
    (hmap : phase34AfterCell 18 (aligned C 0 1)=(18::T)++[10]) :
    False := by
  cases C with
  | nil =>
    have hh : (14:Nat)=18 := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        exitCarry,List.reverse_nil,List.zipWith_nil_left,phase34AfterCell,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    exact (by decide : ¬(14:Nat)=18) hh
  | cons c D =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hD : bounded D := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hrD : exitCarry D.reverse 1≤1 :=
      exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    let a := c%10+(c+exitCarry D.reverse 1)%10
    let G := aligned D (c/10) 1
    have hword : aligned (c::D) 0 1=a::G := by
      simp only [aligned_cons,Nat.add_zero,a,G]
    have ha : a≤18 := hH a (by rw [hword]; exact List.mem_cons_self)
    have hG : bounded G := fun x hx =>
      hH x (by rw [hword]; exact List.mem_cons_of_mem a hx)
    have hrG : exitCarry G.reverse 1≤1 :=
      exit_bound G.reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hcell : (a+1)%10+(18+(a+exitCarry G.reverse 1)/10)%10=18 := by
      simpa only [hword,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceDiv]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have ha18 := phase34_eighteen_eighteen_scalar a (exitCarry G.reverse 1)
      ha hrG hcell
    have hsource : (c+exitCarry D.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    exact aligned_zero_eighteen_source_one_impossible c
      (exitCarry D.reverse 1) hc hrD hsource
      (by simpa only [a] using ha18)

theorem phase34_eleven_eighteen_m11_impossible
    (B M T : List Nat) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=0) (hMword : M=aligned B 1 1)
    (hmap : phase34AfterCell 11 M=(11::18::T)++[10]) : False := by
  cases B with
  | nil =>
    have hh : (7:Nat)=11 := by
      simpa only [hMword,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,exitCarry,List.reverse_nil,List.zipWith_nil_left,
        phase34AfterCell,List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    exact (by decide : ¬(7:Nat)=11) hh
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hrC : exitCarry C.reverse 1≤1 :=
      exit_bound C.reverse 1 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    let a := (b+1)%10+(b+exitCarry C.reverse 1)%10
    let H := aligned C ((b+1)/10) 1
    have hMform : M=a::H := by simpa only [aligned_cons,a,H] using hMword
    have ha : a≤18 := hM a (by rw [hMform]; exact List.mem_cons_self)
    have hH : bounded H := fun x hx =>
      hM x (by rw [hMform]; exact List.mem_cons_of_mem a hx)
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hfirst :
        (a+11/10)%10+(11+(a+exitCarry H.reverse 1)/10)%10=11 := by
      simpa only [hMform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hfirstRows := fifth18_first_eleven_source 11 a
      (exitCarry H.reverse 1) (Or.inr rfl) ha hrH hfirst
    have ha18 : a=18 := by
      rcases hfirstRows.1 with h2 | h18
      · exact False.elim ((by decide : ¬(11:Nat)=2) h2.1)
      · exact h18
    have hsource : (b+exitCarry C.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hBrow := aligned_eighteen_source_zero b (exitCarry C.reverse 1)
      hb hrC hsource (by simpa only [a] using ha18)
    have hHword : H=aligned C 0 1 := by
      simp only [H,hBrow.1,Nat.reduceAdd,Nat.reduceDiv]
    have hcut : phase34AfterCell 18 H=(18::T)++[10] := by
      have hh := hmap
      rw [hMform,fifth18_phase34_cell_cons 11 a H hfirstRows.2] at hh
      have ht := (List.cons.inj hh).2
      simpa only [List.cons_append,ha18] using ht
    exact phase34_eighteen_low_zero_impossible C T hC
      (by simpa only [hHword] using hH) hBrow.2
      (by simpa only [hHword] using hcut)

theorem phase34_eleven_eighteen_selects_two
    (B M T : List Nat) (m : Nat) (hB : bounded B) (hM : bounded M)
    (hMword : M=aligned B 1 1)
    (hrows : (m=2 ∧ exitCarry B.reverse 1=1) ∨
      (m=11 ∧ exitCarry B.reverse 1=0))
    (hmap : phase34AfterCell m M=(11::18::T)++[10]) :
    m=2 ∧ exitCarry B.reverse 1=1 := by
  rcases hrows with h2 | h11
  · exact h2
  · exact False.elim (phase34_eleven_eighteen_m11_impossible B M T
      hB hM h11.2 hMword (by simpa only [h11.1] using hmap))

abbrev FifthEighteenPreimageTrace
    (Q : Nat → List Nat) (D : List Nat) (t : Nat) : Prop :=
  ∃ B M E,
    Q 33=12::9::10::B ∧ Q 34=5::0::2::M ∧
    Q 35=7::5::2::11::18::E ∧
    Q 36=14::10::5::3::18::aligned E 1 1 ∧
    bounded B ∧ bounded M ∧ bounded E ∧ E≠[] ∧
    exitCarry B 1=1 ∧ exitCarry B.reverse 1=1 ∧
    M=aligned B 1 1 ∧ exitCarry (2::M).reverse 1=0 ∧
    exitCarry E 1=1 ∧ exitCarry E.reverse 1=1 ∧
    phase34AfterCell 2 M=(11::18::E)++[10] ∧
    phase18Prefix (Q 36)=(8::6::6::8::12::t::D)++[4]

theorem phase37_fifth_eighteen_preimages
    (Q : Nat → List Nat) (D : List Nat) (t : Nat)
    (hTrace : Phase37FifthEighteenTrace Q D t) :
    Phase37FifthEighteenTrace Q D t ∧ FifthEighteenPreimageTrace Q D t := by
  have hKeep := hTrace
  obtain ⟨K,L,J,a,m,B,M,A,h33,h34,h35,h37,hCommon,
    hKword,hLword,hJword,hB,hMword,hrows,hFifth⟩ := hTrace
  obtain ⟨hKb,hKne,hLb,hJb,hUb,hKr,hKf,hJf,hJr,
    hLdef,hMap34,hUdef,hMap36,hCommonLater⟩ := hCommon
  have hM : bounded M := fun x hx =>
    hLb x (by rw [hLword]; exact List.mem_cons_of_mem m hx)
  obtain ⟨E,hAword,hE,hEne,hEf,hEr,hUword,hCut34,hCut36⟩ := hFifth
  have hSmallRows :
      (m=2 ∧ exitCarry B.reverse 1=1) ∨
        (m=11 ∧ exitCarry B.reverse 1=0) := by
    rcases hrows with h10 | h15
    · exact Or.inl ⟨h10.2.1,h10.2.2.1⟩
    · exact Or.inr ⟨h15.2.1,h15.2.2.1⟩
  have hSelected := phase34_eleven_eighteen_selects_two B M E m
    hB hM hMword hSmallRows hCut34
  have hActualRow :
      a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧
        exitCarry L.reverse 1=0 := by
    rcases hrows with h10 | h15
    · exact h10
    · exact False.elim ((by decide : ¬(2:Nat)=11)
        (hSelected.1.symm.trans h15.2.1))
  have hBf : exitCarry B 1=1 := by
    simpa only [hKword,hActualRow.1,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hLr : exitCarry (2::M).reverse 1=0 := by
    simpa only [hLword,hActualRow.2.1] using hActualRow.2.2.2
  refine ⟨hKeep,B,M,E,?_,?_,?_,hUword,hB,hM,hE,hEne,
    hBf,hSelected.2,hMword,hLr,hEf,hEr,?_,hCut36⟩
  · simpa only [hKword,hActualRow.1] using h33
  · simpa only [hLword,hActualRow.2.1] using h34
  · simpa only [hJword,hAword] using h35
  · simpa only [hSelected.1] using hCut34

theorem returning_phase37_selected_fifth_eighteen_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (D : List Nat) (t : Nat) (ht : t=12 ∨ t=14 ∨ t=16)
    (h37prefix : Q 37=8::6::6::8::12::t::D) :
    ((Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q (t::D)) ∧
      Phase37FifthEighteenTrace Q D t ∧ Phase35FifthEighteenWord Q) ∧
      FifthEighteenPreimageTrace Q D t := by
  have hPrior := returning_phase37_selected_fifth_eighteen Q h D t ht h37prefix
  exact ⟨hPrior,(phase37_fifth_eighteen_preimages Q D t hPrior.2.1).2⟩

#print axioms phase34_eighteen_low_zero_impossible
#print axioms phase34_eleven_eighteen_m11_impossible
#print axioms phase34_eleven_eighteen_selects_two
#print axioms phase37_fifth_eighteen_preimages
#print axioms returning_phase37_selected_fifth_eighteen_preimages

end PhaseThirtyFourFifthEighteenPreimages
end UniformCapLeftTailDynamics
