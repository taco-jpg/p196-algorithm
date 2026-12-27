import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourFourteenSources
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! The u15 target12/16 rows use the same complete phase32 terminal16
and phase34 terminal10 words. The source14 arm is impossible by the
accepted shifted-nine carry invariant. No word-length bound is imposed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoThirtyFourFourteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoThirtyFourTwelveSixteenSources

macro "twelve_sixteen_zip_add_comm" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.zip_add_comm)
macro "twelve_sixteen_nine_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing.0.UniformCapLeftTailDynamics.PhaseThirtyTwoTenFourteenFollowing.nine_source_scalar)
macro "twelve_sixteen_append_sixteen_ne_nil" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing.0.UniformCapLeftTailDynamics.PhaseThirtyTwoTenFourteenFollowing.append_sixteen_ne_nil)

private theorem phase32_three_source_scalar (p a r : Nat)
    (hp : p=4 ∨ p=13) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=3) :
    p=13 ∧ a=9 ∧ r=0 ∧ (a+p/10)/10=1 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hp with rfl | rfl <;>
    rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

/-- A zero reverse inlet turns the full phase32 residual into the
already accepted shifted-nine word after reversal. -/
theorem phase32_nine_one_reverse_word (R : List Nat)
    (hzero : exitCarry R.reverse 0=0) :
    (phase32AfterSecond R 9 1).reverse=
      ShiftedNinePrefix.word R.reverse (8+exitCarry R 1) := by
  have hlen : (digits R 1++[8+exitCarry R 1]).length=
      (9::(digits R.reverse 0).reverse).length := by
    simp [digits_length]
  have hword : phase32AfterSecond R 9 1=
      List.zipWith (·+·) (digits R 1++[8+exitCarry R 1])
        (9::(digits R.reverse 0).reverse) := by
    simp only [phase32AfterSecond,hzero,Nat.add_zero,Nat.reduceMod]
  rw [hword,List.reverse_zipWith hlen]
  simp only [ShiftedNinePrefix.word,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.reverse_reverse,List.nil_append,List.singleton_append]
  exact twelve_sixteen_zip_add_comm _ _

theorem phase32_nine_one_zero_source_reverse_one
    (R C : List Nat) (hR : bounded R) (hC : bounded C)
    (hzero : exitCarry R.reverse 0=0)
    (hmap : phase32AfterSecond R 9 1=C++[16]) :
    exitCarry C.reverse 1=1 := by
  have hword : ShiftedNinePrefix.word R.reverse (8+exitCarry R 1)=
      (C++[16]).reverse :=
    (phase32_nine_one_reverse_word R hzero).symm.trans
      (congrArg List.reverse hmap)
  have hBound : ∀ x∈ShiftedNinePrefix.word R.reverse (8+exitCarry R 1),x≤18 := by
    intro x hx
    have hxrev : x∈(C++[16]).reverse := by
      simpa only [hword] using hx
    rcases List.mem_append.mp (List.mem_reverse.mp hxrev) with hxc | hx16
    · exact hC x hxc
    · have hx : x=16 := List.mem_singleton.mp hx16
      subst x
      decide
  have hExit := ShiftedNinePrefix.source_zero_target_one
    R.reverse (8+exitCarry R 1)
    (fun x hx => hR x (List.mem_reverse.mp hx)) hzero hBound
  rw [hword] at hExit
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    using hExit

theorem phase32_ten_fourteen_nine_three_cut_sources
    (L C : List Nat) (u i : Nat) (hL : bounded L)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::9::3::C)++[16]) :
    ∃ R, bounded R ∧ exitCarry R.reverse 0=0 ∧
      phase32AfterSecond R 9 1=C++[16] := by
  obtain ⟨a0,p,S,hLword,hS,ha0,hp,hFirst,hCut⟩ :=
    phase32_ten_fourteen_cut_sources L (9::3::C) u i hL hui hmap
  cases S with
  | nil =>
    have hbad : ([] : List Nat)=(3::C)++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut
    exact False.elim (twelve_sixteen_append_sixteen_ne_nil (3::C) hbad.symm)
  | cons b S =>
    have hb : b≤18 := hS b List.mem_cons_self
    have hSbound : bounded S := fun x hx => hS x (List.mem_cons_of_mem b hx)
    have hrS : exitCarry S.reverse 0≤1 :=
      exit_bound S.reverse 0 (by decide)
        (fun x hx => hSbound x (List.mem_reverse.mp hx))
    have hhead9 : (b+p/10)%10+(p+(b+exitCarry S.reverse 0)/10)%10=9 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hCut
    have hNine := twelve_sixteen_nine_source p b (exitCarry S.reverse 0)
      hp hb hrS hhead9
    have hNext : phase32AfterSecond S b (b/10)=(3::C)++[16] := by
      have hh := hCut
      rw [phase32_after_second_cons] at hh
      simpa only [List.cons_append,hNine.2] using (List.cons.inj hh).2
    cases S with
    | nil =>
      have hbad : ([] : List Nat)=C++[16] := by
        simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hNext
      exact False.elim (twelve_sixteen_append_sixteen_ne_nil C hbad.symm)
    | cons a R =>
      have ha : a≤18 := hSbound a List.mem_cons_self
      have hR : bounded R := fun x hx => hSbound x (List.mem_cons_of_mem a hx)
      have hrR : exitCarry R.reverse 0≤1 :=
        exit_bound R.reverse 0 (by decide)
          (fun x hx => hR x (List.mem_reverse.mp hx))
      have hhead3 : (a+b/10)%10+(b+(a+exitCarry R.reverse 0)/10)%10=3 := by
        simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
          using congrArg (fun W : List Nat => W.headD 0) hNext
      have hChosen := phase32_three_source_scalar b a (exitCarry R.reverse 0)
        hNine.1 ha hrR hhead3
      have hFinal : phase32AfterSecond R 9 1=C++[16] := by
        have hh := hNext
        rw [phase32_after_second_cons] at hh
        have hTail : phase32AfterSecond R a ((a+b/10)/10)=C++[16] := by
          simpa only [List.cons_append] using (List.cons.inj hh).2
        rw [hChosen.2.2.2,hChosen.2.1] at hTail
        exact hTail
      exact ⟨R,hR,hChosen.2.2.1,hFinal⟩

theorem phase32_ten_fourteen_nine_three_reverse_one
    (L C : List Nat) (u i : Nat) (hL : bounded L) (hC : bounded C)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::9::3::C)++[16]) :
    exitCarry C.reverse 1=1 := by
  obtain ⟨R,hR,hRzero,hCut⟩ :=
    phase32_ten_fourteen_nine_three_cut_sources L C u i hL hui hmap
  exact phase32_nine_one_zero_source_reverse_one R C hR hC hRzero hCut

private theorem twelve_sixteen_source14_scalar (b c r z t : Nat)
    (hb : b=4 ∨ b=9) (hc : c≤18) (hr : r≤1)
    (hzero : (c+r)/10=0)
    (hz : z=(c+(b+1)/10)%10+(c+r)%10)
    (ht : t=12 ∨ t=16) (htz : t=z+9)
    (hlower4 : b=4 → 9≤c) (hlower9 : b=9 → 3≤c) :
    b=9 ∧ c=3 ∧ r=0 ∧ z=7 ∧ t=16 := by
  rcases hb with hb4 | hb9
  · have hc9 := hlower4 hb4
    have hcEq : c=9 := by omega
    have hr0 : r=0 := by omega
    have hz18 : z=18 := by
      simpa only [hb4,hcEq,hr0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hz
    rcases ht with ht12 | ht16 <;> omega
  · have hc3 := hlower9 hb9
    have hcr : c+r<10 := by omega
    have hcLe : c≤9 := by omega
    have hcNe : c≠9 := by
      intro hc9
      have hr0 : r=0 := by omega
      have hz9 : z=9 := by
        simpa only [hb9,hc9,hr0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hz
      rcases ht with ht12 | ht16 <;> omega
    have hci : c+1<10 := by omega
    have hzEq : z=(c+1)+(c+r) := by
      simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv,
        Nat.mod_eq_of_lt hci,Nat.mod_eq_of_lt hcr] using hz
    rcases ht with ht12 | ht16
    · omega
    · have hcEq : c=3 := by omega
      have hr0 : r=0 := by omega
      exact ⟨hb9,hcEq,hr0,(by omega),ht16⟩

theorem phase32_phase34_twelve_sixteen_source14_impossible
    (B M T L : List Nat) (u i : Nat)
    (hB : bounded B) (hM : bounded M) (hL : bounded L)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 1 1)
    (h34 : phase34AfterCell 2 M=(11::18::T)++[10])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (h32 : phase32AfterSecond L u i=(10::B)++[16])
    (hThead : T.headD 0=12 ∨ T.headD 0=16)
    (hBhead : B.headD 0=14) : False := by
  cases T with
  | nil =>
    rcases hThead with h12 | h16
    · exact False.elim ((by decide : ¬(0:Nat)=12) h12)
    · exact False.elim ((by decide : ¬(0:Nat)=16) h16)
  | cons t S =>
    have htset : t=12 ∨ t=16 := by
      simpa only [List.headD_cons] using hThead
    obtain ⟨a,b,p,V,H,hBword,hMform,hV,hH,hHword,hRows,hCut⟩ :=
      phase34_eleven_eighteen_aligned_prefix_sources B M (t::S)
        hB hM hBr hMword h34
    have ha14 : a=14 := by
      simpa only [hBword,List.headD_cons] using hBhead
    have hSelected : (b=4 ∨ b=9) ∧ p=9 ∧
        exitCarry V.reverse 1=0 ∧ exitCarry H.reverse 1=0 := by
      rcases hRows with h4 | h9 | h18
      · exact ⟨Or.inl h4.2.1,h4.2.2.1,h4.2.2.2.1,h4.2.2.2.2⟩
      · exact ⟨Or.inr h9.2.1,h9.2.2.1,h9.2.2.2.1,h9.2.2.2.2⟩
      · exact False.elim
          ((by decide : ¬(14:Nat)=18) (ha14.symm.trans h18.1))
    have hB14 : B=14::b::V := by simpa only [ha14] using hBword
    have hCut2 : phase34AfterCell 9 H=(t::S)++[10] := by
      simpa only [hSelected.2.1] using hCut
    cases V with
    | nil =>
      have hHnil : H=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hHword
      have hbad : ([] : List Nat)=S++[10] := by
        simpa only [hHnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut2
      exact False.elim (thirtyfour_append_ten_ne_nil S hbad.symm)
    | cons c C =>
      have hc : c≤18 := hV c List.mem_cons_self
      have hC : bounded C := fun x hx => hV x (List.mem_cons_of_mem c hx)
      have hrC : exitCarry C.reverse 1≤1 :=
        exit_bound C.reverse 1 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      let z := (c+(b+1)/10)%10+(c+exitCarry C.reverse 1)%10
      let X := aligned C ((c+(b+1)/10)/10) 1
      have hHform : H=z::X := by
        simpa only [aligned_cons,z,X] using hHword
      have hZport : (z+exitCarry X.reverse 1)/10=0 := by
        simpa only [hHform,List.reverse_cons,exit_append,exitCarry] using hSelected.2.2.2
      have hz9 : z≤9 :=
        thirtyfour_zero_head z (exitCarry X.reverse 1) hZport
      have htz : t=z+9 := by
        have hm : z%10=z := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hz9)
        simpa only [hHform,phase34AfterCell,digits,List.reverse_cons,
          exit_append,exitCarry,hZport,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod,hm,
          List.cons_append,List.zipWith_cons_cons,List.headD_cons] using
          (congrArg (fun W : List Nat => W.headD 0) hCut2).symm
      have hCport : (c+exitCarry C.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hSelected.2.2.1
      have hLower4 : b=4 → 9≤c := by
        intro hb4
        have hh := phase32_ten_fourteen_four_following_lower L (c::C) u i
          hL (by intro hn; cases hn) hui
          (by simpa only [hB14,hb4] using h32)
        simpa only [List.headD_cons] using hh
      have hLower9 : b=9 → 3≤c := by
        intro hb9
        have hh := phase32_ten_fourteen_nine_following_lower L (c::C) u i
          hL (by intro hn; cases hn) hui
          (by simpa only [hB14,hb9] using h32)
        simpa only [List.headD_cons] using hh
      have hChosen := twelve_sixteen_source14_scalar b c
        (exitCarry C.reverse 1) z t hSelected.1 hc hrC hCport rfl
        htset htz hLower4 hLower9
      have hBfinal : B=14::9::3::C := by
        simpa only [hChosen.1,hChosen.2.1] using hB14
      have hReverseOne := phase32_ten_fourteen_nine_three_reverse_one
        L C u i hL hC hui (by simpa only [hBfinal] using h32)
      exact Nat.zero_ne_one (hChosen.2.2.1.symm.trans hReverseOne)

abbrev TwelveSixteenEighteenRows (c r z e : Nat) : Prop :=
  (c=11 ∧ r=0 ∧ z=3 ∧ e=12) ∨
  (c=15 ∧ r=1 ∧ z=12 ∧ e=12) ∨
  (c=13 ∧ r=0 ∧ z=7 ∧ e=16) ∨
  (c=17 ∧ r=1 ∧ z=16 ∧ e=16)

private theorem eighteen_twelve_sixteen_scalar (c r x z e : Nat)
    (hc : c≤18) (hr : r≤1) (hx : x≤1)
    (hcarry : (c+r)/10=1)
    (hz : z=(c+1)%10+(c+r)%10)
    (he : e=12 ∨ e=16)
    (hhead : e=(z+1)%10+(18+(z+x)/10)%10) :
    TwelveSixteenEighteenRows c r z e ∧ (c+1)/10=1 ∧
      (z+1)/10=z/10 := by
  subst z
  subst e
  have hcs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨
      c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨
      c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hxs : x=0 ∨ x=1 := by omega
  rcases hrs with rfl | rfl <;>
    rcases hxs with rfl | rfl <;>
    rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [TwelveSixteenEighteenRows,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hcarry he ⊢
  all_goals first | decide | omega

def TwelveSixteenEighteenSources (B M T L : List Nat) (u i : Nat) : Prop :=
  ∃ (c z e : Nat) (C X S : List Nat),
    B=18::18::c::C ∧ M=18::18::z::X ∧ T=e::S ∧
    bounded C ∧ bounded X ∧
    TwelveSixteenEighteenRows c (exitCarry C.reverse 1) z e ∧
    exitCarry C 1=1 ∧ X=aligned C 1 1 ∧
    (z+1)/10=z/10 ∧
    phase34AfterCell z X=S++[10] ∧
    phase34AfterCell 2 M=(11::18::T)++[10] ∧
    phase32AfterSecond L u i=(10::B)++[16]

theorem phase32_phase34_twelve_sixteen_eighteen_sources
    (B M T L : List Nat) (u i : Nat)
    (hB : bounded B) (hM : bounded M) (hL : bounded L)
    (hBf : exitCarry B 1=1) (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 1 1)
    (h34 : phase34AfterCell 2 M=(11::18::T)++[10])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (h32 : phase32AfterSecond L u i=(10::B)++[16])
    (hThead : T.headD 0=12 ∨ T.headD 0=16) :
    TwelveSixteenEighteenSources B M T L u i := by
  cases T with
  | nil =>
    rcases hThead with h12 | h16
    · exact False.elim ((by decide : ¬(0:Nat)=12) h12)
    · exact False.elim ((by decide : ¬(0:Nat)=16) h16)
  | cons e S =>
    have heSet : e=12 ∨ e=16 := by
      simpa only [List.headD_cons] using hThead
    obtain ⟨a,b,p,V,H,hBword,hMform,hV,hH,hHword,hRows,hCut⟩ :=
      phase34_eleven_eighteen_aligned_prefix_sources B M (e::S)
        hB hM hBr hMword h34
    have hSelected : a=18 ∧ b=18 ∧ p=18 ∧ exitCarry V.reverse 1=1 := by
      rcases hRows with h4 | h9 | h18
      · exact False.elim
          (phase32_phase34_twelve_sixteen_source14_impossible B M (e::S) L u i
            hB hM hL hBr hMword h34 hui h32 hThead
            (by simpa only [hBword,List.headD_cons] using h4.1))
      · exact False.elim
          (phase32_phase34_twelve_sixteen_source14_impossible B M (e::S) L u i
            hB hM hL hBr hMword h34 hui h32 hThead
            (by simpa only [hBword,List.headD_cons] using h9.1))
      · exact h18
    have hB18 : B=18::18::V := by
      simpa only [hSelected.1,hSelected.2.1] using hBword
    have hM18 : M=18::18::H := by
      simpa only [hSelected.2.2.1] using hMform
    have hCut2 : phase34AfterCell 18 H=(e::S)++[10] := by
      simpa only [hSelected.2.2.1] using hCut
    cases V with
    | nil =>
      have hHnil : H=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hHword
      have hbad : ([] : List Nat)=S++[10] := by
        simpa only [hHnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut2
      exact False.elim (thirtyfour_append_ten_ne_nil S hbad.symm)
    | cons c C =>
      have hc : c≤18 := hV c List.mem_cons_self
      have hC : bounded C := fun x hx => hV x (List.mem_cons_of_mem c hx)
      have hrC : exitCarry C.reverse 1≤1 :=
        exit_bound C.reverse 1 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      let z := (c+1)%10+(c+exitCarry C.reverse 1)%10
      let X := aligned C ((c+1)/10) 1
      have hHform : H=z::X := by
        simpa only [hSelected.2.1,Nat.reduceAdd,Nat.reduceDiv,aligned_cons,z,X]
          using hHword
      have hX : bounded X := fun x hx => hH x
        (by rw [hHform]; exact List.mem_cons_of_mem z hx)
      have hrX : exitCarry X.reverse 1≤1 :=
        exit_bound X.reverse 1 (by decide)
          (fun x hx => hX x (List.mem_reverse.mp hx))
      have hCport : (c+exitCarry C.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hSelected.2.2.2
      have hhead : e=(z+1)%10+(18+(z+exitCarry X.reverse 1)/10)%10 := by
        simpa only [hHform,phase34AfterCell,digits,List.reverse_cons,
          exit_append,exitCarry,Nat.reduceDiv,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using
          (congrArg (fun W : List Nat => W.headD 0) hCut2).symm
      have hChosen := eighteen_twelve_sixteen_scalar c
        (exitCarry C.reverse 1) (exitCarry X.reverse 1) z e
        hc hrC hrX hCport rfl heSet hhead
      have hBfinal : B=18::18::c::C := hB18
      have hMfinal : M=18::18::z::X := by simpa only [hHform] using hM18
      have hCf : exitCarry C 1=1 := by
        simpa only [hBfinal,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hChosen.2.1]
          using hBf
      have hXword : X=aligned C 1 1 := by
        simp only [X,hChosen.2.1]
      have hFinalCut : phase34AfterCell z X=S++[10] := by
        have hh := hCut2
        rw [hHform,fifth18_phase34_cell_cons 18 z X
          (by simpa only [Nat.reduceDiv] using hChosen.2.2)] at hh
        simpa only [List.cons_append] using (List.cons.inj hh).2
      exact ⟨c,z,e,C,X,S,hBfinal,hMfinal,rfl,hC,hX,hChosen.1,hCf,hXword,
        hChosen.2.2,hFinalCut,h34,h32⟩

#print axioms phase32_nine_one_reverse_word
#print axioms phase32_nine_one_zero_source_reverse_one
#print axioms phase32_ten_fourteen_nine_three_cut_sources
#print axioms phase32_ten_fourteen_nine_three_reverse_one
#print axioms phase32_phase34_twelve_sixteen_source14_impossible
#print axioms phase32_phase34_twelve_sixteen_eighteen_sources

end PhaseThirtyTwoThirtyFourTwelveSixteenSources
end UniformCapLeftTailDynamics
