import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing

/-! Join the identical phase32 terminal16 output to the phase34 terminal10
source. The actual source14 arm is refined without choosing new suffixes. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseThirtyTwoTenFourteenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoThirtyFourFourteenSources

macro "thirtyfour_selected_aligned_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.selected_fifth_source)
macro "thirtyfour_append_ten_ne_nil" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.append_ten_ne_nil)

macro "thirtyfour_zero_head" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.zero_quotient_head_le_nine)

macro "thirtyfour_eighteen_next_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages.0.UniformCapLeftTailDynamics.PhaseThirtyFourFifthEighteenPreimages.phase34_eighteen_eighteen_scalar)

private theorem nine_reverse_zero_port (r : Nat) (h : (9+r)/10=0) :
    r=0 := by omega

private theorem aligned_nine_zero_source (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=0)
    (hhead : (a+1)%10+(a+r)%10=9) :
    (a=4 ∨ a=9) ∧ r=0 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hhead ⊢
  all_goals first | decide | omega

private theorem same_source_lower_selection (b c r z t : Nat)
    (hb : b=4 ∨ b=9) (hc : c≤18) (hr : r≤1)
    (hzero : (c+r)/10=0)
    (hz : z=(c+(b+1)/10)%10+(c+r)%10)
    (ht : t=13 ∨ t=17) (htz : t=z+9)
    (hlower4 : b=4 → 9≤c) (hlower9 : b=9 → 3≤c) :
    b=9 ∧ c=3 ∧ r=1 ∧ z=8 ∧ t=17 := by
  have hcs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨
      c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨
      c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases ht with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hrs with rfl | rfl <;> rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hzero hz
  all_goals subst z
  all_goals first | decide | omega

/-- The actual first aligned coefficient is selected by the full11 cut.
Both possible source words and their correlated reflected ports survive. -/
theorem phase34_eleven_aligned_opening_sources
    (B M T : List Nat) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 1 1)
    (hmap : phase34AfterCell 2 M=(11::18::T)++[10]) :
    ∃ a v S G,
      B=a::S ∧ bounded S ∧ bounded G ∧ G=aligned S 1 1 ∧ M=v::G ∧
      ((a=14 ∧ exitCarry S.reverse 1=0 ∧ v=9 ∧
          exitCarry G.reverse 1=0) ∨
       (a=18 ∧ exitCarry S.reverse 1=1 ∧ v=18)) ∧
      phase34AfterCell v G=(18::T)++[10] := by
  cases B with
  | nil =>
    have hMnil : M=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hMword
    have hbad : ([] : List Nat)=(18::T)++[10] := by
      simpa only [hMnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (thirtyfour_append_ten_ne_nil (18::T) hbad.symm)
  | cons a S =>
    have ha : a≤18 := hB a List.mem_cons_self
    have hS : bounded S := fun x hx => hB x (List.mem_cons_of_mem a hx)
    have hrS : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    let v := (a+1)%10+(a+exitCarry S.reverse 1)%10
    let G := aligned S ((a+1)/10) 1
    have hMform : M=v::G := by
      simpa only [aligned_cons,v,G] using hMword
    have hv : v≤18 := hM v (by rw [hMform]; exact List.mem_cons_self)
    have hG : bounded G := fun x hx => hM x
      (by rw [hMform]; exact List.mem_cons_of_mem v hx)
    have hrG : exitCarry G.reverse 1≤1 :=
      exit_bound G.reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hcell :
        (v+2/10)%10+(2+(v+exitCarry G.reverse 1)/10)%10=11 := by
      simpa only [hMform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hmap
    have hfirst := fifth18_first_eleven_source 2 v (exitCarry G.reverse 1)
      (Or.inl rfl) hv hrG hcell
    have hvset : v=9 ∨ v=18 :=
      hfirst.1.elim (fun hh => Or.inl hh.2.1) Or.inr
    have hsource : (a+exitCarry S.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hselected := thirtyfour_selected_aligned_source a
      (exitCarry S.reverse 1) v ha hrS hsource hvset rfl
    have hinlet : (a+1)/10=1 := by
      rcases hselected with hh | hh
      · simpa only [hh.1] using (show ((14:Nat)+1)/10=1 by decide)
      · simpa only [hh.1] using (show ((18:Nat)+1)/10=1 by decide)
    have hGword : G=aligned S 1 1 := by
      dsimp only [G]
      rw [hinlet]
    have hrows :
        (a=14 ∧ exitCarry S.reverse 1=0 ∧ v=9 ∧
          exitCarry G.reverse 1=0) ∨
        (a=18 ∧ exitCarry S.reverse 1=1 ∧ v=18) := by
      rcases hselected with h14 | h18
      · have hGr : exitCarry G.reverse 1=0 := by
          rcases hfirst.1 with h9 | hv18
          · exact h9.2.2
          · exact False.elim
              ((by decide : ¬(9:Nat)=18) (h14.2.2.symm.trans hv18))
        exact Or.inl ⟨h14.1,h14.2.1,h14.2.2,hGr⟩
      · exact Or.inr h18
    have hcut : phase34AfterCell v G=(18::T)++[10] := by
      have hh := hmap
      rw [hMform,fifth18_phase34_cell_cons 2 v G hfirst.2] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    exact ⟨a,v,S,G,rfl,hS,hG,hGword,hMform,hrows,hcut⟩


/-- The same two complete output cells retain every actual source port. -/
theorem phase34_eleven_eighteen_aligned_prefix_sources
    (B M T : List Nat) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 1 1)
    (hmap : phase34AfterCell 2 M=(11::18::T)++[10]) :
    ∃ a b p V H,
      B=a::b::V ∧ M=p::p::H ∧ bounded V ∧ bounded H ∧
      H=aligned V ((b+1)/10) 1 ∧
      ((a=14 ∧ b=4 ∧ p=9 ∧ exitCarry V.reverse 1=0 ∧
          exitCarry H.reverse 1=0) ∨
       (a=14 ∧ b=9 ∧ p=9 ∧ exitCarry V.reverse 1=0 ∧
          exitCarry H.reverse 1=0) ∨
       (a=18 ∧ b=18 ∧ p=18 ∧ exitCarry V.reverse 1=1)) ∧
      phase34AfterCell p H=T++[10] := by
  obtain ⟨a,p,S,G,hBword,hS,hG,hGword,hMform,hFirst,hCut⟩ :=
    phase34_eleven_aligned_opening_sources B M T hB hM hBr hMword hmap
  cases S with
  | nil =>
    have hGnil : G=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hGword
    have hbad : ([] : List Nat)=T++[10] := by
      simpa only [hGnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut
    exact False.elim (thirtyfour_append_ten_ne_nil T hbad.symm)
  | cons b V =>
    have hb : b≤18 := hS b List.mem_cons_self
    have hV : bounded V := fun x hx => hS x (List.mem_cons_of_mem b hx)
    have hrV : exitCarry V.reverse 1≤1 :=
      exit_bound V.reverse 1 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
    let z := (b+1)%10+(b+exitCarry V.reverse 1)%10
    let H := aligned V ((b+1)/10) 1
    have hGform : G=z::H := by
      simpa only [aligned_cons,z,H] using hGword
    have hz : z≤18 := hG z (by rw [hGform]; exact List.mem_cons_self)
    have hH : bounded H := fun x hx => hG x
      (by rw [hGform]; exact List.mem_cons_of_mem z hx)
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hcell : (z+p/10)%10+(p+(z+exitCarry H.reverse 1)/10)%10=18 := by
      simpa only [hGform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hCut
    have hNext : z=p ∧ (p=9 ∨ p=18) ∧
        ((a=14 ∧ b=4 ∧ p=9 ∧ exitCarry V.reverse 1=0 ∧
          exitCarry H.reverse 1=0) ∨
         (a=14 ∧ b=9 ∧ p=9 ∧ exitCarry V.reverse 1=0 ∧
          exitCarry H.reverse 1=0) ∨
         (a=18 ∧ b=18 ∧ p=18 ∧ exitCarry V.reverse 1=1)) := by
      rcases hFirst with h14 | h18
      · have hport : (z+exitCarry H.reverse 1)/10=0 := by
          simpa only [hGform,List.reverse_cons,exit_append,exitCarry] using h14.2.2.2
        have hhead18 : z%10+9=18 := by
          simpa only [h14.2.2.1,hport,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod]
            using hcell
        have hz9 : z=9 := thirtytwo_nine_source z (exitCarry H.reverse 1)
          18 hport hhead18
        have hHr : exitCarry H.reverse 1=0 :=
          nine_reverse_zero_port (exitCarry H.reverse 1)
            (by simpa only [hz9] using hport)
        have hsource : (b+exitCarry V.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using h14.2.1
        have hrow := aligned_nine_zero_source b (exitCarry V.reverse 1)
          hb hrV hsource (by simpa only [z] using hz9)
        refine ⟨hz9.trans h14.2.2.1.symm,Or.inl h14.2.2.1,?_⟩
        rcases hrow.1 with hb4 | hb9
        · exact Or.inl ⟨h14.1,hb4,h14.2.2.1,hrow.2,hHr⟩
        · exact Or.inr (Or.inl ⟨h14.1,hb9,h14.2.2.1,hrow.2,hHr⟩)
      · have hz18 : z=18 := thirtyfour_eighteen_next_source z
          (exitCarry H.reverse 1) hz hrH
          (by simpa only [h18.2.2,Nat.reduceDiv] using hcell)
        have hsource : (b+exitCarry V.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using h18.2.1
        have hrow := thirtyfour_selected_aligned_source b
          (exitCarry V.reverse 1) z hb hrV hsource (Or.inr hz18) rfl
        rcases hrow with hbad | hgood
        · exact False.elim
            ((by decide : ¬(9:Nat)=18) (hbad.2.2.symm.trans hz18))
        · exact ⟨hz18.trans h18.2.2.symm,Or.inr h18.2.2,
            Or.inr (Or.inr ⟨h18.1,hgood.1,h18.2.2,hgood.2.1⟩)⟩
    have hMfull : M=p::p::H := by simpa only [hGform,hNext.1] using hMform
    have hquot : (z+p/10)/10=z/10 := by
      rw [hNext.1]
      rcases hNext.2.1 with rfl | rfl <;> decide
    have hFinal : phase34AfterCell p H=T++[10] := by
      have hh := hCut
      rw [hGform,fifth18_phase34_cell_cons p z H hquot] at hh
      simpa only [List.cons_append,hNext.1] using (List.cons.inj hh).2
    exact ⟨a,b,p,V,H,hBword,hMfull,hV,hH,rfl,hNext.2.2,hFinal⟩

abbrev FourteenJoinedSources (B M T L : List Nat) (u i : Nat) : Prop :=
  ∃ C X R,
    B=14::9::3::C ∧ M=9::9::8::X ∧ T=17::R ∧
    bounded C ∧ C≠[] ∧ bounded X ∧ X≠[] ∧
    exitCarry C.reverse 1=1 ∧ exitCarry C 0=1 ∧
    X=aligned C 0 1 ∧
    phase34AfterCell 8 X=R++[10] ∧
    phase34AfterCell 2 M=(11::18::T)++[10] ∧
    phase32AfterSecond L u i=(10::B)++[16]

/-- The SAME source14 arm is selected by both complete terminal cuts.
The bound on the phase32 output is applied to the very same V used by
the phase34 alignment, before any head equality is projected. -/
theorem phase32_phase34_fourteen_sources
    (B M T L : List Nat) (u i : Nat)
    (hB : bounded B) (hM : bounded M) (hL : bounded L)
    (hBf : exitCarry B 1=1) (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 1 1)
    (h34 : phase34AfterCell 2 M=(11::18::T)++[10])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (h32 : phase32AfterSecond L u i=(10::B)++[16])
    (hThead : T.headD 0=13 ∨ T.headD 0=17)
    (hBhead : B.headD 0=14) :
    FourteenJoinedSources B M T L u i := by
  cases T with
  | nil =>
    rcases hThead with h13 | h17
    · exact False.elim ((by decide : ¬(0:Nat)=13) h13)
    · exact False.elim ((by decide : ¬(0:Nat)=17) h17)
  | cons t R =>
    have htset : t=13 ∨ t=17 := by
      simpa only [List.headD_cons] using hThead
    obtain ⟨a,b,p,V,H,hBword,hMform,hV,hH,hHword,hRows,hCut⟩ :=
      phase34_eleven_eighteen_aligned_prefix_sources B M (t::R)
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
    have hM9 : M=9::9::H := by simpa only [hSelected.2.1] using hMform
    have hCut2 : phase34AfterCell 9 H=(t::R)++[10] := by
      simpa only [hSelected.2.1] using hCut
    cases V with
    | nil =>
      have hHnil : H=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hHword
      have hbad : ([] : List Nat)=R++[10] := by
        simpa only [hHnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hCut2
      exact False.elim (thirtyfour_append_ten_ne_nil R hbad.symm)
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
      have hX : bounded X := fun x hx => hH x
        (by rw [hHform]; exact List.mem_cons_of_mem z hx)
      have hZport : (z+exitCarry X.reverse 1)/10=0 := by
        simpa only [hHform,List.reverse_cons,exit_append,exitCarry] using hSelected.2.2.2
      have hz9 : z≤9 :=
        thirtyfour_zero_head z (exitCarry X.reverse 1) hZport
      have htz : t=z+9 := by
        have hm : z%10=z := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hz9)
        simpa only [hHform,phase34AfterCell,digits,List.reverse_cons,
          exit_append,exitCarry,hZport,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod,hm,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using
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
      have hChosen := same_source_lower_selection b c
        (exitCarry C.reverse 1) z t hSelected.1 hc hrC hCport rfl
        htset htz hLower4 hLower9
      have hBfinal : B=14::9::3::C := by
        simpa only [hChosen.1,hChosen.2.1] using hB14
      have hMfinal : M=9::9::8::X := by
        simpa only [hHform,hChosen.2.2.2.1] using hM9
      have hXword : X=aligned C 0 1 := by
        simp only [X,hChosen.1,hChosen.2.1,Nat.reduceAdd,Nat.reduceDiv]
      have hCf : exitCarry C 0=1 := by
        simpa only [hBfinal,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBf
      have hCne : C≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hCf
        exact Nat.zero_ne_one hbad
      have hXne : X≠[] := by
        intro hn
        have hbad := hXword.symm.trans hn
        cases C with
        | nil => exact hCne rfl
        | cons c0 C0 =>
          rw [aligned_cons] at hbad
          cases hbad
      have hLastCut : phase34AfterCell 8 X=R++[10] := by
        have hh := hCut2
        rw [hHform,fifth18_phase34_cell_cons 9 z X
          (by simp only [Nat.reduceDiv,Nat.add_zero])] at hh
        simpa only [List.cons_append,hChosen.2.2.2.1] using (List.cons.inj hh).2
      exact ⟨C,X,R,hBfinal,hMfinal,
        (by simpa only [hChosen.2.2.2.2]),
        hC,hCne,hX,hXne,hChosen.2.2.1,hCf,hXword,hLastCut,h34,h32⟩

#print axioms phase34_eleven_aligned_opening_sources
#print axioms phase34_eleven_eighteen_aligned_prefix_sources
#print axioms phase32_phase34_fourteen_sources

end PhaseThirtyTwoThirtyFourFourteenSources
end UniformCapLeftTailDynamics
