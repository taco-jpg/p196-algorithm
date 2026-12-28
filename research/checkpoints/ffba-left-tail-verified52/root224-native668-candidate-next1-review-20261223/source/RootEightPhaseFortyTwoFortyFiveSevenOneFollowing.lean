import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFortyTwoSevenOneFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenLaterSources
import Init.Data.List.Nat.TakeDrop

/-! The SAME next1 ten arm through the complete phase42 terminal4 and
phase44 terminal16 maps. The phase45 sixth cell is at most4, with the
two reflected exits retained as exits of the actual named suffixes.
The whole previous trace remains the first return. The physical late
adapter also preserves the complete accepted SevenContinuationTrace.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseFortyFortyTwoSevenOneFollowing
open PhaseFortyOneFortyFiveComplete
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyTwoFortyFiveSevenOneFollowing

def sevenOnePhase42Residual (H : List Nat) (r : Nat) : List Nat :=
  paddedScan H 1 0 (7+r+exitCarry H.reverse 0) 2

def sevenOnePhase44Residual (E : List Nat) : List Nat :=
  paddedScan E 1 0 (exitCarry E.reverse 0) 8

/-- A nonempty complete residual puts the entire prefix before the
terminal cell. The suffix may otherwise have arbitrary length. -/
private theorem terminal_prefix_cut
    (P F A : List Nat) (t : Nat) (hF : 1≤F.length)
    (hMap : P++F=A++[t]) :
    ∃ R : List Nat, A=P++R ∧ F=R++[t] := by
  have hlen : P.length≤A.length := by
    have he := congrArg List.length hMap
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have htakeP : (P++F).take P.length=P := by
    simpa only [Nat.add_zero,List.take_zero,List.append_nil] using
      (List.take_append (l₁:=P) (l₂:=F) 0)
  have htakeA : (A++[t]).take P.length=A.take P.length :=
    List.take_append_of_le_length hlen
  have htake : P=A.take P.length :=
    htakeP.symm.trans ((congrArg (fun X : List Nat => X.take P.length) hMap).trans htakeA)
  have hdropP : (P++F).drop P.length=F := by
    simpa only [Nat.add_zero,List.drop_zero] using
      (List.drop_append (l₁:=P) (l₂:=F) 0)
  have hdropA : (A++[t]).drop P.length=A.drop P.length++[t] :=
    List.drop_append_of_le_length hlen
  refine ⟨A.drop P.length,?_,?_⟩
  · exact (List.take_append_drop P.length A).symm.trans
      (congrArg (fun X : List Nat => X++A.drop P.length) htake.symm)
  · exact hdropP.symm.trans
      ((congrArg (fun X : List Nat => X.drop P.length) hMap).trans hdropA)

/-- The complete phase42 factor retains its actual reflected exit. -/
theorem phase42_seven_one_six_factor
    (H : List Nat) (r : Nat) (hH : bounded H) (hr : r≤1) :
    phase42Prefix (1::15::12::17::6::(17+r)::H)=
      6::7::9::11::14::(14+r)::sevenOnePhase42Residual H r := by
  have hs : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  change paddedScan (1::15::12::17::6::(17+r)::H) 0 0
      (5+exitCarry (1::15::12::17::6::(17+r)::H).reverse 0) 2 =
    6::7::9::11::14::(14+r)::
      paddedScan H 1 0 (7+r+exitCarry H.reverse 0) 2
  have hrCases : r=0 ∨ r=1 := by omega
  have hsCases : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hrCases with rfl | rfl
  all_goals
    rcases hsCases with hS | hS
    all_goals
      simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hS,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- The second reflected exit is the exit of the SAME phase43 suffix. -/
theorem phase43_seven_one_six_aligned
    (R : List Nat) (r : Nat) (hR : bounded R) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned
        (6::7::9::11::14::(14+r)::R) 0 0 =
      12::15::9::3::10::(9+2*r+exitCarry R.reverse 0)::
        N152CarrySeparation.NeutralRunInverse.aligned R 1 0 := by
  have hq : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  change N152CarrySeparation.NeutralRunInverse.aligned
      ([6,7,9,11,14,14+r]++R) 0 0=_
  rw [N152CarrySeparation.NeutralRunInverse.aligned_append]
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : exitCarry R.reverse 0=0 ∨ exitCarry R.reverse 0=1 := by omega
  rcases hrCases with rfl | rfl
  all_goals
    rcases hqCases with hQ | hQ
    all_goals
      rw [hQ]
      rfl

/-- The phase44 terminal16 equation keeps this complete residual. -/
theorem phase44_seven_one_five_factor
    (E : List Nat) (hE : bounded E) :
    phase44Prefix (12::15::9::3::10::E)=
      8::9::5::13::4::sevenOnePhase44Residual E := by
  have hs : exitCarry E.reverse 0≤1 :=
    exit_bound E.reverse 0 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
  change paddedScan (12::15::9::3::10::E) 1 0
      (4+exitCarry (12::15::9::3::10::E).reverse 0) 8 =
    8::9::5::13::4::paddedScan E 1 0 (exitCarry E.reverse 0) 8
  have hsCases : exitCarry E.reverse 0=0 ∨ exitCarry E.reverse 0=1 := by omega
  rcases hsCases with hS | hS
  all_goals
    simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hS,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

abbrev SevenOneFollowingCellRows (r q z w : Nat) : Prop :=
  (r=0 ∧ q=0 ∧ w=z) ∨
  (r=0 ∧ q=1 ∧ w=2) ∨
  (r=1 ∧ q=0 ∧ w=3) ∨
  (r=1 ∧ q=1 ∧ w=4)

/-- Only three established carry bits are split. No word length or
independent suffix value is assumed. -/
theorem phase44_seven_one_small_following_cell
    (r q z w : Nat) (hr : r≤1) (hq : q≤1) (hz : z≤1)
    (hw : w=(9+2*r+q+1)%10+(9+2*r+q+z)/10) :
    w≤4 ∧ SevenOneFollowingCellRows r q z w := by
  subst w
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  rcases hrCases with rfl | rfl
  all_goals
    rcases hqCases with rfl | rfl
    all_goals
      rcases hzCases with rfl | rfl
      all_goals decide

abbrev SevenOneFortyFiveFollowingBounds (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenOneFortyTwoFollowingBounds Q W ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      ∃ (C H R T S : List Nat) (r q z w : Nat),
        bounded C ∧ C≠[] ∧ exitCarry C 0=1 ∧
        r=exitCarry C.reverse 1 ∧ r≤1 ∧
        H=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
        bounded H ∧ H≠[] ∧ H.length=C.length ∧
        Q 42=1::15::12::17::6::(17+r)::H ∧
        Q 43=6::7::9::11::14::(14+r)::R ∧
        bounded R ∧ R≠[] ∧ exitCarry R 1=0 ∧
        sevenOnePhase42Residual H r=R++[4] ∧ R.length=H.length ∧
        q=exitCarry R.reverse 0 ∧ q≤1 ∧
        T=N152CarrySeparation.NeutralRunInverse.aligned R 1 0 ∧
        bounded T ∧ T≠[] ∧ T.length=R.length ∧
        Q 44=12::15::9::3::10::(9+2*r+q)::T ∧
        z=exitCarry T.reverse 0 ∧ z≤1 ∧
        Q 45=8::9::5::13::4::w::S ∧ bounded S ∧ S≠[] ∧
        sevenOnePhase44Residual ((9+2*r+q)::T)=(w::S)++[16] ∧
        paddedScan T 1 0 ((9+2*r+q+z)%10) 8=S++[16] ∧
        S.length=T.length ∧
        w=(9+2*r+q+1)%10+(9+2*r+q+z)/10 ∧
        w≤4 ∧ SevenOneFollowingCellRows r q z w ∧
        (Q 45).tail.tail.tail.tail.tail.headD 0=w)

/-- Both terminal cuts are made on the complete actual words. All three
carry parameters are exits of their named suffixes on this SAME Q. -/
theorem phase39_seven_one_following_fortyfive_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneFortyFiveFollowingBounds Q W := by
  have hPrior := phase39_seven_one_following_fortytwo_bounds Q W hKeep
  refine ⟨hPrior,?_⟩
  intro hTen
  obtain ⟨v,Z,Y,C,hWword,hZ,hv,hYdef,hY,h40word,h41word,hC,hCne,hCf,
    h40Residual,hCr,h42word0,h38cell,h39cell,h40cell,h42six⟩ := hPrior.2 hTen
  let r := exitCarry C.reverse 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have hr : r≤1 := hCr
  have h42word : Q 42=1::15::12::17::6::(17+r)::H := h42word0
  have hLate : FortyOneFortyFiveTrace Q := hKeep.1.2.2.2.2.1
  obtain ⟨hEdges,U,hb42,hb43,hb44,hb45,h41f,h42aligned,h42map,
    h43f,h43r,h44aligned,h44map,h45map,h45word0,hU,hUne,hUr,
    h45r,h46word⟩ := hLate
  have hH : bounded H := by
    intro x hx
    apply hb42 x
    rw [h42word]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 15
      (List.mem_cons_of_mem 12 (List.mem_cons_of_mem 17
        (List.mem_cons_of_mem 6 (List.mem_cons_of_mem (17+r) hx)))))
  have hHlen : H.length=C.length := aligned_length C 0 1
  have hHne : H≠[] := by
    intro hnil
    apply hCne
    apply List.length_eq_zero.mp
    exact hHlen.symm.trans (congrArg List.length hnil)
  have hMap42 : phase42Prefix (1::15::12::17::6::(17+r)::H)=Q 43++[4] := by
    simpa only [h42word] using h42map
  have hFactor42 := phase42_seven_one_six_factor H r hH hr
  have hF42pos : 1≤(sevenOnePhase42Residual H r).length := by
    simp only [sevenOnePhase42Residual,padded_scan_length]
    omega
  obtain ⟨R,h43cut,h42Residual⟩ :=
    terminal_prefix_cut [6,7,9,11,14,14+r]
      (sevenOnePhase42Residual H r) (Q 43) 4 hF42pos
      (hFactor42.symm.trans hMap42)
  have h43word : Q 43=6::7::9::11::14::(14+r)::R := h43cut
  have hR : bounded R := by
    intro x hx
    apply hb43 x
    rw [h43word]
    exact List.mem_cons_of_mem 6 (List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 11
        (List.mem_cons_of_mem 14 (List.mem_cons_of_mem (14+r) hx)))))
  have hRlen : R.length=H.length := by
    have he : H.length+1=R.length+1 := by
      simpa only [sevenOnePhase42Residual,padded_scan_length,List.length_append,
        List.length_cons,List.length_nil,Nat.reduceAdd] using
        congrArg List.length h42Residual
    exact Nat.succ.inj he.symm
  have hRne : R≠[] := by
    intro hnil
    apply hHne
    apply List.length_eq_zero.mp
    exact hRlen.symm.trans (congrArg List.length hnil)
  have hLastDiv : (14+r+1)/10=1 := by omega
  have hRf : exitCarry R 1=0 := by
    simpa only [h43word,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hLastDiv] using h43f
  let q := exitCarry R.reverse 0
  have hq : q≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  let T := N152CarrySeparation.NeutralRunInverse.aligned R 1 0
  have h44word : Q 44=12::15::9::3::10::(9+2*r+q)::T :=
    h44aligned.trans (by
      simpa only [h43word,q,T] using phase43_seven_one_six_aligned R r hR hr)
  have hT : bounded T := by
    intro x hx
    apply hb44 x
    rw [h44word]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 15
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 3
        (List.mem_cons_of_mem 10 (List.mem_cons_of_mem (9+2*r+q) hx)))))
  have hTlen : T.length=R.length := aligned_length R 1 0
  have hTne : T≠[] := by
    intro hnil
    apply hRne
    apply List.length_eq_zero.mp
    exact hTlen.symm.trans (congrArg List.length hnil)
  let z := exitCarry T.reverse 0
  have hz : z≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
  let y := 9+2*r+q
  let E := y::T
  have h44E : Q 44=12::15::9::3::10::E := h44word
  have hE : bounded E := by
    intro x hx
    apply hb44 x
    rw [h44E]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 15
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 3
        (List.mem_cons_of_mem 10 hx))))
  have hMap44 : phase44Prefix (12::15::9::3::10::E)=Q 45++[16] := by
    simpa only [h44E] using h44map
  have hFactor44 := phase44_seven_one_five_factor E hE
  have hF44pos : 1≤(sevenOnePhase44Residual E).length := by
    simp only [sevenOnePhase44Residual,padded_scan_length]
    omega
  obtain ⟨B,h45cut,h44Residual⟩ :=
    terminal_prefix_cut [8,9,5,13,4] (sevenOnePhase44Residual E)
      (Q 45) 16 hF44pos (hFactor44.symm.trans hMap44)
  have hBlen : B.length=E.length := by
    have he : E.length+1=B.length+1 := by
      simpa only [sevenOnePhase44Residual,padded_scan_length,List.length_append,
        List.length_cons,List.length_nil,Nat.reduceAdd] using
        congrArg List.length h44Residual
    exact Nat.succ.inj he.symm
  cases B with
  | nil =>
    have hBad : T.length+1=0 := by
      simpa only [E,List.length_cons,List.length_nil] using hBlen.symm
    exact False.elim (Nat.succ_ne_zero T.length hBad)
  | cons w S =>
    have h45word : Q 45=8::9::5::13::4::w::S := h45cut
    have hS : bounded S := by
      intro x hx
      apply hb45 x
      rw [h45word]
      exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem 9
        (List.mem_cons_of_mem 5 (List.mem_cons_of_mem 13
          (List.mem_cons_of_mem 4 (List.mem_cons_of_mem w hx)))))
    have hyDiv : (y+1)/10=1 := by
      dsimp only [y]
      omega
    have hCell :
        ((y+1)%10+(y+z)/10)::paddedScan T 1 0 ((y+z)%10) 8=
          w::(S++[16]) := by
      simpa only [sevenOnePhase44Residual,E,padded_scan_cons,List.reverse_cons,
        exit_append,exitCarry,hyDiv,z,List.cons_append] using h44Residual
    have hw : w=(9+2*r+q+1)%10+(9+2*r+q+z)/10 := by
      simpa only [y] using (List.cons.inj hCell).1.symm
    have hTail : paddedScan T 1 0 ((9+2*r+q+z)%10) 8=S++[16] :=
      (List.cons.inj hCell).2
    have hSlen : S.length=T.length := by
      have he : T.length+1=S.length+1 := by
        simpa only [padded_scan_length,List.length_append,List.length_cons,
          List.length_nil,Nat.reduceAdd] using congrArg List.length hTail
      exact Nat.succ.inj he.symm
    have hSne : S≠[] := by
      intro hnil
      apply hTne
      apply List.length_eq_zero.mp
      exact hSlen.symm.trans (congrArg List.length hnil)
    obtain ⟨hwUpper,hRows⟩ :=
      phase44_seven_one_small_following_cell r q z w hr hq hz hw
    have h45six : (Q 45).tail.tail.tail.tail.tail.headD 0=w := by
      simp only [h45word,List.tail_cons,List.headD_cons]
    exact ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,rfl,hr,rfl,hH,hHne,hHlen,
      h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,rfl,hq,rfl,hT,hTne,hTlen,
      h44word,rfl,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,hwUpper,hRows,
      h45six⟩

theorem returning_phase39_seven_one_following_fortyfive_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneFortyFiveFollowingBounds Q W := by
  exact phase39_seven_one_following_fortyfive_bounds Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix)

/-- The accepted phase43-seven producer applies to this SAME physical Q.
Its entire return is retained before the selected actual later heads. -/
theorem returning_phase39_seven_one_following_late_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0) := by
  have hKeep :=
    returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix
  have hCurrent := phase39_seven_one_following_fortyfive_bounds Q W hKeep
  refine ⟨hCurrent,?_⟩
  intro hTen
  obtain ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  have hsix : (Q 37).tail.headD 0=6 := by
    obtain ⟨d0,c0,a0,b0,D0,R0,T0,S0,h37,h38,h39,hb36,hT0,hS0,hD0,hR0,
      hT0f,hT0r,hT0shape,hRest⟩ := hKeep.2
    simp only [h37,hT0shape,List.tail_cons,List.headD_cons]
  have hsecond : (Q 39).tail.headD 0=6 := by
    simp only [hPrefix,List.tail_cons,List.headD_cons]
  have hseven : (Q 43).tail.headD 0=7 := by
    simp only [h43word,List.tail_cons,List.headD_cons]
  have hSeven :=
    returning_phase43_seven_later_sources Q h hsix (Or.inr hsecond) hseven
  have hActual : SevenActualTrace Q := hSeven.2.2.2.2.2.2.2
  obtain ⟨L,U0,W0,V0,c0,h43old,hL,hLne,hc0def,hc0,h44old,h45old,hU0,hU0ne,
    hU0f,hU0r,hU0shape,hW0,hW0ne,hW0f,hW0r,hW0port,hV0def,hV0,
    h46,h46map,h47,h48,h48map,hFollowing,hPhase46,hPhase48,hRows⟩ :=
    hActual.2.2.2.2
  have hLword : L=9::11::14::(14+r)::R :=
    (List.cons.inj (List.cons.inj (h43old.symm.trans h43word)).2).2
  have hRr : exitCarry R.reverse 0≤1 := by
    simpa only [hqdef] using hq
  have hLr : exitCarry L.reverse 0=1 := by
    rw [hLword]
    have hrCases : r=0 ∨ r=1 := by omega
    have hqCases : exitCarry R.reverse 0=0 ∨ exitCarry R.reverse 0=1 := by omega
    rcases hrCases with rfl | rfl
    all_goals
      rcases hqCases with hQ | hQ
      all_goals
        simp only [List.reverse_cons,exit_append,exitCarry,hQ,
          Nat.reduceAdd,Nat.reduceDiv]
  have hc0one : c0=1 := hc0def.trans hLr
  unfold SevenLaterRows at hRows
  rcases hRows with
    ⟨hcZero,hRest⟩ | ⟨hcZero,hRest⟩ |
      ⟨hcOne,hqZero,hrOne,h47head,h48head,h49head,h49reverse⟩
  · have hBad : (1:Nat)=0 := hc0one.symm.trans hcZero
    exact False.elim ((by decide : (1:Nat)≠0) hBad)
  · have hBad : (1:Nat)=0 := hc0one.symm.trans hcZero
    exact False.elim ((by decide : (1:Nat)≠0) hBad)
  · exact ⟨hSeven,h47head,h48head,h49head,h49reverse⟩

#print axioms phase42_seven_one_six_factor
#print axioms phase43_seven_one_six_aligned
#print axioms phase44_seven_one_five_factor
#print axioms phase44_seven_one_small_following_cell
#print axioms phase39_seven_one_following_fortyfive_bounds
#print axioms returning_phase39_seven_one_following_fortyfive_bounds
#print axioms returning_phase39_seven_one_following_late_seven

end PhaseFortyTwoFortyFiveSevenOneFollowing
end UniformCapLeftTailDynamics
