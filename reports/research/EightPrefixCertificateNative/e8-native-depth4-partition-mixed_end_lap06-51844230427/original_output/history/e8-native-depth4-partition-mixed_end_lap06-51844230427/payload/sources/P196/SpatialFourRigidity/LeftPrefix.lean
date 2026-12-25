import P196.PeriodicCapGluing.Interface
import P196.N76PhysicalBridge.Transitions

/-! Source-only LEFT-to-physical-prefix adapter.  This file does not infer
First228, right acceptance, a cap obstruction, or a new finite certificate.
All normalization and window arithmetic is reused from existing modules. -/
namespace SpatialFourRigidity.LeftOnly
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour
open N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual original prefix guard and an exact retained output prefix.
The remainder of the raw window is existential; no right-edge guard is used. -/
def PrefixData (f : PeriodicCapGluing.CapFrame) (Q Z : List Nat) : Prop :=
  bounded Q ∧
  (if exitCarry Q.reverse f.highIn=0 then f.prefix0 else f.prefix1)=true ∧
  ∃ T, frameWindow f Q=f.targetLeft++Z++T

/-- Both copies of the existing collar are retained.  The arbitrary right
word needs only its coefficient bound, never an accepted right successor. -/
theorem prefix_data_of_left (t s : Nat) (P R P' : List Nat)
    (hR : bounded R)
    (hL : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s)) :
    PrefixData (tableFrame (t%76))
      ((P++word t s)++(word t s++R)) (P'++word (t+1) s) := by
  have hP : bounded P := by
    intro x hx
    exact hL.1 x (List.mem_append_left _ hx)
  have hB : bounded (word t s++R) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hL.1 x (List.mem_append_right _ hx)
    · exact hR x hx
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  obtain ⟨hA,hBexit,hDR,hHR,hHL⟩ :=
    collar_interfaces (tableFrame (t%76)) P R t s hf hP hR
  have hj := PeriodicCapGluing.frameWindow_join (tableFrame (t%76))
    (P++word t s) (word t s++R)
    (N228SpatialFourBulk.lowIn t s) (N228SpatialFourBulk.highIn t s)
    (N228SpatialFourBulk.lowDigit t s) (N228SpatialFourBulk.highDigit t s)
    (N228SpatialFourBulk.highDigit t (s+3)) (cell (t+1) s) (cell (t+1) (s+3))
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    hA hBexit hDR hHR hHL
  have hhex := (PeriodicCapGluing.normalizations_join
    (P++word t s) (word t s++R)
    (tableFrame (t%76)).lowIn (tableFrame (t%76)).highIn
    (N228SpatialFourBulk.lowIn t s) (N228SpatialFourBulk.highIn t s)
    hA hBexit).2.2.2
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hL.1 x hx
    · exact hB x hx
  · rw [hhex]
    exact hL.2.1
  · refine ⟨List.replicate (tableFrame (t%76)).targetRight.length (cell (t+1) s) ++
      (frameWindow (rightFrameAt t s) (word t s++R)).tail,?_⟩
    change frameWindow (tableFrame (t%76)) ((P++word t s)++(word t s++R)) = _
    change frameWindow (tableFrame (t%76)) ((P++word t s)++(word t s++R)) =
      frameWindow (leftFrameAt t s) (P++word t s) ++
      (frameWindow (rightFrameAt t s) (word t s++R)).tail at hj
    rw [hj,hL.2.2.1]
    simp only [leftFrameAt,PeriodicCapGluing.leftFrame,List.append_assoc]

/-- The existing finite-period border identities act on exactly the fields
observed by PrefixData.  No phase identification of unknown words occurs. -/
theorem actual_prefix_shift76 (t : Nat) (ht : t<380) (Q Z : List Nat) :
    PrefixData (ofPublic (N76Construction.WidthFour.actualFrame (t+76))) Q Z ↔
    PrefixData (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z := by
  simp only [PrefixData,frameWindow,ofPublic,N76Construction.WidthFour.actualFrame,
    lowInlet_shift76,highInlet_shift76 t 0 0 (by decide) (by decide),
    lowHead_shift76 t 0 ht (by decide),lowHead_shift76 t 1 ht (by decide),
    highLeft_shift76 t 0 ht (by decide),highLeft_shift76 t 1 ht (by decide),
    highRight_shift76 t 0 ht (by decide),highRight_shift76 t 1 ht (by decide),
    prefixMatches_shift76 t 0 ht (by decide),prefixMatches_shift76 t 1 ht (by decide),
    targetLeft_shift76 t ht]

theorem actual_prefix_mod76 (Q Z : List Nat) : ∀ t, t<456 →
    (PrefixData (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z ↔
      PrefixData (ofPublic (N76Construction.WidthFour.actualFrame (t%76))) Q Z) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hs : t<76
    · simp only [Nat.mod_eq_of_lt hs]
    · have hp : t-76<t := by omega
      have he : t-76+76=t := by omega
      have hm : (t-76)%76=t%76 := by omega
      have hshift := actual_prefix_shift76 (t-76) (by omega) Q Z
      rw [he] at hshift
      exact hshift.trans (by simpa only [hm] using ih (t-76) hp (by omega))

theorem prefix_data_of_table (t : Nat) (ht : t<456) (Q Z : List Nat)
    (h : PrefixData (tableFrame (t%76)) Q Z) :
    PrefixData (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z := by
  have he := N76Construction.WidthFour.frames_checked
    ⟨t%76,Nat.mod_lt _ (by decide)⟩
  have h0 : PrefixData (ofPublic (N76Construction.WidthFour.actualFrame (t%76))) Q Z := by
    simpa only [tableFrame,← he] using h
  exact (actual_prefix_mod76 Q Z t ht).mpr h0

/-- Translate only the retained prefix fields of the actual frame.  Both
branch selectors remain the actual normalization exits of the same Q. -/
theorem actual_prefix_window (t : Nat) (Q Z : List Nat)
    (h : PrefixData (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z) :
    prefixMatches t (seamHigh t Q).2 ∧
      ∃ T, middleOut t (seamLow t Q).2 (seamHigh t Q).2
        (seamLow t Q).1 (seamHigh t Q).1 = targetLeft t++Z++T := by
  have hlo := seamLow_exit_le t Q h.1
  have hhi := seamHigh_exit_le t Q h.1
  simp only [seamLow,seamHigh,norm_eq] at hlo hhi
  have hl : exitCarry Q (lowInlet t)=0 ∨ exitCarry Q (lowInlet t)=1 := by omega
  have hh : exitCarry Q.reverse (highInlet t 0)=0 ∨
      exitCarry Q.reverse (highInlet t 0)=1 := by omega
  obtain ⟨_,hp,T,hw⟩ := h
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    constructor
    · simpa only [ofPublic,N76Construction.WidthFour.actualFrame,
        seamHigh,norm_eq,hh,Nat.one_ne_zero,ite_true,ite_false,
        decide_eq_true_eq] using hp
    · refine ⟨T,?_⟩
      simpa only [frameWindow,ofPublic,N76Construction.WidthFour.actualFrame,
        window,middleOut,seamLow,seamHigh,norm_eq,hl,hh,Nat.one_ne_zero,
        ite_true,ite_false,List.append_assoc] using hw

/-- The complete original raw nextJ has this exact finite left prefix.
The original right output and suffix guard are not asserted. -/
theorem nextJ_prefix_of_actual (t : Nat) (ht : t<456) (Q Z : List Nat)
    (h : PrefixData (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z) :
    ∃ T, mwNextJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
      (pieces t).V (pieces t).C = targetBefore t++Z++T := by
  have hJ := junction_bounded t ht Q h.1
  have hg := border_geometry t ht
  obtain ⟨hp,T,hw⟩ := actual_prefix_window t Q Z h
  change prefixOut t (seamHigh t Q).2=targetPrefix t at hp
  refine ⟨T++suffixOut t (seamLow t Q).2,?_⟩
  rw [nextJ_border_factorization t Q hJ,
    source_window_factorization_variable t (seamLow t Q).2 (seamHigh t Q).2
      (seamLow t Q).1 (seamHigh t Q).1 hg.outer_length hg.inner_length
      (by simp only [seamLow_length,seamHigh_length]),hp,hw]
  simp only [targetPrefix,targetLeft,← List.append_assoc,List.take_append_drop]

/-- Exact physical-prefix consequence of one synthetic LEFT edge, including
its real source word, both collar copies, actual carries, and outer guard. -/
theorem left_nextJ_prefix (t s : Nat) (ht : t<456) (P R P' : List Nat)
    (hR : bounded R)
    (hL : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s)) :
    ∃ T, mwNextJ 10 (pieces t).B (pieces t).U
      (junction (pieces t) ((P++word t s)++(word t s++R)))
      (pieces t).V (pieces t).C = targetBefore t++(P'++word (t+1) s)++T := by
  exact nextJ_prefix_of_actual t ht _ _
    (prefix_data_of_table t ht _ _ (prefix_data_of_left t s P R P' hR hL))

/-- Read the retained raw prefix after the real 20*pJL copy trim.  This is
the local physical equation that otherwise used complete target equality.
Only the displayed target prefix is read; no right successor is supplied. -/
theorem nextJ_prefix_digit (t : Nat) (ht : t<456) (Q Z : List Nat)
    (hQ : bounded Q)
    (hprefix : ∃ T, mwNextJ 10 (pieces t).B (pieces t).U
      (junction (pieces t) Q) (pieces t).V (pieces t).C=targetBefore t++Z++T)
    (hU' : (pieces (t+1)).U.length=20)
    (i j : Nat) (hi : i<(junction (pieces t) Q).length)
    (hj : j<((pieces (t+1)).left++Z).length)
    (hgi : growth t≤i) (halign : 20+i=20*(trims t).pJL+j) :
    ((pieces (t+1)).left++Z).getD j 0 =
      N76PhysicalBridge.lowDigit (localEdge t Q Z) i +
      N76PhysicalBridge.highDigit (localEdge t Q Z) (i-growth t) := by
  have hJ := junction_bounded t ht Q hQ
  have hg := actual_growth t Q hJ
  have hU := (border_geometry t ht).outer_length
  have hg1 := growth_bound t
  have hr := nextJ_digit (localEdge t Q Z) i hi
    (by
      change mwGam 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
        (pieces t).V (pieces t).C≤i
      rw [hg]
      exact hgi)
    (by
      change mwGam 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
        (pieces t).V (pieces t).C≤(pieces t).U.length
      rw [hg,hU]
      omega)
  change (mwNextJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
    (pieces t).V (pieces t).C)[(pieces t).U.length+i]? =
      some (N76PhysicalBridge.lowDigit (localEdge t Q Z) i +
        N76PhysicalBridge.highDigit (localEdge t Q Z)
          (i-mwGam 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
            (pieces t).V (pieces t).C)) at hr
  obtain ⟨T,hT⟩ := hprefix
  rw [hg,hU,hT] at hr
  have hsplit : targetBefore t++Z++T =
      rp (pieces (t+1)).U (trims t).pJL ++ (((pieces (t+1)).left++Z)++T) := by
    simp only [targetBefore,List.append_assoc]
  have hrplen : (rp (pieces (t+1)).U (trims t).pJL).length=20*(trims t).pJL := by
    rw [length_rp,hU']
  rw [hsplit,List.getElem?_append_right (by rw [hrplen]; omega),hrplen,
    show 20+i-20*(trims t).pJL=j by omega,
    List.getElem?_append_left hj] at hr
  simpa only [List.getD_eq_getElem?_getD,Option.getD_some] using
    congrArg (fun z => z.getD 0) hr

/-- An exact single-edge LEFT-only physical-column interface.  All index
and crop premises are explicit; no First228 or RIGHT-cap hypothesis occurs. -/
theorem left_column_rule (t s : Nat) (ht : t<456) (P R P' : List Nat)
    (hR : bounded R)
    (hL : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s))
    (hU' : (pieces (t+1)).U.length=20)
    (i j : Nat)
    (hi : i<(junction (pieces t) ((P++word t s)++(word t s++R))).length)
    (hj : j<((pieces (t+1)).left++(P'++word (t+1) s)).length)
    (hgi : growth t≤i) (halign : 20+i=20*(trims t).pJL+j) :
    let Q := (P++word t s)++(word t s++R)
    let Z := P'++word (t+1) s
    ((pieces (t+1)).left++Z).getD j 0 =
      N76PhysicalBridge.lowDigit (localEdge t Q Z) i +
      N76PhysicalBridge.highDigit (localEdge t Q Z) (i-growth t) := by
  exact nextJ_prefix_digit t ht _ _ (prefix_data_of_left t s P R P' hR hL).1
    (left_nextJ_prefix t s ht P R P' hR hL) hU' i j hi hj hgi halign

#print axioms prefix_data_of_left
#print axioms prefix_data_of_table
#print axioms left_nextJ_prefix
#print axioms left_column_rule
end SpatialFourRigidity.LeftOnly
