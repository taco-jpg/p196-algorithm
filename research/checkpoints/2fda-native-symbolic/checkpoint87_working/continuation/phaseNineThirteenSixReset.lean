import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.N228RootSuffixObstruction.Bridge
import P196.NeutralNineCap.EightBulkPhaseFifteenLargeSixteenPredecessors

/-! The genuine phase9 suffix13,6 forces the same actual phase11
prefix carry zero when the retained phase21 two-five reset is present. -/
namespace NeutralNineCap.EightBulkPhaseNineThirteenSixReset
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def frame13 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩

private def frame14 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[j],[],true,true,[5],[j],[],true,true,[],[5]⟩

private theorem window13 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 13) X Z) :
    window X (lowInAt r 13) 0 [2+exitCarry X (lowInAt r 13)] [] [2]=Z++[4] := by
  change Accept (frame13 (lowInAt r 13)) X Z at h
  have hb := exit_bound X (lowInAt r 13) (lowInAt_le r 13) h.1
  rcases bit_options (exitCarry X (lowInAt r 13)) hb with he|he
  all_goals simpa [frameWindow,frame13,he] using h.2.2.1

private theorem window14 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 14) X Z) :
    window X (lowInAt r 14) 0 [4+exitCarry X (lowInAt r 14)]
      [highAAt r 14] []=Z++[5] := by
  change Accept (frame14 (lowInAt r 14) (highAAt r 14)) X Z at h
  have hb := exit_bound X (lowInAt r 14) (lowInAt_le r 14) h.1
  rcases bit_options (exitCarry X (lowInAt r 14)) hb with he|he
  all_goals simpa [frameWindow,frame14,he] using h.2.2.1

private theorem image9 (c : Nat) (hc : c≤1) :
    oddTail [13,6,1,2,10,9,10,0,2] c 5=
      [6+c,13,2,5,1,0,1,1,4,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image10 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [6+c,13,2,5,1,0,1,1,4] d 1 0=
      [10+c,6,7,6,1,1,2,5,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image11 (c : Nat) (hc : c≤1) :
    oddTail [10+c,6,7,6,1,1,2,5] 1 5=
      [1+2*c,13,14,12,2,2,4,10,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image12 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [1+2*c,13,14,12,2,2,4,10] d 1 0=
      [5+2*c,9,8,5,4,6,5,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image13 (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [5+2*c,9,8,5,4,6,5] e 2=
      [10+4*c+e,18,16,10,8,12,10,4] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem image14 (c e d : Nat) (hc : c≤1) (he : e≤1) (hd : d≤1) :
    evenTail [10+4*c+e,18,16,10,8,12,10] d 0 4=
      [10+4*c+e,16,8,9,11,4,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem last_bounds (c e : Nat) (hc : c≤1) (he : e≤1) :
    10≤10+4*c+e ∧ 10+4*c+e≤15 := by omega

private theorem last_impossible (c e : Nat) (hc : c≤1) (he : e≤1)
    (h : 10+4*c+e=12 ∨ 10+4*c+e=13) : False := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases h with h|h <;> omega

theorem phase9_thirteen_six_reset
    (r : Nat) (R : Nat → List Nat) (N Q21 : List Nat)
    (hrow9 : wordAt r 9++R 9=N++[13,6,1,2,10,9,10,0,2])
    (hrow21 : wordAt r 21++R 21=Q21++[2,5])
    (hzero21 : exitCarry Q21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 9≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ P10 P11 : List Nat,
      wordAt r 10++R 10=P10++[6+exitCarry N (lowInAt r 9),13,2,5,1,0,1,1,4] ∧
      wordAt r 11++R 11=P11++[10+exitCarry N (lowInAt r 9),6,7,6,1,1,2,5] ∧
      exitCarry P11 (lowInAt r 11)=0 := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (N++[13,6,1,2,10,9,10,0,2]) (wordAt r 10++R 10) := by
    rw [←hrow9]
    exact h9
  let c9 := exitCarry N (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 N [13,6,1,2,10,9,10,0,2] (wordAt r 10++R 10) h9'
  have hw9 := existingCorridorAdvanceWindow9 r (N++[13,6,1,2,10,9,10,0,2]) (wordAt r 10++R 10) h9'
  obtain ⟨P10,hs9⟩ := odd_window_split N [13,6,1,2,10,9,10,0,2] (lowInAt r 9) 5
  have hrow10 : wordAt r 10++R 10=P10++[6+c9,13,2,5,1,0,1,1,4] := by
    have hh := hs9.symm.trans hw9
    change P10++oddTail [13,6,1,2,10,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
    rw [image9 c9 hc9] at hh
    have he : (P10++[6+c9,13,2,5,1,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10' : Accept (rightFrameAtCut r 10) (P10++[6+c9,13,2,5,1,0,1,1,4]) (wordAt r 11++R 11) := by
    rw [←hrow10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [6+c9,13,2,5,1,0,1,1,4] (wordAt r 11++R 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r (P10++[6+c9,13,2,5,1,0,1,1,4]) (wordAt r 11++R 11) h10'
  obtain ⟨P11,hs10⟩ := even_window_split P10 [13,2,5,1,0,1,1,4] (6+c9)
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hrow11 : wordAt r 11++R 11=P11++[10+c9,6,7,6,1,1,2,5] := by
    have hh := hs10.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [6+c9,13,2,5,1,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
    rw [image10 c9 c10 hc9 hc10] at hh
    have he : (P11++[10+c9,6,7,6,1,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11' : Accept (rightFrameAtCut r 11) (P11++[10+c9,6,7,6,1,1,2,5]) (wordAt r 12++R 12) := by
    rw [←hrow11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [10+c9,6,7,6,1,1,2,5] (wordAt r 12++R 12) h11'
  have hreset : c11=0 := by
    rcases bit_options c11 hc11 with h0|h1
    · exact h0
    · apply False.elim
      have hw11 := existingCorridorMiddleWindow11 r (P11++[10+c9,6,7,6,1,1,2,5]) (wordAt r 12++R 12) h11'
      obtain ⟨P12,hs11⟩ := odd_window_split P11 [10+c9,6,7,6,1,1,2,5] (lowInAt r 11) 5
      have hrow12 : wordAt r 12++R 12=P12++[1+2*c9,13,14,12,2,2,4,10] := by
        have hh := hs11.symm.trans hw11
        change P12++oddTail [10+c9,6,7,6,1,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
        rw [h1,image11 c9 hc9] at hh
        have he : (P12++[1+2*c9,13,14,12,2,2,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have h12' : Accept (rightFrameAtCut r 12) (P12++[1+2*c9,13,14,12,2,2,4,10]) (wordAt r 13++R 13) := by
        rw [←hrow12]
        exact h12
      let c12 := exitCarry P12 (lowInAt r 12)
      have hc12 : c12≤1 := prefix_bound r 12 P12 [1+2*c9,13,14,12,2,2,4,10] (wordAt r 13++R 13) h12'
      have hw12 := existingCorridorMiddleWindow12 r (P12++[1+2*c9,13,14,12,2,2,4,10]) (wordAt r 13++R 13) h12'
      obtain ⟨P13,hs12⟩ := even_window_split P12 [13,14,12,2,2,4,10] (1+2*c9)
        (lowInAt r 12) 1 0 (highAAt r 12)
      have hrow13 : wordAt r 13++R 13=P13++[5+2*c9,9,8,5,4,6,5] := by
        have hh := hs12.symm.trans (by simpa only [Nat.zero_add] using hw12)
        change P13++evenTail [1+2*c9,13,14,12,2,2,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
        rw [image12 c9 c12 hc9 hc12] at hh
        have he : (P13++[5+2*c9,9,8,5,4,6,5])++[2]=(wordAt r 13++R 13)++[2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have h13' : Accept (rightFrameAtCut r 13) (P13++[5+2*c9,9,8,5,4,6,5]) (wordAt r 14++R 14) := by
        rw [←hrow13]
        exact h13
      let c13 := exitCarry P13 (lowInAt r 13)
      have hc13 : c13≤1 := prefix_bound r 13 P13 [5+2*c9,9,8,5,4,6,5] (wordAt r 14++R 14) h13'
      have hw13 := window13 r (P13++[5+2*c9,9,8,5,4,6,5]) (wordAt r 14++R 14) h13'
      obtain ⟨P14,hs13⟩ := odd_window_split P13 [5+2*c9,9,8,5,4,6,5] (lowInAt r 13) 2
      let Z := 10+4*c9+c13
      have hZ := last_bounds c9 c13 hc9 hc13
      have hrow14 : wordAt r 14++R 14=P14++[Z,18,16,10,8,12,10] := by
        have hh := hs13.symm.trans hw13
        change P14++oddTail [5+2*c9,9,8,5,4,6,5] c13 2=(wordAt r 14++R 14)++[4] at hh
        rw [image13 c9 c13 hc9 hc13] at hh
        have he : (P14++[Z,18,16,10,8,12,10])++[4]=(wordAt r 14++R 14)++[4] := by
          simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have h14' : Accept (rightFrameAtCut r 14) (P14++[Z,18,16,10,8,12,10]) (wordAt r 15++R 15) := by
        rw [←hrow14]
        exact h14
      let c14 := exitCarry P14 (lowInAt r 14)
      have hc14 : c14≤1 := prefix_bound r 14 P14 [Z,18,16,10,8,12,10] (wordAt r 15++R 15) h14'
      have hw14 := window14 r (P14++[Z,18,16,10,8,12,10]) (wordAt r 15++R 15) h14'
      obtain ⟨P15,hs14⟩ := even_window_split P14 [18,16,10,8,12,10] Z
        (lowInAt r 14) 0 4 (highAAt r 14)
      have hrow15 : wordAt r 15++R 15=P15++[Z,16,8,9,11,4] := by
        have hh := hs14.symm.trans hw14
        change P15++evenTail [Z,18,16,10,8,12,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
        rw [image14 c9 c13 c14 hc9 hc13 hc14] at hh
        have he : (P15++[Z,16,8,9,11,4])++[5]=(wordAt r 15++R 15)++[5] := by
          simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have hz := EightBulkPhaseFifteenLargeSixteenPredecessors.phase15_large_sixteen_predecessors
        r R P15 Q21 Z hZ.1 hZ.2 hrow15 hrow21 hzero21
        (fun t ht htt => hsteps t (Nat.le_trans (by decide : 9≤15) ht) htt)
      exact last_impossible c9 c13 hc9 hc13 hz
  exact ⟨P10,P11,hrow10,hrow11,hreset⟩

#print axioms phase9_thirteen_six_reset
end NeutralNineCap.EightBulkPhaseNineThirteenSixReset
