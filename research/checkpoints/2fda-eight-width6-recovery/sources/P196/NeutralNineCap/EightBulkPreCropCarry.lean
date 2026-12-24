import P196.NeutralNineCap.EightBulkCropPredecessor

/-! Backward propagation of an actual right-prefix carry through the first
moving crop. The phase5 alphabet is the existing CapFive.ctails5 alphabet;
this file does not recalculate that table or assert its root adapter.

Six complete physical edges constrain the same actual rows. The prefix
carry entering the two-cell suffix is not chosen independently. This is
a necessary local corridor condition, not a returned-cap construction or
an arbitrary-prefix six-cell root obstruction.
-/
namespace NeutralNineCap.EightBulkPreCropCarry

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private def odd5Frame (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩

private def even6Frame (l d : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[d],[],true,true,[1],[d],[],true,true,[],[5]⟩

private theorem window5 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 5) X Z) :
    window X (lowInAt r 5) 0 [5+exitCarry X (lowInAt r 5)] [] [5]=Z++[10] := by
  change Accept (odd5Frame (lowInAt r 5)) X Z at h
  have hb := exit_bound X (lowInAt r 5) (lowInAt_le r 5) h.1
  have he : exitCarry X (lowInAt r 5)=0 ∨ exitCarry X (lowInAt r 5)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,odd5Frame,he] using h.2.2.1

private theorem window6 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 6) X Z) :
    window X (lowInAt r 6) 1 [exitCarry X (lowInAt r 6)]
      [highAAt r 6] []=Z++[5] := by
  change Accept (even6Frame (lowInAt r 6) (highAAt r 6)) X Z at h
  have hb := exit_bound X (lowInAt r 6) (lowInAt_le r 6) h.1
  have he : exitCarry X (lowInAt r 6)=0 ∨ exitCarry X (lowInAt r 6)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,even6Frame,he] using h.2.2.1

private theorem fields6 (r : Nat) :
    TerminalRightEnd.Fields (rightFrameAtCut r 6)
      (highAAt r 6) (highAAt r 6) := by
  exact ⟨lowInAt_le r 6,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem odd_pair (b c : Nat) (hb : b≤13) (hc : c≤1) :
    oddTail [b,6] c 5=[(b+c)%10+b%10,12+(b+c)/10,10] := by
  have hq : (b+c)/10≤1 := by omega
  have hm : (6+(b+c)/10)%10=6+(b+c)/10 := by omega
  have hd : (6+(b+c)/10)/10=0 := by omega
  have hs : (6+(b+c)/10)+6=12+(b+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem even_pair (s d : Nat) (hs : s≤7) (hd : d≤1) :
    evenTail [s,13] d 1 0=[s+4,5] := by
  have hq : (s+d)/10=0 := by omega
  have hm : (s+1)%10=s+1 := by omega
  have ha : 3+(s+1)=s+4 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,ha]

/-- The actual phase5 prefix must emit carry1 into tail[11,6].
The same six physical edges then force phase7 tail7 with prefix carry0.
The phase5 alphabet is an explicit hypothesis, reused from CapFive. -/
theorem first_crop_precrop_carry (r : Nat)
    (R5 R6 R7 R8 R9 R10 R11 P : List Nat) (b : Nat)
    (hb : b∈[4,5,11,12,13])
    (hroot : wordAt r 5++R5=P++[b,6])
    (h5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R5) (wordAt r 6++R6))
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11)) :
    b=11 ∧ exitCarry P (lowInAt r 5)=1 ∧
      ∃ U, wordAt r 7++R7=U++[7] ∧ exitCarry U (lowInAt r 7)=0 := by
  have hbc : b=4 ∨ b=5 ∨ b=11 ∨ b=12 ∨ b=13 := by
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hb
  have hb13 : b≤13 := by rcases hbc with hbc|hbc|hbc|hbc|hbc <;> omega
  let c := exitCarry P (lowInAt r 5)
  have hc : c≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro x hx
    apply h5.1 x
    rw [hroot]
    exact List.mem_append_left [b,6] hx)
  let s := (b+c)%10+b%10
  let q := (b+c)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have hw5 := window5 r (wordAt r 5++R5) (wordAt r 6++R6) h5
  rw [hroot] at hw5
  obtain ⟨V,hV⟩ := odd_window_split P [b,6] (lowInAt r 5) 5
  have he5 : V++[s,12+q,10]=(wordAt r 6++R6)++[10] := by
    have hh := hV.symm.trans hw5
    change V++oddTail [b,6] c 5=(wordAt r 6++R6)++[10] at hh
    rw [odd_pair b c hb13 hc] at hh
    exact hh
  have hX6 : wordAt r 6++R6=V++[s,12+q] := by
    have hh : (V++[s,12+q])++[10]=(wordAt r 6++R6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he5
    exact (List.append_cancel_right hh).symm
  have ht6 := TerminalRightEnd.last_coefficient (rightFrameAtCut r 6)
    (highAAt r 6) (highAAt r 6) (fields6 r) (V++[s])
    (wordAt r 7++R7) (12+q) (by
      simpa only [hX6,List.append_assoc,List.singleton_append] using h6)
  have hq1 : q=1 := by rcases ht6 with ht6|ht6 <;> omega
  have hb11 : 11≤b := by
    have he : (b+c)/10=1 := hq1
    rcases hbc with hbc|hbc|hbc|hbc|hbc <;> omega
  have hs : s+20=2*b+c := by dsimp only [s]; omega
  have hslo : 2≤s := by omega
  have hshi : s≤7 := by omega
  have hX6' : wordAt r 6++R6=V++[s,13] := by
    simpa only [hq1,Nat.reduceAdd] using hX6
  let d := exitCarry V (lowInAt r 6)
  have hd : d≤1 := exit_bound V (lowInAt r 6) (lowInAt_le r 6) (by
    intro x hx
    apply h6.1 x
    rw [hX6']
    exact List.mem_append_left [s,13] hx)
  have hw6 := window6 r (wordAt r 6++R6) (wordAt r 7++R7) h6
  rw [hX6'] at hw6
  obtain ⟨U,hU⟩ := even_window_split V [13] s (lowInAt r 6) 1 0 (highAAt r 6)
  have he6 : U++[s+4,5]=(wordAt r 7++R7)++[5] := by
    have hh := hU.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change U++evenTail [s,13] d 1 0=(wordAt r 7++R7)++[5] at hh
    rw [even_pair s d hshi hd] at hh
    exact hh
  have hX7 : wordAt r 7++R7=U++[s+4] := by
    have hh : (U++[s+4])++[5]=(wordAt r 7++R7)++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using he6
    exact (List.append_cancel_right hh).symm
  have hg := EightBulkCropPredecessor.first_crop_source_terminal r
    R7 R8 R9 R10 R11 U (s+4) hX7 h7 h8 h9 h10
  have hf : s=3 ∧ exitCarry U (lowInAt r 7)=0 := by
    rcases hg with hg|hg|hg|hg <;> omega
  have hbc1 : b=11 ∧ c=1 := by omega
  refine ⟨hbc1.1,hbc1.2,U,?_,hf.2⟩
  simpa only [hf.1,Nat.reduceAdd] using hX7

#print axioms first_crop_precrop_carry
end NeutralNineCap.EightBulkPreCropCarry
