import P196.NeutralNineCap.EightBulkPhaseFifteenSixteenEightPrefix

/-! A genuine coefficient10..15 before the late16,8 boundary must be12
or13. The same crop15 prefix and actual phase17 carry supply the selection. -/
namespace NeutralNineCap.EightBulkPhaseFifteenLargeSixteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def crop15Frame (l v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,1,[5],[],[5],true,true,[6],[],[5],true,true,[v],[]⟩

private theorem crop15_window (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 15) X Z) :
    aligned X (lowInAt r 15) 0++[10+exitCarry X (lowInAt r 15)]=
      [vPrevAt r 15]++Z := by
  change Accept (crop15Frame (lowInAt r 15) (vPrevAt r 15)) X Z at h
  have hb := exit_bound X (lowInAt r 15) (lowInAt_le r 15) h.1
  have he : exitCarry X (lowInAt r 15)=0 ∨ exitCarry X (lowInAt r 15)=1 := by omega
  have hw : window X (lowInAt r 15) 0 [5+exitCarry X (lowInAt r 15)] [] [5]=
      [vPrevAt r 15]++Z := by
    rcases he with he|he
    all_goals simpa [frameWindow,crop15Frame,he] using h.2.2.1
  rw [odd_window] at hw
  have hs : (5+exitCarry X (lowInAt r 15))+5=10+exitCarry X (lowInAt r 15) := by omega
  simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,hs] using hw

private theorem large_exit (z c : Nat) (hz10 : 10≤z) (hz15 : z≤15) (hc : c≤1) :
    (z+c)/10=1 := by omega

private theorem crop_image (P : List Nat) (l z : Nat)
    (hz10 : 10≤z) (hz15 : z≤15) (hc : exitCarry P l≤1) :
    aligned (P++[z,16,8,9,11,4]) l 0=
      aligned P l 1++[2*z+exitCarry P l-19,13,18,9,2,9] := by
  rw [aligned_append]
  have hz : z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 := by omega
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [NeutralRunInverse.aligned,digits,exitCarry,hbit]

private theorem crop_exit (P : List Nat) (l z : Nat)
    (hz10 : 10≤z) (hz15 : z≤15) (hc : exitCarry P l≤1) :
    exitCarry (P++[z,16,8,9,11,4]) l=0 := by
  rw [exit_append]
  have hz : z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 := by omega
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options (exitCarry P l) hc with hbit|hbit <;>
    simp [exitCarry,hbit]

private theorem crop_length_impossible (n : Nat) (h : 7=1+(8+n)) : False := by omega

private theorem crop_extended (r : Nat) (P Rs : List Nat) (z : Nat)
    (hz10 : 10≤z) (hz15 : z≤15)
    (h15 : Accept (rightFrameAtCut r 15) (P++[z,16,8,9,11,4]) (wordAt r 16++Rs)) :
    ∃ P16, wordAt r 16++Rs=
        P16++[2*z+exitCarry P (lowInAt r 15)-19,13,18,9,2,9,10] ∧
      aligned P (lowInAt r 15) 1=[vPrevAt r 15]++P16 := by
  have hc := prefix_bound r 15 P [z,16,8,9,11,4] (wordAt r 16++Rs) h15
  have hw := crop15_window r (P++[z,16,8,9,11,4]) (wordAt r 16++Rs) h15
  rw [crop_exit P (lowInAt r 15) z hz10 hz15 hc,
    crop_image P (lowInAt r 15) z hz10 hz15 hc] at hw
  simp only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] at hw
  obtain ⟨P16,hX16⟩ : ∃ P16, wordAt r 16++Rs=
      P16++[2*z+exitCarry P (lowInAt r 15)-19,13,18,9,2,9,10] := by
    cases hp : aligned P (lowInAt r 15) 1 with
    | nil =>
      have hl := congrArg List.length hw
      have hbad : 7=1+(8+Rs.length) := by
        simpa only [hp,List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.add_comm] using hl
      exact False.elim (crop_length_impossible Rs.length hbad)
    | cons v P16 =>
      have ht := congrArg List.tail hw
      refine ⟨P16,?_⟩
      simpa only [hp,List.cons_append,List.nil_append,List.tail_cons] using ht.symm
  refine ⟨P16,hX16,?_⟩
  have hh : aligned P (lowInAt r 15) 1++
        [2*z+exitCarry P (lowInAt r 15)-19,13,18,9,2,9,10]=
      ([vPrevAt r 15]++P16)++
        [2*z+exitCarry P (lowInAt r 15)-19,13,18,9,2,9,10] := by
    rw [hX16] at hw
    simpa only [List.append_assoc] using hw
  exact List.append_cancel_right hh

private theorem first_bounds (z c : Nat) (hz10 : 10≤z) (hz15 : z≤15) (hc : c≤1) :
    1≤2*z+c-19 ∧ 2*z+c-19≤12 := by omega

private theorem image16 (b d : Nat) (hb1 : 1≤b) (hb12 : b≤12) (hd : d≤1) :
    evenTail [b,13,18,9,2,9,10] d 1 0=
      [3+(b+d)/10+(b+1)%10,13,8,12,12,0,2] := by
  have hb : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨
      b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem select (z c d e : Nat)
    (hz10 : 10≤z) (hz15 : z≤15) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : (3+(2*z+c-19+d)/10+(2*z+c-19+1)%10+e)/10=1) :
    z=12 ∨ z=13 := by
  have hz : z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 := by omega
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl
  all_goals
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,Nat.reduceMod] at h
    omega

theorem phase15_large_sixteen_predecessors
    (r : Nat) (R : Nat → List Nat) (P Q21 : List Nat) (z : Nat)
    (hz10 : 10≤z) (hz15 : z≤15)
    (hrow15 : wordAt r 15++R 15=P++[z,16,8,9,11,4])
    (hrow21 : wordAt r 21++R 21=Q21++[2,5])
    (hzero21 : exitCarry Q21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 15≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    z=12 ∨ z=13 := by
  have h15 := hsteps 15 (by decide) (by decide)
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h15' : Accept (rightFrameAtCut r 15) (P++[z,16,8,9,11,4])
      (wordAt r 16++R 16) := by
    rw [←hrow15]
    exact h15
  let c := exitCarry P (lowInAt r 15)
  have hc : c≤1 := prefix_bound r 15 P [z,16,8,9,11,4] (wordAt r 16++R 16) h15'
  have hPone : exitCarry (P++[z]) (lowInAt r 15)=1 := by
    simpa only [exit_append,exitCarry,c] using large_exit z c hz10 hz15 hc
  have hrow15' : wordAt r 15++R 15=(P++[z])++[16,8,9,11,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow15
  obtain ⟨_Q16,Q17,_hcrop0,_h160,h170,hQ17one⟩ :=
    EightBulkPhaseFifteenSixteenEightPrefix.phase15_sixteen_eight_prefix
      r R (P++[z]) Q21 hrow15' hrow21 hzero21 hsteps
  have hQ17 : wordAt r 17++R 17=Q17++[13,8,12,12,0] := by
    simpa only [hPone,Nat.reduceAdd] using h170
  obtain ⟨P16,hrow16,_hcrop15⟩ := crop_extended r P (R 16) z hz10 hz15 h15'
  let B := 2*z+c-19
  have hB := first_bounds z c hz10 hz15 hc
  have h16' : Accept (rightFrameAtCut r 16) (P16++[B,13,18,9,2,9,10])
      (wordAt r 17++R 17) := by
    rw [←hrow16]
    exact h16
  let d := exitCarry P16 (lowInAt r 16)
  have hd : d≤1 := prefix_bound r 16 P16 [B,13,18,9,2,9,10] (wordAt r 17++R 17) h16'
  have hw16 := existingSixteenEightWindow16 r (P16++[B,13,18,9,2,9,10])
    (wordAt r 17++R 17) h16'
  obtain ⟨P17,hs16⟩ := even_window_split P16 [13,18,9,2,9,10] B
    (lowInAt r 16) 1 0 (highAAt r 16)
  let E := 3+(B+d)/10+(B+1)%10
  have hrow17 : wordAt r 17++R 17=P17++[E,13,8,12,12,0] := by
    have hh := hs16.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change P17++evenTail [B,13,18,9,2,9,10] d 1 0=(wordAt r 17++R 17)++[2] at hh
    rw [image16 B d hB.1 hB.2 hd] at hh
    have hh' : (P17++[E,13,8,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hsame : Q17=P17++[E] := by
    have hh : Q17++[13,8,12,12,0]=(P17++[E])++[13,8,12,12,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ17.symm.trans hrow17
    exact List.append_cancel_right hh
  have h17' : Accept (rightFrameAtCut r 17) (P17++[E,13,8,12,12,0]) (wordAt r 18++R 18) := by
    rw [←hrow17]
    exact h17
  let e := exitCarry P17 (lowInAt r 17)
  have he : e≤1 := prefix_bound r 17 P17 [E,13,8,12,12,0] (wordAt r 18++R 18) h17'
  have hcarry : (E+e)/10=1 := by
    simpa only [hsame,exit_append,exitCarry,e] using hQ17one
  exact select z c d e hz10 hz15 hc hd he hcarry

#print axioms phase15_large_sixteen_predecessors
end NeutralNineCap.EightBulkPhaseFifteenLargeSixteenPredecessors
