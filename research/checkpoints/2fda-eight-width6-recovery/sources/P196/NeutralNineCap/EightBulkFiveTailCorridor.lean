import P196.NeutralNineCap.EightBulkMatchedSixTail

/-! Collapse the surviving five-cell root suffix to its actual carry-aware
opening corridor. The old RootFour gate supplies the coefficient9 and the
actual first prefix carry. The old CapFive phase4 certificate supplies its
existing phase5 alphabet; no finite table is regenerated here.

The complete actual edges5 through10 feed the pending physical PreCropCarry
adapter. Its conclusion forces the earlier positive suffix path to be
unique. Prefix carries at phases2,4,6 remain unrestricted. This is not a
contradiction, a head-rigidity theorem, or a returned-cap construction.
-/
namespace NeutralNineCap.EightBulkFiveTailCorridor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCorridorActualEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkSevenTail
    `NeutralNineCap.EightBulkSevenTail.actual_edge))

/-- Every displayed carry is the normalization exit of the prefix in the
same displayed source row. There is no independently chosen carry stream. -/
structure Corridor (X : Nat → List Nat) (C : Nat → Nat)
    (P : List Nat) (a : Nat) : Prop where
  root_gate : a=9 ∧ exitCarry P (C 0)=1
  route : ∃ P1 P2 P3 P4 P5 P6 P7 : List Nat,
    X 1=P1++[10,1,2,5] ∧
    X 2=P2++[0,3,4,10] ∧
    X 3=P3++[3,7,5] ∧
    X 4=P4++[6,14,10] ∧
    X 5=P5++[11,6] ∧
    X 6=P6++[3,13] ∧
    X 7=P7++[7] ∧
    exitCarry P1 (C 1)=0 ∧
    exitCarry P3 (C 3)=0 ∧
    exitCarry P5 (C 5)=1 ∧
    exitCarry P7 (C 7)=0

private theorem positive1 (c : Nat) (hc : c≤1) :
    oddTail [10,1,2,5] c 5=[c,3,4,10,10] := by
  have hq : (10+c)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm]

private theorem positive2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [c,3,4,10] d 1 0=[c+3,7,5,2] := by
  have hq : (c+d)/10=0 := by omega
  have hm : c%10=c := by omega
  have hs : 3+c=c+3 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem positive3 (p c : Nat) (hp : p≤4) (hc : c≤1) :
    oddTail [p,7,5] c 2=[2*p+c,14,10,4] := by
  have hq : (p+c)/10=0 := by omega
  have hm : (p+c)%10=p+c := by omega
  have hp0 : p%10=p := by omega
  have hs : (p+c)+p=2*p+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hp0,hs]

private theorem positive4 (q c : Nat) (hq : q≤9) (hc : c≤1) :
    evenTail [q,14,10] c 0 4=
      [(q+1)%10+4+(q+c)/10,6,5] := by
  have hdiv : (q+c)/10≤1 := by omega
  have hm : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
  have hd : (14+(q+c)/10)/10=1 := by omega
  have hs : (4+(q+c)/10)+(q+1)%10=(q+1)%10+4+(q+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hm,hd,hs]

/-- A positive whole-clock return with this arbitrary full root prefix
must traverse the unique suffix corridor. The hypothesis retains the
complete physical edges0 through10, including the true phase7 crop.
No assumption about the unspecified prefixes or their widths is added. -/
theorem returning_full_five_tail_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : word 0++R 0=P++[a,0,1,1,4]) :
    Corridor (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) P a := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  change Corridor X C P a
  change X 0=P++[a,0,1,1,4] at hroot
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hgate := EightBulkMatchedSixTail.opening_five_tail_gate
    X C (fun _ => 9) hW P a hroot
  have hX0 : X 0=P++[9,0,1,1,4] := by
    simpa only [hgate.1] using hroot

  have hw0 := hW.window0
  rw [hX0] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [0,1,1,4] 9 (C 0) 1 0 9
  have h1 : X 1=P1++[10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    rw [hgate.2] at he
    change P1++[10,1,2,5,5]=X 1++[5] at he
    have hh : (P1++[10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [10,1,2,5] hx)

  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[c1,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [10,1,2,5] c1 5=X 2++[10] at he
    rw [positive1 c1 hc1] at he
    have hh : (P2++[c1,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [c1,3,4,10] hx)
  let p := c1+3
  have hp : p≤4 := by omega

  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [3,4,10] c1 (C 2) 1 0 9
  have h3 : X 3=P3++[p,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [c1,3,4,10] c2 1 0=X 3++[2] at he
    rw [positive2 c1 c2 hc1 hc2] at he
    have hh : (P3++[p,7,5])++[2]=X 3++[2] := by
      simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [p,7,5] hx)
  let q := 2*p+c3
  have hqlo : 6≤q := by dsimp only [q,p]; omega
  have hqhi : q≤9 := by omega

  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [p,7,5] (C 3) 2
  have h4 : X 4=P4++[q,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [p,7,5] c3 2=X 4++[4] at he
    rw [positive3 p c3 hp hc3] at he
    have hh : (P4++[q,14,10])++[4]=X 4++[4] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [q,14,10] hx)
  let b := (q+1)%10+4+(q+c4)/10

  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [14,10] q (C 4) 0 4 9
  have h5 : X 5=P5++[b,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [q,14,10] c4 0 4=X 5++[5] at he
    rw [positive4 q c4 hqhi hc4] at he
    have hh : (P5++[b,6])++[5]=X 5++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm

  have hqmem : [q,14,10]∈CapFive.ctails4 := by
    have hh : q=6 ∨ q=7 ∨ q=8 ∨ q=9 := by omega
    rcases hh with hq6|hq7|hq8|hq9
    · rw [hq6]; simp [CapFive.ctails4]
    · rw [hq7]; simp [CapFive.ctails4]
    · rw [hq8]; simp [CapFive.ctails4]
    · rw [hq9]; simp [CapFive.ctails4]
  have hgood := (CapFive.check4 [q,14,10] hqmem).2 ⟨c4,by omega⟩
  change Good CapFive.ctails5 5 (evenTail [q,14,10] c4 0 4) at hgood
  rw [positive4 q c4 hqhi hc4] at hgood
  have hmem : [b,6]∈CapFive.ctails5 := by
    have hh := hgood.2 (by rfl)
    exact hh
  have hb : b∈[4,5,11,12,13] := by
    simpa [CapFive.ctails5] using hmem

  have e5 := existingCorridorActualEdge k R hk h 5 (by decide)
  have e6 := existingCorridorActualEdge k R hk h 6 (by decide)
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  have hroot5 : wordAt 0 5++R 5=P5++[b,6] := h5
  have hf := EightBulkPreCropCarry.first_crop_precrop_carry 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) P5 b hb hroot5
    e5
    e6
    e7
    e8
    e9
    e10
  have hq6 : q=6 := by
    have hh : (q+1)%10+4+(q+c4)/10=11 := hf.1
    by_cases hq9 : q=9
    · have hd : (q+c4)/10≤1 := by omega
      have hm : (q+1)%10=0 := by omega
      omega
    · have hm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (q+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
  have hc10 : c1=0 := by
    dsimp only [q,p] at hq6
    omega
  have hc30 : c3=0 := by
    dsimp only [q,p] at hq6
    omega
  have hc5 : exitCarry P5 (C 5)=1 := by
    have he : lowInAt 0 5=C 5 := rfl
    simpa only [he] using hf.2.1
  have h5' : X 5=P5++[11,6] := by
    simpa only [hf.1] using h5

  have hw5 := hW.window5
  rw [h5'] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [11,6] (C 5) 5
  have h6 : X 6=P6++[3,13] := by
    have he := hP6.symm.trans hw5
    rw [hc5] at he
    change P6++[3,13,10]=X 6++[10] at he
    have hh : (P6++[3,13])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨P7,h7,hc7⟩ := hf.2.2
  have h7' : X 7=P7++[7] := h7
  have hc7' : exitCarry P7 (C 7)=0 := by
    have he : lowInAt 0 7=C 7 := rfl
    simpa only [he] using hc7
  refine ⟨hgate,P1,P2,P3,P4,P5,P6,P7,h1,?_,?_,?_,h5',h6,h7',hc10,hc30,hc5,hc7'⟩
  · simpa only [hc10] using h2
  · simpa only [p,hc10,Nat.zero_add] using h3
  · simpa only [hq6] using h4

/-- The full collar is retained in the prefix when the same suffix is
specified inside the free cap itself. Empty unspecified prefixes are allowed. -/
theorem returning_cap_five_tail_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,0,1,1,4]) :
    Corridor (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0)
      (word 0++P) a := by
  apply returning_full_five_tail_corridor k R hk h (word 0++P) a
  rw [hroot,List.append_assoc]

#print axioms returning_full_five_tail_corridor
#print axioms returning_cap_five_tail_corridor
end NeutralNineCap.EightBulkFiveTailCorridor
