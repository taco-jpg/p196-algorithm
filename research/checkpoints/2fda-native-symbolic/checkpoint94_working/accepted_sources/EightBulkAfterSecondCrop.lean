import P196.NeutralNineCap.EightBulkAfterCropTail

/-! The real three right-border tests after the second moving crop.
The earlier phase16_910_suffix result addresses one original-inlet branch;
this adapter retains arbitrary actual synthetic inlets and prefix carries.
No earlier finite table, trace, or cap census is reevaluated.
-/
namespace NeutralNineCap.EightBulkAfterSecondCrop

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private def frame16 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[2]⟩

private def frame17 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩

private def frame18 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[j],[],true,true,[5],[j],[],true,true,[],[5]⟩

private theorem small_terminal_options (z e : Nat) (hz : z≤18) (he : e≤1)
    (hlast : 4+(z+e)/10+z%10=5) : z=1 ∨ z=10 := by
  by_cases hz10 : z<10
  · have hm : z%10=z := Nat.mod_eq_of_lt hz10
    have hz1 : z≤1 := by omega
    have hd : (z+e)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hd : (z+e)/10=1 := by omega
    have hm : z%10=z-10 := by omega
    exact Or.inr (by omega)

private theorem window16 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 16) X Z) :
    window X (lowInAt r 16) 1 [exitCarry X (lowInAt r 16)]
      [highAAt r 16] []=Z++[2] := by
  change Accept (frame16 (lowInAt r 16) (highAAt r 16)) X Z at h
  have hb := exit_bound X (lowInAt r 16) (lowInAt_le r 16) h.1
  have he : exitCarry X (lowInAt r 16)=0 ∨ exitCarry X (lowInAt r 16)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,frame16,he] using h.2.2.1

private theorem window17 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 17) X Z) :
    window X (lowInAt r 17) 0 [2+exitCarry X (lowInAt r 17)] [] [2]=Z++[4] := by
  change Accept (frame17 (lowInAt r 17)) X Z at h
  have hb := exit_bound X (lowInAt r 17) (lowInAt_le r 17) h.1
  have he : exitCarry X (lowInAt r 17)=0 ∨ exitCarry X (lowInAt r 17)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,frame17,he] using h.2.2.1

private theorem window18 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 18) X Z) :
    window X (lowInAt r 18) 0 [4+exitCarry X (lowInAt r 18)]
      [highAAt r 18] []=Z++[5] := by
  change Accept (frame18 (lowInAt r 18) (highAAt r 18)) X Z at h
  have hb := exit_bound X (lowInAt r 18) (lowInAt_le r 18) h.1
  have he : exitCarry X (lowInAt r 18)=0 ∨ exitCarry X (lowInAt r 18)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,frame18,he] using h.2.2.1

/-- The penultimate phase16 coefficient is4,9,or13. In the9 branch the
carry is the actual low carry of the same prefix P, and it must be0.
All three complete actual edges and every spatial cut remain explicit. -/
theorem phase16_penultimate (r : Nat) (P : List Nat) (x : Nat)
    (X17 X18 X19 : List Nat)
    (h16 : Accept (rightFrameAtCut r 16) (P++[x,10]) X17)
    (h17 : Accept (rightFrameAtCut r 17) X17 X18)
    (h18 : Accept (rightFrameAtCut r 18) X18 X19) :
    x∈[4,9,13] ∧ (x=9 → exitCarry P (lowInAt r 16)=0) := by
  have hx : x≤18 := h16.1 x (by simp)
  let c := exitCarry P (lowInAt r 16)
  have hc : c≤1 := exit_bound P (lowInAt r 16) (lowInAt_le r 16)
    (fun a ha => h16.1 a (List.mem_append_left [x,10] ha))
  let b := (x+c)/10+(x+1)%10
  have hq : (x+c)/10≤1 := by omega
  have hm : (10+(x+c)/10)%10=(x+c)/10 := by omega
  have hd : (10+(x+c)/10)/10=1 := by omega
  have hpair : evenTail [x,10] c 1 0=[b,2] := by
    simp [evenTail,digits,exitCarry,hm,hd,b]
  have hw16 := window16 r (P++[x,10]) X17 h16
  obtain ⟨W,hW⟩ := even_window_split P [10] x (lowInAt r 16) 1 0 (highAAt r 16)
  have he16 : W++[b,2]=X17++[2] := by
    have hh := hW.symm.trans (by simpa only [Nat.zero_add] using hw16)
    change W++evenTail [x,10] c 1 0=X17++[2] at hh
    rw [hpair] at hh
    exact hh
  have hX17 : X17=W++[b] := by
    have hh : (W++[b])++[2]=X17++[2] := by
      simpa only [List.append_assoc,List.singleton_append] using he16
    exact (List.append_cancel_right hh).symm
  let d := exitCarry W (lowInAt r 17)
  have hd1 : d≤1 := exit_bound W (lowInAt r 17) (lowInAt_le r 17) (by
    intro a ha
    apply h17.1 a
    rw [hX17]
    exact List.mem_append_left [b] ha)
  have hw17 := window17 r X17 X18 h17
  rw [hX17] at hw17
  obtain ⟨V,hV⟩ := odd_window_split W [b] (lowInAt r 17) 2
  have he17 : V++[(b+d)%10+b%10,4+(b+d)/10]=X18++[4] := by
    have hh := hV.symm.trans hw17
    change V++[(b+d)%10+b%10,4+(b+d)/10]=X18++[4] at hh
    exact hh
  have he : 4+(b+d)/10=4 := by
    have hcat : (V++[(b+d)%10+b%10])++[4+(b+d)/10]=X18++[4] := by
      simpa only [List.append_assoc,List.singleton_append] using he17
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hcat
    simpa only [List.getLastD_concat] using hh
  have hbd : b+d<10 := by omega
  have hb : b<10 := by omega
  have hz : (b+d)%10+b%10=2*b+d := by
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb]
    omega
  have hX18 : X18=V++[2*b+d] := by
    rw [hz,he] at he17
    have hh : (V++[2*b+d])++[4]=X18++[4] := by
      simpa only [List.append_assoc,List.singleton_append] using he17
    exact (List.append_cancel_right hh).symm
  let e := exitCarry V (lowInAt r 18)
  have he1 : e≤1 := exit_bound V (lowInAt r 18) (lowInAt_le r 18) (by
    intro a ha
    apply h18.1 a
    rw [hX18]
    exact List.mem_append_left [2*b+d] ha)
  have hzb : 2*b+d≤18 := h18.1 (2*b+d) (by rw [hX18]; simp)
  have hw18 := window18 r X18 X19 h18
  rw [hX18] at hw18
  have hl := congrArg (fun L : List Nat => L.getLastD 0) hw18
  have hlast : 4+(2*b+d+e)/10+(2*b+d)%10=5 := by
    simpa only [existingEightOuterRawLast,Nat.add_zero,List.getLastD_concat,
      exit_append,exitCarry,e] using hl
  have ht : 2*b+d=1 ∨ 2*b+d=10 := small_terminal_options (2*b+d) e hzb he1 hlast
  have hb05 : b=0 ∨ b=5 := by rcases ht with ht|ht <;> omega
  have hqc : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have hxopts : x=4 ∨ x=9 ∨ x=13 := by
    rcases hb05 with hb0|hb5
    · change (x+c)/10+(x+1)%10=0 at hb0
      rcases hqc with hq0|hq1 <;> omega
    · change (x+c)/10+(x+1)%10=5 at hb5
      rcases hqc with hq0|hq1 <;> omega
  refine ⟨?_,?_⟩
  · simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hxopts
  · intro hx9
    change c=0
    have hbval : b=c := by
      dsimp only [b]
      rw [hx9]
      omega
    rcases hb05 with hb0|hb5 <;> omega

#print axioms phase16_penultimate
end NeutralNineCap.EightBulkAfterSecondCrop
