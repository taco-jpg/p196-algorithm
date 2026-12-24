import P196.NeutralNineCap.EightBulkFiveTailCorridor

/-! Tailward constraints for the surviving five-tail branch. Every carry
is the exit of a prefix in its actual source row. The true phase7 crop
and complete physical edges through10 enter through PreCropCarry.
Only symbolic division/remainder identities and existing window splits
are used; no finite table, root census, or transition scan is introduced.
-/
namespace NeutralNineCap.EightBulkCorridorPredecessors

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem odd3_quad (d c : Nat) (hd : d≤18) (hc : c≤1) :
    oddTail [d,3,7,5] c 2=
      [(d+c)%10+d%10,6+(d+c)/10,14,10,4] := by
  have hq : (d+c)/10≤1 := by omega
  have hm : (3+(d+c)/10)%10=3+(d+c)/10 := by omega
  have hz : (3+(d+c)/10)/10=0 := by omega
  have hs : (3+(d+c)/10)+3=6+(d+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hz,hs]

private theorem even4_quad (u q e : Nat) (hu : u≤18) (hq : q≤1) (he : e≤1) :
    evenTail [u,6+q,14,10] e 0 4=
      [u%10+6+q+(u+e)/10,11+q,6,5] := by
  have hr : (u+e)/10≤1 := by omega
  have hm : (6+q+(u+e)/10)%10=6+q+(u+e)/10 := by omega
  have hz : (6+q+(u+e)/10)/10=0 := by omega
  have hh : (6+q+1)%10=7+q := by omega
  have hd : (6+q+1)/10=0 := by omega
  have hs : (6+q+(u+e)/10)+u%10=u%10+6+q+(u+e)/10 := by omega
  have hs' : 4+(7+q)=11+q := by omega
  simp [evenTail,digits,exitCarry,hm,hz,hh,hd,hs,hs']

/-- A phase3 predecessor of the surviving [3,7,5] suffix is constrained
by the same actual prefix carries and the complete following crop. -/
theorem phase_three_predecessor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat)
    (hsource : word 3++R 3=P++[d,3,7,5]) :
    d≤9 ∧ d≠0 ∧ d≠5 ∧ (d=1 → exitCarry P 0=1) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[d,3,7,5] at hsource
  have hd : d≤18 := by
    apply hW.source_bounded 3 (by decide) d
    rw [hsource]
    simp
  let c := exitCarry P (C 3)
  have hc : c≤1 := exit_bound P (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [hsource]
    exact List.mem_append_left [d,3,7,5] hx)
  let q := (d+c)/10
  let u := (d+c)%10+d%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hu : u≤18 := by
    have h1 := Nat.mod_lt (d+c) (show 0<10 by decide)
    have h2 := Nat.mod_lt d (show 0<10 by decide)
    dsimp only [u]
    omega
  have hw3 := hW.window3
  rw [hsource] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P [d,3,7,5] (C 3) 2
  have h4 : X 4=P4++[u,6+q,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [d,3,7,5] c 2=X 4++[4] at he
    rw [odd3_quad d c hd hc] at he
    have hh : (P4++[u,6+q,14,10])++[4]=X 4++[4] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P4 (C 4)
  have he : e≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [u,6+q,14,10] hx)
  let L := u%10+6+q+(u+e)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6+q,14,10] u (C 4) 0 4 9
  have h5 : X 5=P5++[L,11+q,6] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [u,6+q,14,10] e 0 4=X 5++[5] at hh
    rw [even4_quad u q e hu hq he] at hh
    have hh' : (P5++[L,11+q,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hb : 11+q∈[4,5,11,12,13] := by
    have hh : q=0 ∨ q=1 := by omega
    rcases hh with hq0|hq1
    · rw [hq0]; simp
    · rw [hq1]; simp
  have e5 := existingCorridorActualEdge k R hk h 5 (by decide)
  have e6 := existingCorridorActualEdge k R hk h 6 (by decide)
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  have hroot5 : wordAt 0 5++R 5=(P5++[L])++[11+q,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  have hf := EightBulkPreCropCarry.first_crop_precrop_carry 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11)
    (P5++[L]) (11+q) hb hroot5 e5 e6 e7 e8 e9 e10
  have hq0 : q=0 := by
    have hb11 := hf.1
    omega
  have hsmall : d+c≤9 := by
    have hh : (d+c)/10=0 := hq0
    omega
  have hum : u=2*d+c := by
    dsimp only [u]
    omega
  let z := exitCarry P5 (C 5)
  have hz : z≤1 := exit_bound P5 (C 5) (hW.low_binary 5 (by decide)) (by
    intro x hx
    apply hW.source_bounded 5 (by decide) x
    rw [h5]
    exact List.mem_append_left [L,11+q,6] hx)
  have hcarry : (L+z)/10=1 := by
    have hi : lowInAt 0 5=C 5 := rfl
    simpa only [hi,exit_append,exitCarry] using hf.2.1
  have hn0 : d≠0 := by
    intro hd0
    have hb' : u≤1 := by omega
    dsimp only [L] at hcarry
    omega
  have hn5 : d≠5 := by
    intro hd5
    have hb' : 10≤u ∧ u≤11 := by omega
    dsimp only [L] at hcarry
    omega
  have hone : d=1 → c=1 := by
    intro hd1
    by_cases hc0 : c=0
    · have hu2 : u=2 := by omega
      dsimp only [L] at hcarry
      omega
    · omega
  exact ⟨by omega,hn0,hn5,hone⟩

private theorem first_single (u c : Nat) (hu : u≤8) (hc : c≤1) :
    evenTail [10+u,9,0,1,1,4] c 1 0=[u,10,1,2,5,5] := by
  have hq : (10+u+c)/10=1 := by omega
  have hm : (10+u)%10=u := by omega
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem first_pair (a u c : Nat) (ha : a≤18) (hu : u≤8) (hc : c≤1) :
    evenTail [a,10+u,9,0,1,1,4] c 1 0=
      [u+(a+c)/10+(a+1)%10,u,10,1,2,5,5] := by
  have hca : (a+c)/10≤1 := by omega
  have hq : (10+u+(a+c)/10)/10=1 := by omega
  have hm : (10+u+(a+c)/10)%10=u+(a+c)/10 := by omega
  have hh : (10+u)%10=u := by omega
  have hd : (10+u)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hh,hd]

private theorem odd1_single (u c : Nat) (hu : u≤8) (hc : c≤1) :
    oddTail [u,10,1,2,5] c 5=[2*u+c+1,0,3,4,10,10] := by
  have hq : (u+c)/10=0 := by omega
  have hm : (u+c)%10=u+c := by omega
  have hh : (u+1)%10=u+1 := by omega
  have hs : (u+c)+(u+1)=2*u+c+1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hh,hs]

private theorem even2_single (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,0,3,4,10] c 1 0=
      [v%10+(v+c)/10,3,7,5,2] := by
  have hq : (v+c)/10≤1 := by omega
  have hm : ((v+c)/10)%10=(v+c)/10 := by omega
  have hz : ((v+c)/10)/10=0 := by omega
  have hs : (v+c)/10+v%10=v%10+(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hm,hz,hs]

private theorem first_single_prefix (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat) (hu : u≤8)
    (hroot : word 0++R 0=P++[10+u,9,0,1,1,4]) :
    ∃ P1, word 1++R 1=P1++[u,10,1,2,5] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[10+u,9,0,1,1,4] at hroot
  have hc : exitCarry P (C 0)≤1 := exit_bound P (C 0)
    (hW.low_binary 0 (by decide)) (by
      intro x hx
      apply hW.source_bounded 0 (by decide) x
      rw [hroot]
      exact List.mem_append_left [10+u,9,0,1,1,4] hx)
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [9,0,1,1,4] (10+u) (C 0) 1 0 9
  have hh := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
  rw [first_single u (exitCarry P (C 0)) hu hc] at hh
  have he : (P1++[u,10,1,2,5])++[5]=X 1++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
  exact ⟨P1,(List.append_cancel_right he).symm⟩

private theorem phase_one_carries (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (u : Nat) (hu : u≤8)
    (hsource : word 1++R 1=P1++[u,10,1,2,5]) :
    (u=2 → exitCarry P1 0=1) ∧ (u=6 → exitCarry P1 0=0) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[u,10,1,2,5] at hsource
  let c := exitCarry P1 (C 1)
  have hc : c≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [hsource]
    exact List.mem_append_left [u,10,1,2,5] hx)
  let v := 2*u+c+1
  have hv : v≤18 := by omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [u,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[v,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [u,10,1,2,5] c 5=X 2++[10] at he
    rw [odd1_single u c hu hc] at he
    have hh : (P2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P2 (C 2)
  have he : e≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] hx)
  let w := v%10+(v+e)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=P3++[w,3,7,5] := by
    have hh := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [v,0,3,4,10] e 1 0=X 3++[2] at hh
    rw [even2_single v e hv he] at hh
    have hh' : (P3++[w,3,7,5])++[2]=X 3++[2] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hn5 := (phase_three_predecessor k R hk h P3 w h3).2.2.1
  constructor
  · intro hu2
    change c=1
    by_cases hc0 : c=0
    · apply False.elim
      apply hn5
      dsimp only [w,v]
      omega
    · omega
  · intro hu6
    change c=0
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      apply False.elim
      apply hn5
      dsimp only [w,v]
      omega

/-- The actual phase1 prefix carry is forced at two surviving outer
root coefficients. The prefix itself is retained in the conclusion. -/
theorem root_last_prefix_carries (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat) (hu : u≤8)
    (hroot : word 0++R 0=P++[10+u,9,0,1,1,4]) :
    ∃ P1, word 1++R 1=P1++[u,10,1,2,5] ∧
      (u=2 → exitCarry P1 0=1) ∧ (u=6 → exitCarry P1 0=0) := by
  obtain ⟨P1,h1⟩ := first_single_prefix k R hk h P u hu hroot
  exact ⟨P1,h1,phase_one_carries k R hk h P1 u hu h1⟩

/-- The coefficient before12 or16 in the surviving five-tail branch
lies in a strict range. The implication is derived from the actual phase1
carry of the same displayed prefix, not a freely selected Boolean inlet. -/
theorem root_two_prefix_ranges (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a u : Nat) (hu : u≤8)
    (hroot : word 0++R 0=P++[a,10+u,9,0,1,1,4]) :
    a≤18 ∧
    (u=2 → (6≤a ∧ a≤8) ∨ (15≤a ∧ a≤18)) ∧
    (u=6 → a≤2 ∨ (9≤a ∧ a≤11)) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,10+u,9,0,1,1,4] at hroot
  have ha : a≤18 := by
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    simp
  let c := exitCarry P (C 0)
  have hc : c≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [a,10+u,9,0,1,1,4] hx)
  let s := u+(a+c)/10+(a+1)%10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [10+u,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,u,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,10+u,9,0,1,1,4] c 1 0=X 1++[5] at he
    rw [first_pair a u c ha hu hc] at he
    have hh : (V1++[s,u,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hroot' : word 0++R 0=(P++[a])++[10+u,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P1,hP1,hc2,hc6⟩ := root_last_prefix_carries k R hk h (P++[a]) u hu hroot'
  have hprefix : P1=V1++[s] := by
    have hh := hP1.symm.trans h1
    have he : P1++[u,10,1,2,5]=(V1++[s])++[u,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact List.append_cancel_right he
  let e := exitCarry V1 0
  have he : e≤1 := exit_bound V1 0 (by decide) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [s,u,10,1,2,5] hx)
  have hcarry : exitCarry P1 0=(s+e)/10 := by
    rw [hprefix,exit_append]
    rfl
  refine ⟨ha,?_,?_⟩
  · intro hu2
    have hh : (s+e)/10=1 := by
      rw [←hcarry]
      exact hc2 hu2
    dsimp only [s] at hh
    omega
  · intro hu6
    have hh : (s+e)/10=0 := by
      rw [←hcarry]
      exact hc6 hu6
    dsimp only [s] at hh
    omega

#print axioms phase_three_predecessor
#print axioms root_last_prefix_carries
#print axioms root_two_prefix_ranges
end NeutralNineCap.EightBulkCorridorPredecessors
