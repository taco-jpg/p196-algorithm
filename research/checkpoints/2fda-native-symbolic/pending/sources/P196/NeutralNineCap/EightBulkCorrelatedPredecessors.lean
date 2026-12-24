import Lean.PrivateName
import P196.NeutralNineCap.EightBulkRootPredecessorAlphabet
import P196.NeutralNineCap.EightBulkTenRefinedPredecessors

/-! Correlated predecessors for surviving root branches. Every compared carry
is the exit of a prefix of the same actual row. The root10 branch is reused. -/
namespace NeutralNineCap.EightBulkCorrelatedPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCorrelatedFirstPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_single_prefix))
macro "existingCorrelatedFirstPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_pair))
macro "existingCorrelatedOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd1_single))
macro "existingCorrelatedEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even2_single))
macro "existingCorrelatedOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd3_quad))
macro "existingCorrelatedEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even4_quad))

private theorem small_phase_three_options (d c e : Nat)
    (hd : d=3 ∨ d=4 ∨ d=5) (hc : c≤1) (he : e≤1)
    (h : (2*d+c)%10+6+(2*d+c+e)/10=11 ∨
         (2*d+c)%10+6+(2*d+c+e)/10=16) :
    d=4 ∧ c=1 ∧ e=1 := by
  rcases hd with rfl|rfl|rfl
  · have hm : (2*3+c)%10=2*3+c := Nat.mod_eq_of_lt (by omega)
    have hq : (2*3+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · by_cases hc0 : c=0
    · have hm : (2*4+c)%10=8 := by omega
      have hq : (2*4+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hc1 : c=1 := by omega
      have hm : (2*4+c)%10=9 := by omega
      have hq : (2*4+c+e)/10=e := by omega
      omega
  · have hm : (2*5+c)%10=c := by omega
    have hq : (2*5+c+e)/10=1 := by omega
    omega

private theorem phase_three_small (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hd : d=3 ∨ d=4 ∨ d=5)
    (hsource : word 3++R 3=P++[d,3,7,5]) :
    d=4 ∧ exitCarry P 0=1 ∧
      ∃ P4, word 4++R 4=P4++[9,6,14,10] ∧ exitCarry P4 1=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[d,3,7,5] at hsource
  let c := exitCarry P (C 3)
  have hc : c≤1 := exit_bound P (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [hsource]
    exact List.mem_append_left [d,3,7,5] ha)
  have hd5 : d≤5 := by omega
  have hm : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hm' : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hq : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
  let w := 2*d+c
  have hw18 : w≤18 := by dsimp only [w]; omega
  have hsum : d+c+d=w := by dsimp only [w]; omega
  have hw3 := hW.window3
  rw [hsource] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P [d,3,7,5] (C 3) 2
  have h4 : X 4=P4++[w,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [d,3,7,5] c 2=X 4++[4] at he
    have hf : oddTail [d,3,7,5] c 2=[w,6,14,10,4] := by
      simpa only [hm,hm',hq,hsum,Nat.add_zero] using
        existingCorrelatedOddThree d c (by omega) hc
    rw [hf] at he
    have hh : (P4++[w,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P4 (C 4)
  have he : e≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [w,6,14,10] ha)
  let L := w%10+6+(w+e)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6,14,10] w (C 4) 0 4 9
  have h5 : X 5=P5++[L,11,6] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [w,6,14,10] e 0 4=X 5++[5] at hh
    have hf := existingCorrelatedEvenFour w 0 e hw18 (by decide) he
    simp only [Nat.add_zero] at hf
    rw [hf] at hh
    have hcat : (P5++[L,11,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hcat).symm
  have hs5 : wordAt 0 5++R 5=(P5++[L])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  obtain ⟨Q5,b,_,_,_,_,_,hb,hbo,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[L]) hs5
      (existingCorridorMiddleEdge k R hk h 5 (by decide))
      (existingCorridorMiddleEdge k R hk h 6 (by decide))
      (existingCorridorMiddleEdge k R hk h 7 (by decide))
      (existingCorridorMiddleEdge k R hk h 8 (by decide))
      (existingCorridorMiddleEdge k R hk h 9 (by decide))
      (existingCorridorMiddleEdge k R hk h 10 (by decide))
      (existingCorridorMiddleEdge k R hk h 11 (by decide))
      (existingCorridorMiddleEdge k R hk h 12 (by decide))
  have hLb : L=b := by
    have hcat : (P5++[L])++[11,6]=(Q5++[b])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hb
    have hp := List.append_cancel_right hcat
    simpa only [List.getLastD_concat] using congrArg (fun A : List Nat => A.getLastD 0) hp
  have hopts : L=11 ∨ L=16 := by
    rcases hbo with h11|h16
    · exact Or.inl (hLb.trans h11.1)
    · exact Or.inr (hLb.trans h16.1)
  have hsmall := small_phase_three_options d c e hd hc he (by
    simpa only [L,w] using hopts)
  refine ⟨hsmall.1,hsmall.2.1,P4,?_,hsmall.2.2⟩
  simpa only [w,hsmall.1,hsmall.2.1,Nat.reduceMul,Nat.reduceAdd] using h4

private theorem phase_one_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (u : Nat) (hu : u=1 ∨ u=6)
    (hsource : word 1++R 1=P1++[u,10,1,2,5]) :
    (u=1 ∧ exitCarry P1 0=1 ∨ u=6 ∧ exitCarry P1 0=0) ∧
      ∃ P3 P4, word 3++R 3=P3++[4,3,7,5] ∧ exitCarry P3 0=1 ∧
        word 4++R 4=P4++[9,6,14,10] ∧ exitCarry P4 1=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[u,10,1,2,5] at hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [hsource]
    exact List.mem_append_left [u,10,1,2,5] ha)
  let v := 2*u+c1+1
  have hv : v≤18 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [u,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[v,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [u,10,1,2,5] c1 5=X 2++[10] at he
    rw [existingCorrelatedOddOne u c1 (by omega) hc1] at he
    have hh : (P2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] ha)
  let d := v%10+(v+c2)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=P3++[d,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingCorrelatedEvenTwo v c2 hv hc2] at he
    have hh : (P3++[d,3,7,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hform : (u=1 ∧ d=3+c1) ∨ (u=6 ∧ d=4+c1) := by
    rcases hu with hu1|hu6
    · have hv' : v=3+c1 := by dsimp only [v]; omega
      have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
      have hq : (v+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl ⟨hu1,by dsimp only [d]; omega⟩
    · have hv' : v=13+c1 := by dsimp only [v]; omega
      have hm : v%10=v-10 := by omega
      have hq : (v+c2)/10=1 := by omega
      exact Or.inr ⟨hu6,by dsimp only [d]; omega⟩
  have hd : d=3 ∨ d=4 ∨ d=5 := by omega
  obtain ⟨hd4,hc3,P4,h4,hc4⟩ := phase_three_small k R hk h P3 d hd h3
  refine ⟨?_,P3,P4,?_,hc3,h4,hc4⟩
  · rcases hform with ⟨hu1,hdf⟩|⟨hu6,hdf⟩
    · exact Or.inl ⟨hu1,by change c1=1; omega⟩
    · exact Or.inr ⟨hu6,by change c1=0; omega⟩
  · simpa only [hd4] using h3

private theorem odd_one_pair (s u c : Nat)
    (hu : u≤8) (hq : (s+c)/10≤1) :
    oddTail [s,u,10,1,2,5] c 5=
      [(s+c)%10+s%10,2*u+(s+c)/10+1,0,3,4,10,10] := by
  have hm : (u+(s+c)/10)%10=u+(s+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hz : (u+(s+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  have hz' : (u+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : (u+(s+c)/10)+(u+1)=2*u+(s+c)/10+1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hz,hm',hz',hs]

private theorem even_two_pair (t b c : Nat)
    (ht : t≤18) (hb : b=4 ∨ b=13) (hc : c≤1) :
    evenTail [t,b,0,3,4,10] c 1 0=
      [b%10+(t+c)/10+(t+b/10)%10,4,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  rcases hb with rfl|rfl
  · have hm : (4+(t+c)/10)%10=4+(t+c)/10 := Nat.mod_eq_of_lt (by omega)
    have hz : (4+(t+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hm,hz]
  · have hm : (13+(t+c)/10)%10=3+(t+c)/10 := by omega
    have hz : (13+(t+c)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hm,hz]

private theorem odd_three_pair (L c : Nat) (hq : (L+c)/10=1) :
    oddTail [L,4,3,7,5] c 2=
      [(L+c)%10+L%10,9,6,14,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem arithmetic_predecessor
    (a u c0 c1 c2 c3 c4 s t b L : Nat)
    (ha : a≤18) (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (ht18 : t≤18)
    (hs : s=u+(a+c0)/10+(a+1)%10)
    (hq : (u=1 ∧ (s+c1)/10=1) ∨ (u=6 ∧ (s+c1)/10=0))
    (ht : t=(s+c1)%10+s%10)
    (hb : b=2*u+(s+c1)/10+1)
    (hL : L=b%10+(t+c2)/10+(t+b/10)%10)
    (hcarry3 : (L+c3)/10=1)
    (hcarry4 : ((L+c3)%10+L%10+c4)/10=1) :
    (u=1 ∧ (a=7 ∨ a=16)) ∨ (u=6 ∧ (a=0 ∨ a=9)) := by
  have haQ : (a+c0)/10≤1 := by omega
  rcases hq with ⟨hu,hq⟩|⟨hu,hq⟩
  · have hb4 : b=4 := by omega
    have hs11 : s≤11 := by omega
    have hslt : s<10 := by
      apply Classical.byContradiction
      intro hh
      have hsge : 10≤s := by omega
      have hm : s%10=s-10 := by omega
      have hm' : (s+c1)%10=s+c1-10 := by omega
      have ht3 : t≤3 := by omega
      have htq : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
      rw [hb4] at hL
      simp only [Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] at hL
      omega
    have hs9 : s=9 := by omega
    have hF : (a+c0)/10+(a+1)%10=8 := by omega
    refine Or.inl ⟨hu,?_⟩
    by_cases ha9 : a=9
    · have hm : (a+1)%10=0 := by omega
      omega
    · by_cases hal : a<9
      · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        exact Or.inl (by omega)
      · have hm : (a+1)%10=a-9 := by omega
        have hd : (a+c0)/10=1 := by omega
        exact Or.inr (by omega)
  · have hb13 : b=13 := by omega
    have hs6 : 6≤s := by omega
    have hslt : s<10 := by omega
    have hsm : s%10=s := Nat.mod_eq_of_lt hslt
    have hsq : s+c1<10 := by omega
    have hsm' : (s+c1)%10=s+c1 := Nat.mod_eq_of_lt hsq
    have htform : t=2*s+c1 := by omega
    have htlo : 12≤t := by omega
    have htq : (t+c2)/10=1 := by omega
    have htm : (t+1)%10=t-9 := by omega
    have hLform : L=t-5 := by
      rw [hb13] at hL
      simp only [Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] at hL
      omega
    have hLlo : 7≤L := by omega
    have hLhi : L≤13 := by omega
    have hLlt : L<10 := by
      apply Classical.byContradiction
      intro hh
      have hLge : 10≤L := by omega
      have hm : L%10=L-10 := by omega
      have hm' : (L+c3)%10=L+c3-10 := by omega
      have hsmall : (L+c3)%10+L%10+c4<10 := by omega
      have hz : ((L+c3)%10+L%10+c4)/10=0 := Nat.div_eq_of_lt hsmall
      omega
    have hL9 : L=9 := by omega
    have ht14 : t=14 := by omega
    have hs7 : s=7 := by omega
    have hF : (a+c0)/10+(a+1)%10=1 := by omega
    refine Or.inr ⟨hu,?_⟩
    by_cases ha9 : a=9
    · exact Or.inr ha9
    · by_cases hal : a<9
      · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        exact Or.inl (by omega)
      · have hm : (a+1)%10=a-9 := by omega
        have hd : (a+c0)/10=1 := by omega
        omega

private theorem root_one_six_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a u : Nat) (hu : u=1 ∨ u=6)
    (hroot : word 0++R 0=P++[a,10+u,9,0,1,1,4]) :
    (u=1 ∧ (a=7 ∨ a=16)) ∨ (u=6 ∧ (a=0 ∨ a=9)) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[a])++[10+u,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q1,hQ1⟩ := existingCorrelatedFirstPrefix k R hk h (P++[a]) u (by omega) hr
  obtain ⟨ho,Q3,Q4,hQ3,hcQ3,hQ4,hcQ4⟩ :=
    phase_one_corridor k R hk h Q1 u hu hQ1
  change X 0=P++[a,10+u,9,0,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [a,10+u,9,0,1,1,4] hz)
  let s := u+(a+c0)/10+(a+1)%10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [10+u,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,u,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,10+u,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [existingCorrelatedFirstPair a u c0 ha (by omega) hc0] at he
    have hh : (V1++[s,u,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,u,10,1,2,5] hz)
  have hs18 : s≤18 := hW.source_bounded 1 (by decide) s (by rw [h1]; simp)
  have hprefix1 : Q1=V1++[s] := by
    have hh : Q1++[u,10,1,2,5]=(V1++[s])++[u,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hqo : (u=1 ∧ (s+c1)/10=1) ∨ (u=6 ∧ (s+c1)/10=0) := by
    rw [hprefix1,exit_append] at ho
    simpa only [exitCarry,c1,C] using ho
  let q := (s+c1)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let t := (s+c1)%10+s%10
  let b := 2*u+q+1
  have hb : b=4 ∨ b=13 := by dsimp only [b,q]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,u,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[t,b,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,u,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one_pair s u c1 (by omega) hq] at he
    have hh : (V2++[t,b,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [t,b,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,b,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := b%10+(t+c2)/10+(t+b/10)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [b,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=V3++[L,4,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [t,b,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two_pair t b c2 ht18 hb hc2] at he
    have hh : (V3++[L,4,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left [L,4,3,7,5] hz)
  have hprefix3 : Q3=V3++[L] := by
    have hh : Q3++[4,3,7,5]=(V3++[L])++[4,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hcarry3 : (L+c3)/10=1 := by
    rw [hprefix3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  let A := (L+c3)%10+L%10
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨V4,hV4⟩ := odd_window_split V3 [L,4,3,7,5] (C 3) 2
  have h4 : X 4=V4++[A,9,6,14,10] := by
    have he := hV4.symm.trans hw3
    change V4++oddTail [L,4,3,7,5] c3 2=X 4++[4] at he
    rw [odd_three_pair L c3 hcarry3] at he
    have hh : (V4++[A,9,6,14,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := exit_bound V4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left [A,9,6,14,10] hz)
  have hprefix4 : Q4=V4++[A] := by
    have hh : Q4++[9,6,14,10]=(V4++[A])++[9,6,14,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ4.symm.trans h4
    exact List.append_cancel_right hh
  have hcarry4 : (A+c4)/10=1 := by
    rw [hprefix4,exit_append] at hcQ4
    simpa only [exitCarry,c4,C] using hcQ4
  exact arithmetic_predecessor a u c0 c1 c2 c3 c4 s t b L
    ha hc0 hc1 hc2 hc3 hc4 ht18 rfl hqo rfl rfl rfl hcarry3 hcarry4

/-- One correlated language for the actual two coefficients before the
surviving five-tail. The root10 case is the already established consumer. -/
theorem returning_full_correlated_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a b : Nat)
    (hroot : word 0++R 0=P++[a,b,9,0,1,1,4]) :
    b∈[10,11,13,15,16,17] ∧
      (b=10 → a=8 ∨ a=17) ∧
      (b=11 → a=7 ∨ a=16) ∧
      (b=16 → a=0 ∨ a=9) := by
  have hr : word 0++R 0=(P++[a])++[b,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  refine ⟨EightBulkRootPredecessorAlphabet.returning_full_root_predecessor_options
    k R hk h (P++[a]) b hr,?_,?_,?_⟩
  · intro hb
    apply EightBulkTenRefinedPredecessors.returning_full_ten_predecessor_eight_seventeen
      k R hk h P a
    simpa only [hb] using hroot
  · intro hb
    have hr1 : word 0++R 0=P++[a,10+1,9,0,1,1,4] := by
      simpa only [hb,Nat.reduceAdd] using hroot
    have ho := root_one_six_options k R hk h P a 1 (Or.inl rfl) hr1
    rcases ho with ⟨_,ha⟩|⟨hn,_⟩
    · exact ha
    · omega
  · intro hb
    have hr6 : word 0++R 0=P++[a,10+6,9,0,1,1,4] := by
      simpa only [hb,Nat.reduceAdd] using hroot
    have ho := root_one_six_options k R hk h P a 6 (Or.inr rfl) hr6
    rcases ho with ⟨hn,_⟩|⟨_,ha⟩
    · omega
    · exact ha

/-- The full bulk remains in the unspecified prefix for the free-cap form. -/
theorem returning_cap_correlated_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a b : Nat) (hroot : R 0=P++[a,b,9,0,1,1,4]) :
    b∈[10,11,13,15,16,17] ∧
      (b=10 → a=8 ∨ a=17) ∧
      (b=11 → a=7 ∨ a=16) ∧
      (b=16 → a=0 ∨ a=9) := by
  apply returning_full_correlated_predecessors k R hk h (word 0++P) a b
  rw [hroot,List.append_assoc]

#print axioms returning_full_correlated_predecessors
#print axioms returning_cap_correlated_predecessors
end NeutralNineCap.EightBulkCorrelatedPredecessors
