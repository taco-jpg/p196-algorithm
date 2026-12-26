import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveFiveClosing

/-! Exclude the original root suffix [15,5,5,1,4].
The final two actual rows force its preceding root cell to be at least14.
The first three actual opening rows force the prefix before11,10,6,5
to have exit0. Extending that same opening prefix gives the contradiction.
No shorter returned family or independent carry stream is introduced. -/
namespace NeutralNineCap.EightBulkFifteenFiveFiveExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkFiveFiveClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFifteenFiveFiveImageZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFivePredecessors
    `NeutralNineCap.EightBulkFiveFivePredecessors.long_image0))
macro "existingFifteenFiveFiveImageOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFivePredecessors
    `NeutralNineCap.EightBulkFiveFivePredecessors.long_image1))
macro "existingFifteenFiveFiveImageTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFivePredecessors
    `NeutralNineCap.EightBulkFiveFivePredecessors.long_image2))

private theorem image0 (c : Nat) (hc : c≤1) :
    evenTail [15,5,5,1,4] c 1 0=[11,10,6,5,5] := by
  have hq : (15+c)/10=1 := by omega
  rw [existingFifteenFiveFiveImageZero 15 c (by decide) hc]
  simp only [hq,Nat.reduceMod,Nat.reduceAdd]

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [11,10,6,5] c 5=[3+c,1,13,10,10] := by
  have hq : (11+c)/10=1 := by omega
  have hm : (11+c)%10=1+c := by omega
  rw [existingFifteenFiveFiveImageOne 11 c hq]
  simp only [hm,Nat.reduceAdd,Nat.reduceMod]
  have he : 1+c+2=3+c := by omega
  rw [he]

private theorem image2 (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [3+c,1,13,10] e 1 0=[4+c,5,5,2] := by
  have hq : (3+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  have heq : 1+0+(3+c)=4+c := by omega
  rw [existingFifteenFiveFiveImageTwo (3+c) e (by omega) he]
  simp only [hq,hm]
  rw [heq]

private theorem third_selection (c b d : Nat) (hc : c≤1)
    (he : 4+c=b) (hb : ThirdOptions b d) : c=0 := by
  rcases hb with h2|h4|h6|h7 <;> omega

private theorem opening_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,5,5,1,4]) :
    ∃ Q1 : List Nat,
      word 1++R 1=Q1++[11,10,6,5] ∧ exitCarry Q1 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hprofile := (returning_full_five_five_predecessor_options
    k R hk h P 15 hroot).2.2
  obtain ⟨Q3,_,_,b,_,_,hQ3,hb,_,_,_,_,_,_,_⟩ := hprofile
  change X 0=P++[15,5,5,1,4] at hroot
  change X 3=Q3++[b,5,5] at hQ3
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [5,5,1,4] 15 (C 0) 1 0 9
  have h1 : X 1=P1++[11,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [15,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 c0 hc0] at he
    have hh : (P1++[11,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [11,10,6,5] (C 1) 5
  have h2 : X 2=P2++[3+c1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [11,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[3+c1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,13,10] (3+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[4+c1,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [3+c1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[4+c1,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : P3++[4+c1]=Q3++[b] := by
    have hh : (P3++[4+c1])++[5,5]=(Q3++[b])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h3.symm.trans hQ3
    exact List.append_cancel_right hh
  have he : 4+c1=b := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hsame
    simpa only [List.getLastD_concat] using hh
  have hc10 := third_selection c1 b (exitCarry Q3 0) hc1 he hb
  exact ⟨P1,h1,hc10⟩

private theorem fifteen_closing_values (a q n : Nat)
    (h : ClosingOptions 15 a q n) : a=17 ∧ n=0 := by
  rcases h with h5|h6|h7|h9a|h9b|h14|h15|h16|h18 <;> omega

private theorem seventeen_mod (q : Nat) (hq : q≤1) :
    (17+q)%10=7+q := by omega

private theorem equal_extended_lengths (p u v : Nat)
    (hp : 3≤p) (hv : v=u+1) (he : v=1+p) : 3≤u := by omega

private theorem seven_sum_lower (q d : Nat) : 7≤7+q+d := by omega

private theorem double_seven_lower (D c u : Nat)
    (hD : 7≤D) (hu : 2*D+c=u) : 14≤u := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_zero_reset_last (T : List Nat) (D : Nat)
    (hz : (D+exitCarry T 0)/10=0) :
    aligned (T++[D]) 0 0=aligned T 0 0++[2*D+exitCarry T 0] := by
  have hlt : D+exitCarry T 0<10 := by omega
  have hm : (D+exitCarry T 0)%10=D+exitCarry T 0 := Nat.mod_eq_of_lt hlt
  have hd : D/10=0 := Nat.div_eq_of_lt (by omega)
  have hmD : D%10=D := Nat.mod_eq_of_lt (by omega)
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hmD,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem root_prefix_length (R0 P : List Nat)
    (hroot : word 0++R0=P++[15,5,5,1,4]) : 3≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hl := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hl
  omega

private theorem closing_predecessor_lower
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,5,5,1,4]) :
    ∃ P0 : List Nat, ∃ u : Nat,
      word 0++R 0=P0++[u,15,5,5,1,4] ∧ 14≤u := by
  obtain ⟨U,V,a,hX,_,_,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h P 15 hroot
  obtain ⟨ha17,hn0⟩ :=
    fifteen_closing_values a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,_,_,_,_⟩ := existingClosingActualWindows k R hk h
  have hUb : bounded U := fun z hz => hXb z (by
    rw [hX]
    exact List.mem_append_left _ hz)
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hUb
  change V=window U 1 1 [(17+q)%10] [highA 302] [] at hV
  rw [seventeen_mod q hq] at hV
  have hprefix' : aligned V 0 0=[9]++P := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hPlen : 3≤P.length := root_prefix_length (R 0) P hroot
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+P.length := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm] using hh
  have hUlen : 3≤U.length :=
    equal_extended_lengths P.length U.length V.length hPlen hVlen hVPlen
  have hUne : U≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hUlen
    exact (by decide : ¬(3≤0)) hUlen
  have hPne : P≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hPlen
    exact (by decide : ¬(3≤0)) hPlen
  rcases List.eq_nil_or_concat U with hz|⟨S,t,hU⟩
  · exact False.elim (hUne hz)
  · rw [List.concat_eq_append] at hU
    let T := window S 1 ((t+1)/10)
      [(t+exitCarry S 1)%10] [highA 302] []
    let D := 7+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [7+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [7+q] [highA 302] [] := by rw [hU]
        _=T++[D] := padded_window_append S t 1 (7+q) (highA 302)
    have hD : 7≤D := seven_sum_lower q ((t+1)%10)
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      simpa only [exitCarry] using hh
    have hrootimage : aligned T 0 0++[2*D+exitCarry T 0]=[9]++P := by
      calc
        aligned T 0 0++[2*D+exitCarry T 0] =
            aligned (T++[D]) 0 0 := (aligned_zero_reset_last T D hreset).symm
        _=aligned V 0 0 := by rw [hVT]
        _=[9]++P := hprefix'
    rcases List.eq_nil_or_concat P with hz|⟨P0,u,hP⟩
    · exact False.elim (hPne hz)
    · rw [List.concat_eq_append] at hP
      have heq : aligned T 0 0++[2*D+exitCarry T 0]=([9]++P0)++[u] := by
        simpa only [hP,List.append_assoc] using hrootimage
      have hu : 2*D+exitCarry T 0=u := by
        have hh := congrArg (fun L : List Nat => L.getLastD 0) heq
        simpa only [List.getLastD_concat] using hh
      refine ⟨P0,u,?_,double_seven_lower D (exitCarry T 0) u hD hu⟩
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot

private theorem high_first_image (u c : Nat)
    (hu : 14≤u) (hu18 : u≤18) (hc : c≤1) :
    evenTail [u,15,5,5,1,4] c 1 0=[u-3,11,10,6,5,5] := by
  have hq : (u+c)/10=1 := by omega
  have hm : (u+1)%10=u-9 := by omega
  have he : 6+(u-9)=u-3 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,he]

private theorem high_cell_cannot_reset (u c : Nat) (hu : 14≤u)
    (hz : (u-3+c)/10=0) : False := by
  omega

/-- The actual closing inverse and actual opening prefix exclude15
before the general5,5,1,4 root, for every positive whole-clock return. -/
theorem returning_full_not_fifteen_five_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,5,5,1,4]) : False := by
  obtain ⟨P0,u,hs0,hu⟩ := closing_predecessor_lower k R hk h P hroot
  obtain ⟨Q1,hQ1,hQzero⟩ := opening_prefix_zero k R hk h P hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P0++[u,15,5,5,1,4] at hs0
  change X 1=Q1++[11,10,6,5] at hQ1
  have hu18 : u≤18 := hW.source_bounded 0 (by decide) u (by rw [hs0]; simp)
  let c0 := exitCarry P0 (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P0 _ hs0
  obtain ⟨P1,hw0⟩ := even_window_split P0 [15,5,5,1,4] u (C 0) 1 0 9
  have h1 : X 1=P1++[u-3,11,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hs0,Nat.zero_add] using hW.window0)
    change P1++evenTail [u,15,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [high_first_image u c0 hu hu18 hc0] at he
    have hh : (P1++[u-3,11,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : Q1=P1++[u-3] := by
    have hh : Q1++[11,10,6,5]=(P1++[u-3])++[11,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hreset : (u-3+exitCarry P1 0)/10=0 := by
    rw [hsame,exit_append] at hQzero
    simpa only [exitCarry] using hQzero
  exact high_cell_cannot_reset u (exitCarry P1 0) hu hreset

theorem returning_cap_not_fifteen_five_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,5,5,1,4]) : False := by
  apply returning_full_not_fifteen_five_five k R hk h (word 0++P)
  simpa only [hroot,List.append_assoc]

private theorem remove_fifteen (z : Nat)
    (hz : z∈[5,6,7,9,14,15,16,18]) (hne : z≠15) :
    z∈[5,6,7,9,14,16,18] := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz ⊢
  omega

/-- Seven predecessor values remain. This is not a full55 exclusion. -/
theorem returning_full_five_five_seven_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,5,5,1,4]) :
    z∈[5,6,7,9,14,16,18] := by
  have hz := (returning_full_five_five_predecessor_options k R hk h P z hroot).1
  have hne : z≠15 := by
    intro he
    subst z
    exact returning_full_not_fifteen_five_five k R hk h P hroot
  exact remove_fifteen z hz hne

#print axioms returning_full_not_fifteen_five_five
#print axioms returning_cap_not_fifteen_five_five
#print axioms returning_full_five_five_seven_predecessors
end NeutralNineCap.EightBulkFifteenFiveFiveExclusion
