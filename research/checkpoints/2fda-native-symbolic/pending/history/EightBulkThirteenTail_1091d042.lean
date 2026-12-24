import P196.NeutralNineCap.EightBulkTwelvePredecessors
import P196.NeutralNineCap.EightBulkThirteenPredecessors
import P196.NeutralNineCap.EightBulkSixTwelveTail

/-! Arbitrary-prefix exclusion of the complete root13 branch.
The extra predecessor comes from the actual retained bulk, and the
correlated physical continuation includes both crops and edge20. -/
namespace NeutralNineCap.EightBulkThirteenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem even_zero (p a c : Nat) (hp : p≤18) (hc : c≤1)
    (ha : a=1 ∨ a=10) :
    evenTail [p,a,13,9,0,1,1,4] c 1 0=
      [(a+(p+c)/10)%10+(p+(a+1)/10)%10,5,3,10,1,2,5,5] := by
  have hq : (p+c)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hm : (1+(p+c)/10)%10=1+(p+c)/10 := Nat.mod_eq_of_lt (by omega)
    have hd : (1+(p+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hm,hd]
  · have hm : (10+(p+c)/10)%10=(p+c)/10 := by omega
    have hd : (10+(p+c)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_one (r c : Nat) (hsmall : r+c<10) :
    oddTail [r,5,3,10,1,2,5] c 5=[2*r+c,10,7,0,3,4,10,10] := by
  have hm : (r+c)%10=r+c := Nat.mod_eq_of_lt hsmall
  have hd : (r+c)/10=0 := Nat.div_eq_of_lt hsmall
  have hm' : r%10=r := Nat.mod_eq_of_lt (by omega)
  have hs : r+c+r=2*r+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hs]

private theorem even_two (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,10,7,0,3,4,10] c 1 0=
      [(t+c)/10+(t+1)%10,8,7,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (10+(t+c)/10)%10=(t+c)/10 := by omega
  have hd : (10+(t+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_three (L c : Nat) (hsmall : L+c<10) :
    oddTail [L,8,7,3,7,5] c 2=[2*L+c,16,14,6,14,10,4] := by
  have hm : (L+c)%10=L+c := Nat.mod_eq_of_lt hsmall
  have hd : (L+c)/10=0 := Nat.div_eq_of_lt hsmall
  have hm' : L%10=L := Nat.mod_eq_of_lt (by omega)
  have hs : L+c+L=2*L+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hs]

private theorem even_four (N c : Nat) (hN : N≤18) (hc : c≤1) :
    evenTail [N,16,14,6,14,10] c 0 4=
      [6+(N+c)/10+(N+1)%10,12,11,11,6,5] := by
  have hq : (N+c)/10≤1 := by omega
  have hm : (16+(N+c)/10)%10=6+(N+c)/10 := by omega
  have hd : (16+(N+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem zero_quotient_lt (a : Nat) (h : a/10=0) : a<10 := by omega

private theorem D_lower (N c : Nat) : 6≤6+(N+c)/10+(N+1)%10 := by omega

private theorem only_six (D c : Nat) (hD : 6≤D)
    (h : D=0 ∨ D=1 ∨ (D=4 ∧ c=1) ∨ D=5 ∨ (D=6 ∧ c=0)) :
    D=6 ∧ c=0 := by
  rcases h with h0|h1|h4|h5|h6 <;> omega

/-- This local adapter reaches edge20 without modifying the earlier
checked edge adapter or equating any temporal cap rows. -/
private theorem actual_edge (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t≤20) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using he

private theorem returning_pair_impossible (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (a : Nat)
    (hroot : word 0++R 0=Q++[a,13,9,0,1,1,4]) : False := by
  obtain ⟨ha,Q1,Q3,_,hQ1,hcQ1,hQ3,hcQ3,_,_⟩ :=
    EightBulkThirteenPredecessors.returning_full_thirteen_correlated
      k R hk h Q a hroot
  have hlen : (word 0).length=8 := by decide
  have hQne : Q≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat Q with hz|⟨P,p,hP⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP
    have hs0 : word 0++R 0=P++[p,a,13,9,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=P++[p,a,13,9,0,1,1,4] at hs0
    have hp : p≤18 := hW.source_bounded 0 (by decide) p (by rw [hs0]; simp)
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
      intro z hz
      apply hW.source_bounded 0 (by decide) z
      rw [hs0]
      exact List.mem_append_left [p,a,13,9,0,1,1,4] hz)
    let v := (a+(p+c0)/10)%10+(p+(a+1)/10)%10
    have hw0 := hW.window0
    rw [hs0] at hw0
    obtain ⟨P1,hP1⟩ := even_window_split P [a,13,9,0,1,1,4] p (C 0) 1 0 9
    have hs1 : X 1=P1++[v,5,3,10,1,2,5] := by
      have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
      change P1++evenTail [p,a,13,9,0,1,1,4] c0 1 0=X 1++[5] at he
      rw [even_zero p a c0 hp hc0 ha] at he
      have hh : (P1++[v,5,3,10,1,2,5])++[5]=X 1++[5] := by
        simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c1 := exitCarry P1 (C 1)
    have hp1 : Q1=P1++[v] := by
      have he : Q1++[5,3,10,1,2,5]=(P1++[v])++[5,3,10,1,2,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans hs1
      exact List.append_cancel_right he
    have hq1 : (v+c1)/10=0 := by
      rw [hp1,exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    let t := 2*v+c1
    have hw1 := hW.window1
    rw [hs1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [v,5,3,10,1,2,5] (C 1) 5
    have hs2 : X 2=P2++[t,10,7,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [v,5,3,10,1,2,5] c1 5=X 2++[10] at he
      rw [odd_one v c1 (zero_quotient_lt (v+c1) hq1)] at he
      have hh : (P2++[t,10,7,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm

    have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [hs2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
      intro z hz
      apply hW.source_bounded 2 (by decide) z
      rw [hs2]
      exact List.mem_append_left [t,10,7,0,3,4,10] hz)
    let L := (t+c2)/10+(t+1)%10
    have hw2 := hW.window2
    rw [hs2] at hw2
    obtain ⟨P3,hP3⟩ := even_window_split P2 [10,7,0,3,4,10] t (C 2) 1 0 9
    have hs3 : X 3=P3++[L,8,7,3,7,5] := by
      have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change P3++evenTail [t,10,7,0,3,4,10] c2 1 0=X 3++[2] at he
      rw [even_two t c2 ht18 hc2] at he
      have hh : (P3++[L,8,7,3,7,5])++[2]=X 3++[2] := by
        simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c3 := exitCarry P3 (C 3)
    have hp3 : Q3=P3++[L] := by
      have he : Q3++[8,7,3,7,5]=(P3++[L])++[8,7,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans hs3
      exact List.append_cancel_right he
    have hq3 : (L+c3)/10=0 := by
      rw [hp3,exit_append] at hcQ3
      simpa only [exitCarry,c3,C] using hcQ3
    let N := 2*L+c3
    have hw3 := hW.window3
    rw [hs3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,8,7,3,7,5] (C 3) 2
    have hs4 : X 4=P4++[N,16,14,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,8,7,3,7,5] c3 2=X 4++[4] at he
      rw [odd_three L c3 (zero_quotient_lt (L+c3) hq3)] at he
      have hh : (P4++[N,16,14,6,14,10])++[4]=X 4++[4] := by
        simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [hs4]; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
      intro z hz
      apply hW.source_bounded 4 (by decide) z
      rw [hs4]
      exact List.mem_append_left [N,16,14,6,14,10] hz)
    let D := 6+(N+c4)/10+(N+1)%10
    have hDmin : 6≤D := D_lower N c4
    have hw4 := hW.window4
    rw [hs4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [16,14,6,14,10] N (C 4) 0 4 9
    have hs5 : X 5=P5++[D,12,11,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [N,16,14,6,14,10] c4 0 4=X 5++[5] at he
      rw [even_four N c4 hN hc4] at he
      have hh : (P5++[D,12,11,11,6])++[5]=X 5++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hout := EightBulkTwelvePredecessors.phase_five_twelve_predecessor_options
      0 R P5 D hs5 (fun t _ ht => actual_edge k R hk h t
        (Nat.le_trans ht (by decide : 14≤20)))
    obtain ⟨hD,hc5⟩ := only_six D (exitCarry P5 (lowInAt 0 5)) hDmin hout.2
    have hs5' : wordAt 0 5++R 5=P5++[6,12,11,11,6] := by
      simpa only [hD] using hs5
    exact EightBulkSixTwelveTail.phase_five_six_twelve_impossible
      0 R P5 hs5' hc5 (fun t _ ht => actual_edge k R hk h t ht)

/-- The full retained source row cannot end in the root13 suffix.
No condition is imposed on its actual prefix. -/
theorem returning_full_not_thirteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[13,9,0,1,1,4]) : False := by
  have hlen : (word 0).length=8 := by decide
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hQ
    apply returning_pair_impossible k R hk h Q a
    simpa only [hQ,List.append_assoc,List.singleton_append] using hroot

/-- Free-cap form with the same complete physical return. -/
theorem returning_cap_not_thirteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[13,9,0,1,1,4]) : False := by
  apply returning_full_not_thirteen_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_thirteen_tail
#print axioms returning_cap_not_thirteen_tail
end NeutralNineCap.EightBulkThirteenTail
