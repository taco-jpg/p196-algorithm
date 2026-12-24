import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenPhaseTwo
import P196.NeutralNineCap.EightBulkCorrelatedPredecessors

/-! The root11 branch cannot meet the correlated phase5 predecessor law.
All new identities are symbolic suffix calculations with actual carries.
The complete source collar supplies the predecessor at phase2. -/
namespace NeutralNineCap.EightBulkElevenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkCorridorRefinement

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingElevenWindow2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window2))
macro "existingElevenWindow3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window3))
macro "existingElevenWindow4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window4))
macro "existingElevenPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.phase_one_corridor))

private theorem even_two (z c q : Nat) (hdiv : (z+c)/10=q) (hq : q≤1) :
    evenTail [z,9,4,0,3,4,10] c 1 0=
      [(9+q)%10+z%10,13+q,4,3,7,5,2] := by
  have hd9 : (9+q)/10=q := by omega
  have hm4 : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
  have hd4 : (4+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 4+q+9=13+q := by omega
  simp [evenTail,digits,exitCarry,hdiv,hd9,hm4,hd4,ha]

private theorem odd_three (a c q j : Nat)
    (hdiv : (a+c)/10=j) (hq : q≤1) (hj : j≤1) :
    oddTail [a,13+q,4,3,7,5] c 2=
      [(a+c)%10+(a+1)%10,6+2*q+j,9,6,14,10,4] := by
  have hml : (13+q+j)%10=3+q+j := by omega
  have hdl : (13+q+j)/10=1 := by omega
  have hmh : (13+q)%10=3+q := by omega
  have hdh : (13+q)/10=1 := by omega
  have ha : (3+q+j)+(3+q)=6+2*q+j := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,
    hdiv,hml,hdl,hmh,hdh,ha]

private theorem even_four (a c B k v : Nat)
    (hdiv : (a+c)/10=k) (hB : B≤9) (hv : v≤1)
    (hcarry : (B+k)/10=v) :
    evenTail [a,B,9,6,14,10] c 0 4=
      [(B+k)%10+a%10,(9+v)%10+B,15+v,11,6,5] := by
  have hmh : B%10=B := Nat.mod_eq_of_lt (by omega)
  have hdh : B/10=0 := Nat.div_eq_of_lt (by omega)
  have hd9 : (9+v)/10=v := by omega
  have hm6 : (6+v)%10=6+v := Nat.mod_eq_of_lt (by omega)
  have hd6 : (6+v)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 6+v+9=15+v := by omega
  simp [evenTail,digits,exitCarry,hdiv,hcarry,hmh,hdh,hd9,hm6,hd6,ha]

private theorem fifteen_options (v d : Nat)
    (hd : 15+v=d) (h : d=11 ∨ d=16) : v=1 := by
  rcases h with h|h <;> omega

private theorem three_carries_eq_one (q j k : Nat)
    (hq : q≤1) (hj : j≤1) (hk : k≤1)
    (h : (6+2*q+j+k)/10=1) : q=1 ∧ j=1 ∧ k=1 := by
  exact ⟨by omega,by omega,by omega⟩

private theorem nine_input (a c : Nat) (ha : a≤9) (hc : c≤1)
    (h : (a+c)/10=1) : a=9 ∧ c=1 := by
  exact ⟨by omega,by omega⟩

/-- Actual all-cut edges2…12 exclude the displayed full phase2 suffix.
The later crop constraints enter only through the existing corrected
phase5 law, with its actual row and prefix intact. -/
theorem phase_two_nine_four_suffix_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hroot : wordAt r 2++R 2=P++[9,4,0,3,4,10])
    (hsteps : ∀ t, 2≤t → t≤12 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h2 := hsteps 2 (by decide) (by decide)
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P2,z,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs2 : wordAt r 2++R 2=P2++[z,9,4,0,3,4,10] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hz : z≤18 := h2.1 z (by rw [hs2]; simp)
    let c2 := exitCarry P2 (lowInAt r 2)
    have hc2 : c2≤1 := exit_bound P2 (lowInAt r 2) (lowInAt_le r 2) (by
      intro a ha
      apply h2.1 a
      rw [hs2]
      exact List.mem_append_left [z,9,4,0,3,4,10] ha)
    let q := (z+c2)/10
    have hq : q≤1 := by dsimp only [q]; omega
    let L := (9+q)%10+z%10
    have hw2 := existingElevenWindow2 r (wordAt r 2++R 2) (wordAt r 3++R 3) h2
    rw [hs2] at hw2
    obtain ⟨P3,hP3⟩ := even_window_split P2 [9,4,0,3,4,10] z
      (lowInAt r 2) 1 0 (highAAt r 2)
    have hs3 : wordAt r 3++R 3=P3++[L,13+q,4,3,7,5] := by
      have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change P3++evenTail [z,9,4,0,3,4,10] c2 1 0=(wordAt r 3++R 3)++[2] at he
      rw [even_two z c2 q rfl hq] at he
      have hh : (P3++[L,13+q,4,3,7,5])++[2]=(wordAt r 3++R 3)++[2] := by
        simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hL : L≤18 := h3.1 L (by rw [hs3]; simp)
    let c3 := exitCarry P3 (lowInAt r 3)
    have hc3 : c3≤1 := exit_bound P3 (lowInAt r 3) (lowInAt_le r 3) (by
      intro a ha
      apply h3.1 a
      rw [hs3]
      exact List.mem_append_left [L,13+q,4,3,7,5] ha)
    let j := (L+c3)/10
    have hj : j≤1 := by dsimp only [j]; omega
    let N := (L+c3)%10+(L+1)%10
    have hw3 := existingElevenWindow3 r (wordAt r 3++R 3) (wordAt r 4++R 4) h3
    rw [hs3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,13+q,4,3,7,5] (lowInAt r 3) 2
    have hs4 : wordAt r 4++R 4=P4++[N,6+2*q+j,9,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,13+q,4,3,7,5] c3 2=(wordAt r 4++R 4)++[4] at he
      rw [odd_three L c3 q j rfl hq hj] at he
      have hh : (P4++[N,6+2*q+j,9,6,14,10])++[4]=(wordAt r 4++R 4)++[4] := by
        simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hN : N≤18 := h4.1 N (by rw [hs4]; simp)
    let c4 := exitCarry P4 (lowInAt r 4)
    have hc4 : c4≤1 := exit_bound P4 (lowInAt r 4) (lowInAt_le r 4) (by
      intro a ha
      apply h4.1 a
      rw [hs4]
      exact List.mem_append_left [N,6+2*q+j,9,6,14,10] ha)
    let k4 := (N+c4)/10
    have hk4 : k4≤1 := by dsimp only [k4]; omega
    let B := 6+2*q+j
    have hB : B≤9 := by dsimp only [B]; omega
    let v := (B+k4)/10
    have hv : v≤1 := by dsimp only [v]; omega
    let T := (B+k4)%10+N%10
    let H := (9+v)%10+B
    have hw4 := existingElevenWindow4 r (wordAt r 4++R 4) (wordAt r 5++R 5) h4
    rw [hs4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [B,9,6,14,10] N
      (lowInAt r 4) 0 4 (highAAt r 4)
    have hs5 : wordAt r 5++R 5=P5++[T,H,15+v,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [N,B,9,6,14,10] c4 0 4=(wordAt r 5++R 5)++[5] at he
      rw [even_four N c4 B k4 v rfl hB hv rfl] at he
      have hh : (P5++[T,H,15+v,11,6])++[5]=(wordAt r 5++R 5)++[5] := by
        simpa only [T,H,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hroot5 : wordAt r 5++R 5=(P5++[T,H,15+v])++[11,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs5
    obtain ⟨Q5,d,_,_,_,_,_,hd5,hopts,_,_,_,_,_,_⟩ :=
      first_crop_corridor_refined r (R 5) (R 6) (R 7) (R 8) (R 9)
        (R 10) (R 11) (R 12) (R 13) (P5++[T,H,15+v]) hroot5
        (hsteps 5 (by decide) (by decide)) (hsteps 6 (by decide) (by decide))
        (hsteps 7 (by decide) (by decide)) (hsteps 8 (by decide) (by decide))
        (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
        (hsteps 11 (by decide) (by decide)) (hsteps 12 (by decide) (by decide))
    have hp : (P5++[T,H])++[15+v]=Q5++[d] := by
      have he : ((P5++[T,H])++[15+v])++[11,6]=(Q5++[d])++[11,6] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using hs5.symm.trans hd5
      exact List.append_cancel_right he
    have hpred : 15+v=d := by
      have hh := congrArg (fun S : List Nat => S.getLastD 0) hp
      simpa only [List.getLastD_concat] using hh
    have hdopts : d=11 ∨ d=16 := by
      rcases hopts with h11|h16
      · exact Or.inl h11.1
      · exact Or.inr h16.1
    have hv1 : v=1 := fifteen_options v d hpred hdopts
    have hbits : q=1 ∧ j=1 ∧ k4=1 :=
      three_carries_eq_one q j k4 hq hj hk4 hv1
    have hLm : L=z%10 := by
      dsimp only [L]
      rw [hbits.1] <;> simp
    have hLhi : L≤9 := by
      rw [hLm]
      exact Nat.le_of_lt_succ (Nat.mod_lt z (by decide))
    have hLc : L=9 ∧ c3=1 := nine_input L c3 hLhi hc3 hbits.2.1
    have hN0 : N=0 := by
      dsimp only [N]
      rw [hLc.1,hLc.2] <;> rfl
    have hk0 : k4=0 := by
      change (N+c4)/10=0
      rw [hN0,Nat.zero_add]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hc4 (by decide))
    exact Nat.one_ne_zero (hbits.2.2.symm.trans hk0)

/-- The b11 correlated predecessor theorem supplies the exact actual
phase2 suffix. The full positive return remains the only global premise. -/
theorem returning_full_not_eleven_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[11,9,0,1,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    change (wordAt 0 0++R 0).length=(P++[11,9,0,1,1,4]).length at hl
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P0,a,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs0 : X 0=P0++[a,11,9,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hcor :=
      EightBulkCorrelatedPredecessors.returning_full_correlated_predecessors
        k R hk h P0 a 11 hs0
    have haopts : a=7 ∨ a=16 := hcor.2.2.1 rfl
    have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hs0]; simp)
    let c0 := exitCarry P0 (C 0)
    have hc0 : c0≤1 := exit_bound P0 (C 0) (hW.low_binary 0 (by decide)) (by
      intro b hb
      apply hW.source_bounded 0 (by decide) b
      rw [hs0]
      exact List.mem_append_left [a,11,9,0,1,1,4] hb)
    have hs : 1+(a+c0)/10+(a+1)%10=9 := by
      rcases haopts with ha7|ha16
      · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [hd,ha7] <;> rfl
      · have hd : (a+c0)/10=1 := by omega
        rw [hd,ha16] <;> rfl
    have hw0 := hW.window0
    rw [hs0] at hw0
    obtain ⟨P1,hP1⟩ := even_window_split P0 [11,9,0,1,1,4] a (C 0) 1 0 9
    have hs1 : X 1=P1++[9,1,10,1,2,5] := by
      have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
      change P1++evenTail [a,11,9,0,1,1,4] c0 1 0=X 1++[5] at he
      have hf := existingCorrelatedFirstPair a 1 c0 ha (by decide) hc0
      simp only [Nat.reduceAdd,hs] at hf
      rw [hf] at he
      have hh : (P1++[9,1,10,1,2,5])++[5]=X 1++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hQ1 : word 1++R 1=(P1++[9])++[1,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs1
    have hphase1 := existingElevenPhaseOne k R hk h (P1++[9]) 1 (Or.inl rfl) hQ1
    have hcQ1 : exitCarry (P1++[9]) 0=1 := by
      rcases hphase1.1 with h1|h6
      · exact h1.2
      · omega
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
      intro b hb
      apply hW.source_bounded 1 (by decide) b
      rw [hs1]
      exact List.mem_append_left [9,1,10,1,2,5] hb)
    have hcarry : (9+c1)/10=1 := by
      rw [exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    have hc11 : c1=1 := by omega
    have hw1 := hW.window1
    rw [hs1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [9,1,10,1,2,5] (C 1) 5
    have hs2 : X 2=P2++[9,4,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [9,1,10,1,2,5] c1 5=X 2++[10] at he
      rw [hc11] at he
      have hf : oddTail [9,1,10,1,2,5] 1 5=[9,4,0,3,4,10,10] := rfl
      rw [hf] at he
      have hh : (P2++[9,4,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    apply phase_two_nine_four_suffix_impossible 0 R P2 hs2
    intro t _ht0 ht1
    have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using right_frame_time 0 t
    have hword : ∀ u, wordAt 0 u=word u := by
      intro u
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using wordAt_time 0 u
    simpa only [hcut,hword] using
      (existingCorridorMiddleEdge k R hk h t (by omega))

/-- The free-cap corollary retains the unchanged full bulk in the prefix. -/
theorem returning_cap_not_eleven_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[11,9,0,1,1,4]) : False := by
  apply returning_full_not_eleven_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms phase_two_nine_four_suffix_impossible
#print axioms returning_full_not_eleven_tail
#print axioms returning_cap_not_eleven_tail
end NeutralNineCap.EightBulkElevenTail
