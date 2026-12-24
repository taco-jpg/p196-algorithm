import Lean.PrivateName
import P196.NeutralNineCap.EightBulkNineFiveTail
import P196.NeutralNineCap.EightBulkElevenPredecessors
import P196.NeutralNineCap.EightBulkEightSevenTail

/-! The surviving phase4 nine-fifteen row forces an additional
actual predecessor9 before the phase5 five corridor. Its carry is
obtained from the same full row, rather than prescribed independently. -/
namespace NeutralNineCap.EightBulkFiveTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFiveTailWindow4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEightSevenTail
    `NeutralNineCap.EightBulkEightSevenTail.window4))

private theorem even_four (c : Nat) (hc : c≤1) :
    evenTail [9,15,14,6,14,10] c 0 4=[5+c,11,11,11,6,5] := by
  have hq : (9+c)/10=c := by omega
  have hm : (15+c)%10=5+c := by omega
  have hd : (15+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hd]

private theorem only_five (c q : Nat) (hc : c≤1)
    (h : EightBulkElevenPredecessorArithmetic.Options (5+c) q) :
    c=0 ∧ q=0 := by
  rcases h with h5|h7|h8|h9|h10|h14 <;> omega

private theorem even_four_extended (F e : Nat) (hq : (F+e)/10=0) :
    evenTail [F,9,15,14,6,14,10] e 0 4=
      [9+(F+1)%10,5,11,11,11,6,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem nine_from_zero (E e : Nat) (hE : 9≤E)
    (h : (E+e)/10=0) : E=9 ∧ e=0 := by omega

/-- A full phase4 suffix[9,15,14,6,14,10] cannot follow the actual
physical edges4 through18 at any spatial cut. The complete bulk
collar supplies the preceding coefficient; no carry is added as a premise. -/
theorem phase_four_nine_fifteen_impossible
    (r : Nat) (R : Nat → List Nat) (P4 : List Nat)
    (hsource : wordAt r 4++R 4=P4++[9,15,14,6,14,10])
    (hsteps : ∀ t, 4≤t → t≤18 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have h4 := hsteps 4 (by decide) (by decide)
  let c4 := exitCarry P4 (lowInAt r 4)
  have hc4 : c4≤1 := exit_bound P4 (lowInAt r 4) (lowInAt_le r 4) (by
    intro a ha
    apply h4.1 a
    rw [hsource]
    exact List.mem_append_left [9,15,14,6,14,10] ha)
  let D := 5+c4
  have hw4 := existingFiveTailWindow4 r (wordAt r 4++R 4)
    (wordAt r 5++R 5) h4
  rw [hsource] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [15,14,6,14,10] 9
    (lowInAt r 4) 0 4 (highAAt r 4)
  have hs5 : wordAt r 5++R 5=P5++[D,11,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [9,15,14,6,14,10] c4 0 4=
      (wordAt r 5++R 5)++[5] at he
    rw [even_four c4 hc4] at he
    have hh : (P5++[D,11,11,11,6])++[5]=(wordAt r 5++R 5)++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hout := EightBulkElevenPredecessors.phase_five_eleven_predecessor_options
    r R P5 D (by dsimp only [D]; omega) hs5
    (fun t htlo hthi => hsteps t (by omega) hthi)
  obtain ⟨hc40,hc50⟩ := only_five c4 (exitCarry P5 (lowInAt r 5)) hc4 hout
  have hs5short : wordAt r 5++R 5=P5++[5,11,11,11,6] := by
    simpa only [D,hc40,Nat.add_zero] using hs5
  have hP4ne : P4≠[] := by
    intro hz
    have hl := congrArg List.length hsource
    simp only [hz,List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
    omega
  rcases List.eq_nil_or_concat P4 with hz|⟨Q4,F,hQ4⟩
  · exact False.elim (hP4ne hz)
  · rw [List.concat_eq_append] at hQ4
    have hs4ext : wordAt r 4++R 4=Q4++[F,9,15,14,6,14,10] := by
      simpa only [hQ4,List.append_assoc,List.singleton_append] using hsource
    let e4 := exitCarry Q4 (lowInAt r 4)
    have hq4 : (F+e4)/10=0 := by
      have hh : exitCarry P4 (lowInAt r 4)=0 := hc40
      rw [hQ4,exit_append] at hh
      simpa only [exitCarry,e4] using hh
    let E := 9+(F+1)%10
    have hw4ext := existingFiveTailWindow4 r (wordAt r 4++R 4)
      (wordAt r 5++R 5) h4
    rw [hs4ext] at hw4ext
    obtain ⟨Q5,hQ5⟩ := even_window_split Q4 [9,15,14,6,14,10] F
      (lowInAt r 4) 0 4 (highAAt r 4)
    have hs5ext : wordAt r 5++R 5=Q5++[E,5,11,11,11,6] := by
      have he := hQ5.symm.trans hw4ext
      change Q5++evenTail [F,9,15,14,6,14,10] e4 0 4=
        (wordAt r 5++R 5)++[5] at he
      rw [even_four_extended F e4 hq4] at he
      have hh : (Q5++[E,5,11,11,11,6])++[5]=(wordAt r 5++R 5)++[5] := by
        simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpref : P5=Q5++[E] := by
      have hh : P5++[5,11,11,11,6]=(Q5++[E])++[5,11,11,11,6] := by
        simpa only [List.append_assoc,List.singleton_append] using hs5short.symm.trans hs5ext
      exact List.append_cancel_right hh
    have he5zero : (E+exitCarry Q5 (lowInAt r 5))/10=0 := by
      rw [hpref,exit_append] at hc50
      simpa only [exitCarry] using hc50
    obtain ⟨hE9,hQ50⟩ := nine_from_zero E (exitCarry Q5 (lowInAt r 5))
      (by dsimp only [E]; omega) he5zero
    have hs5nine : wordAt r 5++R 5=Q5++[9,5,11,11,11,6] := by
      simpa only [hE9] using hs5ext
    exact EightBulkNineFiveTail.phase_five_nine_five_impossible r R Q5 hs5nine hQ50
      (fun t htlo hthi => hsteps t (by omega) hthi)

#print axioms phase_four_nine_fifteen_impossible
end NeutralNineCap.EightBulkFiveTail
