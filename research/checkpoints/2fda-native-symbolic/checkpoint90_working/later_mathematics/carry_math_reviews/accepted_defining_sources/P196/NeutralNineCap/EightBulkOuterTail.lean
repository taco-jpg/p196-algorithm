import P196.N76LiteralBridge.TerminalRightEnd
import P196.NeutralNineCap.EightBulkWidth
import P196.N76MovingCutPorts.N76MovingCutPorts
import Lean.PrivateName

/-! The existing moving-cut outer-tail calculation at the actual first
eight-band crop, at every spatial cut. Only a physical adapter is added:
the original scalar classification is imported unchanged. At cut zero the
phase7 discarded coefficient is0 and the phase8 low inlet/high-left cell
are0/1. At other cuts these remain their actual synthetic port values.
Both complete accepted edges remain premises.

This arbitrary-width constraint neither forces the cap head nor proves a
positive propagation speed. In particular it does not replace the moving
crop with a stationary row equation.
-/
namespace NeutralNineCap.EightBulkOuterTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.FrontierZeroCycle

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

macro "existingEightOuterRawLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.N76LiteralBridge.TerminalRightEnd
    `N76LiteralBridge.TerminalRightEnd.raw_last_cell))

private def crop7Frame (l v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,1,[5],[],[5],true,true,[6],[],[5],true,true,[v],[]⟩

private def after8Frame (l d : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[d],[],true,true,[5],[d],[],true,true,[],[5]⟩

private theorem crop7_window (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 7) X Z) :
    aligned X (lowInAt r 7) 0++[10+exitCarry X (lowInAt r 7)]=
      [vPrevAt r 7]++Z := by
  change Accept (crop7Frame (lowInAt r 7) (vPrevAt r 7)) X Z at h
  have hb := exit_bound X (lowInAt r 7) (lowInAt_le r 7) h.1
  have he : exitCarry X (lowInAt r 7)=0 ∨ exitCarry X (lowInAt r 7)=1 := by omega
  have hw : window X (lowInAt r 7) 0 [5+exitCarry X (lowInAt r 7)] [] [5]=
      [vPrevAt r 7]++Z := by
    rcases he with he|he
    all_goals simpa [frameWindow,crop7Frame,he] using h.2.2.1
  rw [odd_window] at hw
  have hs : (5+exitCarry X (lowInAt r 7))+5=10+exitCarry X (lowInAt r 7) := by omega
  simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,hs] using hw

private theorem after8_window (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 8) X Z) :
    window X (lowInAt r 8) 0 [4+exitCarry X (lowInAt r 8)]
      [highAAt r 8] []=Z++[5] := by
  change Accept (after8Frame (lowInAt r 8) (highAAt r 8)) X Z at h
  have hb := exit_bound X (lowInAt r 8) (lowInAt_le r 8) h.1
  have he : exitCarry X (lowInAt r 8)=0 ∨ exitCarry X (lowInAt r 8)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,after8Frame,he] using h.2.2.1

private theorem phase8_word_not_ten (r : Nat) : 10∉wordAt r 8 := by
  have hn : 10∉eightEven := by decide
  intro hx
  change 10∈eightEven.rotateLeft ((1+r)%8) at hx
  change 10∈eightEven.drop (((1+r)%8)%8)++
    eightEven.take (((1+r)%8)%8) at hx
  rcases List.mem_append.mp hx with hd|ht
  · exact hn (List.mem_of_mem_drop hd)
  · exact hn (List.mem_of_mem_take ht)

/-- The real phase7 crop followed by the real phase8 right-border test
forces the appended cap coefficient10. Both low exits are normalized from
the actual full rows; there is no independently selected carry stream. -/
theorem first_crop_outer_tail (r : Nat) (R7 R8 R9 : List Nat)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    exitCarry (wordAt r 7++R7) (lowInAt r 7)=0 ∧
    exitCarry (wordAt r 8++R8) (lowInAt r 8)=1 ∧
      (∃ P, R8=P++[10]) ∧
      aligned (wordAt r 7++R7) (lowInAt r 7) 0++[10]=
        [vPrevAt r 7]++(wordAt r 8++R8) := by
  let X := wordAt r 7++R7
  let Y := wordAt r 8++R8
  let e := exitCarry X (lowInAt r 7)
  have he : e≤1 := exit_bound X (lowInAt r 7) (lowInAt_le r 7) h7.1
  have hw7 := crop7_window r X Y h7
  change aligned X (lowInAt r 7) 0++[10+e]=[vPrevAt r 7]++Y at hw7
  have hYn : Y≠[] := by
    intro hz
    have hh := congrArg List.length hz
    simp only [Y,List.length_append,wordAt_length,List.length_nil] at hh
    omega
  rcases List.eq_nil_or_concat Y with hz|⟨A,y,hY⟩
  · exact False.elim (hYn hz)
  · rw [List.concat_eq_append] at hY
    let c := exitCarry A (lowInAt r 8)
    have hbA : bounded A := by
      intro a ha
      apply h8.1 a
      change a∈Y
      rw [hY]
      exact List.mem_append_left [y] ha
    have hc : c≤1 := exit_bound A (lowInAt r 8) (lowInAt_le r 8) hbA
    have hlast7 := congrArg (fun L : List Nat => L.getLastD 0) hw7
    rw [hY] at hlast7
    have hy : 10+e=y := by
      simpa only [←List.append_assoc,List.getLastD_concat] using hlast7
    have hnew : (N76MovingCutPorts.oddCuts (0:Fin 6)).newTail e=y := by
      change (if e=0 then 10 else 11)=y
      have hec : e=0 ∨ e=1 := by omega
      rcases hec with he0|he1
      · simpa only [he0,ite_true,Nat.add_zero] using hy
      · simpa only [he1,Nat.one_ne_zero,ite_false] using hy
    have hw8 := after8_window r Y (wordAt r 9++R9) h8
    rw [hY] at hw8
    have hlast8 := congrArg (fun L : List Nat => L.getLastD 0) hw8
    have heq : 4+exitCarry (A++[y]) (lowInAt r 8)+y%10=5 := by
      simpa only [existingEightOuterRawLast,Nat.add_zero,List.getLastD_concat] using hlast8
    have hcarry : exitCarry (A++[y]) (lowInAt r 8)=(y+c)/10 := by
      simp only [exit_append,exitCarry,c]
    rw [hcarry] at heq
    have hbound : (y+c)/10≤1 := by
      rw [←hcarry,←hY]
      exact exit_bound Y (lowInAt r 8) (lowInAt_le r 8) h8.1
    have hok : (N76MovingCutPorts.oddCuts (0:Fin 6)).nextRightOK e c := by
      unfold N76MovingCutPorts.OddCut.nextRightOK
      rw [hnew]
      change y%10+(if (y+c)/10=0 then 4 else 5)=5
      have hh : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hh with hh|hh <;> simp only [hh,ite_true,Nat.one_ne_zero,ite_false] <;> omega
    have hforced := (N76MovingCutPorts.odd_cut_two_phase_exact
      (0:Fin 6) ⟨e,by omega⟩ ⟨c,by omega⟩).mp hok
    have he0 : e=0 := hforced.1
    have hy10 : y=10 := by
      rw [hnew] at hforced
      exact hforced.2.1
    have hnext : exitCarry Y (lowInAt r 8)=1 := by
      rw [hnew] at hforced
      rw [hY,hcarry]
      exact hforced.2.2
    have hR8n : R8≠[] := by
      intro hz
      have hm : 10∈Y := by rw [hY,hy10]; simp
      apply phase8_word_not_ten r
      simpa only [Y,hz,List.append_nil] using hm
    have htail : ∃ P, R8=P++[10] := by
      rcases List.eq_nil_or_concat R8 with hz|⟨P,a,hR8⟩
      · exact False.elim (hR8n hz)
      · rw [List.concat_eq_append] at hR8
        have hh := congrArg (fun L : List Nat => L.getLastD 0) hY
        have ha : a=10 := by
          simpa only [Y,hR8,←List.append_assoc,List.getLastD_concat,hy10] using hh
        exact ⟨P,by simpa only [ha] using hR8⟩
    refine ⟨he0,hnext,htail,?_⟩
    · change aligned X (lowInAt r 7) 0++[10]=[vPrevAt r 7]++Y
      simpa only [he0,Nat.add_zero] using hw7

#print axioms first_crop_outer_tail

end NeutralNineCap.EightBulkOuterTail
