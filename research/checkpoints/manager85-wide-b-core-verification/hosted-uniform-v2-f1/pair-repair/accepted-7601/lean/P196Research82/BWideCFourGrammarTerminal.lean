import P196.Direct196Overflow.ZeroGapBSecond

/-!
SOURCE_ONLY_UNCOMPILED. Uniform grammar residue/terminal-carry certificate.
The proof is induction on arbitrary m. No numerical solver result or finite
gap-length census is used. This module imports the accepted grammar only.
It does not claim actual196 exclusion or native verification.
-/
namespace P196Research82.BWideCFourGrammarTerminal

open Direct196Overflow.ZeroGapBSecond

set_option autoImplicit false
set_option Elab.async false

def statePotential : State → Nat
  | .s00 => 0
  | .s01 => 4
  | .s11 => 0
  | .s10 => 5

def terminalCarry : State → Nat
  | .s00 | .s01 => 1
  | .s11 | .s10 => 0

def scanCarry : List Nat → Nat → Nat
  | [], c => c
  | a :: w, c => scanCarry w ((a+c)/10)

private theorem sum_append_nat (a b : List Nat) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem edge_weight_and_low (s t : State) (a : Nat)
    (he : (a,t) ∈ edges s) :
    (∃ k : Nat, a + statePotential s = statePotential t + 9*k) ∧
    (a + low s) / 10 = low t := by
  cases s with
  | s00 =>
      simp [edges] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨⟨0,by decide⟩,by decide⟩
  | s01 =>
      simp [edges] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨⟨1,by decide⟩,by decide⟩
      · exact ⟨⟨2,by decide⟩,by decide⟩
  | s11 =>
      simp [edges] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨⟨1,by decide⟩,by decide⟩
  | s10 =>
      simp [edges] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨⟨1,by decide⟩,by decide⟩
      · exact ⟨⟨1,by decide⟩,by decide⟩

private theorem suffix_final_carry (s : State) :
    scanCarry (suffix s) (low s) = terminalCarry s := by
  cases s <;> decide

/-- A witness for the actual terminal state of the original length-m language. -/
theorem language_terminal_certificate (m : Nat) (s : State) (w : List Nat)
    (hw : w ∈ language m s) :
    ∃ (z : State) (p : List Nat) (k : Nat),
      w = p ++ suffix z ∧ p.length = m ∧
      p.sum + statePotential s = statePotential z + 9*k ∧
      scanCarry w (low s) = terminalCarry z := by
  induction m generalizing s w with
  | zero =>
      change w ∈ [suffix s] at hw
      have he := List.mem_singleton.mp hw
      subst w
      refine ⟨s,[],0,?_,rfl,?_,suffix_final_carry s⟩
      · rfl
      · simp
  | succ m ih =>
      change w ∈ (edges s).flatMap (fun e =>
        (language m e.2).map (fun v => e.1 :: v)) at hw
      obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp hw
      rcases e with ⟨a,t⟩
      obtain ⟨v,hv,heq⟩ := List.mem_map.mp hw
      subst w
      obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry⟩ := ih t v hv
      obtain ⟨⟨j,hstep⟩,hlow⟩ := edge_weight_and_low s t a he
      refine ⟨z,a::p,j+k,?_,?_,?_,?_⟩
      · simpa only [List.cons_append] using congrArg (List.cons a) hsplit
      · simp only [List.length_cons,hlen]
      · simp only [List.sum_cons]
        omega
      · simpa only [scanCarry,hlow] using hcarry

/-- Residue one from s11 leaves exactly terminal s00 or terminal s11. -/
theorem language_residue_one_terminals (m : Nat) (w : List Nat)
    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :
    ∃ (z : State) (p : List Nat) (k : Nat),
      w = p ++ suffix z ∧ p.length = m ∧
      p.sum = statePotential z + 9*k ∧
      scanCarry w 1 = terminalCarry z ∧
      (z = State.s00 ∨ z = State.s11) := by
  obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry⟩ :=
    language_terminal_certificate m State.s11 w hw
  have hp : p.sum = statePotential z + 9*k := by
    simpa only [statePotential,Nat.add_zero] using hweight
  have hc : scanCarry w 1 = terminalCarry z := by
    simpa only [low] using hcarry
  have htotal : w.sum = p.sum + (suffix z).sum := by
    rw [hsplit,sum_append_nat]
  have hz : z = State.s00 ∨ z = State.s11 := by
    cases z with
    | s00 => exact Or.inl rfl
    | s01 =>
        have hp' : p.sum = 4 + 9*k := by simpa only [statePotential] using hp
        have ht' : w.sum = p.sum + 29 := by simpa [suffix] using htotal
        omega
    | s11 => exact Or.inr rfl
    | s10 =>
        have hp' : p.sum = 5 + 9*k := by simpa only [statePotential] using hp
        have ht' : w.sum = p.sum + 9 := by simpa [suffix] using htotal
        omega
  exact ⟨z,p,k,hsplit,hlen,hp,hc,hz⟩

/-- The terminal state is correlated with the SAME complete word's low scan. -/
theorem language_residue_one_suffixes (m : Nat) (w : List Nat)
    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :
    ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ scanCarry w 1 = 0) ∨
       (w = p ++ [7,12] ∧ scanCarry w 1 = 1)) := by
  obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry,hz⟩ :=
    language_residue_one_terminals m w hw hmod
  refine ⟨p,hlen,?_⟩
  rcases hz with rfl | rfl
  · apply Or.inr
    exact ⟨by simpa only [suffix] using hsplit,
      by simpa only [terminalCarry] using hcarry⟩
  · apply Or.inl
    exact ⟨by simpa only [suffix] using hsplit,
      by simpa only [terminalCarry] using hcarry⟩

#print axioms language_terminal_certificate
#print axioms language_residue_one_terminals
#print axioms language_residue_one_suffixes

end P196Research82.BWideCFourGrammarTerminal

