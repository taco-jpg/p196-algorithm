import P196.OriginalCountObserver.StageThirtyThreePrefixFamily

/-!
The exact three-pair terminal family for the fixed first-hit89 certificate.
Only the one-positive-symbol prefix is new. The bounded two-symbol residue
family and its transport theorems are imported unchanged.
-/
namespace P196.OriginalCountObserver.FirstHit89PrefixFamily

open Agent107.FoldedDFA
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.StageThirtyThreePrefixFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def terminalFamily3 (m : Fin 9) (r : Fin 11) : List (List Nat) :=
  (List.range 18).flatMap fun a0 =>
    (pairFamily
      (need9 (massObserver.run massObserver.start [a0+1]) m)
      (need11 (residueObserver.run residueObserver.start [a0+1]) r)).map
      (fun bc => [a0+1, bc.1, bc.2])

/-- Every eligible three-symbol prefix with both specified echo residues
occurs in the imported two-symbol family after its SAME first symbol. -/
theorem terminal_family_three_complete (xs : List Nat) (hx : Eligible 3 xs)
    (m : Fin 9) (r : Fin 11)
    (hm : massObserver.run massObserver.start xs = m)
    (hr : residueObserver.run residueObserver.start xs = r) :
    xs ∈ terminalFamily3 m r := by
  rcases xs with _ | ⟨a, xs⟩
  · have h := hx.1
    simp only [List.length_nil] at h
    omega
  rcases xs with _ | ⟨b, xs⟩
  · have h := hx.1
    simp only [List.length_cons, List.length_nil] at h
    omega
  rcases xs with _ | ⟨c, xs⟩
  · have h := hx.1
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hnil : xs = [] := by
    apply List.length_eq_zero.mp
    have h := hx.1
    simp only [List.length_cons] at h
    omega
  subst xs
  have ha : a < 19 := hx.2.1 a List.mem_cons_self
  have hb : b < 19 := hx.2.1 b (List.mem_cons_of_mem a List.mem_cons_self)
  have hc : c < 19 := hx.2.1 c
    (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
  have hp : 0 < a := hx.2.2
  let pm := massObserver.run massObserver.start [a]
  let pr := residueObserver.run residueObserver.start [a]
  have hm' : (pm.val + (b+c)%9)%9 = m.val := by
    have h := congrArg Fin.val hm
    change (massObserver.run pm [b, c]).val = m.val at h
    rw [mass_pair_value pm ⟨b, hb⟩ ⟨c, hc⟩] at h
    exact h
  have hr' : (pr.val + (10*b+c)%11)%11 = r.val := by
    have h := congrArg Fin.val hr
    change (residueObserver.run pr [b, c]).val = r.val at h
    rw [residue_pair_value pr ⟨b, hb⟩ ⟨c, hc⟩] at h
    exact h
  have hm'' : (b+c)%9 = (need9 pm m).val :=
    (shift9_exact pm ⟨(b+c)%9, Nat.mod_lt _ (by decide)⟩ m).mp hm'
  have hr'' : (10*b+c)%11 = (need11 pr r).val :=
    (shift11_exact pr ⟨(10*b+c)%11, Nat.mod_lt _ (by decide)⟩ r).mp hr'
  have hpair : (b,c) ∈ pairFamily (need9 pm m) (need11 pr r) :=
    (pair_family_exact (need9 pm m) (need11 pr r) ⟨b, hb⟩ ⟨c, hc⟩).mpr
      ⟨hm'', hr''⟩
  have hae : a-1+1 = a := by omega
  apply List.mem_flatMap.mpr
  refine ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
  rw [hae]
  exact List.mem_map.mpr ⟨(b,c), hpair, rfl⟩

/-- A leaf checks the SAME full prefix against both echoes, the allowed
mask and every positive query clause. No empirical cover is a premise. -/
theorem terminal_family_three_checked (q : Query CompactNode)
    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)
    (hEcho : ∀ xs, Eligible 3 xs →
      test q (run nextFast xs compactInitial) = true →
      massObserver.run massObserver.start xs = m ∧
      residueObserver.run residueObserver.start xs = r)
    (hCheck : (terminalFamily3 m r).all (fun xs =>
      decide (test q (run nextFast xs compactInitial) = true →
        xs ∈ answers)) = true) :
    Complete nextFast compactInitial 3 q answers := by
  intro xs hx ht
  have he := hEcho xs hx ht
  have hm := terminal_family_three_complete xs hx m r he.1 he.2
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck xs hm)) ht

#print axioms terminal_family_three_complete
#print axioms terminal_family_three_checked

end P196.OriginalCountObserver.FirstHit89PrefixFamily
