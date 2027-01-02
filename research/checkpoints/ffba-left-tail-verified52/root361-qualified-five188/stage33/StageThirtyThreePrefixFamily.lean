import P196.OriginalCountObserver.StageThirtyThreeCompactExecution

namespace P196.OriginalCountObserver.StageThirtyThreePrefixFamily

open Agent107.FoldedDFA
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- All bounded two-letter suffixes, classified by both actual echo residues. -/
def pairTable : List (List (List (Nat × Nat))) := [
  [[(0, 0), (9, 9), (18, 18)],
   [(3, 15), (4, 5), (13, 14), (14, 4)],
   [(8, 10), (9, 0), (18, 9)],
   [(2, 16), (3, 6), (12, 15), (13, 5)],
   [(7, 11), (8, 1), (17, 10), (18, 0)],
   [(1, 17), (2, 7), (11, 16), (12, 6)],
   [(6, 12), (7, 2), (16, 11), (17, 1)],
   [(0, 18), (1, 8), (10, 17), (11, 7)],
   [(5, 13), (6, 3), (15, 12), (16, 2)],
   [(0, 9), (9, 18), (10, 8)],
   [(4, 14), (5, 4), (14, 13), (15, 3)]],
  [[(4, 15), (5, 5), (14, 14), (15, 4)],
   [(0, 1), (9, 10), (10, 0)],
   [(3, 16), (4, 6), (13, 15), (14, 5)],
   [(8, 11), (9, 1), (18, 10)],
   [(2, 17), (3, 7), (12, 16), (13, 6)],
   [(7, 12), (8, 2), (17, 11), (18, 1)],
   [(1, 18), (2, 8), (11, 17), (12, 7)],
   [(6, 13), (7, 3), (16, 12), (17, 2)],
   [(1, 9), (10, 18), (11, 8)],
   [(5, 14), (6, 4), (15, 13), (16, 3)],
   [(0, 10), (1, 0), (10, 9)]],
  [[(0, 11), (1, 1), (10, 10), (11, 0)],
   [(4, 16), (5, 6), (14, 15), (15, 5)],
   [(0, 2), (9, 11), (10, 1)],
   [(3, 17), (4, 7), (13, 16), (14, 6)],
   [(8, 12), (9, 2), (18, 11)],
   [(2, 18), (3, 8), (12, 17), (13, 7)],
   [(7, 13), (8, 3), (17, 12), (18, 2)],
   [(2, 9), (11, 18), (12, 8)],
   [(6, 14), (7, 4), (16, 13), (17, 3)],
   [(1, 10), (2, 0), (11, 9)],
   [(5, 15), (6, 5), (15, 14), (16, 4)]],
  [[(5, 16), (6, 6), (15, 15), (16, 5)],
   [(0, 12), (1, 2), (10, 11), (11, 1)],
   [(4, 17), (5, 7), (14, 16), (15, 6)],
   [(0, 3), (9, 12), (10, 2)],
   [(3, 18), (4, 8), (13, 17), (14, 7)],
   [(8, 13), (9, 3), (18, 12)],
   [(3, 9), (12, 18), (13, 8)],
   [(7, 14), (8, 4), (17, 13), (18, 3)],
   [(2, 10), (3, 0), (12, 9)],
   [(6, 15), (7, 5), (16, 14), (17, 4)],
   [(1, 11), (2, 1), (11, 10), (12, 0)]],
  [[(1, 12), (2, 2), (11, 11), (12, 1)],
   [(5, 17), (6, 7), (15, 16), (16, 6)],
   [(0, 13), (1, 3), (10, 12), (11, 2)],
   [(4, 18), (5, 8), (14, 17), (15, 7)],
   [(0, 4), (9, 13), (10, 3)],
   [(4, 9), (13, 18), (14, 8)],
   [(8, 14), (9, 4), (18, 13)],
   [(3, 10), (4, 0), (13, 9)],
   [(7, 15), (8, 5), (17, 14), (18, 4)],
   [(2, 11), (3, 1), (12, 10), (13, 0)],
   [(6, 16), (7, 6), (16, 15), (17, 5)]],
  [[(6, 17), (7, 7), (16, 16), (17, 6)],
   [(1, 13), (2, 3), (11, 12), (12, 2)],
   [(5, 18), (6, 8), (15, 17), (16, 7)],
   [(0, 14), (1, 4), (10, 13), (11, 3)],
   [(5, 9), (14, 18), (15, 8)],
   [(0, 5), (9, 14), (10, 4)],
   [(4, 10), (5, 0), (14, 9)],
   [(8, 15), (9, 5), (18, 14)],
   [(3, 11), (4, 1), (13, 10), (14, 0)],
   [(7, 16), (8, 6), (17, 15), (18, 5)],
   [(2, 12), (3, 2), (12, 11), (13, 1)]],
  [[(2, 13), (3, 3), (12, 12), (13, 2)],
   [(6, 18), (7, 8), (16, 17), (17, 7)],
   [(1, 14), (2, 4), (11, 13), (12, 3)],
   [(6, 9), (15, 18), (16, 8)],
   [(0, 15), (1, 5), (10, 14), (11, 4)],
   [(5, 10), (6, 0), (15, 9)],
   [(0, 6), (9, 15), (10, 5)],
   [(4, 11), (5, 1), (14, 10), (15, 0)],
   [(8, 16), (9, 6), (18, 15)],
   [(3, 12), (4, 2), (13, 11), (14, 1)],
   [(7, 17), (8, 7), (17, 16), (18, 6)]],
  [[(7, 18), (8, 8), (17, 17), (18, 7)],
   [(2, 14), (3, 4), (12, 13), (13, 3)],
   [(7, 9), (16, 18), (17, 8)],
   [(1, 15), (2, 5), (11, 14), (12, 4)],
   [(6, 10), (7, 0), (16, 9)],
   [(0, 16), (1, 6), (10, 15), (11, 5)],
   [(5, 11), (6, 1), (15, 10), (16, 0)],
   [(0, 7), (9, 16), (10, 6)],
   [(4, 12), (5, 2), (14, 11), (15, 1)],
   [(8, 17), (9, 7), (18, 16)],
   [(3, 13), (4, 3), (13, 12), (14, 2)]],
  [[(3, 14), (4, 4), (13, 13), (14, 3)],
   [(8, 9), (17, 18), (18, 8)],
   [(2, 15), (3, 5), (12, 14), (13, 4)],
   [(7, 10), (8, 0), (17, 9)],
   [(1, 16), (2, 6), (11, 15), (12, 5)],
   [(6, 11), (7, 1), (16, 10), (17, 0)],
   [(0, 17), (1, 7), (10, 16), (11, 6)],
   [(5, 12), (6, 2), (15, 11), (16, 1)],
   [(0, 8), (9, 17), (10, 7)],
   [(4, 13), (5, 3), (14, 12), (15, 2)],
   [(8, 18), (9, 8), (18, 17)]]
]

def pairFamily (m : Fin 9) (r : Fin 11) : List (Nat × Nat) :=
  (pairTable.getD m.val []).getD r.val []

theorem pair_family_exact (m : Fin 9) (r : Fin 11) (b c : Fin 19) :
    (b.val, c.val) ∈ pairFamily m r ↔
      (b.val + c.val) % 9 = m.val ∧
      (10*b.val + c.val) % 11 = r.val := by
  revert m r b c
  decide +kernel

def need9 (start target : Fin 9) : Fin 9 :=
  ⟨(target.val + 9 - start.val) % 9, Nat.mod_lt _ (by decide)⟩

def need11 (start target : Fin 11) : Fin 11 :=
  ⟨(target.val + 11 - start.val) % 11, Nat.mod_lt _ (by decide)⟩

theorem shift9_exact (start suffix target : Fin 9) :
    (start.val + suffix.val) % 9 = target.val ↔
      suffix.val = (need9 start target).val := by
  revert start suffix target
  decide +kernel

theorem shift11_exact (start suffix target : Fin 11) :
    (start.val + suffix.val) % 11 = target.val ↔
      suffix.val = (need11 start target).val := by
  revert start suffix target
  decide +kernel

theorem mass_pair_value (start : Fin 9) (b c : Fin 19) :
    (massObserver.run start [b.val, c.val]).val =
      (start.val + (b.val + c.val) % 9) % 9 := by
  revert start b c
  decide +kernel

theorem residue_pair_value (start : Fin 11) (b c : Fin 19) :
    (residueObserver.run start [b.val, c.val]).val =
      (start.val + (10*b.val + c.val) % 11) % 11 := by
  revert start b c
  decide +kernel

def terminalFamily (m : Fin 9) (r : Fin 11) : List (List Nat) :=
  (List.range 18).flatMap fun a0 =>
    (List.range 19).flatMap fun b =>
      (pairFamily
        (need9 (massObserver.run massObserver.start [a0+1, b]) m)
        (need11 (residueObserver.run residueObserver.start [a0+1, b]) r)).map
        (fun cd => [a0+1, b, cd.1, cd.2])

theorem terminal_family_complete (xs : List Nat) (hx : Eligible 4 xs)
    (m : Fin 9) (r : Fin 11)
    (hm : massObserver.run massObserver.start xs = m)
    (hr : residueObserver.run residueObserver.start xs = r) :
    xs ∈ terminalFamily m r := by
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
  rcases xs with _ | ⟨d, xs⟩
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
  have hc : c < 19 := hx.2.1 c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
  have hd : d < 19 := hx.2.1 d (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self)))
  have hp : 0 < a := hx.2.2
  let pm := massObserver.run massObserver.start [a, b]
  let pr := residueObserver.run residueObserver.start [a, b]
  have hm' : (pm.val + (c+d)%9)%9 = m.val := by
    have h := congrArg Fin.val hm
    change (massObserver.run pm [c, d]).val = m.val at h
    rw [mass_pair_value pm ⟨c, hc⟩ ⟨d, hd⟩] at h
    exact h
  have hr' : (pr.val + (10*c+d)%11)%11 = r.val := by
    have h := congrArg Fin.val hr
    change (residueObserver.run pr [c, d]).val = r.val at h
    rw [residue_pair_value pr ⟨c, hc⟩ ⟨d, hd⟩] at h
    exact h
  have hm'' : (c+d)%9 = (need9 pm m).val :=
    (shift9_exact pm ⟨(c+d)%9, Nat.mod_lt _ (by decide)⟩ m).mp hm'
  have hr'' : (10*c+d)%11 = (need11 pr r).val :=
    (shift11_exact pr ⟨(10*c+d)%11, Nat.mod_lt _ (by decide)⟩ r).mp hr'
  have hpair : (c,d) ∈ pairFamily (need9 pm m) (need11 pr r) :=
    (pair_family_exact (need9 pm m) (need11 pr r) ⟨c, hc⟩ ⟨d, hd⟩).mpr
      ⟨hm'', hr''⟩
  have hae : a-1+1 = a := by omega
  apply List.mem_flatMap.mpr
  refine ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
  rw [hae]
  apply List.mem_flatMap.mpr
  refine ⟨b, List.mem_range.mpr hb, ?_⟩
  exact List.mem_map.mpr ⟨(c,d), hpair, rfl⟩

/-- The certificate checks complete prefixes, with one common prefix in
both echo constraints, every physical mask, and every positive clause. -/
theorem terminal_family_checked (q : Query CompactNode)
    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)
    (hEcho : ∀ xs, Eligible 4 xs →
      test q (run nextFast xs compactInitial) = true →
      massObserver.run massObserver.start xs = m ∧
      residueObserver.run residueObserver.start xs = r)
    (hCheck : (terminalFamily m r).all (fun xs =>
      decide (test q (run nextFast xs compactInitial) = true →
        xs ∈ answers)) = true) :
    Complete nextFast compactInitial 4 q answers := by
  intro xs hx ht
  have he := hEcho xs hx ht
  have hm := terminal_family_complete xs hx m r he.1 he.2
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck xs hm)) ht

#print axioms pair_family_exact
#print axioms shift9_exact
#print axioms shift11_exact
#print axioms mass_pair_value
#print axioms residue_pair_value
#print axioms terminal_family_complete
#print axioms terminal_family_checked

end P196.OriginalCountObserver.StageThirtyThreePrefixFamily
