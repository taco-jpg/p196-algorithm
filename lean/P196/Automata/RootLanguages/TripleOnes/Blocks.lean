import P196.Automata.RootLanguages.TripleOnes.Core
import P196.Automata.OverflowWords.FirstCoordinate.F1Recurrence

/-! Exact single-block classification, including every possible zero-run length. -/

namespace P196.PaperTripleOnes

theorem three_steps_iff (x y z w : Nat) (a b c : Bool) :
    (CarryStep true x a y ∧ CarryStep true y b z ∧ CarryStep true z c w) ↔
      x = 18 ∧ y = 9 ∧ z = 10 ∧ w = 1 ∧ b = true := by
  cases a <;> cases b <;> cases c <;> simp [carry_step_iff,bit,next] <;> omega

theorem run_triple_prefix (gs : List Bool) {x y : Nat} {cs : List Bool}
    (h : Run ([true,true,true] ++ gs) x cs y) :
    ∃ a b ds, x = 18 ∧ cs = a :: true :: b :: ds ∧ Run gs 1 ds y := by
  cases cs with
  | nil => simp [Run] at h
  | cons a cs =>
    cases cs with
    | nil => obtain ⟨_,_,hr⟩ := h; simp [Run] at hr
    | cons c cs =>
      cases cs with
      | nil => obtain ⟨_,_,_,_,hr⟩ := h; simp [Run] at hr
      | cons b ds =>
        obtain ⟨x1,h0,x2,h1,x3,h2,hr⟩ := h
        obtain ⟨hx,_,_,hx3,hc⟩ := (three_steps_iff x x1 x2 x3 a c b).mp ⟨h0,h1,h2⟩
        exact ⟨a,b,ds,hx,by simp [hc],by simpa only [hx3] using hr⟩

theorem run_triple_intro (gs : List Bool) (a b : Bool) {y : Nat} {ds : List Bool}
    (h : Run gs 1 ds y) : Run ([true,true,true] ++ gs) 18 (a :: true :: b :: ds) y := by
  obtain ⟨h0,h1,h2⟩ := (three_steps_iff 18 9 10 1 a true b).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨9,h0,10,h1,1,h2,h⟩

def zeroCarry : List Bool := [false,false,true,false]

private theorem small_zero_table : ∀ r : Fin 5,
    (F1.allWords r.val).all (fun cs => decide
      (eval (List.replicate r.val false) 1 cs = some 18 ↔
        r.val = 4 ∧ cs = zeroCarry)) = true := by
  decide +kernel

private theorem fifth_zero_table :
    (F1.allWords 5).all (fun cs => decide
      (eval [false,false,false,false,false] 1 cs = none)) = true := by
  decide +kernel

theorem fifth_zero_impossible (cs : List Bool) (y : Nat) :
    ¬ Run [false,false,false,false,false] 1 cs y := by
  intro h
  have hlen := run_length h
  have hmem : cs ∈ F1.allWords 5 := by simpa only [hlen] using F1.mem_allWords cs
  have he : eval [false,false,false,false,false] 1 cs = none :=
    of_decide_eq_true (List.all_eq_true.mp fifth_zero_table cs hmem)
  have hy := (run_iff_eval _ _ _ _).mp h
  rw [he] at hy
  contradiction

/-- Any number of legal zero columns returning the forced reset to eighteen is exactly four. -/
theorem zeros_to_eighteen (r : Nat) (cs : List Bool) :
    Run (List.replicate r false) 1 cs 18 ↔ r = 4 ∧ cs = zeroCarry := by
  constructor
  · intro h
    have hr : r ≤ 4 := by
      by_cases hr : r ≤ 4
      · exact hr
      · have he : r = (r - 5) + 5 := by omega
        rw [he] at h
        change Run ([false,false,false,false,false] ++ List.replicate (r - 5) false) 1 cs 18 at h
        obtain ⟨m,a,b,_,ha,_⟩ := run_split [false,false,false,false,false] _ h
        exact False.elim (fifth_zero_impossible a m ha)
    have hlen : cs.length = r := by simpa using run_length h
    have hmem : cs ∈ F1.allWords r := by simpa only [hlen] using F1.mem_allWords cs
    have ht := List.all_eq_true.mp (small_zero_table ⟨r,by omega⟩) cs hmem
    have he : eval (List.replicate r false) 1 cs = some 18 ↔ r = 4 ∧ cs = zeroCarry :=
      of_decide_eq_true ht
    exact he.mp ((run_iff_eval _ _ _ _).mp h)
  · rintro ⟨rfl,rfl⟩
    decide +kernel

def block (r : Nat) : List Bool := [true,true,true] ++ List.replicate r false

def loopCarry (a b : Bool) : List Bool := [a,true,b,false,false,true,false]

theorem block_forces_start (r : Nat) {x y : Nat} {cs : List Bool}
    (h : Run (block r) x cs y) : x = 18 := by
  obtain ⟨_,_,_,hx,_,_⟩ := run_triple_prefix (List.replicate r false) h
  exact hx

/-- Exactly four actual carry-labelled block returns, with independent first and third carries. -/
theorem block_return_iff (r x : Nat) (cs : List Bool) :
    Run (block r) x cs 18 ↔ x = 18 ∧ r = 4 ∧ ∃ a b, cs = loopCarry a b := by
  constructor
  · intro h
    obtain ⟨a,b,ds,hx,hcs,hr⟩ := run_triple_prefix (List.replicate r false) h
    obtain ⟨hr4,hds⟩ := (zeros_to_eighteen r ds).mp hr
    exact ⟨hx,hr4,a,b,by simpa only [hds,zeroCarry,loopCarry] using hcs⟩
  · rintro ⟨rfl,rfl,a,b,rfl⟩
    exact run_triple_intro (List.replicate 4 false) a b
      ((zeros_to_eighteen 4 zeroCarry).mpr ⟨rfl,rfl⟩)

end P196.PaperTripleOnes
