import P196.Boundaries.UniformCaps.UniformCapGluing.First228

/-! Finite data handoff for the already published uniform six-cycle
`PaperUniformCycles.uniformCycles`: [2,4,8,16,14,10].  The classification
and existence of that abstract bulk cycle are not rederived here.  Only
the scalar reset/successor equations used by the exact cap interface are
checked on its six rows.  A Boolean certificate still checks both actual
normalizations, all physical cap guards, and the genuine 227-to-0 edge. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def sixCycle : List Nat := [2,4,8,16,14,10]

def sixValue (rotation t : Nat) : Nat := sixCycle.getD ((t+rotation)%6) 0

def sixCarry (rotation t : Nat) : Nat := sixValue rotation t / 10

def sixDigit (rotation t : Nat) : Nat :=
  (sixValue rotation t + sixCarry rotation t)%10

private theorem six_data : ∀ i : Fin 6,
    let u := sixCycle.getD i.val 0
    let c := u/10
    let d := (u+c)%10
    u ≤ 18 ∧ (∀ b : Fin 2, (u+b.val)/10 = c) ∧
      sixCycle.getD ((i.val+1)%6) 0 = d+d := by
  decide +kernel

theorem six_bound (rotation t : Nat) : sixValue rotation t ≤ 18 := by
  exact (six_data ⟨(t+rotation)%6,Nat.mod_lt _ (by decide)⟩).1

theorem six_reset (rotation t b : Nat) (hb : b ≤ 1) :
    (sixValue rotation t+b)/10 = sixCarry rotation t := by
  exact (six_data ⟨(t+rotation)%6,Nat.mod_lt _ (by decide)⟩).2.1 ⟨b,by omega⟩

theorem six_next228 (rotation t : Nat) :
    sixValue rotation ((t+1)%228) = sixDigit rotation t + sixDigit rotation t := by
  have hn : (((t+1)%228)+rotation)%6 = (((t+rotation)%6)+1)%6 := by omega
  simpa only [sixValue,sixCarry,sixDigit,hn] using
    (six_data ⟨(t+rotation)%6,Nat.mod_lt _ (by decide)⟩).2.2

/-- Executable reflection of the complete literal Accept proposition. -/
def acceptB (f : CapFrame) (Q Z : List Nat) : Bool :=
  Q.all (fun x => decide (x ≤ 18)) &&
  (if exitCarry Q.reverse f.highIn = 0 then f.prefix0 else f.prefix1) &&
  decide (frameWindow f Q = f.targetLeft ++ Z ++ f.targetRight) &&
  (if exitCarry Q f.lowIn = 0 then f.suffix0 else f.suffix1)

theorem acceptB_iff (f : CapFrame) (Q Z : List Nat) :
    acceptB f Q Z = true ↔ Accept f Q Z := by
  simp only [acceptB,Accept,bounded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]

/-- Every row is addressed by its absolute time in the 228-step cap stream. -/
def rowFn (rows : List (List Nat)) (t : Nat) : List Nat := rows.getD t []

def leftRowB (rotation : Nat) (rows : List (List Nat)) (t : Nat) : Bool :=
  let v := sixValue rotation ((t+1)%228)
  acceptB (leftFrame (tableFrame (t%76)) (sixCarry rotation t) (sixDigit rotation t) v)
    (rowFn rows t ++ [sixValue rotation t,sixValue rotation t])
    (rowFn rows ((t+1)%228) ++ [v,v])

def rightRowB (rotation : Nat) (rows : List (List Nat)) (t : Nat) : Bool :=
  let v := sixValue rotation ((t+1)%228)
  acceptB (rightFrame (tableFrame (t%76)) (sixCarry rotation t) (sixDigit rotation t) v)
    ([sixValue rotation t,sixValue rotation t] ++ rowFn rows t)
    ([v,v] ++ rowFn rows ((t+1)%228))

def leftRowsB (rotation : Nat) (rows : List (List Nat)) : Bool :=
  decide (rows.length = 228) && (List.range 228).all (leftRowB rotation rows)

def rightRowsB (rotation : Nat) (rows : List (List Nat)) : Bool :=
  decide (rows.length = 228) && (List.range 228).all (rightRowB rotation rows)

/-- A single shared rotation is used by both independently returning caps. -/
def capsB (rotation : Nat) (left right : List (List Nat)) : Bool :=
  leftRowsB rotation left && rightRowsB rotation right

theorem capsB_iff (rotation : Nat) (left right : List (List Nat)) :
    capsB rotation left right = true ↔
      left.length = 228 ∧ (∀ t ∈ List.range 228, leftRowB rotation left t = true) ∧
      right.length = 228 ∧ (∀ t ∈ List.range 228, rightRowB rotation right t = true) := by
  simp only [capsB,leftRowsB,rightRowsB,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,and_assoc]

theorem checked_row_counts (rotation : Nat) (left right : List (List Nat))
    (h : capsB rotation left right = true) : left.length = 228 ∧ right.length = 228 := by
  have h0 := (capsB_iff rotation left right).mp h
  exact ⟨h0.1,h0.2.2.1⟩

/-- The finite check discharges every premise of the exact Caps228 interface.
In particular, the final row targets row zero, not a separately supplied row. -/
theorem capsB_sound (rotation : Nat) (left right : List (List Nat))
    (h : capsB rotation left right = true) :
    Caps228 (rowFn left) (rowFn right) (sixValue rotation) (sixCarry rotation) (sixDigit rotation) := by
  obtain ⟨_,hl,_,hr⟩ := (capsB_iff rotation left right).mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t _
    exact six_bound rotation t
  · intro t _ b hb
    exact six_reset rotation t b hb
  · intro t _
    rfl
  · intro t _
    exact six_next228 rotation t
  · intro t ht
    exact (acceptB_iff _ _ _).mp (hl t (List.mem_range.mpr ht))
  · intro t ht
    exact (acceptB_iff _ _ _).mp (hr t (List.mem_range.mpr ht))

/-- Concrete solver rows with a kernel-checked capsB proof produce the
unchanged original First228 witness for every uniform middle length. -/
theorem first228_of_checked (rotation : Nat) (left right : List (List Nat))
    (h : capsB rotation left right = true) (n : Nat) :
    N228Construction.First228 (seam (rowFn left) (rowFn right) (sixValue rotation) n) := by
  exact first228_of_caps _ _ _ _ _ (capsB_sound rotation left right h) n

/-- Only the finite two-cap check remains as a certificate premise. -/
theorem lychrel_of_checked (rotation : Nat) (left right : List (List Nat))
    (h : capsB rotation left right = true) (n a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < N76CycleLift.seed (seam (rowFn left) (rowFn right) (sixValue rotation) n) a k ∧
      Agent120.Neutral.Lychrel 10
        (N76CycleLift.seed (seam (rowFn left) (rowFn right) (sixValue rotation) n) a k) := by
  exact lychrel_of_caps _ _ _ _ _ (capsB_sound rotation left right h) n a k ha hk

#print axioms six_bound
#print axioms six_reset
#print axioms six_next228
#print axioms acceptB_iff
#print axioms checked_row_counts
#print axioms capsB_sound
#print axioms first228_of_checked
#print axioms lychrel_of_checked
end N76UniformCapGluing
