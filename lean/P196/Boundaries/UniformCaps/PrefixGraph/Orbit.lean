import P196.Boundaries.UniformCaps.PrefixGraph.Physical
import P196.Boundaries.UniformCaps.PrefixGraph.Data
import P196.Boundaries.UniformCaps.UniformCapAccounting.Checker

/-! Bind the original returning right-cap predicate to the exact 228-phase
prefix graph. Three source coefficients are required at every phase; no
constant-width assumption or identification of the three laps is introduced. -/
namespace N76UniformCapPrefixGraph
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Finite geometry certificate for the actual original literal frames. -/
theorem original_prefix_geometry : ∀ t : Fin 228,
    (tableFrame (t.val%76)).highLeft0.length=(if Six.high t then 1 else 0) ∧
    (tableFrame (t.val%76)).targetLeft.length=(if Six.moving t then 1 else 0) := by
  decide +kernel

theorem returning_right_bounded (r : Nat) (Q : Nat → List Nat)
    (h : ReturningRightCap r Q) (t : Fin 228) : bounded (Q t) := by
  have hs := h t.val t.isLt
  simp only [rightCapStep,Nat.mod_eq_of_lt t.isLt] at hs
  intro a ha
  exact hs.1 a (List.mem_append_right _ ha)

private theorem bounded_head (R : List Nat) (h : bounded R) : R.headD 0<19 := by
  cases R with
  | nil => simp
  | cons a R =>
    have hh := h a (by simp)
    simpa using (show a<19 by omega)

private theorem bounded_second (R : List Nat) (h : bounded R) : R.tail.headD 0<19 := by
  cases R with
  | nil => simp
  | cons a R =>
    apply bounded_head R
    intro x hx
    exact h x (List.mem_cons_of_mem a hx)

def capA (r : Nat) (Q : Nat → List Nat) (h : ReturningRightCap r Q)
    (t : Fin 228) : Fin 19 :=
  ⟨(Q t).headD 0,bounded_head (Q t) (returning_right_bounded r Q h t)⟩

def capB (r : Nat) (Q : Nat → List Nat) (h : ReturningRightCap r Q)
    (t : Fin 228) : Fin 19 :=
  ⟨(Q t).tail.headD 0,bounded_second (Q t) (returning_right_bounded r Q h t)⟩

private theorem three_coefficients (R : List Nat) (h : 3≤R.length) :
    ∃ a b e T, R=a::b::e::T := by
  cases R with
  | nil => simp at h
  | cons a R =>
    cases R with
    | nil => simp at h
    | cons b R =>
      cases R with
      | nil => simp at h
      | cons e T => exact ⟨a,b,e,T,rfl⟩

/-- Actual acceptance implies every local edge of the 228-step prefix
orbit, including the literal phase227-to-phase0 return. -/
theorem returning_right_prefix_orbit (r : Fin 2) (Q : Nat → List Nat)
    (h : ReturningRightCap r Q)
    (hw : ∀ t : Fin 228, 3≤(Q t).length) :
    PrefixOrbit 228 (by decide) Six.high Six.moving (Six.value r)
      (capA r Q h) (capB r Q h) := by
  intro t
  let tn := cycNext 228 (by decide) t
  obtain ⟨a,b,e,T,hQ⟩ := three_coefficients (Q t) (hw t)
  obtain ⟨y,z,e',Z,hZ⟩ := three_coefficients (Q tn) (hw tn)
  have htarget : Q ((t.val+1)%228)=y::z::e'::Z := hZ
  have hs := h t.val t.isLt
  simp only [rightCapStep,Nat.mod_eq_of_lt t.isLt,value_eq,carry_eq,digit_eq] at hs
  have hn : sixValue r (t.val+1)=sixDigit r t+sixDigit r t := by
    simpa only [sixValue_mod228] using six_next228 r t.val
  rw [hn,hQ,htarget] at hs
  have hf := original_prefix_geometry t
  have he := accepted_right_local_edge (tableFrame (t.val%76)) (Six.high t) (Six.moving t)
    (sixValue r t) a b e y z T (e'::Z) (six_bound r t)
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    (fun k hk => by simpa only [sixCarry] using six_reset r t.val k hk)
    hf.1 hf.2 hs
  change LocalEdge (Six.high t) (Six.moving t) (Six.value r t)
    ((Q t).headD 0) ((Q t).tail.headD 0)
    ((Q tn).headD 0) ((Q tn).tail.headD 0)
  rw [hQ,hZ]
  simpa only [List.headD_cons,List.tail_cons,Six.value,sixValue,sixCycle] using he

#print axioms original_prefix_geometry
#print axioms returning_right_prefix_orbit
end N76UniformCapPrefixGraph
