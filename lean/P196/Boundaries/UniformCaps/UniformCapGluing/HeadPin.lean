import P196.Boundaries.UniformCaps.UniformCapGluing.First228

/-! Necessary head pins for the canonical exact right-cap construction.
This adapts the independently checked head-pin proof to the shared gluing
definitions. It makes no cap-existence or bounded-domain exclusion claim. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem head_arithmetic (u c d x b : Nat)
    (hu : u ≤ 18) (hc : c ≤ 1)
    (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hx : x ≤ 18) (hb : b ≤ 1)
    (hsecond : d+(u+(x+b)/10)%10=d+d)
    (hthird : (x+c)%10+(x+b)%10=d+d) : x=u ∧ b=c := by
  have huc := hr c hc
  have ha : (x+b)/10 ≤ 1 := by omega
  have hac : (x+b)/10=c := by omega
  have hu0 := hr 0 (by decide)
  have hu1 := hr 1 (by decide)
  have hc0 : c=0 ∨ c=1 := by omega
  have hb0 : b=0 ∨ b=1 := by omega
  rcases hc0 with rfl|rfl <;> rcases hb0 with rfl|rfl <;> omega

/-- Complete accepted right caps at an advancing unshifted frame force the
first cap cell and its actual inward carry to equal the adjacent bulk. -/
theorem accepted_right_head_pin (f : CapFrame) (u c d x : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hh : f.highIn ≤ 1) (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(x::T)) ([d+d,d+d]++Z)) :
    x=u ∧ exitCarry T.reverse f.highIn=c := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have hR : bounded (x::T) := by
    intro a ha
    exact hcap.1 a (List.mem_append_right _ ha)
  have hx : x ≤ 18 := hR x (by simp)
  have hT : bounded T := by
    intro a ha
    exact hR a (by simp [ha])
  have hTr : bounded T.reverse := by
    intro a ha
    exact hT a (List.mem_reverse.mp ha)
  have hb := exit_bound T.reverse f.highIn hh hTr
  have ha : (x+exitCarry T.reverse f.highIn)/10 ≤ 1 := by omega
  have hra := hr ((x+exitCarry T.reverse f.highIn)/10) ha
  have hhi : (digits (u::u::x::T).reverse f.highIn).reverse =
      d :: (u+(x+exitCarry T.reverse f.highIn)/10)%10 ::
        (x+exitCarry T.reverse f.highIn)%10 :: (digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons, digits_append, exit_append, exitCarry, digits,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_nil, List.cons_append, List.singleton_append, hra, hd]
  have hlo : digits (u::u::x::T) c =
      d::d::((x+c)%10)::digits T ((x+c)/10) := by
    simp only [digits, hr c hc, hd]
  have hpre := congrArg (fun A : List Nat => A.take 3) hcap.2.2.1
  simp only [frameWindow, rightFrame, hH, hM, List.replicate_zero,
    List.replicate_succ, ite_self, window, List.cons_append, List.nil_append,
    hlo, hhi, List.zipWith_cons_cons, List.take_succ_cons, List.take_zero] at hpre
  have he : d+(u+(x+exitCarry T.reverse f.highIn)/10)%10=d+d ∧
      (x+c)%10+(x+exitCarry T.reverse f.highIn)%10=d+d := by
    simpa using hpre
  exact head_arithmetic u c d x (exitCarry T.reverse f.highIn)
    hu hc hr hd hx hb he.1 he.2

def advancePhases : List Nat := [7,15,37,45,53,75]

theorem advance_phase_flags (t : Nat) (ht : t ∈ advancePhases) :
    (tableFrame t).highLeft0.length=0 ∧ (tableFrame t).targetLeft.length=1 := by
  simp [advancePhases] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The original advancing phases impose the same pins on actual cap
acceptance, with no restriction on the cap width. -/
theorem original_right_head_pin (t u c d x : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (ht : t%76 ∈ advancePhases)
    (hcap : Accept (rightFrame (tableFrame (t%76)) c d (d+d))
      ([u,u]++(x::T)) ([d+d,d+d]++Z)) :
    x=u ∧ exitCarry T.reverse (tableFrame (t%76)).highIn=c := by
  have hf := advance_phase_flags (t%76) ht
  have hs := table_shape (t%76) (Nat.mod_lt _ (by decide))
  exact accepted_right_head_pin (tableFrame (t%76)) u c d x T Z
    hu hr hd hs.highIn hf.1 hf.2 hcap

/-- Every canonical returning cap pair has the head pins at all eighteen
advancing phases of its full 228-step return. -/
theorem right_caps_head_pins (P R : Nat → List Nat) (U C D : Nat → Nat)
    (h : Caps228 P R U C D) (t x : Nat) (T : List Nat) (ht : t < 228)
    (hphase : t%76 ∈ advancePhases) (hword : R t=x::T) :
    x=U t ∧ exitCarry T.reverse (tableFrame (t%76)).highIn=C t := by
  have hc := h.right t ht
  rw [hword, h.next t ht] at hc
  exact original_right_head_pin t (U t) (C t) (D t) x T (R ((t+1)%228))
    (h.bound t ht) (h.reset t ht) (h.digit t ht) hphase hc

#print axioms accepted_right_head_pin
#print axioms advance_phase_flags
#print axioms original_right_head_pin
#print axioms right_caps_head_pins
end N76UniformCapGluing
