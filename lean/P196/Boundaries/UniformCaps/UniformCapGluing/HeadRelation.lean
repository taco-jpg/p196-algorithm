import P196.Boundaries.UniformCaps.UniformCapGluing.HeadPin

/-! Exact coupled first-cell relations for the canonical accepted right caps.
All four high-alignment/target-shift cases retain their actual carries and
complete acceptance premises. No returning cap or domain exclusion is asserted. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem second_carry (u c d x b : Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hx : x ≤ 18) (hb : b ≤ 1)
    (he : d+(u+(x+b)/10)%10=d+d) : (x+b)/10=c := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have huc := hr c hc
  have ha : (x+b)/10 ≤ 1 := by omega
  omega

/-- The shifted synthetic border admits exactly the same-residue choices,
excluding coefficient nine even when it differs from the bulk by nine. -/
theorem shifted_head_arithmetic (u c d x b : Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hx : x ≤ 18) (hb : b ≤ 1) :
    (x+c)%10+(u+(x+b)/10)%10=d+d ↔
      (x=u ∨ x+9=u ∨ x=u+9) ∧ x≠9 := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have hu0 := hr 0 (by decide)
  have hu1 := hr 1 (by decide)
  have ha : (x+b)/10 ≤ 1 := by omega
  have hqa := hr ((x+b)/10) ha
  have hqc := hr c hc
  have ha0 : (x+b)/10=0 ∨ (x+b)/10=1 := by omega
  have hbeta0 : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have hc0 : c=0 ∨ c=1 := by omega
  have hb0 : b=0 ∨ b=1 := by omega
  rcases hc0 with rfl|rfl <;> rcases hb0 with rfl|rfl <;>
    rcases ha0 with ha0|ha0 <;> rcases hbeta0 with hbeta0|hbeta0 <;> omega

/-- Actual normalization and full acceptance imply the coupled head relation
for every canonical high-alignment/target-shift combination. -/
theorem accepted_right_head_equations (f : CapFrame) (H m : Bool)
    (u c d x y : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hh : f.highIn ≤ 1)
    (hH : f.highLeft0.length = if H then 1 else 0)
    (hM : f.targetLeft.length = if m then 1 else 0)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(x::T)) ([d+d,d+d]++(y::Z))) :
    (H=false → (x+exitCarry T.reverse f.highIn)/10=c) ∧
    (if m then d+d else y) =
      (x+c)%10 + (if H then (u+(x+exitCarry T.reverse f.highIn)/10)%10
        else (x+exitCarry T.reverse f.highIn)%10) := by
  have hc : c ≤ 1 := by have h := hr 0 (by decide); omega
  have hR : bounded (x::T) := by
    intro a ha
    exact hcap.1 a (List.mem_append_right _ ha)
  have hx : x ≤ 18 := hR x (by simp)
  have hTr : bounded T.reverse := by
    intro a ha
    exact hR a (by simp [List.mem_reverse.mp ha])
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
    simp only [digits,hr c hc,hd]
  have hpre := congrArg (fun A : List Nat => A.take 3) hcap.2.2.1
  cases H <;> cases m <;>
    simp only [frameWindow,rightFrame,hH,hM,List.replicate_zero,List.replicate_succ,
      Bool.false_eq_true,↓reduceIte,ite_self,window,List.nil_append,List.cons_append,
      hlo,hhi,List.zipWith_cons_cons,List.take_succ_cons,List.take_zero] at hpre
  · have he : d+(u+(x+exitCarry T.reverse f.highIn)/10)%10=d+d ∧
        (x+c)%10+(x+exitCarry T.reverse f.highIn)%10=y := by simpa using hpre
    exact ⟨fun _ => second_carry u c d x _ hu hr hd hx hb he.1, he.2.symm⟩
  · have he : d+(u+(x+exitCarry T.reverse f.highIn)/10)%10=d+d ∧
        (x+c)%10+(x+exitCarry T.reverse f.highIn)%10=d+d := by simpa using hpre
    exact ⟨fun _ => second_carry u c d x _ hu hr hd hx hb he.1, he.2.symm⟩
  · have he : (x+c)%10+(u+(x+exitCarry T.reverse f.highIn)/10)%10=y := by
      simpa using hpre
    exact ⟨by simp, he.symm⟩
  · have he : (x+c)%10+(u+(x+exitCarry T.reverse f.highIn)/10)%10=d+d := by
      simpa using hpre
    exact ⟨by simp, he.symm⟩

/-- At high-left length one and target-left length one, the head is the
bulk or differs from it by a signed nine, and the head cannot equal nine. -/
theorem accepted_right_shifted_head_options (f : CapFrame)
    (u c d x y : Nat) (T Z : List Nat)
    (hu : u ≤ 18) (hr : ∀ a, a ≤ 1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hh : f.highIn ≤ 1) (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(x::T)) ([d+d,d+d]++(y::Z))) :
    (x=u ∨ x+9=u ∨ x=u+9) ∧ x≠9 := by
  have hx : x ≤ 18 := hcap.1 x (by simp)
  have hTr : bounded T.reverse := by
    intro a ha
    exact hcap.1 a (by simp [List.mem_reverse.mp ha])
  have hb := exit_bound T.reverse f.highIn hh hTr
  have he := (accepted_right_head_equations f true true u c d x y T Z
    hu hr hd hh hH hM hcap).2
  exact (shifted_head_arithmetic u c d x _ hu hr hd hx hb).mp he.symm

private theorem binary_length_flag (n : Nat) (hn : n ≤ 1) :
    n = if decide (n=1) then 1 else 0 := by
  by_cases h : n=1
  · simp [h]
  · have hz : n=0 := by omega
    simp [hz]

/-- The equations apply to the canonical complete returning cap pair at
every phase, including the genuine phase 227 to phase zero transition. -/
theorem right_caps_head_equations (P R : Nat → List Nat) (U C D : Nat → Nat)
    (h : Caps228 P R U C D) (t x y : Nat) (T Z : List Nat) (ht : t < 228)
    (hword : R t=x::T) (hnextword : R ((t+1)%228)=y::Z) :
    let f := tableFrame (t%76)
    let H := decide (f.highLeft0.length=1)
    let m := decide (f.targetLeft.length=1)
    (H=false → (x+exitCarry T.reverse f.highIn)/10=C t) ∧
    (if m then U ((t+1)%228) else y) =
      (x+C t)%10 + (if H then (U t+(x+exitCarry T.reverse f.highIn)/10)%10
        else (x+exitCarry T.reverse f.highIn)%10) := by
  have hc := h.right t ht
  rw [hword,hnextword,h.next t ht] at hc
  have hs := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hHlen : (tableFrame (t%76)).highLeft0.length ≤ 1 := by
    have hsum := hs.highSum
    omega
  have hMlen : (tableFrame (t%76)).targetLeft.length ≤ 1 := by
    have hsum := hs.targetSum
    omega
  have he := accepted_right_head_equations (tableFrame (t%76)) _ _
    (U t) (C t) (D t) x y T Z (h.bound t ht) (h.reset t ht) (h.digit t ht)
    hs.highIn (binary_length_flag _ hHlen) (binary_length_flag _ hMlen) hc
  simpa only [h.next t ht] using he

#print axioms shifted_head_arithmetic
#print axioms accepted_right_head_equations
#print axioms accepted_right_shifted_head_options
#print axioms right_caps_head_equations
end N76UniformCapGluing
