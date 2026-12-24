import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherence

/-! Refine the accepted two-edge interior rule to the complete adjacent
source pair. The prefix and reverse-tail carries come from the same actual
word; no carry independence is asserted. -/
namespace N76RightInteriorCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def HighZeroPair (a q : Nat) : Prop :=
  (a=0 ∧ q=0) ∨ (a=9 ∧ q=9) ∨ (a=9 ∧ q=10) ∨ (a=10 ∧ q=9)

private theorem high_zero_pair_finite : ∀ a q : Fin 19, ∀ l h : Fin 2,
    (q.val+(a.val+l.val)/10)%10+(a.val+(q.val+h.val)/10)%10=0 →
    HighZeroPair a.val q.val := by
  unfold HighZeroPair
  decide +kernel

/-- Exact adjacent-pair consequence of one zero shifted coefficient.
Both actual carry ports must be binary. -/
theorem high_zero_pair_arithmetic (a q l h : Nat)
    (ha : a≤18) (hq : q≤18) (hl : l≤1) (hh : h≤1)
    (he : (q+(a+l)/10)%10+(a+(q+h)/10)%10=0) :
    HighZeroPair a q := by
  exact high_zero_pair_finite ⟨a,by omega⟩ ⟨q,by omega⟩
    ⟨l,by omega⟩ ⟨h,by omega⟩ he

private theorem pair_coeff_append (A B : List Nat) (k : Nat)
    (hk : k<A.length) : coeff (A++B) k=coeff A k := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a A ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : k<A.length := by simpa using hk
      simpa only [coeff,List.cons_append,List.drop_succ_cons] using ih k h

/-- A zero on an actual high-stationary output restricts both adjacent
source coefficients, including their shared carry dependence. -/
theorem high_stationary_zero_source_pair (f : CapFrame) (P T Z : List Nat)
    (a q c d v : Nat) (hc : c≤1) (hhi : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=0)
    (hz : P.length+1<Z.length) (hzero : coeff Z (P.length+1)=0)
    (hcap : Accept (rightFrame f c d v) (P++a::q::T) Z) :
    HighZeroPair a q := by
  have hp : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T := by
    intro x hx
    exact hcap.1 x (List.mem_append_right P
      (List.mem_cons_of_mem a (List.mem_cons_of_mem q hx)))
  have ha : a≤18 := hcap.1 a (by simp)
  have hq : q≤18 := hcap.1 q (by simp)
  have hl : exitCarry P c≤1 := exit_bound _ _ hc hp
  have hr : exitCarry T.reverse f.highIn≤1 :=
    exit_bound _ _ hhi (fun x hx => hT x (List.mem_reverse.mp hx))
  have hrc : exitCarry (q::T).reverse f.highIn=
      (q+exitCarry T.reverse f.highIn)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  have hraw : frameWindow (rightFrame f c d v) (P++a::q::T) =
      window (P++a::q::T) c f.highIn
        (loPad (rightFrame f c d v) (P++a::q::T)) [d]
        (endPad (rightFrame f c d v) (P++a::q::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have he := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at he
  rw [hraw,shifted_coefficient] at he
  simp only [rightFrame,hM,List.replicate_zero,List.nil_append] at he
  rw [pair_coeff_append _ _ _ hz,hzero,hrc] at he
  exact high_zero_pair_arithmetic a q (exitCarry P c)
    (exitCarry T.reverse f.highIn) ha hq hl hr he

/-- The double-then-zero target pattern forces one of four actual adjacent
source pairs across a high-stationary / low-moving two-edge window. -/
theorem physical_two_edge_interior_pair_rule
    (f g : CapFrame) (P S T U C : List Nat)
    (a q b r n c0 d0 v0 c1 d1 v1 : Nat)
    (hP : P.length=n+1) (hS : S.length=n+1)
    (hc0 : c0≤1) (hfhi : f.highIn≤1) (hghi : g.highIn≤1) (hc1 : c1≤1)
    (hfH : f.highLeft0.length=1) (hfM : f.targetLeft.length=0)
    (hgH : g.highLeft0.length=0) (hgM : g.targetLeft.length=1)
    (hC : n+1<C.length)
    (hdouble : coeff C n=2*b) (hzero : coeff C (n+1)=0)
    (first : Accept (rightFrame f c0 d0 v0) (P++a::q::T) (S++b::r::U))
    (second : Accept (rightFrame g c1 d1 v1) (S++b::r::U) C) :
    HighZeroPair a q := by
  have hz := low_moving_source_zero g S U C b r c1 d1 v1 n
    hS hc1 hghi hgH hgM hC hdouble hzero second
  have he : coeff (S++b::r::U) (P.length+1)=r := by
    rw [show P.length=S.length by omega]
    simp [coeff,List.drop_append]
  exact high_stationary_zero_source_pair f P T (S++b::r::U) a q c0 d0 v0
    hc0 hfhi hfH hfM (by simp [hP,hS]) (he.trans hz) first

#print axioms high_zero_pair_arithmetic
#print axioms high_stationary_zero_source_pair
#print axioms physical_two_edge_interior_pair_rule
end N76RightInteriorCoherence
