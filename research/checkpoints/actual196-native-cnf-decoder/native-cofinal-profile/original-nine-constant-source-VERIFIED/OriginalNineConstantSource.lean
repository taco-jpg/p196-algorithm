import OriginalGrowthNineWindow
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Three consecutive equal literal source coefficients can emit
    a nine at the MIDDLE position only if that common coefficient
    itself is nine. Both physical overflow modes are covered.
    For a non-nine common source, the relevant low/high carries
    are forced equal by these consecutive original transitions. -/
theorem original_nine_middle_constant {s t e f : State} {q : Nat}
    (h1 : Transition s q t) (h2 : Transition t q e) (h3 : Transition e q f)
    (hlo : s.low≤1) (hmode : t.overflow≤1)
    (ho : emit t q e.high=9) : q=9 := by
  by_cases hq9 : q=9
  · exact hq9
  · exfalso
    have hq := h1.1
    have hb2 := h2.2.2.1
    have hb3 := h3.2.2.1
    have htlow : t.low=(q+s.low)/10 := by rw [h1.2.2.2.2]; rfl
    have hthigh := h2.2.2.2.1
    have hehigh := h3.2.2.2.1
    have hl : t.low=q/10 := by omega
    have hh : t.high=q/10 := by omega
    have heh : e.high=q/10 := by omega
    have hm : t.overflow=0∨t.overflow=1 := by omega
    rcases hm with hg|hg
    · simp [emit,hg,hl,heh] at ho
      omega
    · have h := original_growth_nine_neighbor_exact h1 h2 hg ho
      rw [hl,hh] at h
      omega

/-- Literal segment version, with exact carry ports and no
    dependency on the segment position or surrounding suffix. -/
theorem original_nine_constant_three_source {s e : State} {q : Nat} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e (q::q::q::xs) ys) (hl : s.low≤1)
    (hg : s.overflow≤1) (hys : ∀ y∈ys,y=9) : q=9 := by
  cases h with
  | more h1 htail =>
    cases htail with
    | more h2 htail =>
      cases htail with
      | more h3 hrest =>
        have hm := (originalTransition_overflow_eq h1)
        apply original_nine_middle_constant h1 h2 h3 hl (by rw [hm]; exact hg)
        exact hys _ (by simp)

/-- Any arbitrary internal output all-nine window of width at least
    three, whose exact aligned original consumed source is constant,
    must come from a literal source-nine window. A constant non-nine
    actual band cannot create such a neutral window, regardless of
    surrounding carries, parity or overflow. -/
theorem original_nine_window_constant_source {u v : Word} (h : Link u v)
    (k R q : Nat) (hR : 3≤R) (hwidth : k+R≤u.pairs.length)
    (h9 : OriginalAllNineWindow v k R)
    (hconst : (u.pairs.drop k).take R=List.replicate R q) : q=9 := by
  obtain ⟨a,ha,hw,s,e,ys,hg,hlo,hhi,ht,hys⟩ :=
    original_nine_window_extract h k R hwidth h9
  have he : List.replicate R q=q::q::q::List.replicate (R-3) q := by
    conv => lhs; rw [show R=R-3+3 by omega]
    rfl
  rw [hconst,he] at ht
  exact original_nine_constant_three_source ht hlo (by rw [hg]; exact ha) hys

/-- Actual orbit specialization of the constraint; gives a true
    source neutral band from any known preceding constant aligned
    sufficiently long neutral output window. It is not an assertion
    such bands do or do not occur at arbitrarily large widths. -/
theorem actual_nine_window_constant_source (t k R q : Nat) (hR : 3≤R)
    (hwidth : k+R≤(actualWord t).pairs.length)
    (h9 : OriginalAllNineWindow (actualWord (t+1)) k R)
    (hconst : ((actualWord t).pairs.drop k).take R=List.replicate R q) :
    ((actualWord t).pairs.drop k).take R=List.replicate R 9 := by
  have h := original_nine_window_constant_source (actual_link t) k R q hR hwidth h9 hconst
  simpa [h] using hconst

#print axioms original_nine_middle_constant
#print axioms original_nine_constant_three_source
#print axioms original_nine_window_constant_source
#print axioms actual_nine_window_constant_source
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
