import OriginalFlatNineWindow
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Consecutive ORIGINAL growth-mode consumed positions: if the
    second output is 9, the first high-digit delay and second low
    digit are exact decimal complements. No restriction on the
    first output or on either literal terminal is required. -/
theorem original_growth_nine_neighbor_exact {s t e : State} {q r : Nat}
    (h1 : Transition s q t) (h2 : Transition t r e)
    (hg : t.overflow=1) (ho : emit t r e.high=9) :
    q+r+t.low+t.high=9+10*(s.high+e.low) := by
  have hg0 : s.overflow=1 := (originalTransition_overflow_eq h1).symm.trans hg
  have hd := congrArg (fun x : State => x.delay.toNat) h1.2.2.2.2
  have hd' : t.delay.toNat=(q+t.high)%10 := by
    simpa [nextState,hg0] using hd
  have hl : e.low=(r+t.low)/10 := by rw [h2.2.2.2.2]; rfl
  have hh := h1.2.2.2.1
  simp [emit,hg,hd'] at ho
  omega

/-- Exact low-residue consequence: the sum of the adjacent literal
    input coefficients is congruent to 7, 8 or 9 modulo 10. -/
theorem original_growth_nine_neighbor_residue {s t e : State} {q r : Nat}
    (h1 : Transition s q t) (h2 : Transition t r e)
    (hl : s.low≤1) (hg : t.overflow=1) (ho : emit t r e.high=9) :
    7≤(q+r)%10 ∧ (q+r)%10≤9 := by
  have h := original_growth_nine_neighbor_exact h1 h2 hg ho
  have hl' := originalTransition_low_bit h1 hl
  have hh' := h1.2.2.1
  omega

/-- Uniform internal source neighbor condition for every adjacent
    pair, parameterized by arbitrary source-segment length. -/
def GrowthNineNeighbors : List Nat → Prop
  | [] => True
  | [_] => True
  | q::r::xs => (7≤(q+r)%10 ∧ (q+r)%10≤9) ∧ GrowthNineNeighbors (r::xs)

theorem original_growth_nine_segment {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hg : s.overflow=1)
    (hl : s.low≤1) (hys : ∀ y∈ys,y=9) :
    GrowthNineNeighbors xs := by
  induction h with
  | stop s => trivial
  | @more s t e q xs ys h1 ht ih =>
    have hg' : t.overflow=1 := (originalTransition_overflow_eq h1).trans hg
    have hl' := originalTransition_low_bit h1 hl
    have htail : ∀ y∈ys,y=9 := fun y hy => hys y (by simp [hy])
    have hrec := ih hg' hl' htail
    cases ht with
    | stop t => trivial
    | @more t w e r xs ys h2 hrest =>
      have ho := htail (emit t r w.high) (by simp)
      exact ⟨original_growth_nine_neighbor_residue h1 h2 hl hg' ho,hrec⟩

/-- Arbitrary exact consumed-prefix trace from an initial
    carry-bit state preserves original overflow and both carry
    bit bounds. -/
theorem literalCarryPrefix_bits {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hl : s.low≤1) (hh : s.high≤1) :
    e.overflow=s.overflow ∧ e.low≤1 ∧ e.high≤1 := by
  induction h with
  | stop s => exact ⟨rfl,hl,hh⟩
  | more he ht ih =>
    obtain ⟨hg,hlo,hhi⟩ := ih (originalTransition_low_bit he hl) he.2.2.1
    exact ⟨hg.trans (originalTransition_overflow_eq he),hlo,hhi⟩

/-- Extract the actual correlated original carry segment through
    an arbitrary internal neutral output window. Both endpoint
    carry states and the whole source window are literal, not
    independently chosen. The bound excludes the possible final
    extra pair from being confused with a consumed coefficient. -/
theorem original_nine_window_extract {u v : Word} (hl : Link u v) (k R : Nat)
    (hwidth : k+R≤u.pairs.length) (h9 : OriginalAllNineWindow v k R) :
    ∃ a : Nat, a≤1 ∧ Walk (initial a) u v ∧
      ∃ s e : State, ∃ ys : List Nat,
        s.overflow=a ∧ s.low≤1 ∧ s.high≤1 ∧
        LiteralCarryPrefix s e ((u.pairs.drop k).take R) ys ∧
        (∀ y∈ys,y=9) := by
  obtain ⟨a,ha,hw⟩ := (link_iff u v).mp hl
  obtain ⟨s,p,tail,hv,hp,hr⟩ := literalCarryPrefix_consume (u.pairs.take k) hw
    (u.pairs.drop k) (List.take_append_drop _ _).symm
  have hlp : p.length=k := (literalCarryPrefix_length hp).symm.trans
    (List.length_take_of_le (by omega))
  have hwidth' : R≤(u.pairs.drop k).length := by rw [List.length_drop]; omega
  obtain ⟨e,ys,tail',hv',ht,hr'⟩ := literalCarryPrefix_consume ((u.pairs.drop k).take R) hr
    ((u.pairs.drop k).drop R) (List.take_append_drop _ _).symm
  have hly : ys.length=R := (literalCarryPrefix_length ht).symm.trans
    (List.length_take_of_le hwidth')
  have hseg : v.pairs=p++ys++tail' := by
    change tail=ys++tail' at hv'
    rw [hv,hv',List.append_assoc]
  have hy : (v.pairs.drop k).take R=ys := by
    rw [hseg,List.append_assoc,←hlp,show p.length=p.length+0 by omega,List.drop_append,List.drop_zero]
    rw [List.take_append_of_le_length (by omega),←hly,List.take_length]
  have hmem : ∀ y∈ys,y=9 := by
    intro y hy'
    rw [←hy,List.mem_take_iff_getElem] at hy'
    obtain ⟨i,hi,he⟩ := hy'
    have hi' : i<R := by omega
    have hiv : k+i<v.pairs.length := by
      have hp := List.length_drop (i:=k) (l:=v.pairs)
      omega
    have hget : v.pairs.getD (k+i) 0=y := by
      rw [List.getD_eq_getElem?_getD,getElem?_pos v.pairs _ hiv,Option.getD_some]
      rw [List.getElem_drop] at he
      exact he
    rw [←hget]
    exact h9 (k+i) (by omega) (by omega)
  have hb := literalCarryPrefix_bits hp (by change 0≤1; omega) ha
  exact ⟨a,ha,hw,s,e,ys,hb.1,hb.2.1,hb.2.2,ht,hmem⟩

/-- Exact parameter-uniform original source restrictions of an
    arbitrary internal neutral9 output window. Flat mode forces
    the literal 4,14,14,4 non9 subsequence with carry count
    discrepancy <=2. Growth mode forces every adjacent source
    coefficient sum to have low residue 7,8 or9. No assumption
    is made that either source pattern occurs cofinally on the
    actual orbit. -/
theorem original_nine_window_source_control {u v : Word} (hl : Link u v)
    (k R : Nat) (hwidth : k+R≤u.pairs.length) (h9 : OriginalAllNineWindow v k R) :
    (Walk (initial 0) u v ∧ ∃ s : State,
      flatNineNonNeutral ((u.pairs.drop k).take R)=
        flatNineCycleFrom (flatNinePhase s) (flatNineNonNeutral ((u.pairs.drop k).take R)).length ∧
      -2≤(((u.pairs.drop k).take R).count 14 : Int)-(((u.pairs.drop k).take R).count 4 : Int) ∧
      (((u.pairs.drop k).take R).count 14 : Int)-(((u.pairs.drop k).take R).count 4 : Int)≤2) ∨
    (Walk (initial 1) u v ∧ GrowthNineNeighbors ((u.pairs.drop k).take R)) := by
  obtain ⟨a,ha,hw,s,e,ys,hg,hlo,hhi,ht,hys⟩ :=
    original_nine_window_extract hl k R hwidth h9
  have hh : a=0∨a=1 := by omega
  rcases hh with rfl|rfl
  · have hclass := (original_flat_nine_segment ht hg hlo hhi hys).2.2.2.1
    have hbound := original_flat_nine_count_bound ht hg hlo hhi hys
    exact Or.inl ⟨hw,s,hclass,hbound⟩
  · exact Or.inr ⟨hw,original_growth_nine_segment ht hg hlo hys⟩

#print axioms original_growth_nine_neighbor_exact
#print axioms original_growth_nine_neighbor_residue
#print axioms GrowthNineNeighbors
#print axioms original_growth_nine_segment
#print axioms literalCarryPrefix_bits
#print axioms original_nine_window_extract
#print axioms original_nine_window_source_control
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
