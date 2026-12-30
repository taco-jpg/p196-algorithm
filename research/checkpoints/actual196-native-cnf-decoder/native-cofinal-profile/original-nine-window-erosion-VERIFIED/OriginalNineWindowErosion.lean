import OriginalConstantBandDecomposition
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Every constant subband of width >=3 inside an arbitrary
    original trace producing an all-nine literal output segment
    must itself have source coefficient nine. The proof consumes
    all earlier positions by original transitions, deriving the
    local carry bits rather than assuming independent ports. -/
theorem original_nine_trace_constant_subband {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hl : s.low≤1) (hg : s.overflow≤1)
    (hys : ∀ y∈ys,y=9) (p r : List Nat) (q R : Nat)
    (hR : 3≤R) (hx : xs=p++List.replicate R q++r) : q=9 := by
  induction p generalizing s e xs ys with
  | nil =>
    have he : List.replicate R q=q::q::q::List.replicate (R-3) q := by
      conv => lhs; rw [show R=R-3+3 by omega]
      rfl
    rw [List.nil_append,he] at hx
    subst xs
    exact original_nine_constant_three_source h hl hg hys
  | cons a p ih =>
    cases h with
    | stop s => simp at hx
    | @more s t e b xs ys hb ht =>
      have hcons : b::xs=a::(p++List.replicate R q++r) := hx
      obtain ⟨_,hxs⟩ := List.cons.inj hcons
      have htl := originalTransition_low_bit hb hl
      have htg : t.overflow≤1 := by rw [originalTransition_overflow_eq hb]; exact hg
      have hy : ∀ y∈ys,y=9 := fun y hy => hys y (by simp [hy])
      exact ih ht htl htg hy hxs

/-- Exact length accounting: from an arbitrary consumed all-nine
    output segment, a source with at most K literal bands and
    length exceeding K*(L-1) must have a literal length-L nine
    subband, provided L>=3. No finite upper bound on L or K. -/
theorem original_nine_trace_long_subband {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hl : s.low≤1) (hg : s.overflow≤1)
    (hys : ∀ y∈ys,y=9) (K L : Nat) (hL : 3≤L)
    (hK : (originalBandDecompose xs).length≤K) (htotal : K*(L-1)<xs.length) :
    ∃ p r : List Nat, xs=p++List.replicate L 9++r := by
  obtain ⟨b,hb,hbl⟩ := originalBand_long_exists xs K L hK htotal
  obtain ⟨p,r,hword⟩ := originalBand_occurs hb
  rw [originalBandWord_decompose] at hword
  have hq := original_nine_trace_constant_subband h hl hg hys p r b.1 b.2
    (by omega) hword
  refine ⟨p,List.replicate (b.2-L) 9++r,?_⟩
  have he : List.replicate b.2 9=List.replicate L 9++List.replicate (b.2-L) 9 := by
    rw [List.replicate_append_replicate,show L+(b.2-L)=b.2 by omega]
  rw [hword,hq,he] <;> simp only [List.append_assoc]

/-- Literal replicated subband entails the exact pointwise
    all-nine condition in the original word at its known offset. -/
theorem original_all_nine_from_subband {w : Word} (p r : List Nat) (L : Nat)
    (hw : w.pairs=p++List.replicate L 9++r) :
    OriginalAllNineWindow w p.length L := by
  intro i hi hR
  rw [hw,List.append_assoc]
  have hi' : i<(p++(List.replicate L 9++r)).length := by simp; omega
  rw [List.getD_eq_getElem?_getD,getElem?_pos _ i hi',Option.getD_some,
    List.getElem_append_right hi,List.getElem_append_left (by simp; omega),List.getElem_replicate]

/-- Quantitative backward erosion at an arbitrary internal nine
    window in a genuine original Link. The chosen source nine
    subwindow is inside the actual aligned consumed interval.
    If the source has at most K bands, the threshold R>K*(L-1)
    forces such a subwindow of length L>=3. -/
theorem original_nine_window_backward_subwindow {u v : Word} (h : Link u v)
    (k R K L : Nat) (hR : K*(L-1)<R) (hL : 3≤L)
    (hwidth : k+R≤u.pairs.length) (h9 : OriginalAllNineWindow v k R)
    (hK : (originalBandDecompose ((u.pairs.drop k).take R)).length≤K) :
    ∃ offset, offset+L≤R ∧ OriginalAllNineWindow u (k+offset) L := by
  obtain ⟨a,ha,hw,s,e,ys,hg,hlo,hhi,ht,hys⟩ :=
    original_nine_window_extract h k R hwidth h9
  have hlen : ((u.pairs.drop k).take R).length=R :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  obtain ⟨p,r,hword⟩ := original_nine_trace_long_subband ht hlo
    (by rw [hg]; exact ha) hys K L hL hK (by rw [hlen]; exact hR)
  have hbound : p.length+L≤R := by
    rw [hword,List.length_append,List.length_append,List.length_replicate] at hlen
    omega
  have hu : u.pairs=(u.pairs.take k++p)++List.replicate L 9++
    (r++(u.pairs.drop k).drop R) := by
    have hdrop := List.take_append_drop R (u.pairs.drop k)
    rw [hword] at hdrop
    have hfull := List.take_append_drop k u.pairs
    rw [←hdrop] at hfull
    simpa only [List.append_assoc] using hfull.symm
  have hw := original_all_nine_from_subband _ _ L hu
  have hplen : (u.pairs.take k++p).length=k+p.length := by
    rw [List.length_append,List.length_take_of_le (by omega)]
  rw [hplen] at hw
  exact ⟨p.length,hbound,hw⟩

/-- Adjacent-change version of the exact same result; this avoids
    any external run-decomposition assumption. -/
theorem original_nine_window_backward_adjacent {u v : Word} (h : Link u v)
    (k R C L : Nat) (hR : (C+1)*(L-1)<R) (hL : 3≤L)
    (hwidth : k+R≤u.pairs.length) (h9 : OriginalAllNineWindow v k R)
    (hC : originalAdjacentChanges ((u.pairs.drop k).take R)≤C) :
    ∃ offset, offset+L≤R ∧ OriginalAllNineWindow u (k+offset) L := by
  apply original_nine_window_backward_subwindow h k R (C+1) L hR hL hwidth h9
  exact Nat.le_trans (originalBandDecompose_count_bound _) (Nat.add_le_add_right hC 1)

#print axioms original_nine_trace_constant_subband
#print axioms original_nine_trace_long_subband
#print axioms original_all_nine_from_subband
#print axioms original_nine_window_backward_subwindow
#print axioms original_nine_window_backward_adjacent
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
