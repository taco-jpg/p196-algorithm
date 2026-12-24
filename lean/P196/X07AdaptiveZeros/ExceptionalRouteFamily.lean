import P196.PaperX07ShortReturns.Rows

/-! A parameter-uniform complete ordinary family with the exceptional
paired prefix [2,12]. The existing pumping theorem and final short-row
edge are reused. This does not claim reachability from a regular seed. -/
namespace X07AdaptiveZeros.ExceptionalRouteFamily
open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal
set_option Elab.async false

def row : Nat → Row
  | 0 => ⟨[1,6,4],[9],[9],[13],some 6,0⟩
  | 1 => ⟨[2,12,9],[9],[9],[6],some 14,0⟩
  | _ => ⟨[5,4,9],[9],[9],[14],some 8,0⟩

def edge : Nat → PaperX07Renewal.Edge
  | 0 => ⟨⟨0,1,0,true⟩,⟨0,1,5,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨1,0,3,true⟩,[0,0,1],[1],[1],[0],[6],some 14⟩
  | _ => ⟨⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨0,1,7,true⟩,[1,0,0],[0],[0],[1],[14],some 8⟩

theorem table_checked : ∀ t : Fin 2,
    edgeCheck (row t.val) (row (t.val+1)) (edge t.val)=true ∧
    TAccept 10 (row t.val).gamma (row t.val).mid (edge t.val).centreOut
      (edge t.val).endState true ∧
    TargetShape (row t.val) (row (t.val+1)) (edge t.val) := by
  decide +kernel

def rowWord (t k : Nat) : List Nat := word (row t) (List.replicate k false)

private theorem blocks_nines (t k : Nat) :
    blocks (row t) (List.replicate k false)=List.replicate k 9 := by
  have hx : (row t).X=[9] := by
    cases t with
    | zero => rfl
    | succ t => cases t <;> rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,blocks,Bool.false_eq_true,if_false,hx,ih]
    rfl

theorem row_step (t k : Nat) (ht : t<2) :
    ¬IsPal 10 (val 10 (rowWord t k)) ∧
    step 10 (val 10 (rowWord t k))=val 10 (rowWord (t+1) k) := by
  have hc := table_checked ⟨t,ht⟩
  exact pump_numeric hc.1 hc.2.1 (targetShape_sound hc.2.2) _

theorem row_two_eq_short (k : Nat) :
    rowWord 2 k=PaperX07ShortReturns.rowWord 1 (k+1) := by
  unfold rowWord PaperX07ShortReturns.rowWord word half
  rw [blocks_nines,PaperX07ShortReturns.short_blocks]
  simp [row,PaperX07ShortReturns.shortRow,optList,List.reverse_append,
    List.reverse_replicate,List.append_assoc,List.replicate_succ]

theorem row_zero_shape (k : Nat) :
    rowWord 0 k=[1,6,4] ++ (List.replicate k 9 ++
      ([13,6,13] ++ (List.replicate k 9 ++ [4,6,1]))) := by
  unfold rowWord word half
  rw [blocks_nines]
  simp [row,optList,List.reverse_append,List.reverse_replicate,List.append_assoc]

def actualDigits (k : Nat) : List Nat :=
  [1,6,4] ++ (List.replicate k 9 ++
    ([3,7,3] ++ (List.replicate k 0 ++ [5,6,1])))

theorem row_zero_normalization (k : Nat) :
    norm 10 (rowWord 0 k) 0=(actualDigits k,0) := by
  have h9 (n c : Nat) (hc : c≤1) :=
    norm_replicate_neutral 10 (by omega) n c hc
  have h0 : norm 10 [1,6,4] 0=([1,6,4],0) := by decide +kernel
  have h1 : norm 10 [13,6,13] 0=([3,7,3],1) := by decide +kernel
  have h2 : norm 10 [4,6,1] 1=([5,6,1],0) := by decide +kernel
  rw [row_zero_shape,norm_append,h0]
  simp only [norm_append,h9 k 0 (by omega),h9 k 1 (by omega),h1,h2,
    actualDigits,Nat.reduceSub,Nat.reduceMul,List.append_assoc]

theorem row_zero_actual_digits (k : Nat) :
    digits 10 (val 10 (rowWord 0 k))=actualDigits k := by
  have hlast : (actualDigits k).getLast?=some 1 := by
    have heq : actualDigits k=
        ([1,6,4] ++ List.replicate k 9 ++ [3,7,3] ++
          List.replicate k 0 ++ [5,6]) ++ [1] := by
      simp [actualDigits,List.append_assoc]
    rw [heq,List.getLast?_append]
    rfl
  have h := digits_of_norm 10 (by omega) (rowWord 0 k) (actualDigits k) 0
    (row_zero_normalization k) (by omega) (by
      intro _
      rw [hlast]
      decide)
  simpa using h

/-- The actual paired prefix, not raw coefficients of a value word. -/
theorem actual_exceptional_prefix (k : Nat) :
    (pairs (digits 10 (val 10 (rowWord 0 k)))).take 2=[2,12] := by
  rw [row_zero_actual_digits]
  simp [pairs,actualDigits,List.reverse_append,List.reverse_replicate]

/-- Each parameter gives a true three-addition landing at N_(k+3).
The parameter changes width, not the backward-history depth. -/
theorem three_additions (k : Nat) :
    orbit 10 (val 10 (rowWord 0 k)) 3=
      11*10^(k+3)*(10^(k+5)-1) := by
  change step 10 (step 10 (step 10 (val 10 (rowWord 0 k))))=_
  rw [(row_step 0 k (by decide)).2,(row_step 1 k (by decide)).2,
    row_two_eq_short,(PaperX07ShortReturns.row_step 1 (k+1) (by decide)).2,
    PaperX07ShortReturns.final_value]
  rw [show k+1+4=k+5 by omega,show k+1+2=k+3 by omega]
  ac_rfl

#print axioms table_checked
#print axioms row_step
#print axioms row_two_eq_short
#print axioms row_zero_shape
#print axioms row_zero_normalization
#print axioms row_zero_actual_digits
#print axioms actual_exceptional_prefix
#print axioms three_additions
end X07AdaptiveZeros.ExceptionalRouteFamily
