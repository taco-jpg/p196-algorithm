import P196.PaperX07ShortReturns.Rows

/-! Pending width-parametric obstruction to sixth/seventh positivity.
The exact source/centre data reuse the existing arbitrary-word pump.
The parameter changes width, not image depth or seed reachability. -/
namespace X07AdaptiveZeros.ExceptionalHigherFamily
open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal
set_option Elab.async false
set_option maxRecDepth 10000

def row : Nat → Row
  | 0 => ⟨[2,13,11,14],[9],[9],[5,0],none,0⟩
  | 1 => ⟨[5,7,4,9],[9],[9],[11,0],none,0⟩
  | 2 => ⟨[10,14,9,9],[9],[9],[2,1],none,1⟩
  | 3 => ⟨[1,6,4,9],[9],[9],[12,3],some 2,0⟩
  | 4 => ⟨[2,12,9,9],[9],[9],[4,7],some 4,0⟩
  | _ => ⟨[5,4,9,9],[9],[9],[9,14],some 8,0⟩

def edge : Nat → PaperX07Renewal.Edge
  | 0 => ⟨⟨1,0,4,true⟩,⟨1,0,4,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨0,0,0,true⟩,[1,1,1,0],[0],[0],[0,0],[11,0],none⟩
  | 1 => ⟨⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨0,0,0,true⟩,[0,0,1,1],[1],[1],[0,0],[2,1],none⟩
  | 2 => ⟨⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨0,0,1,true⟩,[1,0,0,0],[0],[0],[0,0],[12,3],some 2⟩
  | 3 => ⟨⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨0,0,3,true⟩,[0,0,1,1],[1],[1],[0,0],[4,7],some 4⟩
  | _ => ⟨⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨0,0,7,true⟩,[1,0,0,0],[0],[0],[0,0],[9,14],some 8⟩

theorem table_checked : ∀ t : Fin 5,
    edgeCheck (row t.val) (row (t.val+1)) (edge t.val)=true ∧
    TAccept 10 (row t.val).gamma (row t.val).mid (edge t.val).centreOut
      (edge t.val).endState true ∧
    TargetShape (row t.val) (row (t.val+1)) (edge t.val) := by
  decide +kernel

def rowWord (t k : Nat) : List Nat := word (row t) (List.replicate k false)

theorem row_step (t k : Nat) (ht : t<5) :
    ¬IsPal 10 (val 10 (rowWord t k)) ∧
    step 10 (val 10 (rowWord t k))=val 10 (rowWord (t+1) k) := by
  have hc := table_checked ⟨t,ht⟩
  exact pump_numeric hc.1 hc.2.1 (targetShape_sound hc.2.2) _

theorem row_orbit (t k : Nat) (ht : t≤5) :
    orbit 10 (val 10 (rowWord 0 k)) t=val 10 (rowWord t k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit_succ,ih (by omega),(row_step t k (by omega)).2]

#print axioms table_checked
#print axioms row_step
#print axioms row_orbit
end X07AdaptiveZeros.ExceptionalHigherFamily


