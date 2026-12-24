import P196.Boundaries.Seam152.LapCharge.RawSplice
namespace N152LapCharge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def residues3 : List Int := [0,0,0,0,0,0,1,2,0,1,2,0,0,1,2,1,2,0,1,1,2,0,0,1,0,0,0,1,0,0,2,2,1,2,0,1,2,0,0,1,1,0,0,1,2,2,1,2,1,0,1,2,1,1,0,2,1,0,0,2,0,2,0,1,0,2,0,1,2,1,2,0,2,0,0,1]

theorem residue_table : ∀ t : Fin 76, advance t.val 0 % 3 = residues3.getD t.val 0 := by
  decide +kernel

theorem sum_bound (Q : List Nat) (h : ∀ x ∈ Q, x ≤ 18) : Q.sum ≤ 18*Q.length := by
  induction Q with
  | nil => simp
  | cons a A ih =>
    have ha := h a (by simp)
    have hb := ih (fun v hv => h v (by simp [hv]))
    simp only [List.sum_cons,List.length_cons]
    omega

/-- Quotient bounds for the proposed future affine export. They do not add
anything to the already frozen 64-row N152 numerical input. -/
theorem width18_mod3_row (Q : List Nat) (t : Fin 76)
    (hw : Q.length = 18) (hQ : ∀ x ∈ Q, x ≤ 18)
    (hres : (Q.sum : Int)%3 = advance t.val 0%3) :
    ∃ q : Int, 0 ≤ q ∧ q ≤ 108 ∧ (Q.sum : Int) - 3*q = residues3.getD t.val 0 := by
  have hb := sum_bound Q hQ
  rw [hw] at hb
  rw [residue_table] at hres
  refine ⟨(Q.sum : Int)/3, ?_, ?_, ?_⟩ <;> omega

theorem width18_lap_difference_row (Q Z : List Nat)
    (hwQ : Q.length = 18) (hwZ : Z.length = 18)
    (hQ : ∀ x ∈ Q, x ≤ 18) (hZ : ∀ x ∈ Z, x ≤ 18)
    (h : (Q.sum : Int)%9 = (Z.sum : Int)%9) :
    ∃ q : Int, -36 ≤ q ∧ q ≤ 36 ∧ (Q.sum : Int) - Z.sum = 9*q := by
  have hbQ := sum_bound Q hQ
  have hbZ := sum_bound Z hZ
  rw [hwQ] at hbQ
  rw [hwZ] at hbZ
  refine ⟨((Q.sum : Int)-Z.sum)/9, ?_, ?_, ?_⟩ <;> omega

#print axioms residue_table
#print axioms width18_mod3_row
#print axioms width18_lap_difference_row
end N152LapCharge
