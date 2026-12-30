import P196.Certificates.Graphs.FiniteArithmetic.Equations
import P196.Boundaries.Seams.PartitionResponse.SeamRuns

/-! Exact nonnegative slack-variable reduction, including strict and
negated signed integer inequalities. -/

namespace PaperFiniteArithmetic

theorem ofFn_split {α : Type} (m n : Nat) (f : Fin (m+n) → α) :
    List.ofFn f = List.ofFn (fun i : Fin m => f (i.castAdd n)) ++
      List.ofFn (fun i : Fin n => f (i.natAdd m)) := by
  apply List.ext_getElem (by simp)
  intro k hk hl
  by_cases h : k<m
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h)]
    simp only [List.getElem_ofFn,List.length_ofFn]
    apply congrArg f
    apply Fin.ext
    dsimp
    omega

theorem sumI_split (m n : Nat) (f : Fin (m+n) → Int) :
    sumI f=sumI (fun i : Fin m => f (i.castAdd n))+
      sumI (fun i : Fin n => f (i.natAdd m)) := by
  simp only [sumI_ofFn]
  rw [ofFn_split,Agent107.SeamRuns.int_sum_append]

theorem sumI_zero (n : Nat) : sumI (fun _ : Fin n => (0 : Int))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI,ih,Int.zero_add]

theorem sumI_delta {n : Nat} (i : Fin n) (c : Int) :
    sumI (fun j => if j=i then c else 0)=c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [sumI,Fin.succ_ne_zero,sumI_zero]
    · have hz : (0 : Fin (n+1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero k)
      simp only [sumI,if_neg hz,Fin.succ_inj,Int.zero_add]
      exact ih k

def slackMatrix {m d : Nat} (A : Fin m → Fin d → Int) : Fin m → Fin (d+m) → Int :=
  fun i => Fin.addCases (A i) (fun j => if j=i then 1 else 0)

theorem dot_slack {m d : Nat} (A : Fin m → Fin d → Int) (i : Fin m)
    (u : Fin (d+m) → Nat) :
    dot (slackMatrix A i) u = dot (A i) (fun j => u (j.castAdd m))+
      (u (i.natAdd d) : Int) := by
  unfold dot
  rw [sumI_split d m]
  simp only [slackMatrix,Fin.addCases_left,Fin.addCases_right]
  have he : (fun j : Fin m => (if j=i then (1 : Int) else 0)*(u (j.natAdd d) : Int)) =
      (fun j => if j=i then (u (i.natAdd d) : Int) else 0) := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  rw [he,sumI_delta]

def Inequalities {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int)
    (z : Fin d → Nat) : Prop := ∀ i, dot (A i) z≤b i

theorem inequalities_iff_slack {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    (∃ z : Fin d → Nat, Inequalities A b z) ↔
      ∃ u : Fin (d+m) → Nat, image (slackMatrix A) u=b := by
  constructor
  · rintro ⟨z,hz⟩
    let s : Fin m → Nat := fun i => (b i-dot (A i) z).toNat
    refine ⟨Fin.addCases z s,?_⟩
    funext i
    change dot (slackMatrix A i) (Fin.addCases z s)=b i
    rw [dot_slack]
    simp only [Fin.addCases_left,Fin.addCases_right]
    have hi:=hz i
    change dot (A i) z+((b i-dot (A i) z).toNat : Int)=b i
    omega
  · rintro ⟨u,hu⟩
    refine ⟨fun j => u (j.castAdd m),?_⟩
    intro i
    have hi:=congrFun hu i
    change dot (slackMatrix A i) u=b i at hi
    rw [dot_slack] at hi
    omega

def solveInequalities {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) : Bool :=
  solveEquations (slackMatrix A) b

theorem solveInequalities_spec {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    solveInequalities A b=true ↔ ∃ z : Fin d → Nat, Inequalities A b z := by
  rw [solveInequalities,solveEquations_spec]
  exact (inequalities_iff_slack A b).symm

theorem inequalities_bounded_solution {m d : Nat} (A : Fin m → Fin d → Int)
    (b : Fin m → Int) (h : ∃ z : Fin d → Nat, Inequalities A b z) :
    ∃ z : Fin d → Nat, Inequalities A b z ∧
      ∀ j, z j<2^boxCount (bounds (slackMatrix A) b) := by
  obtain ⟨u,hu,hbound⟩ := bounded_solution (slackMatrix A) b ((inequalities_iff_slack A b).mp h)
  refine ⟨fun j => u (j.castAdd m),?_,fun j => hbound (j.castAdd m)⟩
  intro i
  have hi:=congrFun hu i
  change dot (slackMatrix A i) u=b i at hi
  rw [dot_slack] at hi
  omega

theorem dot_neg {d : Nat} (a : Fin d → Int) (z : Fin d → Nat) :
    dot (fun j => -a j) z = -dot a z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change -a 0*(z 0 : Int)+dot (fun j => -a j.succ) (fun j => z j.succ)=
      -(a 0*(z 0 : Int)+dot (fun j => a j.succ) (fun j => z j.succ))
    rw [ih,Int.neg_mul]
    omega

theorem strict_inequality {d : Nat} (a : Fin d → Int) (b : Int) (z : Fin d → Nat) :
    dot a z<b ↔ dot a z≤b-1 := by omega

theorem negated_inequality {d : Nat} (a : Fin d → Int) (b : Int) (z : Fin d → Nat) :
    ¬dot a z≤b ↔ dot (fun j => -a j) z≤-b-1 := by
  rw [dot_neg]
  omega

end PaperFiniteArithmetic
