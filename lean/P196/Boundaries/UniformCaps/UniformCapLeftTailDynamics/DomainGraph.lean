import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainRelation

/-! Finite output lists for the exact scalar one-tail relaxation.
The output enumeration ranges over the incoming carry 和, only in the
shifted stationary branch, one normalized digit. It does not scan a target
alphabet or add an independent bound to the relation. -/
namespace UniformCapLeftTailDomains

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- All outputs for one fixed incoming carry. The public relation uses
only carries0/1; keeping this auxiliary argument natural simplifies the
two-list implementation. -/
def outputsForCarry (H m : Bool) (u x a : Nat) : List Nat :=
  let c := u/10
  let d := (u+c)%10
  let e := (x+a)/10
  if H then
    if m then [(u+e)%10+(x+c)%10]
    else if (u+e)%10+(x+c)%10=2*d then
      (List.range 10).map (fun q => (x+a)%10+q)
    else []
  else
    if m then [(u+e)%10+d]
    else if e=c then [(x+a)%10+(x+c)%10]
    else []

/-- At most twenty listed outputs; duplicates are harmless for membership. -/
def outcomes (H m : Bool) (u x : Nat) : List Nat :=
  outputsForCarry H m u x 0 ++ outputsForCarry H m u x 1

private theorem finite_carry_exists (P : Nat → Prop) :
    (∃ a : Fin 2, P a.val) ↔ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨a,ha⟩
    have ha2 : a.val<2 := a.isLt
    have he : a.val=0 ∨ a.val=1 := by omega
    rcases he with he | he
    · exact Or.inl (he ▸ ha)
    · exact Or.inr (he ▸ ha)
  · rintro (h | h)
    · exact ⟨⟨0,by decide⟩,h⟩
    · exact ⟨⟨1,by decide⟩,h⟩

private theorem digit_iff_mem (low y : Nat) :
    (∃ q : Fin 10, y=low+q.val) ↔
      y∈(List.range 10).map (fun q => low+q) := by
  constructor
  · rintro ⟨q,hq⟩
    exact List.mem_map.mpr ⟨q.val,List.mem_range.mpr q.isLt,hq.symm⟩
  · intro h
    obtain ⟨q,hq,hy⟩ := List.mem_map.mp h
    exact ⟨⟨q,List.mem_range.mp hq⟩,hy.symm⟩

private theorem fixed_carry_iff_mem (H m : Bool) (u x a y : Nat) :
    (let c := u/10
     let d := (u+c)%10
     let e := (x+a)/10
     if H then
       (if m then y=(u+e)%10+(x+c)%10
        else (u+e)%10+(x+c)%10=2*d ∧
          ∃ q : Fin 10, y=(x+a)%10+q.val)
     else
       (if m then y=(u+e)%10+d
        else e=c ∧ y=(x+a)%10+(x+c)%10)) ↔
      y∈outputsForCarry H m u x a := by
  cases H <;> cases m
  · by_cases he : (x+a)/10=u/10 <;> simp [outputsForCarry,he]
  · simp [outputsForCarry]
  · by_cases he : (u+(x+a)/10)%10+(x+u/10)%10=2*((u+u/10)%10)
    · simpa [outputsForCarry,he] using digit_iff_mem ((x+a)%10) y
    · simp [outputsForCarry,he]
  · simp [outputsForCarry]

/-- Lossless finite enumeration of the scalar relation, for every natural
source 和 target. The physical cap adapter supplies their actual bounds. -/
theorem step_iff_mem_outcomes (H m : Bool) (u x y : Nat) :
    Step H m u x y ↔ y∈outcomes H m u x := by
  calc
    Step H m u x y ↔ ∃ a : Fin 2, y∈outputsForCarry H m u x a.val := by
      unfold Step
      exact exists_congr (fun a => fixed_carry_iff_mem H m u x a.val y)
    _ ↔ y∈outputsForCarry H m u x 0 ∨ y∈outputsForCarry H m u x 1 :=
      finite_carry_exists (fun a => y∈outputsForCarry H m u x a)
    _ ↔ y∈outcomes H m u x := by simp only [outcomes,List.mem_append]

#print axioms step_iff_mem_outcomes

end UniformCapLeftTailDomains
