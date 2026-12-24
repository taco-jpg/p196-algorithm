import P196.Direct196Overflow.RegularInverse

/-!
A synchronized relation reads the lower half of a mirrored word from both
ends of one complete run. The right component uses the reversed edge,
without assuming determinism, reversibility, or a finite state type.
-/
namespace Direct196Overflow.ReflectedRun
open RegularInverse
universe u
variable {Q : Type u}

def HalfEdge (E : Q → Nat → Q → Prop)
    (s : Q × Q) (a : Nat) (t : Q × Q) : Prop :=
  E s.1 a t.1 ∧ E t.2 a s.2

def HalfFinal (s : Q × Q) : Prop := s.1 = s.2

private theorem run_append_iff (E : Q → Nat → Q → Prop)
    (xs ys : List Nat) (a c : Q) :
    Run E a (xs ++ ys) c ↔ ∃ b, Run E a xs b ∧ Run E b ys c := by
  induction xs generalizing a with
  | nil =>
      constructor
      · intro h
        exact ⟨a, rfl, h⟩
      · rintro ⟨b, h, ht⟩
        change a = b at h
        subst a
        exact ht
  | cons x xs ih =>
      constructor
      · rintro ⟨d, he, ht⟩
        obtain ⟨b, hl, hr⟩ := (ih d).mp ht
        exact ⟨b, ⟨d, he, hl⟩, hr⟩
      · rintro ⟨b, ⟨d, he, hl⟩, hr⟩
        exact ⟨d, he, (ih d).mpr ⟨b, hl, hr⟩⟩

/-- The two components remain one forward run and one reversed suffix run. -/
theorem half_run_iff (E : Q → Nat → Q → Prop)
    (xs : List Nat) (l r l' r' : Q) :
    Run (HalfEdge E) (l,r) xs (l',r') ↔
      Run E l xs l' ∧ Run E r' xs.reverse r := by
  induction xs generalizing l r with
  | nil =>
      constructor
      · intro h
        change (l,r) = (l',r') at h
        exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩
      · rintro ⟨hl, hr⟩
        change l = l' at hl
        change r' = r at hr
        change (l,r) = (l',r')
        rw [hl, hr]
  | cons x xs ih =>
      constructor
      · rintro ⟨⟨a,b⟩, ⟨heL,heR⟩, ht⟩
        obtain ⟨hl,hr⟩ := (ih a b).mp ht
        refine ⟨⟨a, heL, hl⟩, ?_⟩
        rw [List.reverse_cons]
        exact (run_append_iff E xs.reverse [x] r' r).mpr
          ⟨b, hr, ⟨r, heR, rfl⟩⟩
      · rintro ⟨⟨a,heL,hl⟩, hr⟩
        rw [List.reverse_cons] at hr
        obtain ⟨b, hrev, hend⟩ :=
          (run_append_iff E xs.reverse [x] r' r).mp hr
        rcases hend with ⟨c, heR, hc⟩
        change c = r at hc
        subst c
        exact ⟨(a,b), ⟨heL,heR⟩, (ih a b).mpr ⟨hl,hrev⟩⟩

/-- Meeting at a shared state is exactly a complete mirrored run. -/
theorem half_accepts_iff (E : Q → Nat → Q → Prop)
    (xs : List Nat) (l r : Q) :
    Accepts (HalfEdge E) HalfFinal (l,r) xs ↔
      Run E l (xs ++ xs.reverse) r := by
  constructor
  · rintro ⟨⟨a,b⟩, hrun, hfinal⟩
    change a = b at hfinal
    subst b
    obtain ⟨hl,hr⟩ := (half_run_iff E xs l r a a).mp hrun
    exact (run_append_iff E xs xs.reverse l r).mpr ⟨a,hl,hr⟩
  · intro h
    obtain ⟨a,hl,hr⟩ := (run_append_iff E xs xs.reverse l r).mp h
    exact ⟨(a,a), (half_run_iff E xs l r a a).mpr ⟨hl,hr⟩, rfl⟩

#print axioms half_run_iff
#print axioms half_accepts_iff
end Direct196Overflow.ReflectedRun
