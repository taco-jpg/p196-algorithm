import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Local

/-! The interval predicate is equivalent to the usual spatial period-two
condition, including empty, singleton and constant intervals. -/

namespace PaperPeriodTwoBound

open PaperIsolatedInterfaces

def TwoPeriodic (q : Row) (lo hi : Int) : Prop :=
  ∀ i,lo≤i → i+2<hi → q (i+2)=q i

theorem periodic_initial_values (q : Row) (lo : Int) :
    ∃ a b,q lo=alt a b lo ∧ q (lo+1)=alt a b (lo+1) := by
  by_cases h : lo%2=0
  · have hn : (lo+1)%2≠0 := by omega
    exact ⟨q lo,q (lo+1),by simp [alt,h],by simp [alt,hn]⟩
  · have hn : (lo+1)%2=0 := by omega
    exact ⟨q (lo+1),q lo,by simp [alt,h],by simp [alt,hn]⟩

theorem periodic_interval_iff (q : Row) (lo hi : Int) :
    PeriodicOn q lo hi ↔ TwoPeriodic q lo hi := by
  constructor
  · rintro ⟨a,b,h⟩ i hli hih
    rw [h (i+2) (by omega) hih,h i hli (by omega),alt_two]
  · intro h
    obtain ⟨a,b,h0,h1⟩:=periodic_initial_values q lo
    have hn : ∀ n : Nat,lo+(n:Int)<hi → q (lo+n)=alt a b (lo+n) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
          intro hhi
          by_cases hz : n=0
          · subst n; simpa using h0
          by_cases ho : n=1
          · subst n; simpa using h1
          have ht : n-2<n := by omega
          have he : lo+((n-2:Nat):Int)+2=lo+(n:Int) := by omega
          have hs:=h (lo+((n-2:Nat):Int)) (by omega) (by omega)
          rw [he] at hs
          rw [hs,ih (n-2) ht (by omega)]
          simpa only [he] using (alt_two a b (lo+((n-2:Nat):Int))).symm
    refine ⟨a,b,?_⟩
    intro i hli hih
    have he : lo+((i-lo).toNat:Int)=i := by omega
    simpa only [he] using hn (i-lo).toNat (by omega)

end PaperPeriodTwoBound
