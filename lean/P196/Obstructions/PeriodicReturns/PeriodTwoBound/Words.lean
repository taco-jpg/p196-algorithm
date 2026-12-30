import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Iteration
import P196.Bands.Interfaces.IsolatedInterfaces.Ordinary

/-! Finite symmetric words use the carry returned by the original decimal
normalizer. All later words, widths, and two-sided profiles are derived. -/

namespace PaperPeriodTwoBound

open Agent109 PaperIsolatedInterfaces

def ValidWord (W : Word) : Prop := Bounded W ∧ W.reverse=W
def wordClock (W : Word) : Bool := (norm W 0).2==1

theorem word_clock_value (W : Word) (h : Bounded W) :
    (norm W 0).2=if wordClock W then 1 else 0 := by
  have hc:=norm_carry_le W 0 h (by omega)
  by_cases he : (norm W 0).2=1
  · simp [wordClock,he]
  · have hz : (norm W 0).2=0 := by omega
    simp [wordClock,hz]

theorem word_step_profile (W : Word) (h : ValidWord W) :
    ((finiteProfile W h.1).update (wordClock W)).row=extend (stepWord W) :=
  actual_finite_step W h.1 h.2 (wordClock W) (word_clock_value W h.1)

theorem word_step_valid (W : Word) (h : ValidWord W) : ValidWord (stepWord W) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hx
    have hb:=((finiteProfile W h.1).update (wordClock W)).bounded (i:Int)
    rw [word_step_profile W h,extend_nat,List.getElem?_eq_getElem hi,Option.getD_some,he] at hb
    exact hb
  · rw [stepWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]

theorem word_step_width (W : Word) (h : Bounded W) :
    ((stepWord W).length:Int)=(W.length:Int)+offset (wordClock W) := by
  rw [stepWord,pair,zipAdd_length _ _ (by simp),normalize_length W h,word_clock_value W h]
  cases wordClock W <;> simp [offset]

def wordIter : Word → Nat → Word
  | W,0=>W
  | W,m+1=>wordIter (stepWord W) m

def wordItinerary : Word → Nat → List Bool
  | _,0=>[]
  | W,m+1=>wordClock W::wordItinerary (stepWord W) m

theorem word_iter_valid (W : Word) (m : Nat) (h : ValidWord W) :
    ValidWord (wordIter W m) := by
  induction m generalizing W with
  | zero => exact h
  | succ m ih => exact ih (stepWord W) (word_step_valid W h)

theorem word_itinerary_length (W : Word) (m : Nat) : (wordItinerary W m).length=m := by
  induction m generalizing W with
  | zero => rfl
  | succ m ih => simp [wordItinerary,ih]

theorem word_run (W : Word) (m : Nat) (h : ValidWord W) :
    (run (wordItinerary W m) (finiteProfile W h.1)).row=extend (wordIter W m) := by
  induction m generalizing W with
  | zero => rfl
  | succ m ih =>
      change (run (wordItinerary (stepWord W) m)
        ((finiteProfile W h.1).update (wordClock W))).row=_
      have he : ((finiteProfile W h.1).update (wordClock W)).row=
          (finiteProfile (stepWord W) (word_step_valid W h).1).row := word_step_profile W h
      rw [run_ext _ _ _ he]
      exact ih (stepWord W) (word_step_valid W h)

theorem word_width (W : Word) (m : Nat) (h : ValidWord W) :
    ((wordIter W m).length:Int)=(W.length:Int)+overflows (wordItinerary W m) := by
  induction m generalizing W with
  | zero => simp [wordIter,wordItinerary,overflows]
  | succ m ih =>
      rw [wordIter,ih _ (word_step_valid W h),word_step_width W h.1]
      simp only [wordItinerary,overflows]
      omega

theorem word_width_bounds (W : Word) (m : Nat) (h : ValidWord W) :
    W.length≤(wordIter W m).length ∧ (wordIter W m).length≤W.length+m := by
  have he:=word_width W m h
  have hb:=overflows_bounds (wordItinerary W m)
  rw [word_itinerary_length] at hb
  omega

theorem word_growth_iff_overflow (W : Word) (m : Nat) (h : ValidWord W) :
    W.length<(wordIter W m).length ↔ true∈wordItinerary W m := by
  have he:=word_width W m h
  rw [←overflows_pos_iff]
  omega

theorem word_itinerary_mem (W : Word) (m : Nat) :
    true∈wordItinerary W m ↔ ∃ t,t<m ∧ wordClock (wordIter W t)=true := by
  induction m generalizing W with
  | zero => simp [wordItinerary]
  | succ m ih =>
      simp only [wordItinerary,List.mem_cons,ih]
      constructor
      · rintro (h | ⟨t,ht,h⟩)
        · exact ⟨0,by omega,h.symm⟩
        · exact ⟨t+1,by omega,h⟩
      · rintro ⟨t,ht,h⟩
        cases t with
        | zero => exact Or.inl h.symm
        | succ t => exact Or.inr ⟨t,by omega,h⟩

theorem word_constant_core (W : Word) (m : Nat) (h : ValidWord W) (lo hi : Int)
    (hp : PeriodicOn (extend W) lo hi) (ho : true∈wordItinerary W m) :
    ConstantOn (extend (wordIter W m)) (lo+2*(m:Int)) (hi-2*(m:Int)) := by
  have hh:=overflow_run (wordItinerary W m) (finiteProfile W h.1) lo hi hp ho
  rw [word_run W m h,word_itinerary_length] at hh
  exact hh

theorem pair_word_valid (n : Nat) : ValidWord (pairWord n) := by
  refine ⟨bounded_pair_digits n,?_⟩
  rw [pairWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]

theorem ordinary_word_iter (n m : Nat) :
    wordIter (pairWord n) m=pairWord (Lychrel196.orbit n m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
      rw [wordIter,←pairWord_step,←Compat.step_eq,ih,orbit_tail]

theorem ordinary_word_itinerary (n m : Nat) : wordItinerary (pairWord n) m=itinerary n m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
      rw [wordItinerary,←pairWord_step,←Compat.step_eq,ih]
      rfl

end PaperPeriodTwoBound
