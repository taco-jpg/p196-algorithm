import P196.Bands.Interfaces.IsolatedInterfaces.FiniteStep
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility

/-! The itinerary is extracted from actual ordinary integer additions.
The finite isolation theorem assumes only an initial literal window and
its quantified reset margins, not a future matching or carry recurrence. -/

namespace PaperIsolatedInterfaces

open Agent109

def ordinaryProfile (n : Nat) : Profile := finiteProfile (pairWord n) (bounded_pair_digits n)

def clock (n : Nat) : Bool := (norm (pairWord n) 0).2==1

theorem clock_value (n : Nat) : (norm (pairWord n) 0).2=if clock n then 1 else 0 := by
  have hc:=norm_carry_le (pairWord n) 0 (bounded_pair_digits n) (by omega)
  by_cases he : (norm (pairWord n) 0).2=1
  · simp [clock,he]
  · have hz : (norm (pairWord n) 0).2=0 := by omega
    simp [clock,hz]

theorem ordinary_step (n : Nat) :
    ((ordinaryProfile n).update (clock n)).row=(ordinaryProfile (Lychrel196.step n)).row := by
  have hs : (pairWord n).reverse=pairWord n := by
    rw [pairWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]
  have h:=actual_finite_step (pairWord n) (bounded_pair_digits n) hs (clock n) (clock_value n)
  rw [←pairWord_step,←Agent109.Compat.step_eq] at h
  exact h

def itinerary : Nat → Nat → List Bool
  | _,0=>[]
  | n,m+1=>clock n::itinerary (Lychrel196.step n) m

theorem itinerary_length (n m : Nat) : (itinerary n m).length=m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [itinerary,ih]

theorem orbit_tail (n m : Nat) :
    Lychrel196.orbit (Lychrel196.step n) m=Lychrel196.orbit n (m+1) := by
  have h:=LychrelCertificates.orbit_add n 1 m
  simpa only [Lychrel196.orbit,Nat.add_comm 1 m] using h.symm

theorem ordinary_run (n m : Nat) :
    (run (itinerary n m) (ordinaryProfile n)).row=
      (ordinaryProfile (Lychrel196.orbit n m)).row := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
      change (run (itinerary (Lychrel196.step n) m)
        ((ordinaryProfile n).update (clock n))).row=_
      rw [run_ext _ _ _ (ordinary_step n),ih,orbit_tail]

theorem ordinary_step_width (n : Nat) :
    ((pairWord (Lychrel196.step n)).length:Int)=
      ((pairWord n).length:Int)+offset (clock n) := by
  rw [Agent109.Compat.step_eq,pairWord_step,stepWord,pair,
    zipAdd_length _ _ (by simp),normalize_length (pairWord n) (bounded_pair_digits n),clock_value n]
  cases clock n <;> simp [offset]

theorem ordinary_overflows_width (n m : Nat) :
    ((pairWord (Lychrel196.orbit n m)).length:Int)=
      ((pairWord n).length:Int)+overflows (itinerary n m) := by
  induction m generalizing n with
  | zero => simp [Lychrel196.orbit,itinerary,overflows]
  | succ m ih =>
      rw [←orbit_tail,ih,ordinary_step_width]
      simp only [itinerary,overflows]
      omega

/-- REPORT_205 D3's finite-word bridge. The 2m+3 symbols on each side
may be the full gap up to a neighboring core or outside cap. Initial
literal agreement and the margins alone force all later matching. -/
theorem ordinary_isolation (n m : Nat) (u : Profile) (a b : Int)
    (h : Agree u (ordinaryProfile n) a b)
    (hl : a+2*(m:Int)+3≤u.lo) (hr : u.hi+2*(m:Int)+3≤b) :
    (∀ i,a+(m:Int)≤i → i<b-(m:Int) →
      (run (itinerary n m) u).row i=extend (pairWord (Lychrel196.orbit n m)) i) ∧
      a+(m:Int)+3≤(run (itinerary n m) u).lo ∧
      (run (itinerary n m) u).hi+3≤b-(m:Int) := by
  have hh:=isolated_three_resets (itinerary n m) u (ordinaryProfile n) a b h
    (by simpa only [itinerary_length] using hl) (by simpa only [itinerary_length] using hr)
  simp only [itinerary_length] at hh
  refine ⟨?_,hh.2⟩
  intro i hi hj
  have he:=hh.1 i hi hj
  rw [ordinary_run] at he
  exact he

/-- All coordinates in the retained window are actual canonical-word
positions; the ordinary width can only increase by its computed overflows. -/
theorem ordinary_isolation_inside (n m : Nat) (u : Profile) (a b : Int)
    (h : Agree u (ordinaryProfile n) a b)
    (hl : a+2*(m:Int)+3≤u.lo) (hr : u.hi+2*(m:Int)+3≤b)
    (ha : 0≤a) (hb : b≤((pairWord n).length:Int)) :
    ∀ i,a+(m:Int)≤i → i<b-(m:Int) →
      0≤i ∧ i<((pairWord (Lychrel196.orbit n m)).length:Int) ∧
      (run (itinerary n m) u).row i=
        ((pairWord (Lychrel196.orbit n m))[i.toNat]?).getD 0 := by
  intro i hi hj
  have he:=(ordinary_isolation n m u a b h hl hr).1 i hi hj
  have hw:=ordinary_overflows_width n m
  have ho:=overflows_bounds (itinerary n m)
  have hi0 : 0≤i := by omega
  refine ⟨hi0,by omega,?_⟩
  simpa only [extend,if_pos hi0] using he

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.ordinary_step
#print axioms PaperIsolatedInterfaces.ordinary_run
#print axioms PaperIsolatedInterfaces.ordinary_overflows_width
#print axioms PaperIsolatedInterfaces.ordinary_isolation
#print axioms PaperIsolatedInterfaces.ordinary_isolation_inside
