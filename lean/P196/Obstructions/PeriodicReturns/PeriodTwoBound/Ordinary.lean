import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Returns
import P196.Periodic.ReturnConstraints.Saturated612.Orbit
import P196.DigitCarry.Centres.LowCenters.Quantitative

namespace PaperPeriodTwoBound

open Agent109 PaperIsolatedInterfaces PaperThreeRun

theorem pair_word_positive_width (n : Nat) (hn : 0<n) : 0<(pairWord n).length := by
  rw [pairWord,pair,zipAdd_length _ _ (by simp),digits_pos n (by omega)]
  simp

theorem ordinary_five_overflow (n : Nat) (hn : 0<n) :
    true∈wordItinerary (pairWord n) 5 := by
  have ha:=PaperMultiBand.pairWord_admissible n (pair_word_positive_width n hn)
  obtain ⟨t,ht,hc⟩:=PaperLowCenters.five_step_overflow _ _ ha
  rw [PaperSaturated612.ordinary_folded_clock,←PaperSaturated612.norm_column_carry] at hc
  apply (word_itinerary_mem (pairWord n) 5).mpr
  refine ⟨t,ht,?_⟩
  rw [ordinary_word_iter,Compat.orbit_eq]
  simp [wordClock,hc]

theorem ordinary_five_bound (n r B : Nat) (hn : 0<n)
    (hp : HasPartition (pairWord n) r B) :
    runCount (pairWord (Lychrel196.orbit n 5))≤B+21*r+5 := by
  have hh:=finite_word_bound (pairWord n) r B 5 (pair_word_valid n) hp (ordinary_five_overflow n hn)
  simpa only [ordinary_word_iter] using hh

theorem ordinary_eventual_bound (n r B : Nat) (hn : 0<n)
    (hp : ∀ t,HasPartition (pairWord (Lychrel196.orbit n t)) r B)
    (t : Nat) (ht : 5≤t) :
    runCount (pairWord (Lychrel196.orbit n t))≤B+21*r+5 := by
  have hh:=ordinary_five_bound (Lychrel196.orbit n (t-5)) r B
    (DecimalDigits.orbit_positive n hn (t-5)) (hp (t-5))
  rw [←LychrelCertificates.orbit_add,show t-5+5=t by omega] at hh
  exact hh

theorem ordinary_eventual_constant_pieces (n r B : Nat) (hn : 0<n)
    (hp : ∀ t,HasPartition (pairWord (Lychrel196.orbit n t)) r B)
    (t : Nat) (ht : 5≤t) :
    ∃ rs,Reduced rs ∧ expand rs=pairWord (Lychrel196.orbit n t) ∧ rs.length≤B+21*r+5 := by
  obtain ⟨rs,hr,he⟩:=reduced_exists (pairWord (Lychrel196.orbit n t))
  have hh:=ordinary_eventual_bound n r B hn hp t ht
  rw [←he,runCount_expand rs hr] at hh
  exact ⟨rs,hr,he,hh⟩

theorem sharp_five_clock : wordItinerary (pairWord 10) 5=[false,false,false,false,true] := by decide

theorem sharp_five_orbit :
    List.ofFn (fun t : Fin 6 => Lychrel196.orbit 10 t)=[10,11,22,44,88,176] := by decide

end PaperPeriodTwoBound
