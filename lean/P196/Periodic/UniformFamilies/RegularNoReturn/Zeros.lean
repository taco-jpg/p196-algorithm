import P196.Periodic.UniformFamilies.RegularNoReturn.Bridge

/-! The sixteenth phase creates a long zero column-sum interval. The
existing actual carry theorem propagates its interior through every
further ordinary addition, with no prescribed overflow itinerary. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily PaperBulkArithmetic

theorem digitAt_append_left (A B : List Nat) (i : Nat) (hi : i<A.length) :
    digitAt (A++B) i=digitAt A i := by
  unfold digitAt
  rw [List.getElem?_append_left hi]

theorem digitAt_append_right (A B : List Nat) (i : Nat) (hi : A.length≤i) :
    digitAt (A++B) i=digitAt B (i-A.length) := by
  unfold digitAt
  rw [List.getElem?_append_right hi]

theorem digitAt_replicate (n d i : Nat) (hi : i<n) : digitAt (List.replicate n d) i=d := by
  simp only [digitAt,List.getElem?_replicate_of_lt hi,Option.getD_some]

theorem band_left_digit (L C R : List Nat) (x y n i : Nat)
    (hiL : L.length≤i) (hi : i<L.length+n) : digitAt (band L x C y R n) i=x := by
  unfold band
  rw [digitAt_append_right _ _ i hiL,digitAt_append_left _ _ _ (by simp; omega)]
  exact digitAt_replicate n x _ (by omega)

theorem band_right_digit (L C R : List Nat) (x y n i : Nat)
    (hlo : L.length+n+C.length≤i) (hhi : i<L.length+n+C.length+n) :
    digitAt (band L x C y R n) i=y := by
  unfold band
  rw [digitAt_append_right _ _ i (by omega),
    digitAt_append_right _ _ _ (by simp; omega)]
  simp only [List.length_replicate]
  rw [digitAt_append_right _ _ _ (by omega),
    digitAt_append_left _ _ _ (by simp; omega)]
  exact digitAt_replicate n y _ (by omega)

theorem phase16_length (r : Nat) (hr : 7≤r) : (phaseWord 16 r).length=2*r+10 := by
  simp only [phaseWord,sourceRow,Row.word,band,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem phase16_low_zero (r i : Nat) (hr : 7≤r) (hlo : 7≤i) (hhi : i<r) :
    digitAt (phaseWord 16 r) i=0 := by
  apply band_left_digit
  · exact hlo
  · change i<7+(r-7)
    omega

theorem phase16_high_zero (r i : Nat) (hr : 7≤r) (hlo : r+9≤i) (hhi : i<2*r+2) :
    digitAt (phaseWord 16 r) i=0 := by
  apply band_right_digit
  · change 7+(r-7)+9≤i
    omega
  · change i<7+(r-7)+9+(r-7)
    omega

theorem phase16_zero_columns (r i : Nat) (hr : 20≤r) (hlo : 8≤i) (hhi : i<r) :
    digitAt (pairs (phaseWord 16 r)) i=0 := by
  have hlen := phase16_length r (by omega)
  rw [←columnSum_list _ i (by omega)]
  unfold Agent422BaseDigits.columnSum Agent422BaseDigits.reflected
  rw [phase16_low_zero r i (by omega) (by omega) hhi,
    phase16_high_zero r ((phaseWord 16 r).length-1-i) (by omega) (by omega) (by omega)]

theorem zero_step (t : Nat) (h : BulkStep 10 0 t) : t=0 := by
  simpa [BulkStep,phase] using h.2

theorem zero_path (S : Nat → Nat) (m : Nat) (h0 : S 0=0)
    (h : ∀ t, t<m → BulkStep 10 (S t) (S (t+1))) : S m=0 := by
  induction m with
  | zero => exact h0
  | succ m ih =>
      have hz := ih (fun t ht => h t (by omega))
      have hs := h m (by omega)
      rw [hz] at hs
      exact zero_step _ hs

/-- The full protected zero interval, with the actual nondecreasing width.
The canonical numeral is for the ordinary orbit at time 16+h. -/
theorem late_zero_interval (r h : Nat) (hr : 20≤r) (hreserve : 2*h+9≤r) :
    ∃ d L, Agent422BaseDigits.Canonical 10 (orbit 10 (val 10 (W 10 r)) (16+h)) d L ∧
      2*r+10≤L ∧ ∀ i, 8+h≤i → i<r-h → Agent422BaseDigits.columnSum d L i=0 := by
  let D:=phaseWord 16 r
  let q:=digitAt (pairs D)
  have hc := phase_actual_canonical 16 r (by omega)
  have hrep (i : Nat) (hi : i<D.length) : q i=Agent422BaseDigits.columnSum (digitAt D) D.length i :=
    (columnSum_list D i hi).symm
  have hz : ConstantRun q 8 r 0 := fun i hi hj => phase16_zero_columns r i hr hi hj
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hev := ordinary_run_evolution 10 (val 10 D) D.length 8 r 0 h (by omega)
    (digitAt D) q hc hrep (by omega) (by omega) hz
  have hv : bandValue 10 q D.length 8 h=0 := zero_path _ h hev.1 hev.2.2
  obtain ⟨e,he,hrun⟩ := ordinary_band_representation 10 (val 10 D) D.length 8 r 0 h h
    (by omega) (digitAt D) q hc hrep (by omega) (by omega) hz (by omega)
  have hw := iter_width_lower 10 q D.length h
  have hnum : Agent422BaseDigits.orbit 10 (by decide) (val 10 D) h=
      orbit 10 (val 10 (W 10 r)) (16+h) := by
    rw [ordinary_orbit_eq,orbit_add,sixteen_step_table r 16 hr (by omega)]
  refine ⟨e,(PaperPureProfiles.iterPairs 10 q D.length h).1,?_,by omega,?_⟩
  · rw [←hnum]
    exact he
  · intro i hi hj
    rw [hrun i hi hj,hv]

/-- Two adjacent zeros survive under the source's original bound. -/
theorem late_adjacent_zeros (r h : Nat) (hr : 20≤r) (hreserve : 2*h+10≤r) :
    ∃ d L i, Agent422BaseDigits.Canonical 10 (orbit 10 (val 10 (W 10 r)) (16+h)) d L ∧
      i+1<L ∧ Agent422BaseDigits.columnSum d L i=0 ∧
      Agent422BaseDigits.columnSum d L (i+1)=0 := by
  obtain ⟨d,L,hc,hL,hz⟩ := late_zero_interval r h hr (by omega)
  exact ⟨d,L,8+h,hc,by omega,hz (8+h) (by omega) (by omega),
    hz (8+h+1) (by omega) (by omega)⟩

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.phase16_zero_columns
#print axioms PaperRegularNoReturn.late_zero_interval
#print axioms PaperRegularNoReturn.late_adjacent_zeros
