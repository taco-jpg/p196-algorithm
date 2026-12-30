import P196.AffineReturnDynamics.UniformCycles.Step

/-! Complete all-time uniform decimal bulk cycles from actual carry edges. -/

namespace PaperUniformCycles

open PaperTwoCell PaperTwoCell.DecimalCycles

def uniformPeriod (n : Nat) : Nat :=
  if n=0 ∨ n=99 then 1 else if n=33 ∨ n=66 then 2 else 6

theorem uniformPeriod_pos (n : Nat) : 0 < uniformPeriod n := by
  unfold uniformPeriod
  split
  · decide
  · split <;> decide

theorem uniform_least_period : ∀ n, n < 100 → n%11=0 →
    iterate (uniformPeriod n) n=n ∧
      ∀ t, t < uniformPeriod n → 0 < t → iterate t n ≠ n := by
  decide +kernel

theorem uniform_iterate_mod (n : Nat) (hn : n < 100) (hu : n%11=0) :
    ∀ t, iterate t n = iterate (t%uniformPeriod n) n := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < uniformPeriod n
    · rw [Nat.mod_eq_of_lt ht]
    · have hp := uniformPeriod_pos n
      have he : t = (t-uniformPeriod n)+uniformPeriod n := by omega
      have hm : t%uniformPeriod n = (t-uniformPeriod n)%uniformPeriod n := by
        calc
          _ = ((t-uniformPeriod n)+uniformPeriod n)%uniformPeriod n := congrArg (· % uniformPeriod n) he
          _ = _ := Nat.add_mod_right _ _
      calc
        iterate t n = iterate (t-uniformPeriod n) n := by
          rw [he,iterate_add,(uniform_least_period n hn hu).1]
          simp
        _ = iterate ((t-uniformPeriod n)%uniformPeriod n) n := ih _ (by omega)
        _ = _ := by rw [hm]

theorem uniform_iterate_returns_iff (n : Nat) (hn : n < 100)
    (hu : n%11=0) (t : Nat) : iterate t n=n ↔ uniformPeriod n ∣ t := by
  rw [uniform_iterate_mod n hn hu t]
  constructor
  · intro he
    have hz : t%uniformPeriod n=0 := by
      by_cases hz : t%uniformPeriod n=0
      · exact hz
      · exact False.elim ((uniform_least_period n hn hu).2 _
          (Nat.mod_lt _ (uniformPeriod_pos n)) (by omega) he)
    exact Nat.dvd_of_mod_eq_zero hz
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd]
    rfl

/-- Clock bits are arbitrary: a constant bulk's actual digits make its
transition independent of the overflow alignment. -/
theorem uniform_bulk_returns_iff (gs : List Bool) (n : Nat) (hn : n < 100)
    (hu : n%11=0) :
    Path 10 gs (decode n) (decode n) ↔ uniformPeriod n ∣ gs.length := by
  constructor
  · intro hp
    have hfalse := change_path_clock hp ((decode_uniform_iff n hn).mpr hu)
    have he := path_decode (List.replicate gs.length false) n hn (decode n)
      hfalse (by intro g hg; simpa using (List.mem_replicate.mp hg).2)
    simp only [List.length_replicate] at he
    have hnret := decode_injective _ _ (iterate_lt gs.length n hn) hn he.symm
    exact (uniform_iterate_returns_iff n hn hu gs.length).mp hnret
  · intro hd
    have hp := uniform_iterate_path gs n hn hu
    rwa [(uniform_iterate_returns_iff n hn hu gs.length).mpr hd] at hp

/-- Every nonempty closed actual uniform path is either the neutral
nine cycle or one of the ten even recurrent rows with its exact period. -/
theorem closed_uniform_classification (gs : List Bool) (hne : gs ≠ []) (x : Nat) :
    Path 10 gs (x,x) (x,x) ↔ x=9 ∨
      ∃ n, n < 100 ∧ n%11=0 ∧ decode n=(x,x) ∧ uniformPeriod n ∣ gs.length := by
  constructor
  · intro hp
    have hw : Admissible 10 (x,x) := by
      cases hp with
      | nil => exact False.elim (hne rfl)
      | cons hs hp => exact hs.1
    rcases path_last_even_or_nine hp hne (show Uniform (x,x) from rfl) with he | h9
    · right
      let n := encode (x,x)
      have hn : n < 100 := encode_lt hw
      have hdecode : decode n=(x,x) := decode_encode hw he
      have hu : n%11=0 := (decode_uniform_iff n hn).mp (by rw [hdecode]; rfl)
      have hc := (uniform_bulk_returns_iff gs n hn hu).mp (by simpa only [hdecode] using hp)
      exact ⟨n,hn,hu,hdecode,hc⟩
    · left
      exact congrArg Prod.fst h9
  · rintro (rfl | ⟨n,hn,hu,hd,hp⟩)
    · exact nine_path gs
    · simpa only [hd] using (uniform_bulk_returns_iff gs n hn hu).mpr hp

def uniformCycles : List (List Nat) := [[0],[18],[6,12],[2,4,8,16,14,10],[9]]

theorem uniform_cycles_disjoint : uniformCycles.flatten.Nodup := by decide +kernel

theorem uniform_cycles_lengths : uniformCycles.map List.length=[1,1,2,6,1] := by decide +kernel

private theorem cycle_membership_data : ∀ x, x < 19 →
    (x ∈ uniformCycles.flatten ↔ x=9 ∨ x%2=0) := by decide +kernel

theorem recurrent_uniform_iff (x : Nat) :
    (∃ gs, gs ≠ [] ∧ Path 10 gs (x,x) (x,x)) ↔ x ∈ uniformCycles.flatten := by
  constructor
  · rintro ⟨gs,hne,hp⟩
    have hw : x ≤ 18 := by
      cases hp with
      | nil => exact False.elim (hne rfl)
      | cons hs hp => exact hs.1.2.1
    apply (cycle_membership_data x (by omega)).mpr
    rcases path_last_even_or_nine hp hne (show Uniform (x,x) from rfl) with he | hn
    · exact Or.inr he.1
    · exact Or.inl (congrArg Prod.fst hn)
  · intro hx
    have hw : x < 19 := by
      have hfinite : ∀ y ∈ uniformCycles.flatten, y < 19 := by decide +kernel
      exact hfinite x hx
    rcases (cycle_membership_data x hw).mp hx with hn | he
    · subst x
      exact ⟨[false],by decide,nine_path [false]⟩
    · have ha : Admissible 10 (x,x) := ⟨by decide,by omega,by omega⟩
      let n := encode (x,x)
      have hnc : n < 100 := encode_lt ha
      have hd : decode n=(x,x) := decode_encode ha ⟨he,he⟩
      have hu : n%11=0 := (decode_uniform_iff n hnc).mp (by rw [hd]; rfl)
      refine ⟨List.replicate (uniformPeriod n) false,?_,?_⟩
      · intro heq
        have hl := congrArg List.length heq
        simp only [List.length_replicate,List.length_nil] at hl
        have hp := uniformPeriod_pos n
        omega
      · have hp := (uniform_bulk_returns_iff (List.replicate (uniformPeriod n) false) n hnc hu).mpr
          (by simp)
        simpa only [hd] using hp

private theorem uniform_cycle_edge_data : ∀ c ∈ uniformCycles, ∀ i, i < c.length →
    let x := c.getD i 0
    let y := c.getD ((i+1)%c.length) 0
    (x=9 ∧ y=9) ∨ (encode (x,x)<100 ∧ encode (x,x)%11=0 ∧
      decode (encode (x,x))=(x,x) ∧ decode (nextCode (encode (x,x)))=(y,y)) := by
  decide +kernel

theorem uniform_cycles_actual_edges (c : List Nat) (hc : c ∈ uniformCycles)
    (i : Nat) (hi : i < c.length) (g : Bool) :
    Step 10 g (c.getD i 0,c.getD i 0)
      (c.getD ((i+1)%c.length) 0,c.getD ((i+1)%c.length) 0) := by
  rcases uniform_cycle_edge_data c hc i hi with hn | ⟨hn,hu,hx,hy⟩
  · rw [hn.1,hn.2]
    exact nine_step g
  · have hs := change_clock (decoded_step _ hn)
      ((decode_uniform_iff _ hn).mpr hu) g
    simpa only [hx,hy] using hs

#print axioms uniform_step_iff
#print axioms uniform_bulk_returns_iff
#print axioms closed_uniform_classification
#print axioms recurrent_uniform_iff
#print axioms uniform_cycles_actual_edges

end PaperUniformCycles
