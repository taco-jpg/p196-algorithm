import P196.InterfaceDynamics.Multiband.Budgets
import P196.BulkCarryArithmetic.Arithmetic.Examples

/-! Unit-charge returns: their six-phase condition is a theorem of the
actual returning labels. Every signed coordinate gain is divisible by nine;
strict ordinary growth gives the complete 36r and odd-r 36r+6 bounds. -/

namespace PaperMultiBand

open Agent109 PaperSuffixBudgets

theorem phase_bulk_agrees (s : Nat) (hn : s ≠ 9) :
    phase s = PaperBulkArithmetic.phase 10 s := by
  unfold phase tOf kOf PaperBulkArithmetic.phase
  split <;> split <;> omega

theorem phase_bulk_step (s : Nat) (hs : s ≤ 18) (hn : s ≠ 9) :
    PaperBulkArithmetic.BulkStep 10 s (phase s) := by
  refine ⟨hs,?_⟩
  change (if s=9 then _ else _)
  rw [if_neg hn,phase_bulk_agrees s hn]

theorem closed_first_symbol (S T : Config) (gs : List Int) (h : ClosedReturn S T gs) :
    T.first.symbol = S.first.symbol := by
  cases h.2 with
  | cons _ _ _ _ _ _ _ hs _ _ => exact hs

theorem Path.outer_bulk_return {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) :
    PaperBulkArithmetic.Path 10 (S 0).first.symbol (S 0).first.symbol m := by
  refine ⟨fun t => (S t).first.symbol,rfl,closed_first_symbol _ _ gs hr,?_⟩
  intro t ht
  dsimp only
  obtain ⟨u,k,_,hs,_,_⟩ := h.steps t ht
  rw [hs]
  have hv := (valid_tail (S t).first (S t).rest (h.valid t (by omega)).1).1
  exact phase_bulk_step _ hv.2.1 hv.2.2

theorem unit_label_interior (s : Nat) (hs : s ≤ 18) (hu : Nat.gcd s 9 = 1) :
    PaperBulkArithmetic.Interior 10 s ∧ s % 3 ≠ 0 := by
  have table : ∀ s : Fin 19, Nat.gcd s.val 9 = 1 →
      PaperBulkArithmetic.Interior 10 s.val ∧ s.val % 3 ≠ 0 := by
    unfold PaperBulkArithmetic.Interior PaperBulkArithmetic.modulus
    decide +kernel
  exact table ⟨s,by omega⟩ hu

theorem Path.unit_six_period {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hu : UnitCharges (S 0).labels) : m % 6 = 0 := by
  by_cases hz : m=0
  · simp [hz]
  have hunit := hu ((S 0).first.symbol : Int) (by
    simp [Config.labels,PaperMultiBand.labels,bandCharges])
  have hnat : Nat.gcd (S 0).first.symbol 9 = 1 := by simpa using hunit
  have hv := (valid_tail (S 0).first (S 0).rest (h.valid 0 (by omega)).1).1
  obtain ⟨hi,hthree⟩ := unit_label_interior _ hv.2.1 hnat
  have hp := h.outer_bulk_return gs hr
  have hper : PaperBulkArithmetic.Periodic 10 (S 0).first.symbol := ⟨m,by omega,hp⟩
  have hd := (PaperBulkArithmetic.decimal_all_returns _ m hi hper).1.mp hp
  rw [if_neg hthree] at hd
  exact Nat.mod_eq_zero_of_dvd hd

theorem cancel_coprime_mod9 (a r : Int) (hu : Nat.gcd a.natAbs 9 = 1)
    (h : (a*r)%9=0) : r%9=0 := by
  have hd : (9 : Int) ∣ a*r := Int.dvd_iff_emod_eq_zero.mpr h
  have hn : 9 ∣ a.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hd
  have hc : Nat.gcd 9 a.natAbs = 1 := by rw [Nat.gcd_comm]; exact hu
  have hx := (Nat.dvd_gcd_mul_iff_dvd_mul (k := 9) (n := a.natAbs) (m := r.natAbs)).mpr hn
  rw [hc,Nat.one_mul] at hx
  exact Int.dvd_iff_emod_eq_zero.mp (Int.ofNat_dvd_left.mpr hx)

theorem unit_residues (cs gs : List Int) (hu : ∀ a ∈ cs, Nat.gcd a.natAbs 9=1)
    (h : Residues cs gs) : gs.sum%9=0 ∧ ∀ g ∈ gs, g%9=0 := by
  induction cs generalizing gs with
  | nil => cases gs with
    | nil => simp
    | cons g gs => exact False.elim h
  | cons a as ih => cases gs with
    | nil => exact False.elim h
    | cons g gs =>
      have ht := ih gs (fun b hb => hu b (by simp [hb])) h.2
      have hc := cancel_coprime_mod9 a (g+gs.sum) (hu a (by simp)) h.1
      refine ⟨hc,?_⟩
      intro t htmem
      rcases List.mem_cons.mp htmem with rfl | htmem
      · omega
      · exact ht.2 t htmem

theorem Path.unit_signed_gains {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hu : UnitCharges (S 0).labels) :
    gs.sum%9=0 ∧ ∀ g ∈ gs, g%9=0 :=
  unit_residues _ _ hu (h.suffix_residues (h.unit_six_period gs hr hu) gs hr)

theorem Path.unit_growth {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hu : UnitCharges (S 0).labels)
    (hp : ∀ g ∈ gs, 0 < g) : ∀ g ∈ gs, g%9=0 ∧ 9 ≤ g := by
  have hh := h.unit_signed_gains gs hr hu
  intro g hg
  exact ⟨hh.2 g hg,by have := hh.2 g hg; have := hp g hg; omega⟩

theorem Path.unit_overflow_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hu : UnitCharges (S 0).labels)
    (hp : ∀ g ∈ gs, 0 < g) : 18 * (S 0).labels.length ≤ clockSum S m := by
  have hg := h.arithmetic_minimum (h.unit_six_period gs hr hu) gs hr hp
  rw [(unit_exact_optimum _ hu).1] at hg
  have hw := h.overflow_gain gs hr
  omega

theorem Path.unit_period_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hu : UnitCharges (S 0).labels)
    (hp : ∀ g ∈ gs, 0 < g) : 36 * (S 0).labels.length ≤ m := by
  have hb := h.period_bound n hn (h.unit_six_period gs hr hu) gs hr hp
  rw [(unit_exact_optimum _ hu).1] at hb
  omega

theorem Path.unit_odd_period_bound {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) (hu : UnitCharges (S 0).labels)
    (hp : ∀ g ∈ gs, 0 < g)
    (hprefix : 3 ≤ (S 0).first.block.length + (S 0).first.extra + 2)
    (hodd : (S 0).labels.length % 2 = 1) : 36 * (S 0).labels.length + 6 ≤ m := by
  have he := (unit_exact_optimum _ hu).1
  have hb := h.prefix_period_bound n hn (h.unit_six_period gs hr hu) gs hr hp hprefix
    (by rw [he]; omega) (by rw [he]; omega)
  rw [he] at hb
  omega

end PaperMultiBand

#print axioms PaperMultiBand.Path.unit_six_period
#print axioms PaperMultiBand.Path.unit_signed_gains
#print axioms PaperMultiBand.Path.unit_growth
#print axioms PaperMultiBand.Path.unit_overflow_bound
#print axioms PaperMultiBand.Path.unit_period_bound
#print axioms PaperMultiBand.Path.unit_odd_period_bound
