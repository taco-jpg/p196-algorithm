import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter
import P196.ThreeLapSeamCycles.CycleLift.ClosedAssembly

/-! Open 456-step fixture blocks and arbitrary compatible temporal returns.
The original fixture ledger, chain soundness and literal-frame adapter are
reused. The final seam of a block need not equal its initial seam. No
accepted seam stream or cap witness is supplied here. -/
namespace N76PeriodicReturn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N76LiteralBridge N76Fixture
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A complete original fixture block transports its actual final seam.
Only the external pieces close after 456 steps; no seam equality is used. -/
theorem open_block (S : Nat → List Nat)
    (h : ∀ t, t < 456 → Accept (tableFrame (t%76)) (S t) (S (t+1)))
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    (∀ t, t < 456 → ¬ IsPal 10 (orbit 10 (seed S a k) t)) ∧
    orbit 10 (seed S a k) 456 =
      seed (fun t => S (456+t)) (a+3) (k+18) := by
  have hc : mwchainOK 10 (fullChain S) (pieces 0).B (pieces 0).U
      (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C = true := by
    apply N152Audit.unrolled_checked S 0 456
    intro t ht
    simpa only [Nat.zero_add] using
      (table_accept_iff_original_mod76 t ht (S t) (S (t+1))).mp (h t ht)
  obtain ⟨hl, hsa, hsk, hma, hmk⟩ := N152Audit.unrolled_ledger_eq S 0 456
  obtain ⟨hl0, hsa0, hsk0, hma0, hmk0⟩ := cycle_ledger (fun _ => [])
  have hlen : (fullChain S).length = 456 := hl.trans hl0
  have hsumA : sumA (fullChain S) = 915 := hsa.trans hsa0
  have hsumK : sumK (fullChain S) = 930 := hsk.trans hsk0
  have hminA : minA (fullChain S) = 2 := hma.trans hma0
  have hminK : minK (fullChain S) = 2 := hmk.trans hmk0
  have hA := aEnd_spec (fullChain S) a (by simpa only [hminA] using ha)
  have hK := kEnd_spec (fullChain S) k (by simpa only [hminK] using hk)
  rw [hlen, hsumA] at hA
  rw [hlen, hsumK] at hK
  have hga : aEnd (fullChain S) a = a+3 := by omega
  have hgk : kEnd (fullChain S) k = k+18 := by omega
  have hp : pieces 456 = pieces 0 := rfl
  have hend : endB (fullChain S) (pieces 0).B = (pieces 0).B ∧
      endU (fullChain S) (pieces 0).U = (pieces 0).U ∧
      endJ (fullChain S) (junction (pieces 0) (S 0)) =
        junction (pieces 0) (S 456) ∧
      endV (fullChain S) (pieces 0).V = (pieces 0).V ∧
      endC (fullChain S) (pieces 0).C = (pieces 0).C := by
    simpa only [fullChain, Nat.zero_add, hp] using N152Audit.unrolled_end S 0 456
  obtain ⟨hB, hU, hJ, hV, hC⟩ := hend
  obtain ⟨hnp, hrun⟩ := mwchain_run 10 (fullChain S) (pieces 0).B (pieces 0).U
    (junction (pieces 0) (S 0)) (pieces 0).V (pieces 0).C a k hc
    (by simpa only [hminA] using ha) (by simpa only [hminK] using hk)
  constructor
  · simpa only [seed, N76AssemblyMod11.word, hlen] using hnp
  · simpa only [seed, N76AssemblyMod11.word, hlen, hB, hU, hJ, hV,
      hC, hga, hgk, Nat.add_zero] using hrun

def blockSeam (S : Nat → List Nat) (j t : Nat) : List Nat := S (456*j+t)

private theorem block_edges (S : Nat → List Nat)
    (h : ∀ t, Accept (tableFrame (t%76)) (S t) (S (t+1))) (j t : Nat) :
    Accept (tableFrame (t%76)) (blockSeam S j t) (blockSeam S j (t+1)) := by
  have hm : (456*j+t)%76 = t%76 := by omega
  simpa only [blockSeam, Nat.add_assoc, hm] using h (456*j+t)

private theorem block_successor (S : Nat → List Nat) (j : Nat) :
    (fun t => blockSeam S j (456+t)) = blockSeam S (j+1) := by
  funext t
  unfold blockSeam
  congr 1
  omega

/-- An infinite stream of complete literal checks supplies an ordinary
all-time conclusion even with different consecutive 456-step seam blocks.
This is a genuine infinite premise, not a finite horizon. -/
theorem literal_stream_lychrel (S : Nat → List Nat)
    (h : ∀ t, Accept (tableFrame (t%76)) (S t) (S (t+1)))
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed S a k ∧ Lychrel 10 (seed S a k) := by
  have blocks (j : Nat) := open_block (blockSeam S j)
    (fun t _ => block_edges S h j t) (a+3*j) (k+18*j) (by omega) (by omega)
  have at_blocks : ∀ j, orbit 10 (seed S a k) (456*j) =
      seed (blockSeam S j) (a+3*j) (k+18*j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, orbit_add, ih, (blocks j).2, block_successor]
      congr 1 <;> omega
  refine ⟨seed_positive S a k, ?_⟩
  intro t
  have ht : t%456 < 456 := Nat.mod_lt _ (by decide)
  have hn := (blocks (t/456)).1 (t%456) ht
  have he : t = 456*(t/456)+t%456 := by omega
  rw [he, orbit_add, at_blocks]
  exact hn

/-- All rows are independent, with the real final-to-first closing edge. -/
def LiteralPeriod (period : Nat) (S : Nat → List Nat) : Prop :=
  ∀ t, t < period → Accept (tableFrame (t%76)) (S t) (S ((t+1)%period))

theorem periodic_literal_stream (period : Nat) (hp : 0 < period)
    (hclock : 76 ∣ period) (S : Nat → List Nat) (h : LiteralPeriod period S) :
    ∀ t, Accept (tableFrame (t%76)) (S (t%period)) (S ((t+1)%period)) := by
  intro t
  have ht := h (t%period) (Nat.mod_lt _ hp)
  have hc : (t%period)%76 = t%76 := Nat.mod_mod_of_dvd t hclock
  have hn : (t%period+1)%period = (t+1)%period := by
    simp only [Nat.add_mod, Nat.mod_mod]
  simpa only [hc, hn] using ht

/-- The return period need not divide the 456-step exterior fixture.
Any positive multiple of the physical clock, including 684, is admissible
in this interface. An actual complete accepted return remains required. -/
theorem literal_period_lychrel (period : Nat) (hp : 0 < period)
    (hclock : 76 ∣ period) (S : Nat → List Nat) (h : LiteralPeriod period S)
    (a k : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    0 < seed S a k ∧ Lychrel 10 (seed S a k) := by
  have hh := literal_stream_lychrel (fun t => S (t%period))
    (periodic_literal_stream period hp hclock S h) a k ha hk
  simpa only [seed, Nat.zero_mod] using hh

#print axioms open_block
#print axioms literal_stream_lychrel
#print axioms periodic_literal_stream
#print axioms literal_period_lychrel
end N76PeriodicReturn
