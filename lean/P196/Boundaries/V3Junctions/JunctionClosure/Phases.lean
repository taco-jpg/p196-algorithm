import P196.Periodic.Rec0.UniversalPump.Data
import P196.Bands.MovingWall.Cert

/-! Exact decimal rec0/W20 and V3 backgrounds. The imported phase data are
unchanged. These lemmas supply no unknown junction or accepted cycle. -/
namespace V3JunctionClosure
open Agent120.Neutral LatticeBand MovingWall

def phase (t : Nat) : Fin 8 := ⟨t % 8, Nat.mod_lt _ (by decide)⟩
def B (t : Nat) := P8UniversalPump.cap (phase t)
def U (t : Nat) := P8UniversalPump.tile (phase t)
def V (t : Nat) := N76AssemblyMod11.innerBands.getD (t % 6) []
def C (t : Nat) : List Nat :=
  (List.range ((2 + (t + 1) / 2) % 6)).map (fun j => (V t).getD (j % 3) 0)
def growth (t : Nat) : Nat := 1 - t % 2
def pC (t : Nat) : Nat := 1 + ((C t).length + growth t) / 6

/-- Reducing the phase preserves the complete background, including the
centre and trim count, before any fixed offset. -/
theorem background_reduce (t d : Nat) :
    B (t + d) = B (t % 24 + d) ∧ U (t + d) = U (t % 24 + d) ∧
    V (t + d) = V (t % 24 + d) ∧ C (t + d) = C (t % 24 + d) ∧
    growth (t + d) = growth (t % 24 + d) ∧ pC (t + d) = pC (t % 24 + d) := by
  have h8 : (t + d) % 8 = (t % 24 + d) % 8 := by omega
  have h6 : (t + d) % 6 = (t % 24 + d) % 6 := by omega
  have h2 : (t + d) % 2 = (t % 24 + d) % 2 := by omega
  have hc : (2 + (t + d + 1) / 2) % 6 =
      (2 + (t % 24 + d + 1) / 2) % 6 := by omega
  have hp : phase (t + d) = phase (t % 24 + d) := Fin.ext h8
  have hv : V (t + d) = V (t % 24 + d) := by simp only [V, h6]
  have hcenter : C (t + d) = C (t % 24 + d) := by simp only [C, hc, hv]
  have hg : growth (t + d) = growth (t % 24 + d) := by simp only [growth, h2]
  exact ⟨congrArg P8UniversalPump.cap hp, congrArg P8UniversalPump.tile hp,
    hv, hcenter, hg, by simp only [pC, hcenter, hg]⟩

theorem background_periodic (t : Nat) :
    B (t + 24) = B t ∧ U (t + 24) = U t ∧ V (t + 24) = V t ∧
    C (t + 24) = C t ∧ growth (t + 24) = growth t ∧ pC (t + 24) = pC t := by
  simpa only [Nat.mod_self, Nat.zero_add, Nat.add_comm] using background_reduce 24 t

#print axioms background_reduce
#print axioms background_periodic
end V3JunctionClosure
