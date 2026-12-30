import P196.MovingWallRegeneration.CoefficientNineRefill.MirrorTail
import P196.MovingWallRegeneration.CoefficientNineRefill.Refill

/-! The first moving repair of the already selected mirror7 cap. This keeps
the actual LEFT port visible and checks whether this precise repair creates
the desired refund source. No trajectory extension or new literal scan. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def mirrorRepair : List Nat := [3,6,15,3,10,1,11,10,4]

theorem mirror_repair_data :
    nineMirrorCap 11 = [1,3,7,11,14,10] ∧
    highCarry 11 (nineMirrorCap 11) = 0 ∧ capIn 11 (nineMirrorCap 11) = 1 ∧
    capNext 11 (nineMirrorCap 11) = [3,6,15,3,10,1] ∧
    capPort 11 (nineMirrorCap 11) = [11,10,4] ∧
    capNext 11 (nineMirrorCap 11) ++ capPort 11 (nineMirrorCap 11) = mirrorRepair ∧
    highCarry 12 mirrorRepair = 0 := by decide +kernel

theorem mirror_repair_raw (A : List Nat) (q : Nat)
    (hJ : ∀ x ∈ word A q (nineMirrorCap 11), x ≤ 18)
    (hin : lowCarry 11 A = 1) :
    mwNextJ 10 (B 11) (U 11) (word A q (nineMirrorCap 11)) (V 11) (C 11) =
      leftPort 11 (norm 10 A.reverse 0).2 ++ word (leftOdd 11 A 0) q mirrorRepair := by
  have hop : lowCarry 11 A + highCarry 11 (nineMirrorCap 11) = 1 := by
    rw [hin, mirror_repair_data.2.1]
  have h := cap_odd_transport 11 A (nineMirrorCap 11) q (by decide) hJ hop
  rw [mirror_repair_data.2.1, mirror_repair_data.2.2.2.2.2.1] at h
  exact h

theorem mirror_repair_complete (A : List Nat) (q : Nat)
    (hJ : ∀ x ∈ word A q (nineMirrorCap 11), x ≤ 18)
    (hin : lowCarry 11 A = 1)
    (hleft : leftPort 11 (norm 10 A.reverse 0).2 = U 12) :
    mwNextJ 10 (B 11) (U 11) (word A q (nineMirrorCap 11)) (V 11) (C 11) =
      U 12 ++ word (leftOdd 11 A 0) q mirrorRepair := by
  rw [mirror_repair_raw A q hJ hin, hleft]

theorem mirror_repair_not_refill (a : Nat) : mirrorRepair ≠ nineRefillSource a := by
  simp [mirrorRepair, nineRefillSource, nineEntrySource]

/-- At this odd phase, keeping the full inner port always leaves final4.
Consequently zero inner trim cannot directly produce the target's final13,
irrespective of the earlier bounded source coefficients. -/
theorem phase11_zero_trim_not_refill (J A : List Nat) (q a : Nat)
    (hJ : ∀ x ∈ J, x ≤ 18) :
    mwNextJ 10 (B 11) (U 11) J (V 11) (C 11) ≠
      U 12 ++ word A q (nineRefillSource a) := by
  intro h
  have he := (background_hyp 11 J hJ).eJ_le
  have hp : rightPort 11 (mweJ 10 (B 11) (U 11) J) =
      [10 + mweJ 10 (B 11) (U 11) J,10,4] := by
    rcases (by omega : mweJ 10 (B 11) (U 11) J = 0 ∨
      mweJ 10 (B 11) (U 11) J = 1) with he | he
    all_goals rw [he]; decide +kernel
  rw [odd_raw 11 J (by decide) hJ, hp] at h
  have hz := congrArg (fun L : List Nat => L.reverse.take 1) h
  have hc : ([4] : List Nat) = [13] := by
    simpa [word, nineRefillSource, nineEntrySource, List.reverse_append] using hz
  have hn := (List.cons.inj hc).1
  omega

#print axioms mirror_repair_data
#print axioms mirror_repair_raw
#print axioms mirror_repair_complete
#print axioms mirror_repair_not_refill
#print axioms phase11_zero_trim_not_refill
end V3RefillSources
