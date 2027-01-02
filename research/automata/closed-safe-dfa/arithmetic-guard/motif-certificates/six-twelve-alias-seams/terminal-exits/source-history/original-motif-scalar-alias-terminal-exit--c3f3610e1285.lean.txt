import P196.OriginalMotifScalarAliasPrefix

/-! SOURCE_ONLY_UNCOMPILED. Original unequal-center terminal exit after a
whole scalar/alias cap. Prefix43a26 supplies the same finish and ledger.
empty_path_data is a literal private adapter from RawCap9ad2, with no
inherited native credit. No full-return or actual196 exclusion is claimed. -/
namespace P196.OriginalMotifScalarAliasTerminalExit

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifScalarAliasPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem empty_path_data {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : ys = [] ∧ s = t := by
  cases hp
  exact ⟨rfl, rfl⟩

theorem scalar_growth_alias_terminal_exit
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLetters : ∀ r, r ∈ a.right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (c : Nat) (hCenter : a.center = some c) (hDifferent : c ≠ q) :
    ∃ y : Nat,
      e.outRight = motifPower [18-q] a.right.length ∧
      PairPath e.port a.right (motifPower [18-q] a.right.length) e.finish ∧
      terminalExtra e.finish a.center = some y ∧ y ≠ 18-q ∧
      e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower [18-q] a.right.length ++ [y] ∧
      b.center = none ∧
      e.finish.overflow = 1 ∧ e.finish.low ≤ 1 ∧ e.finish.high ≤ 1 ∧
      e.finish.delay =
        Int.ofNat ((if q = 6 then 6 else 3) - e.finish.low + e.finish.high) ∧
      Terminal e.finish a.center := by
  obtain ⟨u, Y, hOutput, hPrefix, hResidual, ho, hl, hh, hd⟩ :=
    scalar_growth_alias_prefix e q hq hMotif hGrowth a.right []
      (by simp only [List.append_nil]) hLetters
  obtain ⟨hY, hEnd⟩ := empty_path_data hResidual
  have hOut : e.outRight = motifPower [18-q] a.right.length := by
    simpa only [hY, List.append_nil] using hOutput
  have hPath :
      PairPath e.port a.right (motifPower [18-q] a.right.length) e.finish := by
    simpa only [hEnd] using hPrefix
  have hOverflow : e.finish.overflow = 1 := by
    simpa only [hEnd] using ho
  have hLow : e.finish.low ≤ 1 := by
    simpa only [hEnd] using hl
  have hHigh : e.finish.high ≤ 1 := by
    simpa only [hEnd] using hh
  have hDelay : e.finish.delay =
      Int.ofNat ((if q = 6 then 6 else 3) - e.finish.low + e.finish.high) := by
    simpa only [hEnd] using hd
  have hDelayNat : e.finish.delay.toNat =
      (if q = 6 then 6 else 3) - e.finish.low + e.finish.high := by
    rw [hDelay] <;> rfl
  have hTerminal : Terminal e.finish (some c) := by
    simpa only [hCenter] using e.terminal
  have hBound : c ≤ 18 := hTerminal.2.1
  have hEven : c % 2 = 0 := hTerminal.2.2.1
  have hCarry : (c + e.finish.low) / 10 = e.finish.high := hTerminal.2.2.2
  have hExtra : terminalExtra e.finish a.center =
      some ((c + e.finish.low) % 10 + e.finish.delay.toNat) := by
    unfold terminalExtra
    rw [hOverflow, hCenter] <;> rfl
  have hNot : (c + e.finish.low) % 10 + e.finish.delay.toNat ≠ 18-q := by
    intro hEqual
    rcases hq with rfl | rfl
    · have hd6 : e.finish.delay.toNat = 6 - e.finish.low + e.finish.high := by
        simpa only [if_pos rfl] using hDelayNat
      change (c + e.finish.low) % 10 + e.finish.delay.toNat = 12 at hEqual
      omega
    · have hn : ¬ (12 : Nat) = 6 := by decide
      have hd3 : e.finish.delay.toNat = 3 - e.finish.low + e.finish.high := by
        simpa only [if_neg hn] using hDelayNat
      change (c + e.finish.low) % 10 + e.finish.delay.toNat = 6 at hEqual
      omega
  have hWhole : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] a.right.length ++
        [(c + e.finish.low) % 10 + e.finish.delay.toNat] := by
    rw [hOut, hExtra] <;> rfl
  have hTargetCenter : b.center = none := by
    rw [← e.center_layout]
    unfold terminalCenter
    rw [hOverflow, hCenter] <;> rfl
  exact ⟨_, hOut, hPath, hExtra, hNot, hWhole, hTargetCenter,
    hOverflow, hLow, hHigh, hDelay, e.terminal⟩

#print axioms P196.OriginalMotifScalarAliasTerminalExit.scalar_growth_alias_terminal_exit

end P196.OriginalMotifScalarAliasTerminalExit
