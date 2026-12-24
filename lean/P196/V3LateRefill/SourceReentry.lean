import P196.V3LateRefill.SourceRefund

/-! Exact obstruction to immediately reusing the verified six-edge source
class. It covers arbitrary replacement outside prefixes, neutral stocks,
source parameters, and whole-V-tile recuts. The obstruction is a literal
terminal-symbol invariant, not a bound on continuation time or cap width.
Later source classes and later physical returns remain open. -/
namespace V3LateRefill.SourceReentry
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillCompatibility.PostRefill
open V3PostRefillContinuation
open V3LateRefill.RightRefund
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem terminal_frames_ne (X Y : List Nat) (b p r : Nat) :
    (X++refundCap)++rp [4,10,10] p ≠
      (Y++second b)++rp [4,10,10] r := by
  induction p generalizing r with
  | zero =>
    intro h
    cases r with
    | zero =>
      have hl := congrArg List.getLast? h
      simp [rp_zero,refundCap,second] at hl
    | succ r =>
      rw [rp_zero, List.append_nil, rp_succ'] at h
      have hl := congrArg List.getLast? h
      simp only [List.getLast?_append] at hl
      simp [refundCap,second] at hl
  | succ p ih =>
    intro h
    cases r with
    | zero =>
      rw [rp_succ', rp_zero, List.append_nil] at h
      have hl := congrArg List.getLast? h
      simp only [List.getLast?_append] at hl
      simp [refundCap,second] at hl
    | succ r =>
      have htail :
          ((X++refundCap)++rp [4,10,10] p)++[4,10,10] =
          ((Y++second b)++rp [4,10,10] r)++[4,10,10] := by
        simpa only [rp_succ',List.append_assoc] using h
      have hc : (X++refundCap)++rp [4,10,10] p =
          (Y++second b)++rp [4,10,10] r := by
        simpa only [List.append_left_inj] using htail
      exact ih r hc

/-- The refunded whole junction cannot be another phase4 source, even
after arbitrary whole-V-tile recutting on either side. The replacement
outside prefix P, neutral stock n, and source parameter b are arbitrary.
After cancelling common trailing tiles, the final symbols are 5 versus
1, or one of those symbols versus the genuine V4 tile's terminal 10. -/
theorem no_refunded_source_reentry
    (t c q n b p r : Nat) (K P : List Nat) (ht : t%6=3) :
    OriginalRefund.refunded t c q K++rp (V (t+1)) p ≠
      OriginalPair.start (t+1) b n P++rp (V (t+1)) r := by
  have hm : (t+1)%6=4 := by omega
  have hv : V (t+1)=[4,10,10] := by
    simp [V,hm,N76AssemblyMod11.innerBands]
  rw [hv]
  have h := terminal_frames_ne
    ((OriginalRefund.outside t c K++dual refundCap)++List.replicate (q+2) 9)
    (((P++buffer (t+1))++dual (second b))++List.replicate (n+1) 9) b p r
  simpa only [OriginalRefund.refunded,OriginalPair.start,
    V3SourceConnection.Regroup.correlated,word,List.append_assoc] using h

/-- In particular, the actual source-compatible six-edge endpoint cannot
feed any instance of its starting source class at the next compatible
phase. This does not exclude a different subsequent physical mechanism. -/
theorem no_six_block_reentry
    (s q n b p r : Nat) (P Pnext : List Nat) (hs : s%6=0) :
    SourceRefund.refundJunction s q P++rp (V (s+10)) p ≠
      OriginalPair.start (s+10) b n Pnext++rp (V (s+10)) r := by
  have h := no_refunded_source_reentry
    (s+9) (V3PostRefillContinuation.LeftPacket.carriedBit s P) q n b p r
    (SourceRefund.remainder s P) Pnext (by omega)
  simpa only [SourceRefund.refundJunction,Nat.add_assoc,Nat.reduceAdd] using h

#print axioms no_refunded_source_reentry
#print axioms no_six_block_reentry
end V3LateRefill.SourceReentry
