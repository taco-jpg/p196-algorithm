import P196.SpatialFourRigidity.PeriodFree.Main

/-! Clock-compatible returning LEFT caps are a special case of a direct
infinite LEFT chain. Only the frame and bulk clocks are reduced modulo76;
the N cap rows remain independent, including the genuine last-to-first edge.
This source remains a draft until its imported assembly and this leaf pass
strict compilation and official replay. -/
namespace SpatialFourRigidity.PeriodFree.Returns
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every actual LEFT edge is retained. The cap target wraps moduloN, while
the target bulk is evaluated at the actual next time t+1. -/
def ReturningLeftCaps (N : Nat) (P : Nat → List Nat) (s : Nat) : Prop :=
  ∀ t, t<N → Accept (leftFrameAt t s)
    (P t++N228SpatialFourBulk.word t s)
    (P ((t+1)%N)++N228SpatialFourBulk.word (t+1) s)

private theorem leftFrame_mod (N t s : Nat) (h76 : 76∣N) :
    leftFrameAt (t%N) s=leftFrameAt t s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  have h1 : (t%N+1)%76=(t+1)%76 := by
    simp only [Nat.add_mod,Nat.mod_mod,h0]
  simp only [leftFrameAt,N228SpatialFourBulk.lowDigit,N228SpatialFourBulk.highDigit,
    N228SpatialFourBulk.lowIn,N228SpatialFourBulk.highIn,cell,h0,h1]

private theorem word_mod (N t s : Nat) (h76 : 76∣N) :
    N228SpatialFourBulk.word (t%N) s=N228SpatialFourBulk.word t s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  simp only [N228SpatialFourBulk.word,cell,h0]

private theorem word_next_mod (N t s : Nat) (h76 : 76∣N) :
    N228SpatialFourBulk.word (t%N+1) s=N228SpatialFourBulk.word (t+1) s := by
  have h0 : (t%N)%76=t%76 := Nat.mod_mod_of_dvd t h76
  have h1 : (t%N+1)%76=(t+1)%76 := by
    simp only [Nat.add_mod,Nat.mod_mod,h0]
  simp only [N228SpatialFourBulk.word,cell,h1]

/-- Extend the N independently accepted rows using only compatible clocks.
The original closing cap edge is used whenever t%N=N-1. -/
theorem returning_left_all_time (N : Nat) (P : Nat → List Nat) (s : Nat)
    (hN : 0<N) (h76 : 76∣N) (h : ReturningLeftCaps N P s) (t : Nat) :
    Accept (leftFrameAt t s)
      (P (t%N)++N228SpatialFourBulk.word t s)
      (P ((t+1)%N)++N228SpatialFourBulk.word (t+1) s) := by
  have he := h (t%N) (Nat.mod_lt t hN)
  have hn : (t%N+1)%N=(t+1)%N := by
    simp only [Nat.add_mod,Nat.mod_mod]
  simpa only [leftFrame_mod N t s h76,word_mod N t s h76,
    word_next_mod N t s h76,hn] using he

/-- No complete spatial-four LEFT return at any positive multiple of76.
No separate periodicity assumption is placed on the cap-row function P. -/
theorem no_returning_left_cap (N : Nat) (P : Nat → List Nat) (s : Nat)
    (hN : 0<N) (h76 : 76∣N) (h : ReturningLeftCaps N P s) : False := by
  apply Main.no_infinite_left_chain (fun t => P (t%N)) s
  intro t
  exact returning_left_all_time N P s hN h76 h t

#print axioms ReturningLeftCaps
#print axioms returning_left_all_time
#print axioms no_returning_left_cap
end SpatialFourRigidity.PeriodFree.Returns
