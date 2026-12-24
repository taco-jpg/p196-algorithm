import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.OpenBlock
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.ResetTiles

/-! Returning resetting-tile caps at periods beyond the original 456-step
exterior fixture. Physical normalization and one-edge joining are imported
unchanged; the new open-block theorem supplies the ordinary all-time result.
All cap words are independently indexed, including the final closing edge.
-/
namespace PeriodicCapReturn
open Agent120.Neutral N76CycleLift N76LiteralBridge N76PeriodicReturn
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def LeftCaps (period : Nat) (W : Nat → ResetTile) (P : Nat → List Nat) : Prop :=
  ∀ t, t<period → Accept (ResetTiles.leftFrameAt W t)
    (P t++(W t).word) (P ((t+1)%period)++(W (t+1)).word)

def RightCaps (period : Nat) (W : Nat → ResetTile) (R : Nat → List Nat) : Prop :=
  ∀ t, t<period → Accept (ResetTiles.rightFrameAt W t)
    ((W t).word++R t) ((W (t+1)).word++R ((t+1)%period))

def seam (W : Nat → ResetTile) (P R : Nat → List Nat) (t : Nat) : List Nat :=
  (P t++(W t).word)++((W t).word++R t)

/-- The same complete physical cap checks now produce a literal return
of any chosen period. The period's final-to-first edge is retained. -/
theorem literal_period_of_caps (period : Nat) (W : Nat → ResetTile)
    (hW : ∀ t, (W (t%period)).word=(W t).word)
    (P R : Nat → List Nat) (hL : LeftCaps period W P) (hR : RightCaps period W R) :
    LiteralPeriod period (seam W P R) := by
  intro t ht
  have he := ResetTiles.collar_accept W t (P t) (R t)
    (P ((t+1)%period)) (R ((t+1)%period)) (hL t ht) (hR t ht)
  simpa only [seam, hW] using he

/-- A positive physical-clock-compatible return period is sufficient.
Neither equality of rows 228 apart nor equality of rows 456 apart is needed. -/
theorem lychrel_of_caps (period : Nat) (hp : 0<period) (hclock : 76 ∣ period)
    (W : Nat → ResetTile) (hW : ∀ t, (W (t%period)).word=(W t).word)
    (P R : Nat → List Nat) (hL : LeftCaps period W P) (hR : RightCaps period W R)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < seed (seam W P R) a k ∧ Lychrel 10 (seed (seam W P R) a k) :=
  literal_period_lychrel period hp hclock (seam W P R)
    (literal_period_of_caps period W hW P R hL hR) a k ha hk

def leftRowsB (period : Nat) (W : Nat → ResetTile) (rows : List (List Nat)) : Bool :=
  decide (rows.length=period) && (List.range period).all (fun t =>
    N76UniformCapGluing.acceptB (ResetTiles.leftFrameAt W t)
      (rows.getD t []++(W t).word)
      (rows.getD ((t+1)%period) []++(W (t+1)).word))

def rightRowsB (period : Nat) (W : Nat → ResetTile) (rows : List (List Nat)) : Bool :=
  decide (rows.length=period) && (List.range period).all (fun t =>
    N76UniformCapGluing.acceptB (ResetTiles.rightFrameAt W t)
      ((W t).word++rows.getD t [])
      ((W (t+1)).word++rows.getD ((t+1)%period) []))

def capsB (period : Nat) (W : Nat → ResetTile) (left right : List (List Nat)) : Bool :=
  leftRowsB period W left && rightRowsB period W right

theorem capsB_sound (period : Nat) (W : Nat → ResetTile) (left right : List (List Nat))
    (h : capsB period W left right=true) :
    LeftCaps period W (fun t=>left.getD t []) ∧
      RightCaps period W (fun t=>right.getD t []) := by
  simp only [capsB,leftRowsB,rightRowsB,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at h
  constructor
  · intro t ht
    exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
      (h.1.2 t (List.mem_range.mpr ht))
  · intro t ht
    exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
      (h.2.2 t (List.mem_range.mpr ht))

/-- A finite literal certificate directly yields the ordinary theorem.
The two actual cap certificates, rather than abstract existence assumptions,
are the sole remaining finite data obligations. -/
theorem lychrel_of_checked (period : Nat) (hp : 0<period) (hclock : 76 ∣ period)
    (W : Nat → ResetTile) (hW : ∀ t, (W (t%period)).word=(W t).word)
    (left right : List (List Nat)) (h : capsB period W left right=true)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < seed (seam W (fun t=>left.getD t []) (fun t=>right.getD t [])) a k ∧
      Lychrel 10 (seed (seam W (fun t=>left.getD t []) (fun t=>right.getD t [])) a k) :=
  lychrel_of_caps period hp hclock W hW _ _
    (capsB_sound period W left right h).1 (capsB_sound period W left right h).2 a k ha hk

#print axioms literal_period_of_caps
#print axioms lychrel_of_caps
#print axioms capsB_sound
#print axioms lychrel_of_checked
end PeriodicCapReturn
