import Lean

/-!
Arithmetic core of the adaptive lag/contact construction.
Draft Lean 4.19 source: compiler unavailable to the author.
No claim that this file has been compiled or that it establishes existence.
-/

namespace MultispeciesAdaptiveLag

def carry (q c : Int) : Int := if 10 ≤ q + c then 1 else 0

def edgeP (s : Int) : Int := 2 + 14*s
def edgeW (s : Int) : Int := 1 + 7*s
def gapP (l r : Int) : Int := 18 - 9*(l+r)
def gapW (l r : Int) : Int := 9 - 10*l + r

theorem equal_pair (r c : Int)
    (hr : r = 1 ∨ r = 9 ∨ r = 17)
    (hc : c = 0 ∨ c = 1) :
    carry r (carry r c) = carry r c := by
  rcases hr with h | h | h <;> rcases hc with g | g <;>
    subst r <;> subst c <;> decide

-- Given the preceding gap's left sign l and right sign s, the
-- internal carry at the next edge is opposite the edge sign.
theorem edge_after_gap (l s c : Int)
    (hl : l = 0 ∨ l = 1) (hs : s = 0 ∨ s = 1)
    (hc : c = 0 ∨ c = 1) :
    carry (gapP l s + edgeW s - gapW l s) c = 1-s := by
  rcases hl with h | h <;> rcases hs with j | j <;>
    rcases hc with g | g <;> subst l <;> subst s <;> subst c <;> decide

-- At adjacent edges of equal sign the internal carry agrees;
-- at adjacent edges of opposite signs it disagrees.
theorem edge_after_edge (l s : Int)
    (hl : l = 0 ∨ l = 1) (hs : s = 0 ∨ s = 1) :
    carry (edgeP l + edgeW s - edgeW l) l =
      (if l = s then s else 1-s) := by
  rcases hl with h | h <;> rcases hs with j | j <;>
    subst l <;> subst s <;> decide

theorem high_digit_resets (s c : Int)
    (hs : s = 0 ∨ s = 1) (hc : c = 0 ∨ c = 1) :
    carry (edgeP s) c = s := by
  rcases hs with h | h <;> rcases hc with g | g <;>
    subst s <;> subst c <;> decide

-- l,r denote indicators of a cluster endpoint on either side.
theorem cluster_debt (s l r : Int) (hs : s = 0 ∨ s = 1) :
    2*s - (s+(1-2*s)*l) - (s+(1-2*s)*r) =
      (2*s-1)*(l+r) := by
  rcases hs with h | h <;> subst s <;> simp <;> omega

-- Algebra of the true even-to-odd growth, with old pair sums
-- (u_i,v_i), internal carries t_i, outgoing carries b_i,
-- and R_i the reflected block. Variables ending P are at i-1.
theorem growth_ledger
    (u uP vP t tP tRP bP bR bRP : Int) :
    u + vP + bP + bR - 10*(t+tRP) =
      (uP+vP+tP+tRP-10*(bP+bRP)) +
      ((u-10*t+bR)-(uP-10*tP+bRP)) +
      11*(bP+bRP-tP-tRP) := by
  omega

-- The true odd-to-odd flat update doubles the old ledger and
-- adds a new contact term, with no modular reduction.
theorem flat_ledger
    (pP w wP eP t tP tRP bP bR bRP : Int) :
    2*(pP+w-wP+11*eP)+bP+bR-10*(t+tRP) =
      (2*pP+tP+tRP-10*(bP+bRP)) +
      ((2*w-10*t+bR)-(2*wP-10*tP+bRP)) +
      11*(2*eP+bP+bRP-tP-tRP) := by
  omega

-- First two flat lag transports before the common sign reversal.
theorem anti_flat (dx b bP : Int) :
    (9+dx+bP-10*b)+(9+dx+(1-b)-10*(1-bP)) =
       9+2*dx-11*(b-bP) := by
  omega

-- The two local edge amplitudes have a common first sign flip.
theorem common_flip (m : Int) (hm : m = 7 ∨ m = 8) :
    0 < 2*m-11 ∧ 4*m-33 < 0 := by
  omega

end MultispeciesAdaptiveLag
