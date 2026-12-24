import P196.N228SpatialEightB.PrefixCertificates.Check

/-! Compact literal potential inputs to the unchanged finite checker.
Expansion is an ordinary total Lean function. Every resulting physical
edge inequality is checked independently on the expanded potential. -/
namespace N228SpatialEightB.PrefixCertificates
set_option Elab.async false

def blockValue (bits v a : Nat) : Nat := (v / 2^(bits*a)) % 2^bits

private def blockMiddle (bits p v : Nat) : PotentialTree :=
  (.node (19*p+9) (blockValue bits v 9) (.node (19*p+5) (blockValue bits v 5) (.node (19*p+3) (blockValue bits v 3) (.node (19*p+2) (blockValue bits v 2) (.node (19*p+1) (blockValue bits v 1) .empty .empty) .empty) (.node (19*p+4) (blockValue bits v 4) .empty .empty)) (.node (19*p+7) (blockValue bits v 7) (.node (19*p+6) (blockValue bits v 6) .empty .empty) (.node (19*p+8) (blockValue bits v 8) .empty .empty))) (.node (19*p+14) (blockValue bits v 14) (.node (19*p+12) (blockValue bits v 12) (.node (19*p+11) (blockValue bits v 11) (.node (19*p+10) (blockValue bits v 10) .empty .empty) .empty) (.node (19*p+13) (blockValue bits v 13) .empty .empty)) (.node (19*p+16) (blockValue bits v 16) (.node (19*p+15) (blockValue bits v 15) .empty .empty) (.node (19*p+17) (blockValue bits v 17) .empty .empty))))

/-- Nineteen consecutive coefficient values share one literal block.
Outer comparisons reach neighboring prefix subtrees directly. -/
def expandPacked (bits : Nat) : PotentialTree → PotentialTree
  | .empty => .empty
  | .node p v left right =>
      .node (19*p) (blockValue bits v 0) (expandPacked bits left)
        (.node (19*p+18) (blockValue bits v 18)
          (blockMiddle bits p v) (expandPacked bits right))

end N228SpatialEightB.PrefixCertificates

