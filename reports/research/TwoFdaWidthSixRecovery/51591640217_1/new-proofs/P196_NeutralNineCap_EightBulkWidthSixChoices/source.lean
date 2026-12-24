import P196.NeutralNineCap.EightBulkWidthSixDomain

/-! Finite indices for the exact already-declared width-six root domain.
These are only the checked third and penultimate alphabets; no physical
transition or root-domain enumeration is introduced by these definitions.
-/
namespace NeutralNineCap.EightBulkWidthSixCertificate

set_option Elab.async false

def thirdChoice (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 10
  | 4 => 12
  | _ => 14

def penChoice (i : Fin 2) : Nat := if i.val=0 then 1 else 10

#print axioms thirdChoice
#print axioms penChoice
end NeutralNineCap.EightBulkWidthSixCertificate
