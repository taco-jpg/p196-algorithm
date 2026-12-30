import P196.CertificateCoordinates.CertificateCoordinateAudit.ExteriorNormalization

/-! REPORT_208 §6.1's two exact normalizer identities. All carries come
from the original norm function, with zero-length padding included. -/

namespace PaperSignedPadding

open Agent109

def entrance (x e : Nat) : Nat := x+e-10*kOf x

theorem entrance_stable (x : Nat) : entrance x (kOf x)=tOf x := by
  unfold entrance tOf kOf
  split <;> omega

theorem stable_prefix (x m : Nat) (W : Word) (hx : x≤18) :
    norm (List.replicate m x++W) (kOf x)=
      (List.replicate m (tOf x)++(norm W (kOf x)).1,(norm W (kOf x)).2) := by
  rw [norm_append,norm_band_tail x m hx]

def augmented (x : Nat) (W : Word) (e : Nat) : Word :=
  (norm W e).1++[entrance x (norm W e).2]

theorem augmented_suffix (x m : Nat) (W : Word) (e : Nat)
    (hx : x≤18) (hn : x≠9) (hW : Bounded W) (he : e≤1) :
    augmented x (W++List.replicate m x) e=
      augmented x W e++List.replicate m (tOf x) := by
  cases m with
  | zero => simp [augmented]
  | succ m =>
      have hc:=norm_carry_le W e hW he
      have hr:=norm_band x m (norm W e).2 hx hn hc
      unfold augmented
      rw [norm_append,hr,entrance_stable]
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.singleton_append]
      rfl

end PaperSignedPadding

#print axioms PaperSignedPadding.stable_prefix
#print axioms PaperSignedPadding.augmented_suffix
