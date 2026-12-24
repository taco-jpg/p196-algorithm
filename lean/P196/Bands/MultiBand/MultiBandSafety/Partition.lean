import P196.Bands.MultiBand.MultiBand.Paths
import P196.Bands.SaturatedEightCycle.ReturnCertificate

/-! Exact normalized-digit partitions for arbitrarily many mirrored bands.
All opposite finite pieces have equal lengths, including the overflow shift. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand

def innerLeft (a b : Nat) (B : Word) (g : Nat) : Word :=
  (if g=0 then [tOf a] else []) ++ (norm B (kOf a)).1 ++
    [entrance b (norm B (kOf a)).2]

def innerRight (a b : Nat) (B : Word) (g : Nat) : Word :=
  (if g=0 then [tOf b] else []) ++ (norm B.reverse (kOf b)).1 ++
    [entrance a (norm B.reverse (kOf b)).2]

def outerLeft (s : Nat) (B : Word) : Word :=
  (norm B 0).1 ++ [entrance s (norm B 0).2]

def outerRight (s : Nat) (B : Word) (g : Nat) : Word :=
  if g=0 then [tOf s] ++ (norm B.reverse (kOf s)).1
  else (norm B.reverse (kOf s)).1 ++ [1]

theorem inner_lengths (a b : Nat) (B : Word) (g : Nat) :
    (innerLeft a b B g).length=(innerRight a b B g).length := by
  simp only [innerLeft,innerRight]
  split <;> simp [norm_length]

theorem outer_lengths (s : Nat) (B : Word) (g : Nat) :
    (outerLeft s B).length=(outerRight s B g).length := by
  simp only [outerLeft,outerRight]
  split <;> simp [norm_length]

theorem palindrome_padded (X Y Z : Word) (m t : Nat) (h : X.length=Y.length) :
    (X++List.replicate m t++Z++List.replicate m t++Y).reverse=
      X++List.replicate m t++Z++List.replicate m t++Y ↔
      Y.reverse=X ∧ Z.reverse=Z := by
  have hh := Agent109.Cert.shape_palindrome_iff X [] Z [] Y m 0 t 0 h rfl
  simpa using hh

theorem core_partition (a b m g : Nat) (B C : Word) (hB : Bounded B)
    (hC : Bounded C) (hb : b≤18) (hn : b≠9) (hg : g≤1) :
    coreDigits a (wrap B b (m+2) C) g=
      innerLeft a b B g ++ List.replicate (m+g) (tOf b) ++ coreDigits b C g ++
        List.replicate (m+g) (tOf b) ++ innerRight a b B g := by
  have hnw := norm_wrap B C b (m+1) (kOf a) hB hC hb hn (kOf_le_one a)
  rw [show (m+1)+1=m+2 by omega] at hnw
  rcases (show g=0 ∨ g=1 by omega) with rfl | rfl
  · simp only [coreDigits,innerLeft,innerRight,hnw,if_pos rfl,ite_true,wrapDigits,
      List.replicate_succ',List.append_assoc,Nat.add_zero]
  · simp only [coreDigits,innerLeft,innerRight,hnw,Nat.one_ne_zero,if_false,
      List.nil_append,wrapDigits,List.append_assoc]

theorem outer_partition (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayers (l::ls)) (hC : Bounded C) :
    normalize (source (l::ls) C) 0=
      outerLeft l.symbol l.block ++
        List.replicate (l.extra+Agent2Exterior.overflow l.symbol l.block) (tOf l.symbol) ++
        coreDigits l.symbol (source ls C) (Agent2Exterior.overflow l.symbol l.block) ++
        List.replicate (l.extra+Agent2Exterior.overflow l.symbol l.block) (tOf l.symbol) ++
        outerRight l.symbol l.block (Agent2Exterior.overflow l.symbol l.block) := by
  have h := valid_tail l ls hl
  have hg := actual_overflow_bit l.symbol l.block h.1.1 h.1.2.1
  have hclock : (norm l.block.reverse (kOf l.symbol)).2=
      Agent2Exterior.overflow l.symbol l.block := by
    simp only [Agent2Exterior.overflow,norm_agrees,kOf_eq_div l.symbol h.1.2.1]
  rw [source,show l.extra+2=(l.extra+1)+1 by omega,
    normalize_wrap _ _ _ _ h.1.1 (source_bounded ls C h.2 hC) h.1.2.1 h.1.2.2,hclock]
  rcases (show Agent2Exterior.overflow l.symbol l.block=0 ∨
      Agent2Exterior.overflow l.symbol l.block=1 by omega) with he | he
  · simp only [he,outerLeft,outerRight,coreDigits,carryWord,if_pos rfl,ite_true,
      List.append_nil,wrapDigits,List.replicate_succ',List.append_assoc,Nat.add_zero]
  · simp only [he,outerLeft,outerRight,coreDigits,carryWord,Nat.one_ne_zero,if_false,
      List.nil_append,wrapDigits,List.append_assoc]

end PaperMultiBandSafety
