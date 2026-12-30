import P196.CarryArithmetic.PhysicalModulo101.Targets
import P196.CarryArithmetic.PhysicalModulo101.CarryDelta
import P196.CarryArithmetic.PhysicalModulo101.Centres
import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates

/-! The published rooted family, actual block-source contributions,
and the already established mod9/mod11 compatibility statements. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges

theorem rooted_sixteen_class_guard (n : Nat) (hn : 0<n) (hc : RootedClock n 120)
    (J D : List Nat) (a : Fin 10) (r : Fin 3) (q k : Nat) (mid : Option Nat)
    (hs : pairword n=foldWord (halfWord PaperMod11.B34 PaperMod11.W9 J (motif a r) D q k) mid)
    (ht : pairword (orbit 10 n 120)=
      foldWord (halfWord PaperMod11.B34 PaperMod11.W9 J (motif a r) D q (k+5)) mid) :
    Eq101 (weightedPackets n 30)
      (targetChecksum PaperMod11.B34 PaperMod11.W9 J (motif a r) D (q%4) (k%4) mid) :=
  actual_sixteen_class_guard n hn hc _ _ J (motif a r) D
    PaperMod11.published_root_facts.2.1 (motif_facts a r).1 q k mid hs ht

theorem actual_odd_midpoint (n : Nat) (w : List Nat) (c : Nat)
    (hs : pairword n=foldWord w (some c)) :
    c=2*(digits 10 n).getD w.length 0 ∧ c%2=0 := by
  have hl:=physical_fold_width n w (some c) hs
  change (digits 10 n).length=2*w.length+1 at hl
  have hm:=odd_midpoint_even (digits 10 n) w.length hl
  change (pairword n).getD w.length 0=2*(digits 10 n).getD w.length 0 at hm
  rw [hs] at hm
  have he : (foldWord w (some c)).getD w.length 0=c := by
    simp only [foldWord,Option.toList,List.append_assoc,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl w.length),Nat.sub_self,List.singleton_append,List.getElem?_cons_zero,
      Option.getD_some]
  rw [he] at hm
  exact ⟨hm,by omega⟩

theorem motif_region_source_delta (A C Z : List Nat) (a : Fin 10) (r : Fin 3)
    (hA : Coefficients A) (hC : Coefficients C) (k : Nat) (hk : 0<k) :
    let U:=motif a r
    let V:=U.reverse
    let preC:=A++copies U k
    let preV:=preC++C
    let preZ:=preV++copies V k
    Eq101 (carrySource (repeatedWord A U C V Z (k+5)) 0-
      carrySource (repeatedWord A U C V Z k) 0)
      ((-10)^preC.length*carrySource U (beta U)+9*regionSource preC C+
        (-10)^preV.length*(9*carrySource V (norm 10 preV 0).2+
          (1-2*geom k)*carrySource V (beta V))-2*regionSource preZ Z) := by
  dsimp only
  have hf:=motif_facts a r
  have hv : ∀ x∈(motif a r).reverse,x≤18 := by simpa only [List.mem_reverse] using hf.2.1
  have hp:=repeated_prefix_carries A (motif a r) C (motif a r).reverse hA hf.2.1 hC hv
    hf.2.2.2.1 hf.2.2.2.2 k hk
  unfold regionSource
  rw [hp.1,hp.2.1,hp.2.2]
  simp only [List.length_append,copies_length,List.length_reverse,hf.1]
  exact motif_source_delta A C Z a r hA hC k hk

theorem actual_motif_source_delta (n n' : Nat) (A C Z : List Nat) (a : Fin 10) (r : Fin 3)
    (hA : Coefficients A) (hC : Coefficients C) (k : Nat) (hk : 0<k)
    (hs : pairword n=repeatedWord A (motif a r) C (motif a r).reverse Z k)
    (ht : pairword n'=repeatedWord A (motif a r) C (motif a r).reverse Z (k+5)) :
    let U:=motif a r
    let V:=U.reverse
    let preC:=A++copies U k
    let preV:=preC++C
    let preZ:=preV++copies V k
    Eq101 (physicalSource n'-physicalSource n)
      ((-10)^preC.length*carrySource U (beta U)+9*regionSource preC C+
        (-10)^preV.length*(9*carrySource V (norm 10 preV 0).2+
          (1-2*geom k)*carrySource V (beta V))-2*regionSource preZ Z) := by
  unfold physicalSource
  rw [hs,ht]
  exact motif_region_source_delta A C Z a r hA hC k hk

theorem rooted_mass_increment (B W J U C : List Nat) (hU : U.sum=27) (q k : Nat) :
    (PaperMod11.rooted B W J U C q (k+5)).sum=
      (PaperMod11.rooted B W J U C q k).sum+270 := by
  rw [PaperLength.rooted_mass,PaperLength.rooted_mass,hU]
  omega

theorem rooted_mod9_automatic (n : Nat) (B W J U C : List Nat)
    (hU : U.sum=27) (q k : Nat)
    (hs : pairword n=PaperMod11.rooted B W J U C q k) :
    (pairword (orbit 10 n 120)).sum%9=(PaperMod11.rooted B W J U C q (k+5)).sum%9 := by
  have hh:=PaperLength.pairWord_epoch_mass n 1
  change (pairword (orbit 10 n 120)).sum%9=(pairword n).sum%9 at hh
  rw [hs] at hh
  rw [rooted_mass_increment B W J U C hU q k]
  omega

theorem rooted_small_moduli (n : Nat) (J C : List Nat) (a : Fin 10) (r : Fin 3)
    (hC : C.reverse=C) (heven : C.length%2=0) (q k : Nat)
    (hs : pairword n=PaperMod11.rooted PaperMod11.B34 PaperMod11.W9 J (motif a r) C q k) :
    Agent2Exterior.alternatingSum
      (PaperMod11.rooted PaperMod11.B34 PaperMod11.W9 J (motif a r) C q k)=0 ∧
    (pairword (orbit 10 n 120)).sum%9=
      (PaperMod11.rooted PaperMod11.B34 PaperMod11.W9 J (motif a r) C q (k+5)).sum%9 :=
  ⟨PaperMod11.rooted_even_centre _ _ J _ C hC heven q k,
    rooted_mod9_automatic n _ _ J _ C (motif_facts a r).2.2.1 q k hs⟩

def centerHalf (C : List Nat) : List Nat := C.take (C.length/2)
def centerMid (C : List Nat) : Option Nat :=
  if C.length%2=0 then none else some (C.getD (C.length/2) 0)

theorem palindrome_center_decomposition (C : List Nat) (hC : C.reverse=C) :
    C=foldWord (centerHalf C) (centerMid C) := by
  unfold centerHalf centerMid
  by_cases h : C.length%2=0
  · simp only [h,if_true,foldWord,Option.toList,List.append_nil]
    exact even_palindrome_half C (C.length/2) (by omega) hC
  · simp only [h,if_false,foldWord,Option.toList]
    have hi : C.length/2<C.length := by omega
    have he : C.length-C.length/2=C.length/2+1 := by omega
    rw [List.reverse_take,hC,he]
    have hg : C.getD (C.length/2) 0=C[C.length/2] := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    rw [hg,List.append_assoc,List.singleton_append,←List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem rooted_fold_identity (B W J U D : List Nat) (q k : Nat) (mid : Option Nat) :
    foldWord (halfWord B W J U D q k) mid=
      PaperMod11.rooted B W J U (foldWord D mid) q k := by
  simp only [foldWord,halfWord,PaperMod11.rooted,PaperMod11.folded,
    List.reverse_append,List.append_assoc]

theorem rooted_all_centres_guard (n : Nat) (hn : 0<n) (hc : RootedClock n 120)
    (J C : List Nat) (hC : C.reverse=C) (a : Fin 10) (r : Fin 3) (q k : Nat)
    (hs : pairword n=PaperMod11.rooted PaperMod11.B34 PaperMod11.W9 J (motif a r) C q k)
    (ht : pairword (orbit 10 n 120)=
      PaperMod11.rooted PaperMod11.B34 PaperMod11.W9 J (motif a r) C q (k+5)) :
    Eq101 (weightedPackets n 30)
      (targetChecksum PaperMod11.B34 PaperMod11.W9 J (motif a r)
        (centerHalf C) (q%4) (k%4) (centerMid C)) := by
  have hcword:=palindrome_center_decomposition C hC
  have hs' : pairword n=foldWord
      (halfWord PaperMod11.B34 PaperMod11.W9 J (motif a r) (centerHalf C) q k) (centerMid C) := by
    rw [rooted_fold_identity,←hcword]
    exact hs
  have ht' : pairword (orbit 10 n 120)=foldWord
      (halfWord PaperMod11.B34 PaperMod11.W9 J (motif a r) (centerHalf C) q (k+5)) (centerMid C) := by
    rw [rooted_fold_identity,←hcword]
    exact ht
  exact rooted_sixteen_class_guard n hn hc J (centerHalf C) a r q k (centerMid C) hs' ht'

end PaperPhysical101
