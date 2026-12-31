import P196.W20ScalarT240.Terminal69SixSeventhSevenEighthExcludedAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryActual
import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

theorem source_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw9 : 9≤width)
    (entry : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1]) : 10≤width := by
  by_cases hw10 : 10≤width
  · exact hw10
  · have w9 : width=9 := by omega
    have value : (Q rows base 68).getD 8 0=1 := by
      calc
        (Q rows base 68).getD 8 0 =
            ([3,18,1,0,11,18,0,6,1] : List Nat).getD 8 0 :=
          take_value _ _ 9 8 (by decide) entry
        _ = 1 := by rfl
    have tail := caps_scalar_tail width rows hc (base+68) (by omega)
    rw [w9] at tail
    change (Q rows base 68).getD 8 0=scalar (base+68) at tail
    exact False.elim (scalar68_one_disjoint base hb (value.symm.trans tail))

def SevenShape (u v w t l p a b c d : Nat) : Prop :=
  (u=14 ∧ v=9 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=0 ∧
    w=9 ∧ t=18 ∧ l=17 ∧ p=14) ∨
  (u=15 ∧ v=10 ∧ a=1 ∧ b=1 ∧ d=1 ∧
    w=1 ∧ t=9 ∧ l=0 ∧ p=6)

theorem seven_shape (u v w t l p a b c d : Nat)
    (early : Terminal69SixSeventhColumnRefined.EarlyPort 7 u v a)
    (late : Terminal69SixSeventhFuturePorts.LatePort v b c d w t l p) :
    SevenShape u v w t l p a b c d := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at early
  unfold Terminal69SixSeventhFuturePorts.LatePort at late
  unfold SevenShape
  omega

theorem early_without_seven (r u v a : Nat)
    (early : Terminal69SixSeventhColumnRefined.EarlyPort r u v a)
    (not_seven : r≠7) : r∈[8,9] := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at early
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (e70 e71 e72 t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (x68 x69 x70 x71 x72 x73 x74 x75 : Nat)
    (F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2) : Prop where
  prior : Terminal69SixSeventhFuturePorts.FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77
  early : Terminal69SixSeventhColumnRefined.EarlyPort 7 e70 e71 (H rows base 69 8)
  shape : SevenShape e70 e71 e72 t73 u74 v75
    (H rows base 69 8) J71.val J72.val J73.val
  fourteen_high : v75=14 → J75.val=1
  width_ten : 10≤width
  old68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,6,1]
  old69 : (Q rows base 69).take 8=[12,10,1,2,11,9,6,7]
  x68value : x68=(Q rows base 68).getD 9 0
  x69value : x69=(Q rows base 69).getD 8 0
  x70value : x70=(Q rows base 70).getD 8 0
  x71value : x71=(Q rows base 71).getD 8 0
  x72value : x72=(Q rows base 72).getD 8 0
  x73value : x73=(Q rows base 73).getD 7 0
  x74value : x74=(Q rows base 74).getD 7 0
  x75value : x75=(Q rows base 75).getD 7 0
  bounds : x68≤18 ∧ x69≤18 ∧ x70≤18 ∧ x71≤18 ∧
    x72≤18 ∧ x73≤18 ∧ x74≤18 ∧ x75≤18
  F68cut : F68.val=H rows base 68 10
  F69cut : F69.val=H rows base 69 9
  F70cut : F70.val=H rows base 70 9
  F71cut : F71.val=H rows base 71 9
  F72cut : F72.val=H rows base 72 9
  F73cut : F73.val=H rows base 73 8
  F74cut : F74.val=H rows base 74 8
  F75cut : F75.val=H rows base 75 8
  q68 : (Q rows base 68).take 10=[3,18,1,0,11,18,0,6,1,x68]
  q69 : (Q rows base 69).take 9=[12,10,1,2,11,9,6,7,x69]
  q70 : (Q rows base 70).take 9=[5,1,3,5,2,9,13,e70,x70]
  q71 : (Q rows base 71).take 9=[13,6,4,8,7,12,3,e71,x71]
  q72 : (Q rows base 72).take 9=[7,13,8,16,15,4,8,e72,x72]
  q73 : (Q rows base 73).take 8=[11,12,15,13,10,12,t73,x73]
  q74 : (Q rows base 74).take 8=[4,6,12,8,2,6,u74,x74]
  q75 : (Q rows base 75).take 8=[10,10,9,11,10,8,v75,x75]
  forward68 : (Q rows base 69).take 9=
    (step 68 ((Q rows base 68).take 10) F68.val).take 9
  forward69 : (Q rows base 70).take 9=
    (step 69 ((Q rows base 69).take 9) F69.val).take 9
  forward70 : (Q rows base 71).take 9=
    (step 70 ((Q rows base 70).take 9) F70.val).take 9
  forward71 : (Q rows base 72).take 9=
    (step 71 ((Q rows base 71).take 9) F71.val).take 9
  forward72 : (Q rows base 73).take 8=
    (step 72 ((Q rows base 72).take 9) F72.val).take 8
  forward73 : (Q rows base 74).take 8=
    (step 73 ((Q rows base 73).take 8) F73.val).take 8
  forward74 : (Q rows base 75).take 8=
    (step 74 ((Q rows base 74).take 8) F74.val).take 8
  forward75 : (Q rows base 76).take 8=
    (step 75 ((Q rows base 75).take 8) F75.val).take 8
  link68 : H rows base 68 9=(x68+F68.val)/10
  link69 : H rows base 69 8=(x69+F69.val)/10
  link70 : J70.val=(x70+F70.val)/10
  link71 : J71.val=(x71+F71.val)/10
  link72 : J72.val=(x72+F72.val)/10
  link73 : J73.val=(x73+F73.val)/10
  link74 : J74.val=(x74+F74.val)/10
  link75 : J75.val=(x75+F75.val)/10
  image68 : x69=ninth69 x68 F68.val
  image69 : x70=next70 x69 F69.val
  image70 : x71=ninth71 e70 x70 F70.val
  image71 : x72=ninth72 e71 x71 F71.val
  image72 : x73=eighth73 e72 x72 F72.val
  image73 : x74=eighth74 x73 F73.val
  image74 : x75=eighth75 u74 x74 F74.val
  upper69 : x69≤11

theorem columns_impossible
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (e70 e71 e72 t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (x68 x69 x70 x71 x72 x73 x74 x75 : Nat)
    (F68 F69 F70 F71 F72 F73 F74 F75 : Fin 2)
    (col : ColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 e70 e71 e72 t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 x68 x69 x70 x71 x72 x73 x74 x75 F68 F69 F70 F71 F72 F73 F74 F75) : False := by
  have b69 : F69.val≤1 := Nat.le_of_lt_succ F69.isLt
  have b70 : F70.val≤1 := Nat.le_of_lt_succ F70.isLt
  have b71 : F71.val≤1 := Nat.le_of_lt_succ F71.isLt
  have b72 : F72.val≤1 := Nat.le_of_lt_succ F72.isLt
  have b73 : F73.val≤1 := Nat.le_of_lt_succ F73.isLt
  have b74 : F74.val≤1 := Nat.le_of_lt_succ F74.isLt
  have b75 : F75.val≤1 := Nat.le_of_lt_succ F75.isLt
  rcases col.bounds with ⟨hx68,hx69,hx70,hx71,hx72,hx73,hx74,hx75⟩
  rcases col.shape with nine | ten
  · rcases nine with ⟨u14,v9,a0,b1,c1,d0,w9,t18,l17,p14⟩
    exact nine_impossible x70 F70.val x71 F71.val x72 F72.val
      x73 F73.val x74 F74.val x75 F75.val
      hx70 b70 b71 b72 b73 b74 b75
      (by simpa only [u14] using col.image70)
      (col.link71.symm.trans b1)
      (by simpa only [v9] using col.image71)
      (col.link72.symm.trans c1)
      (by simpa only [w9] using col.image72)
      (col.link73.symm.trans d0)
      col.image73
      (by simpa only [l17] using col.image74)
      (col.link75.symm.trans (col.fourteen_high p14))
  · rcases ten with ⟨u15,v10,a1,b1,d1,w1,t9,l0,p6⟩
    exact ten_impossible x69 F69.val x70 F70.val x71 F71.val
      x72 F72.val J72.val x73 F73.val
      col.upper69 b69 b70 b71 b72 b73
      (col.link69.symm.trans a1) col.image69
      (by simpa only [u15] using col.image70)
      (col.link71.symm.trans b1)
      (by simpa only [v10] using col.image71)
      col.link72
      (by simpa only [w1] using col.image72)
      (col.link73.symm.trans d1)

#print axioms source_width_ten
#print axioms seven_shape
#print axioms early_without_seven
#print axioms columns_impossible
end W20ScalarT240.Terminal69SixSeventhSevenEighthExcluded
