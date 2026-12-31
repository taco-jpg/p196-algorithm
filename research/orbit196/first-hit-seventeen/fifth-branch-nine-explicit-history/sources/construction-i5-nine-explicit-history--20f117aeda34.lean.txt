import Std

/-!
One explicit finite reverse-add history outside any asserted orbit196 membership.
The complete decimal words and all fourteen transitions are retained.
This technical example does not establish an actual-orbit occurrence.
-/
namespace ConstructionI5NineExplicitHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sampleNumbers : List Nat := [
  9000030600000088384992995739,
  18376023594838888385053295748,
  103135258653227772234585363129,
  1024498844085505494591437894430,
  1369486186040450550395926838631,
  2737872481971001090802743688262,
  5366735954051902092594586475634,
  9732482809004804184099181852269,
  19355064628909618268108264694648,
  104004710909095899959090910750039,
  1034061730000055898549999928150440,
  1474580029999514884050000299754741,
  2949159950000019768209999500609482,
  5798220009999048447310000100128974,
  10596430019999185895719999100357949]

def sampleWidths : List Nat := [28,29,30,31,31,31,31,31,32,33,34,34,34,34,35]

def sampleFoldedWords : List (List Nat) := [
  [18,3,7,5,9,12,2,15,9,4,8,3,8,8,8,8,3,8,4,9,15,2,12,9,5,7,3,18],
  [9,12,10,12,15,2,5,8,5,14,12,11,11,16,16,16,11,11,12,14,5,8,5,2,15,12,10,12,9],
  [10,2,4,4,9,8,7,13,13,10,8,5,4,9,14,14,9,4,5,8,10,13,13,7,8,9,4,4,2,10],
  [1,3,6,8,13,17,15,11,8,5,9,13,9,14,4,10,4,14,9,13,9,5,8,11,15,17,13,8,6,3,1],
  [2,6,12,17,7,16,12,3,17,11,9,7,0,9,10,0,10,9,0,7,9,11,17,3,12,16,7,17,12,6,2],
  [4,13,5,15,16,13,5,8,15,3,9,15,1,9,0,2,0,9,1,15,9,3,15,8,5,13,16,15,5,13,4],
  [9,6,12,11,14,7,11,17,10,8,9,10,3,18,0,4,0,18,3,10,9,8,10,17,11,7,14,11,12,6,9],
  [18,13,5,4,9,16,3,16,1,18,9,0,8,16,1,8,1,16,8,0,9,18,1,16,3,16,9,4,5,13,18],
  [9,13,9,9,14,6,10,10,8,10,8,10,8,15,8,9,9,8,15,8,10,8,10,8,10,10,6,14,9,9,13,9],
  [10,3,4,0,5,11,7,2,9,9,9,9,9,14,14,17,18,17,14,14,9,9,9,9,9,2,7,11,5,0,4,3,10],
  [1,4,7,4,5,7,9,9,12,9,9,9,9,4,10,13,17,17,13,10,4,9,9,9,9,12,9,9,7,5,4,7,4,1],
  [2,8,14,8,10,15,9,9,4,9,9,9,9,10,1,8,16,16,8,1,10,9,9,9,9,4,9,9,15,10,8,14,8,2],
  [4,17,8,18,1,11,9,9,10,9,9,9,9,0,3,17,13,13,17,3,0,9,9,9,9,10,9,9,11,1,18,8,17,4],
  [9,14,18,16,4,3,0,0,1,9,9,9,9,1,7,15,8,8,15,7,1,9,9,9,9,1,0,0,3,4,16,18,14,9],
  [10,4,14,16,11,7,3,0,1,10,18,18,18,10,8,13,14,16,14,13,8,10,18,18,18,10,1,0,3,7,11,16,14,4,10]]

def numberAt (i : Nat) : Nat := sampleNumbers.getD i 0
def widthAt (i : Nat) : Nat := sampleWidths.getD i 0

def reverseAux (n acc : Nat) : Nat → Nat
  | 0 => acc
  | k+1 => reverseAux (n/10) (10*acc+n%10) k

def foldedColumn (n L i : Nat) : Nat :=
  (n/10^i)%10+(n/10^(L-1-i))%10

def foldedWord (n L : Nat) : List Nat :=
  (List.range L).map (foldedColumn n L)

theorem explicit_full_history :
    (∀ i : Fin 15,
      10^(widthAt i.val-1)≤numberAt i.val ∧
      numberAt i.val<10^widthAt i.val) ∧
    (∀ i : Fin 14,
      numberAt (i.val+1)=numberAt i.val+
        reverseAux (numberAt i.val) 0 (widthAt i.val)) ∧
    (List.range 15).map
      (fun i => foldedWord (numberAt i) (widthAt i))=sampleFoldedWords := by
  constructor
  · unfold numberAt widthAt sampleNumbers sampleWidths
    decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

theorem selected_nine_fields :
    foldedColumn (numberAt 3) (widthAt 3) 7=11 ∧
    foldedColumn (numberAt 3) (widthAt 3) 8=8 ∧
    foldedColumn (numberAt 3) (widthAt 3) 9=5 ∧
    foldedColumn (numberAt 3) (widthAt 3) 12=9 ∧
    foldedColumn (numberAt 7) (widthAt 7) 6=3 ∧
    foldedColumn (numberAt 10) (widthAt 10) 6=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 7=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 8=12 ∧
    foldedColumn (numberAt 10) (widthAt 10) 9=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 10=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 11=9 ∧
    foldedColumn (numberAt 10) (widthAt 10) 12=9 ∧
    foldedColumn (numberAt 14) (widthAt 14) 5=7 := by
  decide +kernel

#print axioms explicit_full_history
#print axioms selected_nine_fields

end ConstructionI5NineExplicitHistory
