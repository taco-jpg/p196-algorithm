import Std

/-!
Two complete finite reverse-add histories realize the stated local low-I10=1
alternatives. Neither history is asserted to occur in the orbit of 196.
All fifteen numbers, decimal widths, folded words, and fourteen transitions
are retained, including the two distinct downstream (R9,S9) pairs.
The elementary numeric scaffold adapts the source
ConstructionI5NineExplicitHistory (20f117aeda3417a79febff40849accfd4cebf919),
with zero independent mathematical credit. No project theorem is imported.
-/
namespace CapI18LowOneExplicitHistories

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sampleNumbers : List (List Nat) := [
  [9000006090029919915739,18375205289230825915748,103127158092529076173129,1024498829017819927894430,1369486128204929216838631,2737872257498957433688262,5366735605097904956475634,9732482199195810021852269,19355063399381729934694648,104004707392100129270750039,1034061780313101422978150440,1474580572554114553849754741,2949160056108229106600609482,5798220122127457123101228974,10596441135345004335311457949],
  [900000609000050199229919915739,1837520528923041249230825915748,10312715809252462652529076173129,102449882901778089077819927894430,136948612820549069954929216838631,273787225750009030899957433688262,536673560510007061800014956475634,973248219920015222500030021852269,1935506339950020445010059934694648,10400470739450125885210659270750039,103406178035051384737316152978150440,147458057286665122220466683849754741,294916005673329144442033366600609482,579822012336659388883956743101228974,1059644113684318777767913376311457949]]

def sampleWidths : List (List Nat) := [
  [22,23,24,25,25,25,25,25,26,27,28,28,28,28,29],
  [30,31,32,33,33,33,33,33,34,35,36,36,36,36,37]]

def sampleFoldedWords : List (List (List Nat)) := [
  [
    [18,3,7,5,1,9,15,1,18,9,2,2,9,18,1,15,9,1,5,7,3,18],
    [9,12,10,12,6,11,5,7,10,8,12,4,12,8,10,7,5,11,6,12,10,12,9],
    [10,2,4,4,9,8,7,12,8,9,11,7,7,11,9,8,12,7,8,9,4,4,2,10],
    [1,3,6,8,13,17,15,10,11,18,1,9,14,9,1,18,11,10,15,17,13,8,6,3,1],
    [2,6,12,17,7,16,12,2,4,17,4,9,8,9,4,17,4,2,12,16,7,17,12,6,2],
    [4,13,5,15,16,13,5,5,9,14,9,18,16,18,9,14,9,5,5,13,16,15,5,13,4],
    [9,6,12,11,14,7,11,11,9,9,0,18,14,18,0,9,9,11,11,7,14,11,12,6,9],
    [18,13,5,4,9,16,3,3,9,9,2,17,10,17,2,9,9,3,3,16,9,4,5,13,18],
    [9,13,9,9,14,6,10,6,12,18,11,10,9,9,10,11,18,12,6,10,6,14,9,9,13,9],
    [10,3,4,0,5,11,7,7,9,12,11,3,1,0,1,3,11,12,9,7,7,11,5,0,4,3,10],
    [1,4,7,4,5,7,9,14,17,2,5,5,4,1,1,4,5,5,2,17,14,9,7,5,4,7,4,1],
    [2,8,14,8,10,15,9,9,15,5,10,10,8,2,2,8,10,10,5,15,9,9,15,10,8,14,8,2],
    [4,17,8,18,1,12,0,0,11,12,1,1,17,4,4,17,1,1,12,11,0,0,12,1,18,8,17,4],
    [9,14,18,16,4,4,1,1,3,5,3,3,14,9,9,14,3,3,5,3,1,1,4,4,16,18,14,9],
    [10,4,14,16,11,8,5,2,4,8,8,6,8,5,0,5,8,6,8,8,4,2,5,8,11,16,14,4,10]],
  [
    [18,3,7,5,1,9,15,1,18,9,2,2,9,14,1,1,14,9,2,2,9,18,1,15,9,1,5,7,3,18],
    [9,12,10,12,6,11,5,7,10,8,12,4,12,4,6,2,6,4,12,4,12,8,10,7,5,11,6,12,10,12,9],
    [10,2,4,4,9,8,7,12,8,9,11,7,7,7,10,8,8,10,7,7,7,11,9,8,12,7,8,9,4,4,2,10],
    [1,3,6,8,13,17,15,10,11,18,1,9,14,14,8,9,16,9,8,14,14,9,1,18,11,10,15,17,13,8,6,3,1],
    [2,6,12,17,7,16,12,2,4,17,4,9,9,9,18,9,12,9,18,9,9,9,4,17,4,2,12,16,7,17,12,6,2],
    [4,13,5,15,16,13,5,5,9,14,10,9,9,9,17,0,6,0,17,9,9,9,10,14,9,5,5,13,16,15,5,13,4],
    [9,6,12,11,14,7,11,11,9,9,2,0,0,0,15,1,12,1,15,0,0,0,2,9,9,11,11,7,14,11,12,6,9],
    [18,13,5,4,9,16,3,3,9,9,5,0,0,1,10,4,4,4,10,1,0,0,5,9,9,3,3,16,9,4,5,13,18],
    [9,13,9,9,14,6,10,6,12,18,14,5,0,1,2,5,8,8,5,2,1,0,5,14,18,12,6,10,6,14,9,9,13,9],
    [10,3,4,0,5,11,7,7,9,12,14,10,5,1,3,7,13,16,13,7,3,1,5,10,14,12,9,7,7,11,5,0,4,3,10],
    [1,4,7,4,5,7,9,14,17,2,8,6,6,6,4,10,11,11,11,11,10,4,6,6,6,8,2,17,14,9,7,5,4,7,4,1],
    [2,8,14,8,10,15,9,9,15,5,16,12,12,12,9,1,4,4,4,4,1,9,12,12,12,16,5,15,9,9,15,10,8,14,8,2],
    [4,17,8,18,1,12,0,0,11,12,13,6,6,5,9,3,8,8,8,8,3,9,5,6,6,13,12,11,0,0,12,1,18,8,17,4],
    [9,14,18,16,4,4,1,1,3,6,7,13,12,10,18,6,16,16,16,16,6,18,10,12,13,7,6,3,1,1,4,4,16,18,14,9],
    [10,4,14,16,11,8,5,2,4,9,13,11,7,4,10,15,13,14,14,14,13,15,10,4,7,11,13,9,4,2,5,8,11,16,14,4,10]]]

def sampleModes : List Nat := [1,1,1,0,0,0,0,1,1,1,0,0,0,1]

def numberAt (σ i : Nat) : Nat := (sampleNumbers.getD σ []).getD i 0
def widthAt (σ i : Nat) : Nat := (sampleWidths.getD σ []).getD i 0

def reverseAux (n acc : Nat) : Nat → Nat
  | 0 => acc
  | k+1 => reverseAux (n/10) (10*acc+n%10) k

def foldedColumn (n L i : Nat) : Nat :=
  (n/10^i)%10+(n/10^(L-1-i))%10

def foldedWord (n L : Nat) : List Nat :=
  (List.range L).map (foldedColumn n L)

def foldedCarry (n L : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (foldedColumn n L k+foldedCarry n L k)/10

theorem explicit_full_histories :
    (∀ σ : Fin 2, ∀ i : Fin 15,
      10^(widthAt σ.val i.val-1)≤numberAt σ.val i.val ∧
      numberAt σ.val i.val<10^widthAt σ.val i.val) ∧
    (∀ σ : Fin 2, ∀ i : Fin 14,
      numberAt σ.val (i.val+1)=numberAt σ.val i.val+
        reverseAux (numberAt σ.val i.val) 0 (widthAt σ.val i.val)) ∧
    (∀ σ : Fin 2, (List.range 15).map
      (fun i => foldedWord (numberAt σ.val i) (widthAt σ.val i))=
        sampleFoldedWords.getD σ.val []) ∧
    (∀ σ : Fin 2, (List.range 14).map
      (fun i => foldedCarry (numberAt σ.val i) (widthAt σ.val i)
        (widthAt σ.val i))=sampleModes) := by
  constructor
  · unfold numberAt widthAt sampleNumbers sampleWidths
    decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel

theorem selected_low_one_fields :
    (∀ σ : Fin 2,
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 6=15 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 7=10 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 8=11 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 9=18 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 10=1 ∧
      foldedColumn (numberAt σ.val 3) (widthAt σ.val 3) 11=9 ∧
      foldedColumn (numberAt σ.val 4) (widthAt σ.val 4) 11=9 ∧
      foldedColumn (numberAt σ.val 7) (widthAt σ.val 7) 6=3 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 6=9 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 7=14 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 8=17 ∧
      foldedColumn (numberAt σ.val 10) (widthAt σ.val 10) 9=2 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 5=8 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 6=5 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 7=2 ∧
      foldedColumn (numberAt σ.val 14) (widthAt σ.val 14) 8=4 ∧
      foldedColumn (numberAt σ.val 13) (widthAt σ.val 13) 8=3 ∧
      foldedColumn (numberAt σ.val 1) (widthAt σ.val 1) 10=12 ∧
      foldedColumn (numberAt σ.val 1) (widthAt σ.val 1) 11=4 ∧
      foldedColumn (numberAt σ.val 2) (widthAt σ.val 2) 10=11 ∧
      foldedColumn (numberAt σ.val 2) (widthAt σ.val 2) 11=7 ∧
      foldedCarry (numberAt σ.val 3) (widthAt σ.val 3) (widthAt σ.val 3-11)=1 ∧
      foldedCarry (numberAt σ.val 3) (widthAt σ.val 3) (widthAt σ.val 3-12)=1) ∧
    (foldedColumn (numberAt 0 7) (widthAt 0 7) 10=2 ∧
      foldedColumn (numberAt 0 10) (widthAt 0 10) 10=5 ∧
      foldedColumn (numberAt 0 13) (widthAt 0 13) 9=5 ∧
      foldedColumn (numberAt 0 14) (widthAt 0 14) 9=8) ∧
    (foldedColumn (numberAt 1 7) (widthAt 1 7) 10=5 ∧
      foldedColumn (numberAt 1 10) (widthAt 1 10) 10=8 ∧
      foldedColumn (numberAt 1 13) (widthAt 1 13) 9=6 ∧
      foldedColumn (numberAt 1 14) (widthAt 1 14) 9=9) := by
  decide +kernel

#print axioms explicit_full_histories
#print axioms selected_low_one_fields

end CapI18LowOneExplicitHistories
