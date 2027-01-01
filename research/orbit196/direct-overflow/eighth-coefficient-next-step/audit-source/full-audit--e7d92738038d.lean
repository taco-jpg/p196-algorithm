import P196.Direct196Overflow.COneAOneNextStep
open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
example (L i : Nat) (j h g r p d : Nat → Nat)
    (positive : 0<i) (room : i+4<L)
    (adJ : Admissible L j)
    (adH : Admissible (L+1) h) (adG : Admissible (L+1) g)
    (adR : Admissible (L+2) r) (adP : Admissible (L+2) p)
    (growingJ : carry j L=1) (zeroH : carry h (L+1)=0)
    (growingG : carry g (L+1)=1)
    (zeroR : carry r (L+2)=0) (zeroP : carry p (L+2)=0)
    (mapJ : ∀ a,a<L+1 → nextColumns j L a=h a)
    (mapH : ∀ a,a<L+1 → nextColumns h (L+1) a=g a)
    (mapG : ∀ a,a<L+2 → nextColumns g (L+1) a=r a)
    (mapR : ∀ a,a<L+2 → nextColumns r (L+2) a=p a)
    (mapP : ∀ a,a<L+2 → nextColumns p (L+2) a=d a)
    (previousJ : j (i-1)=0)
    (lowH : carry h i=0) (farH : carry h (L+1-i)=0)
    (previousG : g (i-1)=11)
    (cut : OneZeroCut (L+2) i r p) (nine : r i=9) :
    ((r (i+1)=9 ∧ r (i+2)=9 ∧ r (i+3)=9 ∧
    p i=9 ∧ p (i+1)=9 ∧ p (i+2)=9 ∧ p (i+3)=9 ∧
    OneZeroCut (L+2) (i+4) r p ∧
    h i=3 ∧ h (i+1)=11 ∧ g i=7 ∧ g (i+1)=2 ∧
    7≤h (i+2) ∧ h (i+2)≤9 ∧
    carry h (i+2)=1 ∧ carry h (L+1-(i+2))=0 ∧
    (j i=3 ∨ j i=12) ∧ (j (i+1)=8 ∨ j (i+1)=17)) ∧
    j (i+1)=17 ∧ j (i+2)=9 ∧ h (i+2)=7 ∧ g (i+2)=16 ∧
    carry j (i+2)=1 ∧ carry j (L-(i+2))=0 ∧
    carry j (L-(i+3))=0 ∧ carry h (L+1-(i+3))=1) ∧
    ((j (i+3)=1 ∧ h (i+3)=11 ∧ g (i+3)=2 ∧
       carry h (L+1-(i+4))=0 ∧ carry g (L+1-(i+3))=0) ∨
     (j (i+3)=5 ∧ h (i+3)=15 ∧ g (i+3)=11 ∧
       carry h (L+1-(i+4))=1 ∧ carry g (L+1-(i+3))=1)) ∧
    carry j (i+4)=0 ∧ carry h (i+4)=1 ∧
    1≤r (i+4) ∧ (r (i+4)≤4 ∨ r (i+4)=9) ∧
    (j (i+3)=1 → r (i+4)=3 ∨ r (i+4)=4 ∨ r (i+4)=9) ∧
    ((r (i+4)=1 ∨ r (i+4)=2) → j (i+3)=5) :=
  Direct196Overflow.COneAOneNextStep.two_growth_next_step L i j h g r p d positive room adJ adH adG adR adP growingJ zeroH growingG zeroR zeroP mapJ mapH mapG mapR mapP previousJ lowH farH previousG cut nine
#print axioms Direct196Overflow.COneAOneNextStep.two_growth_next_step
