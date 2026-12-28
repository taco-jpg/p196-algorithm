import GrowingNineReflectedObstruction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.GrowingNineReflectedObstruction
set_option autoImplicit false
set_option Elab.async false
example (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hiP : i+1<W) (hiU : i+1<L)
    (hg : carry P W=1) (hcU : carry U L=0)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hp : P i=9) (hpl : carry P (i+1)=0)
    (hph : carry P (W-(i+1))=1)
    (hul : carry U (i+1)=1) (huh : carry U (L-(i+1))=1)
    (hth : carry (nextColumns U L) (L-(i+1))=1) : False := by
  exact growing_nine_reflected_impossible P U W L i hP hU hT hiP hiU hg hcU hPU hp hpl hph hul huh hth
#print axioms growing_nine_reflected_impossible
