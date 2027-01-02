import ImmediateBirthRankBudget
namespace ImmediateBirthExtremalSlack
open ImmediateBirthRankBudget
set_option autoImplicit false
set_option warningAsError true

theorem perfect_growth : ∀ q : Fin 19, 9≤q.val →
    (pot q.val=3+pot (1+q.val%10) ↔ q.val=10) := by decide

theorem high_first_loss : ∀ q : Fin 19, 11≤q.val →
    pot q.val≤2+pot (1+q.val%10) := by decide

theorem head7_pair : ∀ h : Fin 2,
    pot (2*7+h.val)=3 ∧ pot (1+(2*7+h.val)%10)=2 := by decide

theorem optimal_three_flats : ∀ a b c : Fin 2,
    2*(2*(2*1+a.val)+b.val)+c.val=10 →
    a.val=0 ∧ b.val=1 ∧ c.val=0 := by decide

theorem high_first_forbids_tight (F G p0 p1 : Nat)
    (flat : 3*G≤F) (order : p1≤p0)
    (slack : F+p0+1≤3*G+p1) : False := by omega

theorem head7_forbids_tight (F G p0 p1 : Nat)
    (flat : 3*G≤F) (order : p1≤p0+1)
    (slack : F+p0+2≤3*G+p1) : False := by omega

theorem slack_budget (r r' F G B H p0 p1 d : Nat)
    (stock : 2*r=G+2*B) (width : 2*r'=2*r+G)
    (recover : 4*B≤F) (defineD : 5*r'=7*r+d)
    (defineH : H+F+p0=3*G+p1)
    (endPot : p1≤p0+1) : H≤2*d+1 := by omega

theorem positive_even_slack (r r' d : Nat)
    (oddR : r%2=1) (oddR' : r'%2=1)
    (defineD : 5*r'=7*r+d) (hpositive : 0<d) :
    2≤d := by omega

#print axioms perfect_growth
#print axioms high_first_loss
#print axioms head7_pair
#print axioms optimal_three_flats
#print axioms high_first_forbids_tight
#print axioms head7_forbids_tight
#print axioms slack_budget
#print axioms positive_even_slack
end ImmediateBirthExtremalSlack
