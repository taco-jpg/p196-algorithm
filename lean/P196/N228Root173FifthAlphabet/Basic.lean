import P196.N228RootPrefix173Combined.Recovery
import P196.N228ClosingPrefix173.FifthOne
import P196.N228ClosingPrefix173.FifthSix

namespace N228Root173FifthAlphabet
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Triples left by the checked nine-pair and two closing fifth-cell results. -/
def allowedTriples : List ((Nat × Nat) × Nat) :=
  [((1,13),0),((1,13),1),((1,13),2),((1,13),3),((1,13),4),((1,13),5),((1,13),6),((1,13),7),((1,13),8),((1,13),9),((1,13),10),((1,13),11),((1,13),12),((1,13),13),((1,13),14),((1,13),15),((1,13),16),((1,13),17),((1,13),18),((1,14),0),((1,14),1),((1,14),9),((1,15),0),((1,15),1),((1,15),2),((1,15),3),((1,15),4),((1,15),5),((1,15),6),((1,15),7),((1,15),8),((1,15),9),((1,15),10),((1,15),11),((1,15),12),((1,15),13),((1,15),14),((1,15),15),((1,15),16),((1,15),17),((1,15),18),((1,16),0),((1,16),1),((1,16),2),((1,16),3),((1,16),9),((6,0),0),((6,0),1),((6,0),2),((6,0),3),((6,0),4),((6,1),3),((6,1),4),((6,1),5),((6,1),6),((6,1),7),((6,1),8),((6,1),9),((6,1),10),((6,1),11),((6,1),12),((6,1),13),((6,1),14),((6,1),15),((6,1),16),((6,1),17),((6,1),18),((6,2),0),((6,2),1),((6,2),2),((6,2),3),((6,2),4),((6,2),5),((6,2),6),((6,10),0),((6,10),1),((6,10),2),((6,10),3),((6,10),4),((6,10),5),((6,10),6),((6,10),7),((6,10),8),((6,10),9),((6,10),10),((6,10),11),((6,10),12),((6,10),13),((6,10),14),((6,11),9),((6,11),13),((6,11),14),((6,11),15),((6,11),16),((6,11),17),((6,11),18)]

theorem allowedTriples_length : allowedTriples.length=96 := by rfl

theorem classify96 (c d x : Nat)
    (hp : (c,d) ∈ N228RootPrefix173Combined.ninePairs) (hx : x≤18)
    (h1 : c=1 → (d=14 → x=0 ∨ x=1 ∨ x=9) ∧
      (d=16 → x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9))
    (h6 : c=6 → (d=0 → x≤4) ∧ (d=1 → 3≤x) ∧
      (d=2 → x≤6) ∧ (d=10 → x≤14) ∧ (d=11 → x=9 ∨ 13≤x)) :
    ((c,d),x) ∈ allowedTriples := by
  have hx_cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  simp only [N228RootPrefix173Combined.ninePairs, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    rcases hp with ⟨rfl,rfl⟩
    rcases hx_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp_all [allowedTriples]

/-- The coefficient bound follows from the actual outgoing edge at each
    independent root; no additional width or coefficient premise is used. -/
theorem first228_prefix173_fifth_alphabet (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (c d x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,c,d,x]++T) :
    ((c,d),x) ∈ allowedTriples := by
  have hl := (literal_first228_iff_original Q).mpr h
  have ht : 76*k.val<228 := by omega
  have he := hl (76*k.val) ht
  have hb : bounded (Q (76*k.val)) := by
    simpa only [Nat.mod_eq_of_lt ht] using he.1
  have hx : x≤18 := hb x (by simp [hroot])
  have hp := N228RootPrefix173Combined.first228_pair173_nine_all_widths
    Q h k c d (x::T) hroot
  have h1 : c=1 → (d=14 → x=0 ∨ x=1 ∨ x=9) ∧
      (d=16 → x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) := by
    intro hc
    subst c
    exact N228ClosingPrefix173.first228_prefix1731_fifth Q h k d x T hroot
  have h6 : c=6 → (d=0 → x≤4) ∧ (d=1 → 3≤x) ∧
      (d=2 → x≤6) ∧ (d=10 → x≤14) ∧ (d=11 → x=9 ∨ 13≤x) := by
    intro hc
    subst c
    exact N228ClosingPrefix173.first228_prefix1736_fifth Q h k d x T hroot
  exact classify96 c d x hp hx h1 h6

theorem first228_prefix173_fifth_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::T) :
    ∃ c d x U, T=c::d::x::U ∧ ((c,d),x) ∈ allowedTriples := by
  obtain ⟨c,d,x,U,hT,_⟩ :=
    N228RootPrefix173Combined.first228_prefix173_shape Q h k T hroot
  refine ⟨c,d,x,U,hT,?_⟩
  apply first228_prefix173_fifth_alphabet Q h k c d x U
  simpa only [hT] using hroot

#print axioms allowedTriples_length
#print axioms classify96
#print axioms first228_prefix173_fifth_alphabet
#print axioms first228_prefix173_fifth_shape
end N228Root173FifthAlphabet
