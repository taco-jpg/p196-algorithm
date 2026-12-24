import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate

namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.S2RenewalGate
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct RenewalPrefixBarrier ShortRenewalGate
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem column_eq {odd : Bool} {s t : Port} {x y : Nat}
    (h : column odd s x t.hi = some (t,y)) :
    x≤18 ∧ (x+t.hi)/10=s.hi ∧ y=value odd s x t.hi := by
  unfold column at h
  split at h
  next hh => exact ⟨hh.1,hh.2,(congrArg Prod.snd (Option.some.inj h)).symm⟩
  next hh => contradiction

/-- Every possible third column after the *same* attained s2, with genuine
binary destination carries, emits a phase7 coefficient from 10 through 13. -/
theorem s2_third_range {t : State7} {a b c d e f g h : Nat}
    (p : Column7 TwoColumnJoin.s2 t a b c d e f g h)
    (b1 : t.five.p1.hi≤1) (b3 : t.five.p3.hi≤1) (b5 : t.p5.hi≤1) :
    10≤h ∧ h≤13 := by
  have c0 := column_eq p.five.c0
  have c1 := column_eq p.five.c1
  have c2 := column_eq p.five.c2
  have c3 := column_eq p.five.c3
  have c4 := column_eq p.five.c4
  have c5 := column_eq p.c5
  have c6 := column_eq p.c6
  simp only [TwoColumnJoin.s2,value,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6
  have ha : a=0 := by omega
  have hb : b=9 := by omega
  have hc : c=9 := by omega
  have hd : d=5 := by omega
  have he : e=11 ∨ e=12 := by omega
  have hf : f=7 ∨ f=8 := by omega
  have hg : 14≤g ∧ g≤17 := by omega
  omega

/-- The binary hypotheses above follow from a complete, actual suffix, not
an independently selected carry assignment. -/
theorem s2_actual_third_range {t : State7} {a b c d e f g h : Nat}
    {A B C D E F G H : List Nat}
    (p : Column7 TwoColumnJoin.s2 t a b c d e f g h)
    (q : Complete7 t A B C D E F G H) : 10≤h ∧ h≤13 := by
  have k := (complete7_sound q).1
  have l := complete_path_sound k.path
  apply s2_third_range p
  · rw [l.h1]; exact exit_bound _ _ (by decide) (fun x hx => l.b1 x (List.mem_reverse.mp hx))
  · rw [l.h3]; exact exit_bound _ _ (by decide) (fun x hx => l.b3 x (List.mem_reverse.mp hx))
  · rw [k.h5]; exact exit_bound _ _ (by decide) (fun x hx => k.b5 x (List.mem_reverse.mp hx))

def D7 : List (List Nat) := [[8, 12, 10], [8, 12, 11], [8, 12, 12], [8, 12, 13]]

def D8 : List (List Nat) := [[5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7], [5, 8]]

def D9 : List (List Nat) := [[13, 6], [13, 7], [13, 8], [13, 9], [13, 10], [13, 11], [13, 12], [13, 13]]

def D10 : List (List Nat) := [[7, 9], [7, 13], [7, 14], [7, 15], [7, 16], [7, 17], [7, 18], [8, 0], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 6], [8, 7], [8, 8]]

def D11 : List (List Nat) := [[13, 11], [13, 12], [13, 13], [13, 14], [13, 15], [13, 16], [13, 17], [14, 8], [14, 9], [14, 10], [14, 11], [14, 12], [14, 13], [14, 14], [14, 15], [14, 16]]

def D12 : List (List Nat) := [[8, 3], [8, 4], [8, 5], [8, 6], [8, 7], [8, 8], [8, 9], [8, 10], [8, 11], [8, 12], [8, 13], [8, 14], [8, 15], [8, 16], [9, 9], [9, 17], [9, 18], [10, 0], [10, 1], [10, 2], [10, 3], [10, 4], [10, 5], [10, 6], [10, 7], [10, 8], [10, 9], [10, 10], [10, 11], [10, 12], [10, 13], [10, 14]]

def D13 : List (List Nat) := [[3, 0], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [10, 9], [10, 10], [10, 11], [10, 12], [10, 13], [10, 14], [10, 15], [10, 16], [10, 17], [10, 18], [11, 18], [12, 7], [12, 8], [12, 9]]

def D14 : List (List Nat) := [[6, 0], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 6], [6, 7], [6, 8], [6, 9], [6, 10], [6, 11], [6, 12], [6, 13], [6, 14], [6, 15], [6, 16], [6, 17], [6, 18], [7, 9]]

def D15 : List (List Nat) := [[13, 6], [13, 7], [13, 8], [13, 9], [13, 10], [13, 11], [13, 12], [13, 13], [13, 14], [13, 15], [13, 16], [14, 16], [14, 17]]

def D16 : List (List Nat) := []

/-- This gate excludes the *entire* third-column range after s2, without
restricting the remaining width, root residue, or suffix. -/
theorem s2_prefix_no_renewal (x : Nat) (hx : 10≤x ∧ x≤13)
    (T Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat)
    (h7 : Accept f7 ([8,12,x]++T) Q8)
    (h8 : Accept f8 Q8 Q9) (h9 : Accept f1 Q9 Q10)
    (h10 : Accept f10 Q10 Q11) (h11 : Accept f1 Q11 Q12)
    (h12 : Accept f12 Q12 Q13) (h13 : Accept f13 Q13 Q14)
    (h14 : Accept f14 Q14 Q15) (h15 : Accept f15 Q15 Q16) : False := by
  have hm : x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  have p7 : HasPrefix D7 ([8,12,x]++T) := by
    refine ⟨[8,12,x],?_,T,rfl⟩
    rcases hm with rfl|rfl|rfl|rfl <;> decide
  have p8 := transfer f7 D7 D8 _ _ (by decide) (by decide) (by decide) (by decide) p7 h7
  have p9 := transfer f8 D8 D9 _ _ (by decide) (by decide) (by decide) (by decide) p8 h8
  have p10 := transfer f1 D9 D10 _ _ (by decide) (by decide) (by decide) (by decide) p9 h9
  have p11 := transfer f10 D10 D11 _ _ (by decide) (by decide) (by decide) (by decide) p10 h10
  have p12 := transfer f1 D11 D12 _ _ (by decide) (by decide) (by decide) (by decide) p11 h11
  have p13 := transfer f12 D12 D13 _ _ (by decide) (by decide) (by decide) (by decide) p12 h12
  have p14 := transfer f13 D13 D14 _ _ (by decide) (by decide) (by decide) (by decide) p13 h13
  have p15 := transfer f14 D14 D15 _ _ (by decide) (by decide) (by decide) (by decide) p14 h14
  have p16 := transfer f15 D15 D16 _ _ (by decide) (by decide) (by decide) (by decide) p15 h15
  obtain ⟨P,hP,_⟩ := p16
  simp [D16] at hP

/-- No continuation after the very same attained s2 can repair the
later moving cut. In particular the existing s2/s5 loop families need a
change *before* s2, not a new loop at s2 or a longer suffix. -/
theorem attained_s2_no_renewal {t : State7} {a b c d e f g x : Nat}
    {A B C D E F G T : List Nat}
    (p : Column7 TwoColumnJoin.s2 t a b c d e f g x)
    (q : Complete7 t A B C D E F G T)
    (Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat)
    (h7 : Accept f7 ([8,12,x]++T) Q8)
    (h8 : Accept f8 Q8 Q9) (h9 : Accept f1 Q9 Q10)
    (h10 : Accept f10 Q10 Q11) (h11 : Accept f1 Q11 Q12)
    (h12 : Accept f12 Q12 Q13) (h13 : Accept f13 Q13 Q14)
    (h14 : Accept f14 Q14 Q15) (h15 : Accept f15 Q15 Q16) : False :=
  s2_prefix_no_renewal x (s2_actual_third_range p q) T Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 h7 h8 h9 h10 h11 h12 h13 h14 h15

#print axioms s2_third_range
#print axioms s2_actual_third_range
#print axioms s2_prefix_no_renewal
#print axioms attained_s2_no_renewal
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.S2RenewalGate
