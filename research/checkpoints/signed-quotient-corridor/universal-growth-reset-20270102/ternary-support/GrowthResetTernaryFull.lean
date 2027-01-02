import GrowthResetTernarySupport

set_option warningAsError true

namespace Fusion196.GrowthResetTernarySupport

/-- All reflected pair types of a legal reduced tape whose digits
are multiples of three. The outer matched3/6 constraint remains.
This adds only the two extreme matched pairs to species. -/
def speciesFull (x y : Int) : Prop :=
  species x y ∨ (x=0 ∧ y=0) ∨ (x=9 ∧ y=9)

/-- Head6 symmetry again has upper outgoing multiplier carry0
and joins low outgoing to upper incoming, not upper outgoing. -/
theorem head6_second_full (x y h w : Int)
    (hs : speciesFull x y) (hh : bit h)
    (hl : digit (6+x-10*h)) (hu : digit (6+y+h))
    (hw : w=12+x+y-9*h) :
    (x=3 ∧ y=3 ∧ h=0 ∧ w=18) ∨
    (x=9 ∧ y=0 ∧ h=1 ∧ w=12) ∨
    (x=0 ∧ y=0 ∧ h=0 ∧ w=12) := by
  rcases hs with hS | h0 | h9
  · have q := head6_second x y h w hS hh hl hu hw
    rcases q with q | q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
  · unfold digit at hl
    unfold bit at hh
    omega
  · unfold digit at hu
    unfold bit at hh
    omega

/-- Head3→3 permits one added branch (0,0). The equal signed
carry differences require H=K and give raw12 or15 after the flat.
Matched9 is incompatible with zero upper multiplier outgoing. -/
theorem head3_second_full (x y C H E K w z : Int)
    (hs : speciesFull x y)
    (hC : bit C) (hH : bit H) (hE : bit E) (hK : bit K)
    (hl : digit (3+x-10*C)) (hu : digit (3+y+H))
    (hw : w=6+x+y+H-10*C)
    (hlf : digit (w-10*E)) (huf : digit (w+K))
    (eq : C-H=E-K)
    (hz : z=2*w+K-10*E) :
    (x=9 ∧ y=0 ∧ w=6 ∧ z=12) ∨
    (x=0 ∧ y=0 ∧ (z=12 ∨ z=15)) := by
  rcases hs with hS | h0 | h9
  · obtain ⟨hx,hy,_,_,_,_,hw',hz'⟩ :=
      head3_second x y C H E K w z hS hC hH hE hK hl hu hw hlf huf eq hz
    exact Or.inl ⟨hx,hy,hw',hz'⟩
  · unfold bit at hC hH hE hK
    unfold digit at hl hu hlf huf
    obtain ⟨hx,hy⟩ := h0
    have C0 : C=0 := by omega
    have wr : 6≤w ∧ w≤7 := by omega
    have E0 : E=0 := by omega
    have hk : H=K := by omega
    have z' : z=12 ∨ z=15 := by omega
    exact Or.inr ⟨hx,hy,z'⟩
  · unfold digit at hu
    unfold bit at hH
    omega

/-- Head3→6 fixes both actual upper outgoing bits to one.
Only matched6 on the second D pair survives its literal columns;
it produces raw9 after the flat. No interior hypothesis. -/
theorem head3_six_second_full (x y C H E K w z : Int)
    (hs : speciesFull x y)
    (_hC : bit C) (hH : bit H) (_hE : bit E) (hK : bit K)
    (hl : digit (3+x-10*C)) (hu : digit (3+y+H-10))
    (hw : w=6+x+y+H-10*(C+1))
    (hlf : digit (w-10*E)) (huf : digit (w+K-10))
    (hz : z=2*w+K-10*(E+1)) :
    x=6 ∧ y=6 ∧ C=0 ∧ H=1 ∧ E=0 ∧ K=1 ∧ w=9 ∧ z=9 := by
  unfold bit at _hC hH _hE hK
  unfold digit at hl hu hlf huf
  rcases hs with hS | h0 | h9
  · unfold species at hS
    rcases hS with h | h | h | h
    · omega
    · obtain ⟨hx,hy⟩ := h
      have c0 : C=0 := by omega
      have h1 : H=1 := by omega
      have w9 : w=9 := by omega
      have e0 : E=0 := by omega
      have k1 : K=1 := by omega
      have z9 : z=9 := by omega
      exact ⟨hx,hy,c0,h1,e0,k1,w9,z9⟩
    · omega
    · omega
  · omega
  · omega

/-- The two matched second pairs that can follow head6→3 are
dead in the high-head branch, independently of the remaining tape. -/
theorem matched9_no_link (C H c e K w p : Int)
    (hC : bit C) (hH : bit H) (hc : bit c) (he : bit e) (hK : bit K)
    (hl : digit (12-10*C)) (hu : digit (12+H-10*c))
    (hw : w=24+H-10*(C+c))
    (hf : digit (w+K-10*e))
    (hp : p=3 ∨ p=6) (hp' : p=3+2*c+e) : False := by
  unfold bit at hC hH hc he hK
  unfold digit at hl hu hf
  have C1 : C=1 := by omega
  have c1 : c=1 := by omega
  have wr : 4≤w ∧ w≤5 := by omega
  have e0 : e=0 := by omega
  omega

/-- Necessary relation for the full digitwise-multiple-three
alphabet with outer matched3/6. The last branch leaves its output
second pair unrestricted, deliberately making a sound relaxation. -/
def EdgeFull (a x y b X Y : Int) : Prop :=
  (a=6 ∧ b=3 ∧ ((X=3 ∧ Y=3) ∨ (X=9 ∧ Y=9))) ∨
  (a=3 ∧ b=3 ∧ ((x=9 ∧ y=0) ∨ (x=0 ∧ y=0)) ∧
    ((X=3 ∧ Y=3) ∨ (X=6 ∧ Y=6))) ∨
  (a=3 ∧ b=6 ∧ x=6 ∧ y=6)

def reserve (a x y : Int) : Nat :=
  if a=6 then 1 else
    if (x=3 ∧ y=3) ∨ (x=9 ∧ y=9) then 0 else
      if x=6 ∧ y=6 then 2 else 3

theorem reserve_le (a x y : Int) : reserve a x y ≤ 3 := by
  unfold reserve
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem reserve_decrease (a x y b X Y : Int)
    (h : EdgeFull a x y b X Y) :
    reserve b X Y < reserve a x y := by
  unfold EdgeFull at h
  rcases h with h | h | h
  · obtain ⟨ha,hb,hXY⟩ := h
    rcases hXY with hXY | hXY <;> obtain ⟨hX,hY⟩ := hXY <;>
      simp [reserve,ha,hb,hX,hY]
  · obtain ⟨ha,hb,hxy,hXY⟩ := h
    rcases hxy with hxy | hxy <;> obtain ⟨hx,hy⟩ := hxy <;>
      rcases hXY with hXY | hXY <;> obtain ⟨hX,hY⟩ := hXY <;>
      simp [reserve,ha,hb,hx,hy,hX,hY]
  · obtain ⟨ha,hb,hx,hy⟩ := h
    simp [reserve,ha,hb,hx,hy]

theorem no_four_links_full (a x y b X Y c u v d U V b' X' Y' : Int)
    (h1 : EdgeFull a x y b X Y)
    (h2 : EdgeFull b X Y c u v)
    (h3 : EdgeFull c u v d U V)
    (h4 : EdgeFull d U V b' X' Y') : False := by
  have h := reserve_le a x y
  have h1 := reserve_decrease a x y b X Y h1
  have h2 := reserve_decrease b X Y c u v h2
  have h3 := reserve_decrease c u v d U V h3
  have h4 := reserve_decrease d U V b' X' Y' h4
  omega

end Fusion196.GrowthResetTernarySupport

#print axioms Fusion196.GrowthResetTernarySupport.head6_second_full
#print axioms Fusion196.GrowthResetTernarySupport.head3_second_full
#print axioms Fusion196.GrowthResetTernarySupport.head3_six_second_full
#print axioms Fusion196.GrowthResetTernarySupport.matched9_no_link
#print axioms Fusion196.GrowthResetTernarySupport.reserve_decrease
#print axioms Fusion196.GrowthResetTernarySupport.no_four_links_full
