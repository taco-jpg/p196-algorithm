import Lean

set_option warningAsError true

namespace Fusion196.GrowthResetTernarySupport

def bit (x : Int) : Prop := 0 ≤ x ∧ x ≤ 1
def digit (x : Int) : Prop := 0 ≤ x ∧ x ≤ 9
def species (x y : Int) : Prop :=
  (x=3 ∧ y=3) ∨ (x=6 ∧ y=6) ∨ (x=0 ∧ y=9) ∨ (x=9 ∧ y=0)

/-- If the growth-source raw coefficients are multiples of three,
the reflected multiplier-carry difference has zero adjacent gradient
modulo three. The bounded integer difference therefore vanishes. -/
theorem zero_gradient (r : Nat → Int) (L : Nat)
    (h0 : r 0 = 0) (hb : ∀ i, i ≤ L → -1 ≤ r i ∧ r i ≤ 1)
    (hg : ∀ i, i < L → (r i-r (i+1))%3=0) :
    ∀ i, i ≤ L → r i=0 := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have g := hg i (by omega)
    have b := hb (i+1) hi
    omega

/-- After one actual flat, the old multiplier asymmetry r and
the flat carry asymmetry s have equal bounded differences. -/
theorem equal_gradient (r s : Nat → Int) (L : Nat)
    (hr0 : r 0 = 0) (hs0 : s 0 = 0)
    (hr : ∀ i, i ≤ L → -1 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, i ≤ L → -1 ≤ s i ∧ s i ≤ 1)
    (hg : ∀ i, i < L → (2*(r i-r (i+1))+s i-s (i+1))%3=0) :
    ∀ i, i ≤ L → r i = s i := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    have a := hr (i+1) hi
    have b := hs (i+1) hi
    have g := hg i (by omega)
    omega

/-- The mirrored sum of actual multiplier digits gives the first
gradient identity. a,b are the unnormalized adjacent digit sums. -/
theorem multiplier_mod3 (a b l h L H q r r' : Int)
    (ha : a%3=0) (hb : b%3=0)
    (hq : q=a+b+l+H-10*(L+h))
    (hr : r=l-h) (hr' : r'=L-H) :
    q%3=(r-r')%3 := by omega

/-- The raw sum after a true flat gives the second gradient identity. -/
theorem flat_mod3 (q q' l h L H r r' s s' : Int)
    (hq : q%3=(r-r')%3)
    (hq' : q'=2*q+l+H-10*(L+h))
    (hs : s=l-h) (hs' : s'=L-H) :
    q'%3=(2*(r-r')+s-s')%3 := by omega

/-- A permitted head3 reset has head3/6 at the next reset, with
the two exact outer incoming bits jointly determined. -/
theorem head3_branch (c e p : Int)
    (hc : bit c) (he : bit e) (hp : p=3 ∨ p=6)
    (h : p=3+2*c+e) :
    (p=3 ∧ c=0 ∧ e=0) ∨ (p=6 ∧ c=1 ∧ e=1) := by
  unfold bit at hc he
  omega

/-- In the head6 case true multiplier symmetry sets c_M=0
since the units-column outgoing carry is zero. -/
theorem head6_branch (c p : Int) (hc : c=0)
    (hp : p=3+c) : p=3 := by omega

/-- For head6 with symmetry, the second mirrored multiplier column
has the same low outgoing and high INCOMING bit. It is not equality
of the two outgoing carries. The only physical options have raw18
or raw12; reduced matched9 is excluded by the chosen support. -/
theorem head6_second (x y h w : Int)
    (hs : species x y) (hh : bit h)
    (hl : digit (6+x-10*h)) (hu : digit (6+y+h))
    (hw : w=12+x+y-9*h) :
    (x=3 ∧ y=3 ∧ h=0 ∧ w=18) ∨
    (x=9 ∧ y=0 ∧ h=1 ∧ w=12) := by
  unfold species at hs
  unfold bit at hh
  unfold digit at hl hu
  omega

/-- Head3 to head3 fixes both outer outgoing multiplier and flat bits
to zero. At the next column the equal asymmetry differences force
the single (9,0) pair and exact raw6 -> raw12. -/
theorem head3_second (x y C H E K w z : Int)
    (hs : species x y)
    (_hC : bit C) (hH : bit H) (hE : bit E) (hK : bit K)
    (hl : digit (3+x-10*C)) (hu : digit (3+y+H))
    (hw : w=6+x+y+H-10*C)
    (hlf : digit (w-10*E)) (huf : digit (w+K))
    (eq : C-H=E-K)
    (hz : z=2*w+K-10*E) :
    x=9 ∧ y=0 ∧ C=1 ∧ H=1 ∧ E=0 ∧ K=0 ∧ w=6 ∧ z=12 := by
  unfold species at hs
  unfold bit at _hC hH hE hK
  unfold digit at hl hu hlf huf
  rcases hs with hh | hh | hh | hh
  · obtain ⟨hx,hy⟩ := hh
    omega
  · obtain ⟨hx,hy⟩ := hh
    omega
  · obtain ⟨hx,hy⟩ := hh
    omega
  · obtain ⟨hx,hy⟩ := hh
    have hc : C=1 := by omega
    have wr : 5≤w ∧ w≤6 := by omega
    have he : E=0 := by omega
    have hh : H=1 := by omega
    have hk : K=0 := by omega
    have hw' : w=6 := by omega
    have hz' : z=12 := by omega
    exact ⟨hx,hy,hc,hh,he,hk,hw',hz'⟩

/-- An input with head3 and second pair (3,3) cannot have
top multiplication carry1, regardless of the remaining tape. -/
theorem matched3_no_high (c h : Int)
    (hc : bit c) (hh : bit h) (hd : digit (6+h-10*c)) : c=0 := by
  unfold bit at hc hh
  unfold digit at hd
  omega

/-- Strict-high q=12 or18 necessarily has both outgoing carries1,
so its reset pair is matched3 or matched9 respectively. -/
theorem strict_high_reduce (q a b l h x y : Int)
    (hq : q=12 ∨ q=18) (ha : bit a) (hb : bit b)
    (hl : bit l) (hh : bit h)
    (hd : digit (q+l-10*a)) (he : digit (q+h-10*b))
    (hx : x=q-9*b) (hy : y=q-9*a) :
    a=1 ∧ b=1 ∧ x=q-9 ∧ y=q-9 := by
  unfold bit at ha hb hl hh
  unfold digit at hd he
  omega

/-- Necessary head/second-pair relation of the restricted actual
growth-reset transfer. The third branch is deliberately only a
necessary condition for head3 to head6, not claimed sufficient. -/
def Edge (a x y b X Y : Int) : Prop :=
  (a=6 ∧ b=3 ∧ X=3 ∧ Y=3) ∨
  (a=3 ∧ b=3 ∧ x=9 ∧ y=0 ∧ X=3 ∧ Y=3) ∨
  (a=3 ∧ b=6 ∧ (x≠3 ∨ y≠3))

/-- No chain of three successive supported growth-epoch links can
exist. A 3→6 step may be followed by 6→3, but its target then dies. -/
theorem no_three_links (a x y b X Y c u v d U V : Int)
    (h1 : Edge a x y b X Y) (h2 : Edge b X Y c u v)
    (h3 : Edge c u v d U V) : False := by
  unfold Edge at h1 h2 h3
  omega

end Fusion196.GrowthResetTernarySupport

#print axioms Fusion196.GrowthResetTernarySupport.zero_gradient
#print axioms Fusion196.GrowthResetTernarySupport.equal_gradient
#print axioms Fusion196.GrowthResetTernarySupport.multiplier_mod3
#print axioms Fusion196.GrowthResetTernarySupport.flat_mod3
#print axioms Fusion196.GrowthResetTernarySupport.head3_branch
#print axioms Fusion196.GrowthResetTernarySupport.head6_branch
#print axioms Fusion196.GrowthResetTernarySupport.head6_second
#print axioms Fusion196.GrowthResetTernarySupport.head3_second
#print axioms Fusion196.GrowthResetTernarySupport.matched3_no_high
#print axioms Fusion196.GrowthResetTernarySupport.strict_high_reduce
#print axioms Fusion196.GrowthResetTernarySupport.no_three_links
