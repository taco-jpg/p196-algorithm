import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Converse to the necessary cap-map
projection: a legal sequence of exact cap equations with nonpalindromic
boundary blocks lifts, for ANY initial middle length, to an all-time
original decimal reverse-and-add orbit. No cap cycle is asserted to exist.
The arithmetic repdigit identity retains actual growth; the reversal
uses the original qualified reverse10_value, not an altered checker.
Private value_split/value_lt_pow are literal donor adapters. -/
namespace P196.OriginalMotifScalarBoundaryLift
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem value_split (e : Nat → Nat) (a b : Nat) :
    value e (a+b) = value e a + 10^a*value (fun i => e (a+i)) b := by
  induction b with
  | zero => simp [value]
  | succ b ih =>
    change value e (a+b) + e (a+b) * 10^(a+b) =
      value e a + 10^a *
        (value (fun i => e (a+i)) b + e (a+b) * 10^b)
    rw [ih,Nat.pow_add,Nat.mul_add]
    have h : e (a+b)*(10^a*10^b) =
        10^a*(e (a+b)*10^b) := by ac_rfl
    rw [h]
    omega

private theorem value_lt_pow (e : Nat → Nat) (k : Nat)
    (hd : ∀ i, i < k → e i ≤ 9) : value e k < 10^k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have h := ih (fun i hi => hd i (by omega))
    have hb := Nat.mul_le_mul_right (10^k) (hd k (by omega))
    simp only [value, Nat.pow_succ]
    omega

/-- Same padded reversal expression as the pending ScalarBoundaryDynamics
    definition, placed here to use only the qualified foundation. -/
def liftBlockReverse (S n : Nat) : Nat :=
  value (fun i => (n / 10^(S-1-i)) % 10) S

private def bd (n i : Nat) : Nat := (n / 10^i) % 10

private theorem bd_bounded (n i : Nat) : bd n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10^i) (by decide : 0 < 10)
  exact Nat.le_of_lt_succ h

private theorem bd_value (n S : Nat) (hn : n < 10^S) : value (bd n) S = n := by
  induction S generalizing n with
  | zero =>
    have hz : n = 0 := by
      simp only [Nat.pow_zero] at hn
      omega
    simp only [value, hz]
  | succ S ih =>
    have hq : n / 10 < 10^S :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by
        simpa only [Nat.pow_succ] using hn)
    have he : (fun i => bd n (i+1)) = bd (n/10) := by
      funext i
      unfold bd
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 10 (10^i)]
    rw [value_shift,he,ih (n/10) hq]
    simpa only [bd,Nat.pow_zero,Nat.div_one] using Nat.mod_add_div n 10

private theorem bd_top (n S : Nat) (hS : 0<S)
    (hl : 10^(S-1) ≤ n) (hu : n < 10^S) : 0 < bd n (S-1) := by
  have hpow : (10:Nat)^S=10*10^(S-1) := by
    calc
      (10:Nat)^S = 10^((S-1)+1) := by congr 1; omega
      _ = 10*10^(S-1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < (10:Nat)^(S-1) := Nat.pow_pos (by decide)
  have hqlo : 1 ≤ n/10^(S-1) :=
    (Nat.le_div_iff_mul_le hpos).2 (by simpa only [Nat.one_mul] using hl)
  have hqhi : n/10^(S-1)<10 :=
    (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← hpow]; exact hu)
  unfold bd
  rw [Nat.mod_eq_of_lt hqhi]
  omega

def scalarRepunit (L : Nat) : Nat := value (fun _ => 1) L

private theorem repunit_succ (L : Nat) :
    scalarRepunit (L+1)=scalarRepunit L+10^L := by
  simp only [scalarRepunit,value,Nat.one_mul]

private theorem repunit_nine (L : Nat) : 9*scalarRepunit L+1=10^L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [repunit_succ,Nat.pow_succ,Nat.mul_add]
    omega

private theorem constant_value (d L : Nat) :
    value (fun _ => d) L = d*scalarRepunit L := by
  induction L with
  | zero => simp [value,scalarRepunit]
  | succ L ih =>
    rw [repunit_succ,Nat.mul_add]
    simp only [value,ih]

def scalarPacked (S L x y d : Nat) : Nat :=
  x+10^S*(d*scalarRepunit L+10^L*y)

private def glued (a b : Nat → Nat) (S L d i : Nat) : Nat :=
  if i<S then a i else if i<S+L then d else b (i-(S+L))

private theorem glued_value (a b : Nat → Nat) (S L d : Nat) :
    value (glued a b S L d) (S+L+S) =
      value a S+10^S*(d*scalarRepunit L+10^L*value b S) := by
  have hx : value (glued a b S L d) S=value a S := by
    apply value_congr
    intro i hi
    simp only [glued,if_pos hi]
  have hm : value (fun i => glued a b S L d (S+i)) L =
      value (fun _ => d) L := by
    apply value_congr
    intro i hi
    have h0 : ¬ S+i<S := by omega
    have h1 : S+i<S+L := by omega
    simp only [glued,if_neg h0,if_pos h1]
  have hy : value (fun i => glued a b S L d (S+(L+i))) S=value b S := by
    apply value_congr
    intro i hi
    have h0 : ¬ S+(L+i)<S := by omega
    have h1 : ¬ S+(L+i)<S+L := by omega
    simp only [glued,if_neg h0,if_neg h1]
    rw [show S+(L+i)-(S+L)=i by omega]
  rw [show S+L+S=S+(L+S) by omega,
    value_split (glued a b S L d) S (L+S),
    value_split (fun i => glued a b S L d (S+i)) L S,
    hx,hm,hy,constant_value]

private theorem glued_reflection (a b : Nat → Nat) (S L d : Nat) :
    value (reflected (glued a b S L d) (S+L+S)) (S+L+S) =
      value (glued (reflected b S) (reflected a S) S L d) (S+L+S) := by
  apply value_congr
  intro i hi
  by_cases h0 : i<S
  · have h1 : ¬ S+L+S-1-i<S := by omega
    have h2 : ¬ S+L+S-1-i<S+L := by omega
    simp only [reflected,glued,if_neg h1,if_neg h2,if_pos h0]
    rw [show S+L+S-1-i-(S+L)=S-1-i by omega]
  · by_cases h3 : i<S+L
    · have h1 : ¬ S+L+S-1-i<S := by omega
      have h2 : S+L+S-1-i<S+L := by omega
      simp only [reflected,glued,if_neg h1,if_pos h2,if_neg h0,if_pos h3]
    · have h1 : S+L+S-1-i<S := by omega
      simp only [reflected,glued,if_pos h1,if_neg h0,if_neg h3]
      rw [show S+L+S-1-i=S-1-(i-(S+L)) by omega]

theorem scalar_packed_reverse (S L x y d : Nat)
    (hS : 0<S) (hx : x<10^S)
    (hyl : 10^(S-1)≤y) (hyu : y<10^S) (hd : d≤9) :
    Lychrel196.reverse10 (scalarPacked S L x y d) =
      scalarPacked S L (liftBlockReverse S y) (liftBlockReverse S x) d := by
  let e := glued (bd x) (bd y) S L d
  have he : value e (S+L+S)=scalarPacked S L x y d := by
    change value (glued (bd x) (bd y) S L d) (S+L+S)=_
    rw [glued_value,bd_value x S hx,bd_value y S hyu] <;> rfl
  have hb : ∀ i, i<S+L+S → e i≤9 := by
    intro i hi
    dsimp only [e,glued]
    split
    · exact bd_bounded _ _
    · split
      · exact hd
      · exact bd_bounded _ _
  have hl : 0<e (S+L+S-1) := by
    have h1 : ¬ S+L+S-1<S := by omega
    have h2 : ¬ S+L+S-1<S+L := by omega
    simp only [e,glued,if_neg h1,if_neg h2]
    rw [show S+L+S-1-(S+L)=S-1 by omega]
    exact bd_top y S hS hyl hyu
  rw [← he,reverse10_value e (S+L+S) hb (Or.inr hl)]
  change value (reflected (glued (bd x) (bd y) S L d) (S+L+S))
      (S+L+S)=_
  rw [glued_reflection,glued_value] <;> rfl

/-- Exact finite-boundary edge equations. The high equation for a
growth clock includes the discarded interior digit, not just floor
division. The input and output high blocks are canonically nonzero. -/
def LegalScalarBoundary (S x y d x' y' d' g : Nat) : Prop :=
  let c : Nat := if d=6 then 1 else 0
  x<10^S ∧ 10^(S-1)≤y ∧ y<10^S ∧
  x'<10^S ∧ 10^(S-1)≤y' ∧ y'<10^S ∧
  (d=3 ∨ d=6) ∧ d'=9-d ∧ g≤1 ∧
  x'+c*10^S=x+liftBlockReverse S y ∧
  (g=0 → y+liftBlockReverse S x+c=y') ∧
  (g=1 → y+liftBlockReverse S x+c=10*y'+d')

/-- All middle lengths, including zero, lift through the SAME edge. -/
theorem scalar_packed_step (S L x y d x' y' d' g : Nat)
    (hS : 0<S) (h : LegalScalarBoundary S x y d x' y' d' g) :
    Lychrel196.step (scalarPacked S L x y d) =
      scalarPacked S (L+g) x' y' d' := by
  dsimp only [LegalScalarBoundary] at h
  obtain ⟨hx,hyl,hyu,hx',hyl',hyu',hd,hd',hg,hlo,hflat,hgrow⟩ := h
  let H := (10:Nat)^S
  let Q := (10:Nat)^L
  let R := scalarRepunit L
  let c : Nat := if d=6 then 1 else 0
  let rx := liftBlockReverse S x
  let ry := liftBlockReverse S y
  have hc : d*R+d*R+c=d'*R+Q*c := by
    have hr : 9*R+1=Q := repunit_nine L
    rcases hd with h3|h6
    · have h6 : d'=6 := by omega
      simp only [c,h3,h6,show (3:Nat)≠6 by decide,if_false,
        Nat.mul_zero,Nat.add_zero]
      omega
    · have h3 : d'=3 := by omega
      simp only [c,h6,h3,if_true,Nat.mul_one]
      omega
  have hlo' : x+ry=x'+H*c := by
    change x'+c*H=x+ry at hlo
    rw [Nat.mul_comm H c]
    exact hlo.symm
  have hflat' : g=0 → y+rx+c=y' := hflat
  have hgrow' : g=1 → y+rx+c=10*y'+d' := hgrow
  rw [Lychrel196.step,scalar_packed_reverse S L x y d hS hx hyl hyu (by omega)]
  change (x+H*(d*R+Q*y))+(ry+H*(d*R+Q*rx))=_
  calc
    _ = (x+ry)+H*(d*R+d*R+Q*(y+rx)) := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = x'+H*(d*R+d*R+c+Q*(y+rx)) := by
      rw [hlo']
      simp only [Nat.mul_add]
      ac_rfl
    _ = x'+H*(d'*R+Q*(y+rx+c)) := by
      have hmid : d*R+d*R+c+Q*(y+rx) =
          d'*R+Q*(y+rx+c) := by
        rw [hc]
        simp only [Nat.mul_add]
        ac_rfl
      rw [hmid]
    _ = scalarPacked S (L+g) x' y' d' := by
      by_cases hg0 : g=0
      · rw [hflat' hg0,hg0,Nat.add_zero] <;> rfl
      · have hg1 : g=1 := by omega
        rw [hgrow' hg1,hg1]
        change x'+H*(d'*R+Q*(10*y'+d')) =
          x'+H*(d'*scalarRepunit (L+1)+10^(L+1)*y')
        rw [repunit_succ,Nat.pow_succ]
        change x'+H*(d'*R+Q*(10*y'+d')) =
          x'+H*(d'*(R+Q)+(Q*10)*y')
        simp only [Nat.mul_add,Nat.mul_assoc]
        ac_rfl

theorem scalar_packed_nonpalindrome (S L x y d : Nat)
    (hS : 0<S) (hx : x<10^S)
    (hyl : 10^(S-1)≤y) (hyu : y<10^S) (hd : d≤9)
    (hne : x≠liftBlockReverse S y) :
    ¬ Lychrel196.Palindrome (scalarPacked S L x y d) := by
  intro hp
  change Lychrel196.reverse10 (scalarPacked S L x y d)=scalarPacked S L x y d at hp
  rw [scalar_packed_reverse S L x y d hS hx hyl hyu hd] at hp
  have hry : liftBlockReverse S y<10^S := by
    unfold liftBlockReverse
    exact value_lt_pow _ S (fun i hi => bd_bounded y (S-1-i))
  have hm := congrArg (fun n : Nat => n%10^S) hp
  simp only [scalarPacked,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hry] at hm
  exact hne hm.symm

def grownMiddle (g : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => L
  | t+1 => grownMiddle g L t+g t

theorem scalar_legal_path_orbit (S L : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    ∀ t, Lychrel196.orbit (scalarPacked S L (x 0) (y 0) (d 0)) t =
      scalarPacked S (grownMiddle g L t) (x t) (y t) (d t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lychrel196.orbit,ih]
    exact scalar_packed_step S (grownMiddle g L t) _ _ _ _ _ _ _ hS (h t)

/-- A single everywhere-asymmetric legal finite-width cap path is
sufficient for a positive original Lychrel seed, not just a motif
obstruction. No claim of an actual such path is made here. -/
theorem scalar_legal_path_lychrel (S L : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (ha : ∀ t, x t≠liftBlockReverse S (y t)) :
    0<scalarPacked S L (x 0) (y 0) (d 0) ∧
      Lychrel196.IsLychrel (scalarPacked S L (x 0) (y 0) (d 0)) := by
  constructor
  · have hy : 10^(S-1)≤y 0 := (h 0).2.1
    have hp : 0<y 0 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hy
    have hq : 0<10^L*y 0 := Nat.mul_pos (Nat.pow_pos (by decide)) hp
    have hr : 0<d 0*scalarRepunit L+10^L*y 0 := by omega
    have hs : 0<10^S*(d 0*scalarRepunit L+10^L*y 0) :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0<(10:Nat))) hr
    change 0<x 0+10^S*(d 0*scalarRepunit L+10^L*y 0)
    omega
  · intro t
    rw [scalar_legal_path_orbit S L x y d g hS h t]
    have ht := h t
    dsimp only [LegalScalarBoundary] at ht
    obtain ⟨hx,hyl,hyu,_,_,_,hd,_,_,_,_,_⟩ := ht
    exact scalar_packed_nonpalindrome S (grownMiddle g L t) _ _ _
      hS hx hyl hyu (by omega) (ha t)

theorem scalar_legal_cycle_lychrel (S L p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S) (hp : 0<p)
    (h : ∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i))
    (ha : ∀ i, i<p → x i≠liftBlockReverse S (y i)) :
    ∃ n : Nat, 0<n ∧ Lychrel196.IsLychrel n := by
  let X := fun t => x (t%p)
  let Y := fun t => y (t%p)
  let D := fun t => d (t%p)
  let G := fun t => g (t%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
      (X (t+1)) (Y (t+1)) (D (t+1)) (G t) := by
    intro t
    have hh := h (t%p) (Nat.mod_lt _ hp)
    rw [Nat.mod_add_mod] at hh
    exact hh
  have hn : ∀ t, X t≠liftBlockReverse S (Y t) :=
    fun t => ha (t%p) (Nat.mod_lt _ hp)
  exact ⟨_,scalar_legal_path_lychrel S L X Y D G hS he hn⟩

#print axioms liftBlockReverse
#print axioms scalarRepunit
#print axioms scalarPacked
#print axioms scalar_packed_reverse
#print axioms LegalScalarBoundary
#print axioms scalar_packed_step
#print axioms scalar_packed_nonpalindrome
#print axioms grownMiddle
#print axioms scalar_legal_path_orbit
#print axioms scalar_legal_path_lychrel
#print axioms scalar_legal_cycle_lychrel

/-- Public view of the SAME packed digit witness already used for reversal. -/
def scalarPackedDigits (S L x y d : Nat) : Nat → Nat :=
  glued (bd x) (bd y) S L d

theorem scalar_packed_canonical (S L x y d : Nat)
    (hS : 0<S) (hx : x<10^S)
    (hyl : 10^(S-1)≤y) (hyu : y<10^S) (hd : d≤9) :
    Canonical (scalarPacked S L x y d) (scalarPackedDigits S L x y d) (S+L+S) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    simp only [scalarPackedDigits,glued]
    split
    · exact bd_bounded _ _
    · split
      · exact hd
      · exact bd_bounded _ _
  · have h1 : ¬ S+L+S-1<S := by omega
    have h2 : ¬ S+L+S-1<S+L := by omega
    simp only [scalarPackedDigits,glued,if_neg h1,if_neg h2]
    rw [show S+L+S-1-(S+L)=S-1 by omega]
    exact bd_top y S hS hyl hyu
  · unfold scalarPackedDigits
    rw [glued_value,bd_value x S hx,bd_value y S hyu] <;> rfl

/-- For a uniform middle of at least three digits, all first three folded
columns depend only on the caps and the middle digit, not middle length. -/
theorem scalar_packed_outer_column (S L L' x y d i : Nat)
    (hL : 3≤L) (hL' : 3≤L') (hi : i<3) :
    columnSum (scalarPackedDigits S L x y d) (S+L+S) i =
      columnSum (scalarPackedDigits S L' x y d) (S+L'+S) i := by
  unfold columnSum reflected scalarPackedDigits
  by_cases h : i<S
  · have h0 : ¬ S+L+S-1-i<S := by omega
    have h1 : ¬ S+L+S-1-i<S+L := by omega
    have h0' : ¬ S+L'+S-1-i<S := by omega
    have h1' : ¬ S+L'+S-1-i<S+L' := by omega
    simp only [glued,if_pos h,if_neg h0,if_neg h1,if_neg h0',if_neg h1']
    rw [show S+L+S-1-i-(S+L)=S-1-i by omega,
      show S+L'+S-1-i-(S+L')=S-1-i by omega]
  · have h0 : i<S+L := by omega
    have h0' : i<S+L' := by omega
    have h1 : ¬ S+L+S-1-i<S := by omega
    have h1' : ¬ S+L'+S-1-i<S := by omega
    have h2 : S+L+S-1-i<S+L := by omega
    have h2' : S+L'+S-1-i<S+L' := by omega
    simp only [glued,if_neg h,if_pos h0,if_pos h0',if_neg h1,if_neg h1',if_pos h2,if_pos h2']

#print axioms scalarPackedDigits
#print axioms scalar_packed_canonical
#print axioms scalar_packed_outer_column

end P196.OriginalMotifScalarBoundaryLift
