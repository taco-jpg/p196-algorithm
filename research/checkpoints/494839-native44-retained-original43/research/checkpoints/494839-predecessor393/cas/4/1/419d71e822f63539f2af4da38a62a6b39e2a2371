import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SixthPort (y a c d z v x : Nat) : Prop :=
  (((y=11 ∧ a=0) ∨ (y=15 ∧ a=1)) ∧ z=3 ∧ c=1 ∧ v=7 ∧ x=16) ∨
  (((y=11 ∧ a=1) ∨ (y=16 ∧ a=0)) ∧ z=4 ∧
    v=8+c ∧ x=17+c ∧ (c=1 → d=0))

theorem coordinate61 (y a : Nat) :
    ((step 61 [7,6,8,16,9,y] a).take 6).getD 5 0=
      (y+1)%10+(y+a)%10 := by
  rfl

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,0,t] b).take 6).getD 5 0=
      t%10+(t+b)/10 := by
  change t%10+(0+(t+b)/10)%10=t%10+(t+b)/10
  have hq : (t+b)/10≤1 := by omega
  omega

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,4,z] c).take 6).getD 5 0=
      z%10+(z+c)%10 := by
  rfl

theorem coordinate64 (v d : Nat) (hd : (v+d)/10=0) :
    ((step 64 [15,9,3,5,9,v] d).take 5).getD 4 0=v+9 := by
  change v%10+(9+(v+d)/10)%10=v+9
  rw [hd]
  omega

theorem coordinate60 (s k : Nat) :
    ((step 60 [11,14,10,7,18,9,s] k).take 6).getD 5 0=
      (s+1)%10+(9+(s+k)/10)%10 := by
  rfl

private theorem source_three (y t a b : Nat)
    (hy : y≤18) (ht : t≤18) (ha : a≤1) (hb : b≤1)
    (first : (y+a)/10=1)
    (image : t=(y+1)%10+(y+a)%10)
    (third : t%10+(t+b)/10=3) :
    (y=11 ∧ a=0) ∨ (y=15 ∧ a=1) := by
  have quotient : (t+b)/10≤1 := by omega
  have quotientCases : (t+b)/10=0 ∨ (t+b)/10=1 := by omega
  have tc : t=3 ∨ t=12 := by
    rcases quotientCases with zero | one
    · left
      rw [zero] at third
      have small : t<10 := by omega
      rw [Nat.mod_eq_of_lt small] at third
      omega
    · right
      rw [one] at third
      by_cases small : t<10
      · rw [Nat.mod_eq_of_lt small] at third
        omega
      · have remainder : t%10=t-10 := by omega
        rw [remainder] at third
        omega
  rcases tc with h | h <;> omega

private theorem source_four (y t a b : Nat)
    (hy : y≤18) (ht : t≤18) (ha : a≤1) (hb : b≤1)
    (first : (y+a)/10=1)
    (image : t=(y+1)%10+(y+a)%10)
    (third : t%10+(t+b)/10=4) :
    (y=11 ∧ a=1) ∨ (y=16 ∧ a=0) := by
  have quotient : (t+b)/10≤1 := by omega
  have quotientCases : (t+b)/10=0 ∨ (t+b)/10=1 := by omega
  have tc : t=4 ∨ t=13 := by
    rcases quotientCases with zero | one
    · left
      rw [zero] at third
      have small : t<10 := by omega
      rw [Nat.mod_eq_of_lt small] at third
      omega
    · right
      rw [one] at third
      by_cases small : t<10
      · rw [Nat.mod_eq_of_lt small] at third
        omega
      · have remainder : t%10=t-10 := by omega
        rw [remainder] at third
        omega
  rcases tc with h | h <;> omega

theorem sixth_certificate (y t z v x : Fin 19) (a b c d : Fin 2)
    (first : (y.val+a.val)/10=1)
    (image62 : t.val=(y.val+1)%10+(y.val+a.val)%10)
    (image63 : z.val=t.val%10+(t.val+b.val)/10)
    (image64 : v.val=z.val%10+(z.val+c.val)%10)
    (image65 : x.val=v.val+9)
    (zero63 : (z.val+c.val)/10=0)
    (zero64 : (v.val+d.val)/10=0)
    (cover65 : x.val∈[16,17,18]) :
    SixthPort y a c d z v x := by
  have hy := y.isLt
  have ht := t.isLt
  have hzBound := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have vc : v.val=7 ∨ v.val=8 ∨ v.val=9 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cover65
    omega
  have linear : v.val=2*z.val+c.val := by omega
  have zc : (z.val=3 ∧ c.val=1) ∨ z.val=4 := by omega
  rcases zc with ⟨hz,hcOne⟩ | hz
  · have source := source_three y t a b
      (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ t.isLt)
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
      first image62 (image63.symm.trans hz)
    exact Or.inl ⟨source,hz,hcOne,by omega,by omega⟩
  · have source := source_four y t a b
      (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ t.isLt)
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
      first image62 (image63.symm.trans hz)
    exact Or.inr ⟨source,hz,by omega,by omega,by intro one; omega⟩

theorem source_values (y a c d z v x : Nat) (h : SixthPort y a c d z v x) :
    y∈[11,15,16] := by
  unfold SixthPort at h
  rcases h with ⟨source,_,_,_,_⟩ | ⟨source,_,_,_,_⟩
  all_goals rcases source with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

theorem middle_cut (y t : Fin 19) (a b : Fin 2)
    (image : t.val=(y.val+1)%10+(y.val+a.val)%10) :
    (y.val=11 → (t.val+b.val)/10=0) ∧
      (y.val=15 ∨ y.val=16 → (t.val+b.val)/10=1) := by
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro hy
    rw [hy] at image
    omega
  · intro hy
    rcases hy with hy | hy <;> rw [hy] at image <;> omega

#print axioms sixth_certificate
#print axioms source_values
#print axioms middle_cut
end W20ScalarT240.Terminal56SixSixteenTwelveTenSixth
