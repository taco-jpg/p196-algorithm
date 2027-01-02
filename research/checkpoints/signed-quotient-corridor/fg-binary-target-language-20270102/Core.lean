import Lean
set_option warningAsError true

/- Independent strict Lean 4.19 repair of local FG decoder and three-bit branching bound.
   Original mathematical statements unchanged; physical word assembly and divisibility remain in README.
   This is only the local arithmetic core, not an original physical-word adapter or an all-time proof. -/
namespace FGBinaryTargetLanguage

def edge (u v a b x m : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ a=0 ∧ b=0 ∧ x=0 ∧ m=0) ∨
  (u=0 ∧ v=0 ∧ a=0 ∧ b=1 ∧ x=5 ∧ m=1) ∨
  (u=0 ∧ v=1 ∧ a=1 ∧ b=0 ∧ x=10 ∧ m=0) ∨
  (u=0 ∧ v=1 ∧ a=1 ∧ b=1 ∧ x=15 ∧ m=1) ∨
  (u=1 ∧ v=1 ∧ a=1 ∧ b=1 ∧ x=9 ∧ m=0) ∨
  (u=1 ∧ v=1 ∧ a=1 ∧ b=0 ∧ x=15 ∧ m=1) ∨
  (u=1 ∧ v=0 ∧ a=0 ∧ b=0 ∧ x=5 ∧ m=1)

set_option maxHeartbeats 2000000 in
theorem decoder_iff (u v a b x m : Nat)
    (hu:u≤1) (hv:v≤1) (ha:a≤1) (hb:b≤1)
    (hx:x≤18) (hm:m≤1) :
    ((x+u)/10=a ∧ (x+b)/10=v ∧
      (x+u)%10+(x+b)%10=11*m) ↔ edge u v a b x m := by
  have hform :
      ((x+u)/10=a ∧ (x+b)/10=v ∧
        (x+u)%10+(x+b)%10=11*m) ↔
      (10*a≤x+u ∧ x+u<10*(a+1) ∧
        10*v≤x+b ∧ x+b<10*(v+1) ∧
        2*x+u+b=11*m+10*a+10*v) := by
    have hm1 := Nat.mod_add_div (x+u) 10
    have hm2 := Nat.mod_add_div (x+b) 10
    have hlt1 := Nat.mod_lt (x+u) (by decide : 0<10)
    have hlt2 := Nat.mod_lt (x+b) (by decide : 0<10)
    constructor
    · rintro ⟨h1,h2,h3⟩
      rw [h1] at hm1
      rw [h2] at hm2
      omega
    · rintro ⟨h1,h2,h3,h4,h5⟩
      have hA : (x+u)/10=a := by omega
      have hV : (x+b)/10=v := by omega
      rw [hA] at hm1
      rw [hV] at hm2
      exact ⟨hA,hV,by omega⟩
  rw [hform]
  clear hform
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩
    by_cases hLow : x≤8
    · have hA : a=0 := by omega
      have hV : v=0 := by omega
      by_cases hM : m=0
      · have hU : u=0 := by omega
        have hB : b=0 := by omega
        have hX : x=0 := by omega
        exact Or.inl ⟨hU,hV,hA,hB,hX,hM⟩
      · have hM' : m=1 := by omega
        have hX : x=5 := by omega
        by_cases hU : u=0
        · have hB : b=1 := by omega
          exact Or.inr (Or.inl ⟨hU,hV,hA,hB,hX,hM'⟩)
        · have hU' : u=1 := by omega
          have hB : b=0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hU',hV,hA,hB,hX,hM'⟩)))))
    · by_cases hMid : x=9
      · have hU : u=1 := by omega
        have hV : v=1 := by omega
        have hA : a=1 := by omega
        have hB : b=1 := by omega
        have hM : m=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hV,hA,hB,hMid,hM⟩))))
      · have hA : a=1 := by omega
        have hV : v=1 := by omega
        by_cases hM : m=0
        · have hU : u=0 := by omega
          have hB : b=0 := by omega
          have hX : x=10 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨hU,hV,hA,hB,hX,hM⟩))
        · have hM' : m=1 := by omega
          have hX : x=15 := by omega
          by_cases hU : u=0
          · have hB : b=1 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU,hV,hA,hB,hX,hM'⟩)))
          · have hU' : u=1 := by omega
            have hB : b=0 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hU',hV,hA,hB,hX,hM'⟩)))))
  · intro h
    unfold edge at h
    rcases h with h|h|h|h|h|h|h <;>
      rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> decide

theorem center_iff (u v x : Nat) (hu:u≤1) (hv:v≤1)
    (_hx:x≤18) (he:x%2=0) :
    ((x+u)/10=v ∧ (x+u)%10=0) ↔
      (u=0 ∧ v=0 ∧ x=0) ∨ (u=0 ∧ v=1 ∧ x=10) := by
  omega

theorem parity_transport (u v a b x m : Nat)
    (h:edge u v a b x m) :
    (a+b)%2=(u+v+m)%2 := by
  unfold edge at h
  omega

structure Counts where
  s00 : Nat
  s01 : Nat
  s11 : Nat
  s10 : Nat

def transfer (x : Counts) : Counts :=
  ⟨x.s00+x.s01,x.s10+x.s11,x.s11+x.s10,x.s00⟩

theorem three_bit_bound (x : Counts) (B : Nat)
    (h0:x.s00≤B) (h1:x.s01≤B) (h2:x.s11≤B) (h3:x.s10≤B) :
    let y := transfer (transfer (transfer x))
    y.s00≤7*B ∧ y.s01≤7*B ∧ y.s11≤7*B ∧ y.s10≤7*B := by
  simp only [transfer]
  omega

theorem direct_prefix_100_impossible
    (a b c d e f x y z : Nat)
    (h1:edge 0 0 a b x 1)
    (h2:edge a b c d y 0)
    (h3:edge c d e f z 0) : False := by
  unfold edge at *
  omega

#print axioms FGBinaryTargetLanguage.decoder_iff
#print axioms FGBinaryTargetLanguage.center_iff
#print axioms FGBinaryTargetLanguage.parity_transport
#print axioms FGBinaryTargetLanguage.three_bit_bound
#print axioms FGBinaryTargetLanguage.direct_prefix_100_impossible
end FGBinaryTargetLanguage
