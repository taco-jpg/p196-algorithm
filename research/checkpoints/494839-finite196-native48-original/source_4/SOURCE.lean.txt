
import P196.OriginalMotifScalarBoundaryReturnBudget
import P196.OriginalMotifScalarBoundaryModEleven

/-! SOURCE_ONLY_UNCOMPILED. Original mod9 clock plus exact width
budget excludes a six-clock legal cap return at every cap width.
No palindrome, ancestry, or finite search premise. -/
namespace P196.OriginalMotifScalarBoundarySixClock
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryModEleven
open P196.OriginalMotifScalarBoundaryReturnBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem pow10_mod9 (k : Nat) : (10:Nat)^k%9=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih] <;> decide

private theorem pow2_six_multiple_mod9 (k : Nat) :
    (2:Nat)^(6*k)%9=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih] <;> decide

private theorem orbit_mod9 (n t : Nat) :
    Lychrel196.orbit n t%9=(2^t*n)%9 := by
  induction t with
  | zero => simp [Lychrel196.orbit]
  | succ t ih =>
    rw [Lychrel196.orbit,Lychrel196.step_mod9,
      Nat.mul_mod 2 (Lychrel196.orbit n t) 9,ih,
      Nat.pow_succ,Nat.mul_comm (2^t) 2,Nat.mul_assoc]
    exact (Nat.mul_mod 2 (2^t*n) 9).symm

/-- Adding G copies of the same middle digit changes the actual
packed residue by precisely d*G. Uses the existing exact difference. -/
theorem packed_middle_growth_mod9 (S L G x y d : Nat) :
    scalarPacked S (L+G) x y d%9 =
      (scalarPacked S L x y d+d*G)%9 := by
  induction G with
  | zero => simp
  | succ G ih =>
    have h := congrArg (fun n : Nat => n%9)
      (packed_middle_difference S (L+G) x y d)
    have hfactor : (10^(S+(L+G))*(9*y+d))%9=d%9 := by
      rw [Nat.mul_mod,pow10_mod9]
      omega
    change scalarPacked S (L+G+1) x y d%9 =
      (scalarPacked S (L+G) x y d+10^(S+(L+G))*(9*y+d))%9 at h
    rw [Nat.add_mod,hfactor,ih] at h
    rw [Nat.add_succ]
    calc
      _ = ((scalarPacked S L x y d+d*G)%9+d%9)%9 := h
      _ = (scalarPacked S L x y d+d*(G+1))%9 := by
        rw [Nat.mul_succ,←Nat.add_assoc,
          Nat.add_mod (scalarPacked S L x y d+d*G) d 9]

/-- All positive six-divisible legal return periods have total
middle gain divisible by three. The finite-cap return, exact original
step and true middle growth are retained. -/
theorem scalar_legal_six_multiple_gain_mod3
    (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S) (hp : 0<p) (hp6 : p%6=0)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0) :
    (grownMiddle g 3 p-3)%3=0 := by
  let M := grownMiddle g 3 p
  let G := M-3
  let n := scalarPacked S 3 (x 0) (y 0) (d 0)
  have hb := scalar_legal_return_width_budget S p x y d g hS h hx hy hd
  change 2*G≤p ∧ p≤4*G ∧ (p=2*G → p%8=0) at hb
  have hM : M=3+G := by dsimp [G]; omega
  have hret : Lychrel196.orbit n p=scalarPacked S (3+G) (x 0) (y 0) (d 0) := by
    change Lychrel196.orbit (scalarPacked S 3 (x 0) (y 0) (d 0)) p=_
    rw [scalar_legal_path_orbit S 3 x y d g hS h p,hx,hy,hd]
    change scalarPacked S M (x 0) (y 0) (d 0)=_
    rw [hM]
  have hpow : (2:Nat)^p%9=1 := by
    rw [show p=6*(p/6) by omega]
    exact pow2_six_multiple_mod9 (p/6)
  have hm := orbit_mod9 n p
  rw [hret,packed_middle_growth_mod9,Nat.mul_mod (2^p) n 9,hpow] at hm
  simp only [Nat.one_mul,Nat.mod_mod] at hm
  change (n+d 0*G)%9=n%9 at hm
  have h0 := h 0
  dsimp only [LegalScalarBoundary] at h0
  obtain ⟨_,_,_,_,_,_,hd0,_,_,_,_,_⟩ := h0
  change G%3=0
  rcases hd0 with h3|h6
  · rw [h3] at hm
    omega
  · rw [h6] at hm
    omega

/-- Six is universally excluded; twelve and eighteen force gains
three and six respectively. No bound on the cap width is used. -/
theorem scalar_legal_six_multiple_short_budget
    (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0) :
    p≠6 ∧ (p=12 → grownMiddle g 3 p=6) ∧
      (p=18 → grownMiddle g 3 p=9) := by
  have hb := scalar_legal_return_width_budget S p x y d g hS h hx hy hd
  dsimp only at hb
  obtain ⟨hlo,hhi,hsat⟩ := hb
  refine ⟨?_,?_,?_⟩
  · intro hp
    have hm := scalar_legal_six_multiple_gain_mod3 S p x y d g
      hS (by omega) (by omega) h hx hy hd
    have hs := (scalar_legal_short_return_budget S p x y d g
      hS h hx hy hd).2.2 hp
    omega
  · intro hp
    have hm := scalar_legal_six_multiple_gain_mod3 S p x y d g
      hS (by omega) (by omega) h hx hy hd
    by_cases hs : p=2*(grownMiddle g 3 p-3)
    · have h8 := hsat hs
      omega
    · omega
  · intro hp
    have hm := scalar_legal_six_multiple_gain_mod3 S p x y d g
      hS (by omega) (by omega) h hx hy hd
    by_cases hs : p=2*(grownMiddle g 3 p-3)
    · have h8 := hsat hs
      omega
    · omega

#print axioms packed_middle_growth_mod9
#print axioms scalar_legal_six_multiple_gain_mod3
#print axioms scalar_legal_six_multiple_short_budget
end P196.OriginalMotifScalarBoundarySixClock
