import P196.OriginalMotifScalarBoundaryLift

/-!
Forward direction for the exact scalar boundary interface.
One true original step with a positive uniform middle determines the complete
low-carry and high-discard equations. Canonical cap bounds, the middle digit
flip and actual binary width growth remain explicit hypotheses.
Reuse the public padded reversal theorem; no converse lift or cycle is
reproved. Private value/repunit adapters are literal from the same Lift.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarBoundaryForward
open DecimalDigits
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem value_lt_pow (e : Nat → Nat) (k : Nat)
    (hd : ∀ i, i < k → e i ≤ 9) : value e k < 10^k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have h := ih (fun i hi => hd i (by omega))
    have hb := Nat.mul_le_mul_right (10^k) (hd k (by omega))
    simp only [value, Nat.pow_succ]
    omega

private theorem repunit_succ (L : Nat) :
    scalarRepunit (L+1)=scalarRepunit L+10^L := by
  simp only [scalarRepunit,value,Nat.one_mul]

private theorem repunit_nine (L : Nat) : 9*scalarRepunit L+1=10^L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [repunit_succ,Nat.pow_succ,Nat.mul_add]
    omega

private theorem block_reverse_lt (S n : Nat) :
    liftBlockReverse S n < 10^S := by
  unfold liftBlockReverse
  apply value_lt_pow
  intro i hi
  have hm := Nat.mod_lt (n / 10^(S-1-i)) (by decide : 0 < 10)
  omega

/-- A true original packed step with at least one middle digit supplies
the exact legal cap edge, including its discarded digit on a growth. -/
theorem scalar_packed_step_legal
    (S L x y d x' y' d' g : Nat)
    (hS : 0 < S) (hL : 0 < L)
    (hx : x < 10^S) (hyl : 10^(S-1) ≤ y) (hyu : y < 10^S)
    (hx' : x' < 10^S) (hyl' : 10^(S-1) ≤ y') (hyu' : y' < 10^S)
    (hd : d = 3 ∨ d = 6) (hd' : d' = 9-d) (hg : g ≤ 1)
    (hstep : Lychrel196.step (scalarPacked S L x y d) =
      scalarPacked S (L+g) x' y' d') :
    LegalScalarBoundary S x y d x' y' d' g := by
  let H : Nat := 10^S
  let Q : Nat := 10^L
  let R := scalarRepunit L
  let c : Nat := if d=6 then 1 else 0
  let rx := liftBlockReverse S x
  let ry := liftBlockReverse S y
  let A := x+ry
  let z := if g=0 then y' else 10*y'+d'
  have hc : d*R+d*R+c=d'*R+Q*c := by
    have hr : 9*R+1=Q := repunit_nine L
    rcases hd with h3 | h6
    · have h6' : d'=6 := by omega
      simp only [c,h3,h6',show (3:Nat)≠6 by decide,if_false,
        Nat.mul_zero,Nat.add_zero]
      omega
    · have h3' : d'=3 := by omega
      simp only [c,h6,h3',if_true,Nat.mul_one]
      omega
  have htarget : scalarPacked S (L+g) x' y' d' =
      x'+H*(d'*R+Q*z) := by
    by_cases h0 : g=0
    · subst g
      rfl
    · have h1 : g=1 := by omega
      subst g
      change x'+H*(d'*scalarRepunit (L+1)+10^(L+1)*y') =
        x'+H*(d'*R+Q*(10*y'+d'))
      rw [repunit_succ,Nat.pow_succ]
      change x'+H*(d'*(R+Q)+(Q*10)*y') =
        x'+H*(d'*R+Q*(10*y'+d'))
      simp only [Nat.mul_add]
      ac_rfl
  have hrev := scalar_packed_reverse S L x y d hS hx hyl hyu (by omega)
  rw [Lychrel196.step,hrev] at hstep
  have hstep' :
      A+H*(d*R+d*R+Q*(y+rx)) = x'+H*(d'*R+Q*z) := by
    calc
      _ = scalarPacked S L x y d+
          scalarPacked S L ry rx d := by
        change (x+ry)+H*(d*R+d*R+Q*(y+rx)) =
          (x+H*(d*R+Q*y))+(ry+H*(d*R+Q*rx))
        simp only [Nat.mul_add]
        ac_rfl
      _ = scalarPacked S (L+g) x' y' d' := hstep
      _ = _ := htarget
  have balance :
      A+(H*Q)*(y+rx+c) = (x'+H*c)+(H*Q)*z := by
    have hh :
        (A+(H*Q)*(y+rx+c))+H*(d'*R) =
        ((x'+H*c)+(H*Q)*z)+H*(d'*R) := by
      calc
        _ = A+H*(d'*R+Q*c+Q*(y+rx)) := by
          simp only [Nat.mul_add]
          ac_rfl
        _ = A+H*(d*R+d*R+c+Q*(y+rx)) := by rw [← hc]
        _ = (A+H*(d*R+d*R+Q*(y+rx)))+H*c := by
          simp only [Nat.mul_add]
          ac_rfl
        _ = (x'+H*(d'*R+Q*z))+H*c := by rw [hstep']
        _ = _ := by
          simp only [Nat.mul_add]
          ac_rfl
    exact Nat.add_right_cancel hh
  have hHp : 0 < H := Nat.pow_pos (by decide)
  have hQp : 0 < Q := Nat.pow_pos (by decide)
  have hQ2 : 2 ≤ Q := by
    change 2 ≤ 10^L
    have hp : 0 < (10:Nat)^(L-1) := Nat.pow_pos (by decide)
    have hpred : L = (L-1)+1 := by omega
    rw [hpred,Nat.pow_succ]
    omega
  have hry : ry < H := block_reverse_lt S y
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    split <;> omega
  have hcm : H*c ≤ H := by
    have hm := Nat.mul_le_mul_left H hc1
    simpa only [Nat.mul_one] using hm
  have hMQ : H*2 ≤ H*Q := Nat.mul_le_mul_left H hQ2
  have hA : A < H*Q := by
    change x+ry < H*Q
    change x < H at hx
    omega
  have hB : x'+H*c < H*Q := by
    change x' < H at hx'
    omega
  have hlo := congrArg (fun v : Nat => v%(H*Q)) balance
  simp only [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hB] at hlo
  have hmulti : (H*Q)*(y+rx+c)=(H*Q)*z := by
    have hb := balance
    rw [hlo] at hb
    exact Nat.add_left_cancel hb
  have hhi : y+rx+c=z :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hHp hQp) hmulti
  dsimp only [LegalScalarBoundary]
  refine ⟨hx,hyl,hyu,hx',hyl',hyu',hd,hd',hg,?_,?_,?_⟩
  · change x'+c*H=A
    simpa only [Nat.mul_comm] using hlo.symm
  · intro h0
    simpa only [z,h0,if_true] using hhi
  · intro h1
    have h0 : ¬ g=0 := by omega
    simpa only [z,if_neg h0] using hhi

/-- For a positive middle, exact original arithmetic and the complete
legal boundary predicate are equivalent under their displayed bounds. -/
theorem scalar_packed_step_iff_legal
    (S L x y d x' y' d' g : Nat)
    (hS : 0 < S) (hL : 0 < L)
    (hx : x < 10^S) (hyl : 10^(S-1) ≤ y) (hyu : y < 10^S)
    (hx' : x' < 10^S) (hyl' : 10^(S-1) ≤ y') (hyu' : y' < 10^S)
    (hd : d = 3 ∨ d = 6) (hd' : d' = 9-d) (hg : g ≤ 1) :
    (Lychrel196.step (scalarPacked S L x y d) =
      scalarPacked S (L+g) x' y' d') ↔
    LegalScalarBoundary S x y d x' y' d' g := by
  constructor
  · exact scalar_packed_step_legal S L x y d x' y' d' g
      hS hL hx hyl hyu hx' hyl' hyu' hd hd' hg
  · exact scalar_packed_step S L x y d x' y' d' g hS

end P196.OriginalMotifScalarBoundaryForward

#print axioms P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_legal
#print axioms P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_iff_legal
