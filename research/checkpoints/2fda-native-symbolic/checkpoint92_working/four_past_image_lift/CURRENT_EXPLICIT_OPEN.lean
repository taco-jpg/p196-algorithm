import P196.CausalPastResidualFiveFourPastUnbounded

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A different canonical realization of the same folded word has an actual
positive reverse-and-add predecessor, uniformly in the repetition parameter.
The earlier 0/2 realization's no-image statement remains unchanged. This
source supplies one actual image lift and a necessary next-width branch.
It asserts neither actual196 reachability nor arbitrary backward depth.
Source-only; strict verification and independent source review are pending.
-/

namespace P196.CausalPastResidualFiveFourPastImageLift
open Agent101 DecimalDigits Lychrel196 FoldedDecimal
open Agent103.ResidualFiveResidues

private def copies (B : List Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => B ++ copies B t

private theorem copies_length (B : List Nat) (t : Nat) :
    (copies B t).length = B.length * t := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
      simp only [copies, List.length_append, ih, Nat.mul_succ]
      omega

private theorem copies_add (B : List Nat) (s t : Nat) :
    copies B (s + t) = copies B s ++ copies B t := by
  induction s with
  | zero => simp [copies]
  | succ s ih =>
      simp only [Nat.succ_add, copies, ih, List.append_assoc]

private theorem copies_right (B : List Nat) (t : Nat) :
    copies B (t + 1) = copies B t ++ B := by
  simpa only [copies, List.append_nil] using copies_add B t 1

private theorem copies_reverse (B : List Nat) (t : Nat) :
    (copies B t).reverse = copies B.reverse t := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
      rw [copies, List.reverse_append, ih, ← copies_right]

private theorem zip_comm (xs ys : List Nat) :
    List.zipWith Nat.add xs ys = List.zipWith Nat.add ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          change (x + y) :: List.zipWith Nat.add xs ys =
            (y + x) :: List.zipWith Nat.add ys xs
          rw [ih ys]
          exact congrArg (fun n : Nat => n :: List.zipWith Nat.add ys xs)
            (Nat.add_comm x y)

private theorem zip_copies (A B : List Nat) (hlen : A.length = B.length)
    (t : Nat) :
    List.zipWith Nat.add (copies A t) (copies B t) =
      copies (List.zipWith Nat.add A B) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [copies]
      rw [List.zipWith_append hlen, ih]

private theorem pair_middle (A B : List Nat) (c : Nat)
    (hlen : A.length = B.length) :
    digitPairSums (A ++ [c] ++ B.reverse) =
      List.zipWith Nat.add A B ++ [2*c] ++
        (List.zipWith Nat.add A B).reverse := by
  have hr : (A ++ [c] ++ B.reverse).reverse = B ++ [c] ++ A.reverse := by
    simp [List.reverse_append, List.append_assoc]
  unfold digitPairSums
  rw [hr]
  simp only [List.append_assoc]
  rw [List.zipWith_append hlen]
  simp only [List.cons_append, List.nil_append, List.zipWith_cons_cons]
  rw [zip_comm B.reverse A.reverse, ← List.reverse_zipWith hlen]
  simp only [Nat.two_mul] <;> rfl

private theorem bounded_append (A B : List Nat)
    (hA : digitsBounded A) (hB : digitsBounded B) :
    digitsBounded (A ++ B) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hA d) (hB d)

private theorem copies_bounded (B : List Nat) (hB : digitsBounded B)
    (t : Nat) : digitsBounded (copies B t) := by
  induction t with
  | zero =>
      intro d hd
      simp only [copies, List.not_mem_nil] at hd
  | succ t ih => exact bounded_append B (copies B t) hB ih

private theorem normalize_copies (Q D : List Nat) (e : Nat)
    (hblock : ∀ tail, Agent8.normalize (Q ++ tail) e =
      D ++ Agent8.normalize tail e)
    (t : Nat) (tail : List Nat) :
    Agent8.normalize (copies Q t ++ tail) e =
      copies D t ++ Agent8.normalize tail e := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [copies, List.append_assoc]
      rw [hblock, ih]

private theorem bounded_reverse (A : List Nat) (h : digitsBounded A) :
    digitsBounded A.reverse := by
  intro d hd
  exact h d (List.mem_reverse.mp hd)

private theorem halves_canonical (A B : List Nat) (c : Nat)
    (hA : digitsBounded A) (hB : digitsBounded B) (hc : c ≤ 9)
    (hb : 0 < B.headD 0) :
    canonicalDigits (A ++ [c] ++ B.reverse) := by
  refine ⟨bounded_append _ _ (bounded_append A [c] hA (by
    intro d hd
    have he : d=c := List.mem_singleton.mp hd
    simpa only [he] using hc)) (bounded_reverse B hB), ?_⟩
  cases B with
  | nil => simp at hb
  | cons b bs =>
      have hpos : 0 < b := hb
      have he : A ++ [c] ++ (b :: bs).reverse =
          (A ++ [c] ++ bs.reverse) ++ [b] := by
        simp only [List.reverse_cons, List.append_assoc]
      rw [he, List.getLastD_concat]
      exact hpos

private theorem bounded_four (X Y Z W : List Nat) (k : Nat)
    (hX : digitsBounded X) (hY : digitsBounded Y)
    (hZ : digitsBounded Z) (hW : digitsBounded W) :
    digitsBounded (X ++ Y ++ copies Z k ++ W) :=
  bounded_append _ _ (bounded_append _ _
    (bounded_append X Y hX hY) (copies_bounded Z hZ k)) hW

private def P : List Nat := [2,13,11,14]

private def A : List Nat := [5,9,12,3,2,4]

private def B : List Nat := [16,4,2,3,12,4]

private def C : List Nat := [6,4,12,3,2,4]

private def L0 : List Nat := [0,9,9,9]

private def R0 : List Nat := [2,4,2,5]

private def LA : List Nat := [5,9,9,3,2,4]

private def RA : List Nat := [0,0,3,0,0,0]

private def LB : List Nat := [9,4,2,3,9,4]

private def RB : List Nat := [7,0,0,0,3,0]

private def LC : List Nat := [6,4,9,3,2,4]

private def RC : List Nat := [0,0,3,0,0,0]

private def halfWord (k : Nat) : List Nat :=
  P ++ A ++ copies (B ++ C) k ++ B

private def leftDigits (k : Nat) : List Nat :=
  L0 ++ LA ++ copies (LB ++ LC) k ++ LB

private def rightDigits (k : Nat) : List Nat :=
  R0 ++ RA ++ copies (RB ++ RC) k ++ RB

private def sourceDigits (k : Nat) : List Nat :=
  leftDigits k ++ [3] ++ (rightDigits k).reverse

private theorem source_canonical (k : Nat) : canonicalDigits (sourceDigits k) := by
  apply halves_canonical
  · exact bounded_four L0 LA (LB ++ LC) LB k
      (by simp [digitsBounded, L0]) (by simp [digitsBounded, LA])
      (by simp [digitsBounded, LB, LC]) (by simp [digitsBounded, LB])
  · exact bounded_four R0 RA (RB ++ RC) RB k
      (by simp [digitsBounded, R0]) (by simp [digitsBounded, RA])
      (by simp [digitsBounded, RB, RC]) (by simp [digitsBounded, RB])
  · decide
  · change 0 < 2
    decide

private theorem source_pair_word (k : Nat) :
    digitPairSums (sourceDigits k) =
      halfWord k ++ [6] ++ (halfWord k).reverse := by
  have hlen : (leftDigits k).length = (rightDigits k).length := by
    simp only [leftDigits, rightDigits, List.length_append, copies_length,
      L0, LA, LB, LC, R0, RA, RB, RC, List.length_cons, List.length_nil]
  have hz : List.zipWith Nat.add (leftDigits k) (rightDigits k) =
      halfWord k := by
    simp only [leftDigits, rightDigits, List.append_assoc]
    rw [List.zipWith_append (by decide : L0.length=R0.length),
      List.zipWith_append (by decide : LA.length=RA.length),
      List.zipWith_append (by
        simp only [copies_length, List.length_append, LB, LC, RB, RC,
          List.length_cons, List.length_nil]),
      zip_copies (LB ++ LC) (RB ++ RC) (by decide)]
    simp only [halfWord, List.append_assoc] <;> rfl
  rw [sourceDigits, pair_middle _ _ 3 hlen, hz] <;> rfl

private def PP : List Nat := [1,6,15,16]
private def PA : List Nat := [12,9,5,11,10,11]
private def PB : List Nat := [17,11,10,11,5,12]
private def PC : List Nat := [2,12,5,11,10,11]
private def PL0 : List Nat := [0,0,6,7]
private def PR0 : List Nat := [1,6,9,9]
private def PLA : List Nat := [3,0,0,2,1,2]
private def PRA : List Nat := [9,9,5,9,9,9]
private def PLB : List Nat := [8,2,1,2,0,3]
private def PRB : List Nat := [9,9,9,9,5,9]
private def PLC : List Nat := [0,3,0,2,1,2]
private def PRC : List Nat := [2,9,5,9,9,9]
private def IL0 : List Nat := [1,6,5,7]
private def IR0 : List Nat := [1,7,6,7]
private def ILA : List Nat := [3,0,6,1,1,2]
private def IRA : List Nat := [2,9,6,2,1,2]
private def ILB : List Nat := [8,2,1,2,6,2]
private def IRB : List Nat := [8,2,1,1,6,2]
private def ILC : List Nat := [3,2,6,1,1,2]
private def IRC : List Nat := [3,2,6,2,1,2]

private def preHalf (k : Nat) : List Nat :=
  PP ++ PA ++ copies (PB ++ PC) k ++ PB
private def preLeft (k : Nat) : List Nat :=
  PL0 ++ PLA ++ copies (PLB ++ PLC) k ++ PLB
private def preRight (k : Nat) : List Nat :=
  PR0 ++ PRA ++ copies (PRB ++ PRC) k ++ PRB
private def preDigits (k : Nat) : List Nat :=
  preLeft k ++ [1] ++ (preRight k).reverse
private def imageLeft (k : Nat) : List Nat :=
  IL0 ++ ILA ++ copies (ILB ++ ILC) k ++ ILB
private def imageRight (k : Nat) : List Nat :=
  IR0 ++ IRA ++ copies (IRB ++ IRC) k ++ IRB
private def imageDigits (k : Nat) : List Nat :=
  imageLeft k ++ [3] ++ (imageRight k).reverse

private theorem pre_canonical (k : Nat) : canonicalDigits (preDigits k) := by
  apply halves_canonical
  · exact bounded_four PL0 PLA (PLB ++ PLC) PLB k
      (by simp [digitsBounded, PL0]) (by simp [digitsBounded, PLA])
      (by simp [digitsBounded, PLB, PLC]) (by simp [digitsBounded, PLB])
  · exact bounded_four PR0 PRA (PRB ++ PRC) PRB k
      (by simp [digitsBounded, PR0]) (by simp [digitsBounded, PRA])
      (by simp [digitsBounded, PRB, PRC]) (by simp [digitsBounded, PRB])
  · decide
  · change 0 < 1
    decide

private theorem pre_length (k : Nat) : (preDigits k).length = 24*k+33 := by
  simp only [preDigits, preLeft, preRight, List.length_append,
    List.length_reverse, copies_length, PL0, PLA, PLB, PLC,
    PR0, PRA, PRB, PRC, List.length_cons, List.length_nil]
  omega

private theorem image_canonical (k : Nat) : canonicalDigits (imageDigits k) := by
  apply halves_canonical
  · exact bounded_four IL0 ILA (ILB ++ ILC) ILB k
      (by simp [digitsBounded, IL0]) (by simp [digitsBounded, ILA])
      (by simp [digitsBounded, ILB, ILC]) (by simp [digitsBounded, ILB])
  · exact bounded_four IR0 IRA (IRB ++ IRC) IRB k
      (by simp [digitsBounded, IR0]) (by simp [digitsBounded, IRA])
      (by simp [digitsBounded, IRB, IRC]) (by simp [digitsBounded, IRB])
  · decide
  · change 0 < 1
    decide

private theorem image_length (k : Nat) : (imageDigits k).length = 24*k+33 := by
  simp only [imageDigits, imageLeft, imageRight, List.length_append,
    List.length_reverse, copies_length, IL0, ILA, ILB, ILC,
    IR0, IRA, IRB, IRC, List.length_cons, List.length_nil]
  omega

private theorem pre_pair_word (k : Nat) :
    digitPairSums (preDigits k) =
      preHalf k ++ [2] ++ (preHalf k).reverse := by
  have hlen : (preLeft k).length = (preRight k).length := by
    simp only [preLeft, preRight, List.length_append, copies_length,
      PL0, PLA, PLB, PLC, PR0, PRA, PRB, PRC, List.length_cons, List.length_nil]
  have hz : List.zipWith Nat.add (preLeft k) (preRight k) =
      preHalf k := by
    simp only [preLeft, preRight, List.append_assoc]
    rw [List.zipWith_append (by decide : PL0.length=PR0.length),
      List.zipWith_append (by decide : PLA.length=PRA.length),
      List.zipWith_append (by
        simp only [copies_length, List.length_append, PLB, PLC, PRB, PRC,
          List.length_cons, List.length_nil]),
      zip_copies (PLB ++ PLC) (PRB ++ PRC) (by decide)]
    simp only [preHalf, List.append_assoc] <;> rfl
  rw [preDigits, pair_middle _ _ 1 hlen, hz] <;> rfl

private theorem image_pair_word (k : Nat) :
    digitPairSums (imageDigits k) =
      halfWord k ++ [6] ++ (halfWord k).reverse := by
  have hlen : (imageLeft k).length = (imageRight k).length := by
    simp only [imageLeft, imageRight, List.length_append, copies_length,
      IL0, ILA, ILB, ILC, IR0, IRA, IRB, IRC, List.length_cons, List.length_nil]
  have hz : List.zipWith Nat.add (imageLeft k) (imageRight k) =
      halfWord k := by
    simp only [imageLeft, imageRight, List.append_assoc]
    rw [List.zipWith_append (by decide : IL0.length=IR0.length),
      List.zipWith_append (by decide : ILA.length=IRA.length),
      List.zipWith_append (by
        simp only [copies_length, List.length_append, ILB, ILC, IRB, IRC,
          List.length_cons, List.length_nil]),
      zip_copies (ILB ++ ILC) (IRB ++ IRC) (by decide)]
    simp only [halfWord, List.append_assoc] <;> rfl
  rw [imageDigits, pair_middle _ _ 3 hlen, hz] <;> rfl

private theorem normalize_pre (k : Nat) :
    Agent8.normalize (digitPairSums (preDigits k)) 0 = imageDigits k := by
  rw [pre_pair_word]
  simp only [preHalf, List.reverse_append, copies_reverse, List.append_assoc]
  change IL0 ++ ILA ++ Agent8.normalize
    (copies (PB ++ PC) k ++ PB ++ [2] ++ PB.reverse ++
      copies (PC.reverse ++ PB.reverse) k ++ PA.reverse ++ PP.reverse) 1 = _
  rw [normalize_copies (PB ++ PC) (ILB ++ ILC) 1 (by intro tail; rfl)]
  change IL0 ++ ILA ++ (copies (ILB ++ ILC) k ++
    (ILB ++ [3] ++ IRB.reverse ++
      Agent8.normalize (copies (PC.reverse ++ PB.reverse) k ++
        PA.reverse ++ PP.reverse) 1)) = _
  rw [normalize_copies (PC.reverse ++ PB.reverse) (IRC.reverse ++ IRB.reverse) 1
    (by intro tail; rfl)]
  simp only [imageDigits, imageLeft, imageRight, List.reverse_append,
    copies_reverse, List.append_assoc] <;> rfl

private theorem pre_step (k : Nat) :
    step (natValue (preDigits k)) = natValue (imageDigits k) := by
  rw [step_eq_normalized_pair_value _ (pre_canonical k), normalize_pre]

private theorem image_step_agrees (k : Nat) :
    step (natValue (imageDigits k)) = step (natValue (sourceDigits k)) := by
  rw [step_eq_normalized_pair_value _ (image_canonical k),
    step_eq_normalized_pair_value _ (source_canonical k),
    image_pair_word, source_pair_word]

/-- A genuine predecessor of an alternative digit realization of the
fourth-past coefficient profile. It is not asserted to lie on the 196 orbit. -/
def liftedWitness (u : Nat) : Nat := natValue (preDigits (11*u))

/-- A different canonical digit realization of the same full symmetric
coefficient word used by the original fourth-past family. -/
def imageWitness (u : Nat) : Nat := natValue (imageDigits (11*u))

private theorem original_witness_eq (u : Nat) :
    P196.CausalPastResidualFiveFourPastUnbounded.witness u =
      natValue (sourceDigits (11*u)) := by
  rfl

private theorem lifted_step (u : Nat) :
    step (liftedWitness u) = imageWitness u :=
  pre_step (11*u)

private theorem image_step (u : Nat) :
    step (imageWitness u) =
      step (P196.CausalPastResidualFiveFourPastUnbounded.witness u) := by
  rw [original_witness_eq]
  exact image_step_agrees (11*u)

private theorem pow_two_mod99 (k : Nat) : 10^(2*k) % 99 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega, Nat.pow_add, Nat.mul_mod, ih] <;> rfl

private theorem append_value_mod99 (X Y : List Nat)
    (hp : 10^X.length % 99 = 1) :
    natValue (X ++ Y) % 99 = (natValue X + natValue Y) % 99 := by
  rw [natValue_append, Nat.add_mod, Nat.mul_mod, hp, Nat.one_mul,
    ← Nat.add_mod]

private theorem copies_tail_mod99 (B tail : List Nat) (c a k : Nat)
    (hp : 10^B.length % 99 = 1)
    (hc : natValue B % 99 = c) (ha : natValue tail % 99 = a) :
    natValue (copies B k ++ tail) % 99 = (c*k+a) % 99 := by
  induction k with
  | zero =>
      change natValue tail % 99 = a % 99
      rw [← ha, Nat.mod_mod]
  | succ k ih =>
      rw [copies, List.append_assoc, append_value_mod99 _ _ hp,
        Nat.add_mod, hc, ih, Nat.mul_succ]
      omega

private theorem halves_value_mod99 (X Y : List Nat) (c : Nat)
    (hp : 10^X.length % 99 = 1) :
    natValue (X ++ [c] ++ Y) % 99 =
      (natValue X + c + 10*natValue Y) % 99 := by
  rw [List.append_assoc, natValue_append, List.cons_append,
    List.nil_append, natValue_cons, Nat.add_mod, Nat.mul_mod,
    hp, Nat.one_mul, ← Nat.add_mod]
  omega

private theorem pre_left_mod99 (k : Nat) :
    natValue (preLeft k) % 99 = (1+51*k) % 99 := by
  have hp : natValue (PL0 ++ PLA) % 99 = 21 := by decide
  have ht := copies_tail_mod99 (PLB ++ PLC) PLB 51 79 k
    (by decide) (by decide) (by decide)
  rw [preLeft, List.append_assoc, append_value_mod99 _ _ (by decide)]
  omega

private theorem reverse_pre_right_mod99 (k : Nat) :
    natValue (preRight k).reverse % 99 = (35+48*k) % 99 := by
  have he : (preRight k).reverse =
      PRB.reverse ++ (copies (PRC.reverse ++ PRB.reverse) k ++
        (PRA.reverse ++ PR0.reverse)) := by
    simp only [preRight, List.reverse_append, copies_reverse,
      List.append_assoc]
  have hp : natValue PRB.reverse % 99 = 59 := by decide
  have ht := copies_tail_mod99 (PRC.reverse ++ PRB.reverse)
    (PRA.reverse ++ PR0.reverse) 48 75 k (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem pre_mod99 (k : Nat) :
    natValue (preDigits k) % 99 = (55+36*k) % 99 := by
  have hl : (preLeft k).length = 12*k+16 := by
    simp only [preLeft, List.length_append, copies_length, PL0, PLA,
      PLB, PLC, List.length_cons, List.length_nil]
    omega
  have hpow : 10^(preLeft k).length % 99 = 1 := by
    rw [hl, show 12*k+16=2*(6*k+8) by omega]
    exact pow_two_mod99 _
  rw [preDigits, halves_value_mod99 _ _ _ hpow]
  have hL := pre_left_mod99 k
  have hR := reverse_pre_right_mod99 k
  omega

private theorem image_left_mod99 (k : Nat) :
    natValue (imageLeft k) % 99 = (53+36*k) % 99 := by
  have hp : natValue (IL0 ++ ILA) % 99 = 77 := by decide
  have ht := copies_tail_mod99 (ILB ++ ILC) ILB 36 75 k
    (by decide) (by decide) (by decide)
  rw [imageLeft, List.append_assoc, append_value_mod99 _ _ (by decide)]
  omega

private theorem reverse_image_right_mod99 (k : Nat) :
    natValue (imageRight k).reverse % 99 = (45+63*k) % 99 := by
  have he : (imageRight k).reverse =
      IRB.reverse ++ (copies (IRC.reverse ++ IRB.reverse) k ++
        (IRA.reverse ++ IR0.reverse)) := by
    simp only [imageRight, List.reverse_append, copies_reverse,
      List.append_assoc]
  have hp : natValue IRB.reverse % 99 = 56 := by decide
  have ht := copies_tail_mod99 (IRC.reverse ++ IRB.reverse)
    (IRA.reverse ++ IR0.reverse) 63 88 k (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem image_mod99 (k : Nat) :
    natValue (imageDigits k) % 99 = (11+72*k) % 99 := by
  have hl : (imageLeft k).length = 12*k+16 := by
    simp only [imageLeft, List.length_append, copies_length, IL0, ILA,
      ILB, ILC, List.length_cons, List.length_nil]
    omega
  have hpow : 10^(imageLeft k).length % 99 = 1 := by
    rw [hl, show 12*k+16=2*(6*k+8) by omega]
    exact pow_two_mod99 _
  rw [imageDigits, halves_value_mod99 _ _ _ hpow]
  have hL := image_left_mod99 k
  have hR := reverse_image_right_mod99 k
  omega

private theorem palindrome_reverse (ds : List Nat) (hd : canonicalDigits ds)
    (hp : Palindrome (natValue ds)) : ds.reverse = ds := by
  have hc := (canonicalDigits_iff ds).mp hd
  have hs := (palindrome_value_iff (digitFn ds) ds.length
    hc.2.1 (Or.inr hc.2.2.1)).mp hp
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hr : digitFn ds.reverse i =
      digitFn ds (ds.length-1-i) := by
    unfold digitFn
    rw [List.getElem?_reverse hj]
  calc
    ds.reverse[i] = digitFn ds.reverse i := (digitFn_getElem _ _ hi).symm
    _ = digitFn ds (ds.length-1-i) := hr
    _ = digitFn ds i := (hs i hj).symm
    _ = ds[i] := digitFn_getElem _ _ hj

private theorem pre_not_palindrome (k : Nat) :
    ¬ Palindrome (natValue (preDigits k)) := by
  intro hp
  have hr := palindrome_reverse _ (pre_canonical k) hp
  have he : (preDigits k).reverse =
      preRight k ++ [1] ++ (preLeft k).reverse := by
    simp only [preDigits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.reverse_reverse,
      List.append_assoc]
  rw [he] at hr
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hr
  change 1 = 0 at hh
  omega

private theorem image_not_palindrome (k : Nat) :
    ¬ Palindrome (natValue (imageDigits k)) := by
  intro hp
  have hr := palindrome_reverse _ (image_canonical k) hp
  have he : (imageDigits k).reverse =
      imageRight k ++ [3] ++ (imageLeft k).reverse := by
    simp only [imageDigits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.reverse_reverse,
      List.append_assoc]
  rw [he] at hr
  have hh := congrArg (fun xs : List Nat => digitFn xs 1) hr
  change 7 = 6 at hh
  omega

private theorem lifted_width (u : Nat) :
    decimalWidth (liftedWitness u) (33+264*u) := by
  have hw := canonical_decimalWidth _ _ _
    ((canonicalDigits_iff _).mp (pre_canonical (11*u)))
  have hl : (preDigits (11*u)).length = 33+264*u := by
    rw [pre_length]
    omega
  simpa only [liftedWitness, hl] using hw

private theorem image_width (u : Nat) :
    decimalWidth (imageWitness u) (33+264*u) := by
  have hw := canonical_decimalWidth _ _ _
    ((canonicalDigits_iff _).mp (image_canonical (11*u)))
  have hl : (imageDigits (11*u)).length = 33+264*u := by
    rw [image_length]
    omega
  simpa only [imageWitness, hl] using hw

/-- The alternative full-word realization has a genuine positive image
lift at every repetition parameter. The two carry computations join the
existing family's future after one step, while their initial residues
are 55 and 11 modulo99. No actual196 membership is asserted. -/
theorem actual_image_lift (u : Nat) :
    0 < liftedWitness u ∧ 0 < imageWitness u ∧
      step (liftedWitness u) = imageWitness u ∧
      step (imageWitness u) =
        step (P196.CausalPastResidualFiveFourPastUnbounded.witness u) ∧
      decimalWidth (liftedWitness u) (33+264*u) ∧
      decimalWidth (imageWitness u) (33+264*u) ∧
      liftedWitness u % 99 = 55 ∧ imageWitness u % 99 = 11 ∧
      ¬ Palindrome (liftedWitness u) ∧ ¬ Palindrome (imageWitness u) := by
  refine ⟨natValue_positive _ (pre_canonical (11*u)),
    natValue_positive _ (image_canonical (11*u)), lifted_step u, image_step u,
    lifted_width u, image_width u, ?_, ?_, pre_not_palindrome (11*u),
    image_not_palindrome (11*u)⟩
  · change natValue (preDigits (11*u)) % 99 = 55
    rw [pre_mod99]
    omega
  · change natValue (imageDigits (11*u)) % 99 = 11
    rw [image_mod99]
    omega

/-- All future iterates after the join are equal. This is a forward
identity for one uniform image lift, not arbitrary backward closure. -/
theorem future_orbit_matches (u j : Nat) :
    orbit (liftedWitness u) (j+2) =
      orbit (P196.CausalPastResidualFiveFourPastUnbounded.witness u) (j+1) := by
  induction j with
  | zero =>
      change step (step (liftedWitness u)) =
        step (P196.CausalPastResidualFiveFourPastUnbounded.witness u)
      rw [lifted_step, image_step]
  | succ j ih =>
      change step (orbit (liftedWitness u) (j+2)) =
        step (orbit (P196.CausalPastResidualFiveFourPastUnbounded.witness u) (j+1))
      exact congrArg step ih

private theorem outer_zero_one_predecessor_shorter
    (Y n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hY : Canonical Y e W) (hn : Canonical n d L)
    (h0 : e 0 = 0) (hLast : e (W-1) = 1) (heq : step n = Y) :
    W = L+1 := by
  obtain ⟨h,hw,hp⟩ := Agent105DecoderTarget9df76b.canonical_predecessor_payload
    Y n e d W L hY hn heq
  rcases hw with ⟨hW,hz⟩ | ⟨hW,_,_⟩
  · have hL : L=W := hW.symm
    subst L
    let q := columnSum d W
    have hi : 0 < W := hY.1
    have hj : W-1 < W := by omega
    have hpos : 0 < q 0 := hp.1.2.1
    have hs : q 0 = q (W-1) := by
      simpa only [Nat.sub_zero] using hp.1.2.2.2.1 0 hi
    have hlo : output q 0 = 0 := (hp.2.1 0 hi).trans h0
    have hhi : output q (W-1) = 1 := (hp.2.1 (W-1) hj).trans hLast
    have hc : carry q W = 0 := hp.2.2.trans hz
    have hc0 : carry q 0 = 0 := rfl
    have hce : carry q ((W-1)+1) = 0 := by
      simpa only [show (W-1)+1=W by omega] using hc
    have el := DecimalDigits.column_equation q 0
    have er := DecimalDigits.column_equation q (W-1)
    rw [hlo, hc0] at el
    rw [hhi, ← hs, hce] at er
    omega
  · exact hW

private theorem pre_last_digit (k : Nat) :
    digitFn (preDigits k) ((preDigits k).length-1) = 1 := by
  rw [digitFn_last]
  let tail := [6,9,9] ++ PRA ++ copies (PRB ++ PRC) k ++ PRB
  have hr : preRight k = 1 :: tail := rfl
  have he : preDigits k = (preLeft k ++ [1] ++ tail.reverse) ++ [1] := by
    simp only [preDigits, hr, List.reverse_cons, List.append_assoc]
  rw [he, List.getLastD_concat]

/-- Every further genuine predecessor must use the shorter overflow
branch. Its existence and full interior compatibility remain open. -/
theorem any_further_predecessor_has_shorter_width
    (u n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : Canonical n d L) (heq : step n = liftedWitness u) :
    L+1 = 33+264*u := by
  have hw := outer_zero_one_predecessor_shorter (liftedWitness u) n
    (digitFn (preDigits (11*u))) d (preDigits (11*u)).length L
    ((canonicalDigits_iff _).mp (pre_canonical (11*u))) hn
    (by rfl) (pre_last_digit (11*u)) heq
  rw [pre_length] at hw
  omega

#print axioms actual_image_lift
#print axioms future_orbit_matches
#print axioms any_further_predecessor_has_shorter_width

end P196.CausalPastResidualFiveFourPastImageLift
