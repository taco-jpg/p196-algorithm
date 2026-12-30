import P196.NeutralNineCap.LocalResetAbsorptionFamily

/-! A separate charge-compatible absorption supplement.
The original34553 and fourth11 supplement remain unchanged. This family
has fourth coefficient14 and original alternating charge-22, hence zero
modulo11. Its finite original cap-pair sequence agrees with one complete
stabilized joint cycle. Neither charge compatibility nor that finite
agreement proves an all-time trajectory or an actual196 entry. -/
namespace NeutralNineCap.LocalResetZeroChargeAbsorption
open P196.Agent3
open NeutralNineCap.LocalResetAbsorptionFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem repeatWord_snoc (w : List Nat) (n : Nat) :
    repeatWord w (n+1)=repeatWord w n ++ w := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    change w ++ repeatWord w (n+1)=(w ++ repeatWord w n) ++ w
    rw [ih,List.append_assoc]


private theorem repeatWord_reverse (w : List Nat) (n : Nat) :
    (repeatWord w n).reverse=repeatWord w.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w ++ repeatWord w n).reverse=w.reverse ++ repeatWord w.reverse n
    rw [List.reverse_append,ih]
    exact (repeatWord_snoc w.reverse n).symm


private theorem normalize_append (xs ys : List Nat) (e : Nat) :
    Charge.normalize (xs ++ ys) e=
      let l:=Charge.normalize xs e
      let r:=Charge.normalize ys l.2
      (l.1 ++ r.1,r.2) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,Charge.normalize,ih]


private theorem normalize_repeat (w d : List Nat) (e n : Nat)
    (h : Charge.normalize w e=(d,e)) :
    Charge.normalize (repeatWord w n) e=(repeatWord d n,e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeatWord,normalize_append,h,ih]


private theorem normalize_threes (n : Nat) :
    Charge.normalize (List.replicate n 3) 0=(List.replicate n 3,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,Charge.normalize] using
      congrArg (fun p : List Nat×Nat=>(3::p.1,p.2)) ih


private theorem zip_replicate (a b n : Nat) (xs ys : List Nat) :
    List.zipWith (fun x y=>x+y)
      (List.replicate n a ++ xs) (List.replicate n b ++ ys)=
      List.replicate n (a+b) ++ List.zipWith (fun x y=>x+y) xs ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append,List.zipWith_cons_cons] using
      congrArg (List.cons (a+b)) ih


private theorem replicate_split (a n m : Nat) :
    List.replicate (n+m) a=List.replicate n a ++ List.replicate m a :=
  List.replicate_append_replicate.symm


private theorem trim_snoc (c : Nat) (xs : List Nat) :
    Charge.trim c (xs ++ [c])=Charge.trim c xs := by
  simp [Charge.trim,List.reverse_append,List.dropWhile_cons]


private theorem trim_keep_last (c d : Nat) (xs : List Nat) (hne : d≠c) :
    Charge.trim c (xs ++ [d])=xs ++ [d] := by
  simp [Charge.trim,List.reverse_append,List.dropWhile_cons,hne]


private theorem trim_replicate (c : Nat) (xs : List Nat) (n : Nat) :
    Charge.trim c (xs ++ List.replicate n c)=Charge.trim c xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    have hsplit : xs ++ List.replicate (n+1) c=
        (xs ++ [c]) ++ List.replicate n c := by
      simp only [List.replicate_succ,List.append_assoc,List.singleton_append]
    rw [hsplit,ih,trim_snoc]


private theorem repeatWord_length (w : List Nat) (n : Nat) :
    (repeatWord w n).length=w.length*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [repeatWord,ih,Nat.mul_succ,Nat.add_comm]


private theorem repeatWord_rotate (x y : List Nat) (n : Nat) :
    repeatWord (x ++ y) n ++ x=x ++ repeatWord (y ++ x) n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    simp only [repeatWord,List.append_assoc,ih]

private theorem zip_zero_blocks (n : Nat) (xs ys : List Nat) :
    List.zipWith (fun x y=>x+y)
      (repeatWord [2,2,1,1] n ++ xs)
      (repeatWord [1,1,2,2] n ++ ys)=
      List.replicate (4*n) 3 ++ List.zipWith (fun x y=>x+y) xs ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 3::3::3::3::
        List.zipWith (fun x y=>x+y)
          (repeatWord [2,2,1,1] n ++ xs) (repeatWord [1,1,2,2] n ++ ys)=
      List.replicate (4*(n+1)) 3 ++ List.zipWith (fun x y=>x+y) xs ys
    rw [ih,show 4*(n+1)=4+4*n by omega,replicate_split]
    rfl

def zeroSource (n : Nat) : List Nat :=
  [8,12,9,14,11] ++ repeatWord [11,1,1,11] n ++ [11,1]

def zeroMiddle (n : Nat) : List Nat :=
  [17,5,0,10,4] ++ List.replicate (4*n+2) 3

def zeroFinal : List Nat := [8,13,5,1,5,7]

private theorem rotated_source_identity (n : Nat) :
    zeroSource n=
      [8,12,9,14] ++ repeatWord [11,11,1,1] n ++ [11,11,1] := by
  have hr:=repeatWord_rotate [11] [11,1,1] n
  change repeatWord [11,11,1,1] n ++ [11]=
    [11] ++ repeatWord [11,1,1,11] n at hr
  simpa only [zeroSource,List.append_assoc,List.cons_append,List.nil_append] using
    congrArg (fun w=>[8,12,9,14] ++ w ++ [11,1]) hr.symm

private theorem zero_source_scans (n : Nat) :
    Charge.normalize (zeroSource n) 0=
      ([8,2,0,5,2] ++ repeatWord [2,2,1,1] n ++ [2,2],0) ∧
    Charge.normalize (zeroSource n).reverse 0=
      ([1,1] ++ repeatWord [2,2,1,1] n ++ [2,5,0,3,9],0) := by
  have hr:=normalize_repeat [11,1,1,11] [2,2,1,1] 1 n (by rfl)
  constructor
  · simp only [zeroSource,List.append_assoc,normalize_append,hr,Charge.normalize]
  · simp only [zeroSource,List.reverse_append,repeatWord_reverse,List.append_assoc]
    simp only [normalize_append,hr,Charge.normalize]

private theorem zero_middle_scans (n : Nat) :
    Charge.normalize (zeroMiddle n) 0=
      ([7,6,0,0,5] ++ List.replicate (4*n+2) 3,0) ∧
    Charge.normalize (zeroMiddle n).reverse 1=
      (4 :: List.replicate (4*n+1) 3 ++ [4,0,1,5,7],1) := by
  constructor
  · simp only [zeroMiddle,normalize_append,normalize_threes,Charge.normalize]
  · rw [zeroMiddle,List.reverse_append,List.reverse_replicate]
    change Charge.normalize
      (List.replicate ((4*n+1)+1) 3 ++ [4,10,0,5,17]) 1=_
    simp only [List.replicate_succ,List.cons_append,Charge.normalize,
      normalize_append,normalize_threes]

private theorem zero_flat_raw (n : Nat) :
    Charge.rawZero 6 0 (zeroSource n)=zeroMiddle n ++ [12] := by
  have hs:=zero_source_scans n
  simp only [Charge.rawZero,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([8,2,0,5,2] ++ repeatWord [2,2,1,1] n ++ [2,2]) ++ [6])
      (([1,1] ++ repeatWord [2,2,1,1] n ++ [2,5,0,3,9]).reverse ++ [6])=
    zeroMiddle n ++ [12]
  simp only [List.reverse_append,repeatWord_reverse,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change [17,5,0,10,4] ++
      List.zipWith (fun x y=>x+y)
        (repeatWord [2,2,1,1] n ++ [2,2,6])
        (repeatWord [1,1,2,2] n ++ [1,1,6])=
    zeroMiddle n ++ [12]
  rw [zip_zero_blocks]
  simp [zeroMiddle,replicate_split,List.append_assoc,List.zipWith]

private theorem zero_growing_raw (n : Nat) :
    Charge.rawOne 12 1 (zeroMiddle n)=
      zeroFinal ++ List.replicate (4*n+2) 6 := by
  have hs:=zero_middle_scans n
  simp only [Charge.rawOne,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([7,6,0,0,5] ++ List.replicate (4*n+2) 3) ++ [2])
      (1 :: (4 :: List.replicate (4*n+1) 3 ++ [4,0,1,5,7]).reverse)=
    zeroFinal ++ List.replicate (4*n+2) 6
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change zeroFinal ++
      List.zipWith (fun x y=>x+y)
        (List.replicate (4*n+1) 3 ++ [2])
        (List.replicate (4*n+1) 3 ++ [4])=
    zeroFinal ++ List.replicate ((4*n+1)+1) 6
  rw [zip_replicate]
  simp [replicate_split,List.append_assoc,List.zipWith]

private theorem zero_middle_trim (n : Nat) :
    Charge.trim 12 (zeroMiddle n)=zeroMiddle n := by
  have he : zeroMiddle n=
      ([17,5,0,10,4] ++ List.replicate (4*n+1) 3) ++ [3] := by
    simp [zeroMiddle,show 4*n+2=(4*n+1)+1 by omega,
      replicate_split,List.append_assoc]
  rw [he,trim_keep_last 12 3 _ (by omega)]

private theorem zero_flat_stage (n : Nat) :
    Charge.step 6 (zeroSource n)=(12,zeroMiddle n) := by
  have hg : (Charge.normalize (zeroSource n).reverse 0).2=0 :=
    congrArg Prod.snd (zero_source_scans n).2
  calc
    Charge.step 6 (zeroSource n)=
        (12,Charge.trim 12 (Charge.rawZero 6 0 (zeroSource n))) := by
      simp [Charge.step,Charge.rawZero,hg]
    _=(12,zeroMiddle n) := by
      rw [zero_flat_raw,trim_snoc,zero_middle_trim]

private theorem zero_growing_stage (n : Nat) :
    Charge.step 12 (zeroMiddle n)=(6,zeroFinal) := by
  have hg : (Charge.normalize (zeroMiddle n).reverse 1).2=1 :=
    congrArg Prod.snd (zero_middle_scans n).2
  calc
    Charge.step 12 (zeroMiddle n)=
        (6,Charge.trim 6 (Charge.rawOne 12 1 (zeroMiddle n))) := by
      simp [Charge.step,Charge.rawOne,hg]
    _=(6,zeroFinal) := by
      rw [zero_growing_raw,trim_replicate]
      rfl

/-- Complete original normalization scans for the separate family. -/
theorem exact_zero_scans (n : Nat) :
    (Charge.normalize (zeroSource n) 0=
      ([8,2,0,5,2] ++ repeatWord [2,2,1,1] n ++ [2,2],0) ∧
     Charge.normalize (zeroSource n).reverse 0=
      ([1,1] ++ repeatWord [2,2,1,1] n ++ [2,5,0,3,9],0)) ∧
    (Charge.normalize (zeroMiddle n) 0=
      ([7,6,0,0,5] ++ List.replicate (4*n+2) 3,0) ∧
     Charge.normalize (zeroMiddle n).reverse 1=
      (4 :: List.replicate (4*n+1) 3 ++ [4,0,1,5,7],1)) :=
  ⟨zero_source_scans n,zero_middle_scans n⟩

/-- The exact fourth14 family trims one flat cell, then4*n+2 growing
cells. Its three original cap clocks are0,1,0; all n are covered. -/
theorem zero_growing_absorption (n : Nat) :
    zeroSource n=
      [8,12,9,14] ++ repeatWord [11,11,1,1] n ++ [11,11,1] ∧
    Charge.step 6 (zeroSource n)=(12,zeroMiddle n) ∧
    Charge.step 12 (zeroMiddle n)=(6,zeroFinal) ∧
    (Charge.normalize (zeroSource n).reverse 0).2=0 ∧
    (Charge.normalize (zeroMiddle n).reverse 1).2=1 ∧
    (Charge.normalize zeroFinal.reverse 0).2=0 ∧
    (zeroSource n).length=4*n+7 ∧
    (zeroMiddle n).length=4*n+7 ∧ zeroFinal.length=6 := by
  refine ⟨rotated_source_identity n,zero_flat_stage n,zero_growing_stage n,
    ?_,?_,?_,?_,?_,rfl⟩
  · exact congrArg Prod.snd (zero_source_scans n).2
  · exact congrArg Prod.snd (zero_middle_scans n).2
  · rfl
  · simp only [zeroSource,List.length_append,repeatWord_length]
    change 5+4*n+2=4*n+7
    omega
  · simp only [zeroMiddle,List.length_append,List.length_replicate]
    change 5+(4*n+2)=4*n+7
    omega

/-- Finite original cap-map projections. The five displayed even cap
pairs form one complete stabilized joint cycle. The eight literal
clock values below, together with the first two original scans, give
ten alternating cap clocks; no further persistence is asserted. -/
theorem finite_zero_pair_diagnostics (n : Nat) :
    let U:=(Charge.step 12 (Charge.step 6 zeroFinal).2).2
    let V:=(Charge.step 12 (Charge.step 6 U).2).2
    let W:=(Charge.step 12 (Charge.step 6 V).2).2
    ((zeroSource n).getD 1 0,(zeroSource n).getD 2 0)=(12,9) ∧
    (zeroFinal.getD 1 0,zeroFinal.getD 2 0)=(13,5) ∧
    (U.getD 1 0,U.getD 2 0)=(14,8) ∧
    (V.getD 1 0,V.getD 2 0)=(16,16) ∧
    (W.getD 1 0,W.getD 2 0)=(12,9) ∧
    U=[8,14,8,4,3,6,8] ∧ V=[8,16,16,16,14,9,10,10] ∧
    W=[8,12,9,10,6,1,2,3,5,7] ∧
    (Charge.normalize zeroFinal.reverse 0).2=0 ∧
    (Charge.normalize (Charge.step 6 zeroFinal).2.reverse 1).2=1 ∧
    (Charge.normalize U.reverse 0).2=0 ∧
    (Charge.normalize (Charge.step 6 U).2.reverse 1).2=1 ∧
    (Charge.normalize V.reverse 0).2=0 ∧
    (Charge.normalize (Charge.step 6 V).2.reverse 1).2=1 ∧
    (Charge.normalize W.reverse 0).2=0 ∧
    (Charge.normalize (Charge.step 6 W).2.reverse 1).2=1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem repeatWord_zero_alt_sign (w : List Nat) (n : Nat)
    (ha : Charge.alt w=0) (hs : Charge.sign w=1) :
    Charge.alt (repeatWord w n)=0 ∧ Charge.sign (repeatWord w n)=1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [repeatWord,Charge.alt_append,Charge.sign_append,ha,hs,ih.1,ih.2] <;>
      exact ⟨rfl,rfl⟩

private theorem replicate_even_alt_sign (c n : Nat) :
    Charge.alt (List.replicate (2*n) c)=0 ∧
      Charge.sign (List.replicate (2*n) c)=1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega]
    constructor
    · simp only [List.replicate_succ,Charge.alt,ih.1] <;> omega
    · simp only [List.replicate_succ,Charge.sign,ih.2] <;> rfl

/-- The exact source charge is-22, so it satisfies the original zero
modulo11 invariant. Both displayed successor charges are exactly zero. -/
theorem zero_charge_data (n : Nat) :
    Charge.charge 6 (zeroSource n)=(-22 : Int) ∧
    Charge.charge 6 (zeroSource n)%11=0 ∧
    Charge.charge 12 (zeroMiddle n)=0 ∧ Charge.charge 6 zeroFinal=0 := by
  have hr:=repeatWord_zero_alt_sign [11,1,1,11] n (by rfl) (by rfl)
  have he :
      Charge.alt (List.replicate (4*n+2) 3)=0 ∧
        Charge.sign (List.replicate (4*n+2) 3)=1 := by
    simpa only [show 2*(2*n+1)=4*n+2 by omega] using
      replicate_even_alt_sign 3 (2*n+1)
  have hsource : Charge.charge 6 (zeroSource n)=(-22 : Int) := by
    simp only [zeroSource,Charge.charge,Charge.alt_append,Charge.sign_append,hr.1,hr.2] <;> rfl
  refine ⟨hsource,?_,?_,rfl⟩
  · rw [hsource] <;> rfl
  · simp only [zeroMiddle,Charge.charge,Charge.alt_append,Charge.sign_append,he.1,he.2] <;> rfl

private theorem repeatWord_bounded (w : List Nat) (n : Nat)
    (hw : ∀ x,x∈w→x≤18) : ∀ x,x∈repeatWord w n→x≤18 := by
  induction n with
  | zero =>
    intro x hx
    simp [repeatWord] at hx
  | succ n ih =>
    intro x hx
    change x∈w ++ repeatWord w n at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hw x hx
    · exact ih x hx

/-- All coefficients retain the original bound and the actual cap heads
are8,17,8. No physical entry is inferred from these list facts. -/
theorem zero_family_bounds (n : Nat) :
    (∀ x,x∈zeroSource n→x≤18) ∧
    (∀ x,x∈zeroMiddle n→x≤18) ∧
    (∀ x,x∈zeroFinal→x≤18) ∧
    (zeroSource n).headD 0=8 ∧
    (zeroMiddle n).headD 0=17 ∧ zeroFinal.headD 0=8 := by
  have hb:=repeatWord_bounded [11,1,1,11] n (by
    intro x hx
    simp at hx
    omega)
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · intro x hx
    by_cases hmem : x∈repeatWord [11,1,1,11] n
    · exact hb x hmem
    · simp [zeroSource,hmem] at hx
      omega
  · intro x hx
    by_cases he : x=3
    · omega
    · simp [zeroMiddle,List.mem_replicate,he] at hx
      omega
  · intro x hx
    simp [zeroFinal] at hx
    omega

#print axioms exact_zero_scans
#print axioms zero_growing_absorption
#print axioms finite_zero_pair_diagnostics
#print axioms zero_charge_data
#print axioms zero_family_bounds
end NeutralNineCap.LocalResetZeroChargeAbsorption
