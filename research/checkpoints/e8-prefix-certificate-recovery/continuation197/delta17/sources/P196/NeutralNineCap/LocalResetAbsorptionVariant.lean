import P196.NeutralNineCap.LocalResetAbsorptionFamily

/-! A separate rotated-tail absorption supplement.
The original34553 source is unchanged. All generic private helper
bodies below reuse its unentered source literally. The new family has
a different fourth source coefficient. The later pair statements are
finite cap-map diagnostics, not an all-time or actual196 claim. -/
namespace NeutralNineCap.LocalResetAbsorptionVariant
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

private theorem zip_variant_blocks (n : Nat) (xs ys : List Nat) :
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

def variantSource (n : Nat) : List Nat :=
  [8,12,9,11,11] ++ repeatWord [11,1,1,11] n ++ [11,1]

def variantMiddle (n : Nat) : List Nat :=
  [17,5,0,4,4] ++ List.replicate (4*n+2) 3

def variantFinal : List Nat := [8,13,5,4,8,7]

private theorem rotated_source_identity (n : Nat) :
    variantSource n=
      [8,12,9,11] ++ repeatWord [11,11,1,1] n ++ [11,11,1] := by
  have hr:=repeatWord_rotate [11] [11,1,1] n
  change repeatWord [11,11,1,1] n ++ [11]=
    [11] ++ repeatWord [11,1,1,11] n at hr
  simpa only [variantSource,List.append_assoc,List.cons_append,List.nil_append] using
    congrArg (fun w=>[8,12,9,11] ++ w ++ [11,1]) hr.symm

private theorem variant_source_scans (n : Nat) :
    Charge.normalize (variantSource n) 0=
      ([8,2,0,2,2] ++ repeatWord [2,2,1,1] n ++ [2,2],0) ∧
    Charge.normalize (variantSource n).reverse 0=
      ([1,1] ++ repeatWord [2,2,1,1] n ++ [2,2,0,3,9],0) := by
  have hr:=normalize_repeat [11,1,1,11] [2,2,1,1] 1 n (by rfl)
  constructor
  · simp only [variantSource,List.append_assoc,normalize_append,hr,Charge.normalize]
  · simp only [variantSource,List.reverse_append,repeatWord_reverse,List.append_assoc]
    simp only [normalize_append,hr,Charge.normalize]

private theorem variant_middle_scans (n : Nat) :
    Charge.normalize (variantMiddle n) 0=
      ([7,6,0,4,4] ++ List.replicate (4*n+2) 3,0) ∧
    Charge.normalize (variantMiddle n).reverse 1=
      (4 :: List.replicate (4*n+1) 3 ++ [4,4,0,5,7],1) := by
  constructor
  · simp only [variantMiddle,normalize_append,normalize_threes,Charge.normalize]
  · rw [variantMiddle,List.reverse_append,List.reverse_replicate]
    change Charge.normalize
      (List.replicate ((4*n+1)+1) 3 ++ [4,4,0,5,17]) 1=_
    simp only [List.replicate_succ,List.cons_append,Charge.normalize,
      normalize_append,normalize_threes]

private theorem variant_flat_raw (n : Nat) :
    Charge.rawZero 6 0 (variantSource n)=variantMiddle n ++ [12] := by
  have hs:=variant_source_scans n
  simp only [Charge.rawZero,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([8,2,0,2,2] ++ repeatWord [2,2,1,1] n ++ [2,2]) ++ [6])
      (([1,1] ++ repeatWord [2,2,1,1] n ++ [2,2,0,3,9]).reverse ++ [6])=
    variantMiddle n ++ [12]
  simp only [List.reverse_append,repeatWord_reverse,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change [17,5,0,4,4] ++
      List.zipWith (fun x y=>x+y)
        (repeatWord [2,2,1,1] n ++ [2,2,6])
        (repeatWord [1,1,2,2] n ++ [1,1,6])=
    variantMiddle n ++ [12]
  rw [zip_variant_blocks]
  simp [variantMiddle,replicate_split,List.append_assoc,List.zipWith]

private theorem variant_growing_raw (n : Nat) :
    Charge.rawOne 12 1 (variantMiddle n)=
      variantFinal ++ List.replicate (4*n+2) 6 := by
  have hs:=variant_middle_scans n
  simp only [Charge.rawOne,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([7,6,0,4,4] ++ List.replicate (4*n+2) 3) ++ [2])
      (1 :: (4 :: List.replicate (4*n+1) 3 ++ [4,4,0,5,7]).reverse)=
    variantFinal ++ List.replicate (4*n+2) 6
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change variantFinal ++
      List.zipWith (fun x y=>x+y)
        (List.replicate (4*n+1) 3 ++ [2])
        (List.replicate (4*n+1) 3 ++ [4])=
    variantFinal ++ List.replicate ((4*n+1)+1) 6
  rw [zip_replicate]
  simp [replicate_split,List.append_assoc,List.zipWith]

private theorem variant_middle_trim (n : Nat) :
    Charge.trim 12 (variantMiddle n)=variantMiddle n := by
  have he : variantMiddle n=
      ([17,5,0,4,4] ++ List.replicate (4*n+1) 3) ++ [3] := by
    simp [variantMiddle,show 4*n+2=(4*n+1)+1 by omega,
      replicate_split,List.append_assoc]
  rw [he,trim_keep_last 12 3 _ (by omega)]

private theorem variant_flat_stage (n : Nat) :
    Charge.step 6 (variantSource n)=(12,variantMiddle n) := by
  have hg : (Charge.normalize (variantSource n).reverse 0).2=0 :=
    congrArg Prod.snd (variant_source_scans n).2
  calc
    Charge.step 6 (variantSource n)=
        (12,Charge.trim 12 (Charge.rawZero 6 0 (variantSource n))) := by
      simp [Charge.step,Charge.rawZero,hg]
    _=(12,variantMiddle n) := by
      rw [variant_flat_raw,trim_snoc,variant_middle_trim]

private theorem variant_growing_stage (n : Nat) :
    Charge.step 12 (variantMiddle n)=(6,variantFinal) := by
  have hg : (Charge.normalize (variantMiddle n).reverse 1).2=1 :=
    congrArg Prod.snd (variant_middle_scans n).2
  calc
    Charge.step 12 (variantMiddle n)=
        (6,Charge.trim 6 (Charge.rawOne 12 1 (variantMiddle n))) := by
      simp [Charge.step,Charge.rawOne,hg]
    _=(6,variantFinal) := by
      rw [variant_growing_raw,trim_replicate]
      rfl

/-- Complete original normalization scans for the separate family. -/
theorem exact_variant_scans (n : Nat) :
    (Charge.normalize (variantSource n) 0=
      ([8,2,0,2,2] ++ repeatWord [2,2,1,1] n ++ [2,2],0) ∧
     Charge.normalize (variantSource n).reverse 0=
      ([1,1] ++ repeatWord [2,2,1,1] n ++ [2,2,0,3,9],0)) ∧
    (Charge.normalize (variantMiddle n) 0=
      ([7,6,0,4,4] ++ List.replicate (4*n+2) 3,0) ∧
     Charge.normalize (variantMiddle n).reverse 1=
      (4 :: List.replicate (4*n+1) 3 ++ [4,4,0,5,7],1)) :=
  ⟨variant_source_scans n,variant_middle_scans n⟩

/-- The exact fourth11 variant trims one flat cell, then4*n+2 growing
cells. Its three original cap clocks are0,1,0; all n are covered. -/
theorem variant_growing_absorption (n : Nat) :
    variantSource n=
      [8,12,9,11] ++ repeatWord [11,11,1,1] n ++ [11,11,1] ∧
    Charge.step 6 (variantSource n)=(12,variantMiddle n) ∧
    Charge.step 12 (variantMiddle n)=(6,variantFinal) ∧
    (Charge.normalize (variantSource n).reverse 0).2=0 ∧
    (Charge.normalize (variantMiddle n).reverse 1).2=1 ∧
    (Charge.normalize variantFinal.reverse 0).2=0 ∧
    (variantSource n).length=4*n+7 ∧
    (variantMiddle n).length=4*n+7 ∧ variantFinal.length=6 := by
  refine ⟨rotated_source_identity n,variant_flat_stage n,variant_growing_stage n,
    ?_,?_,?_,?_,?_,rfl⟩
  · exact congrArg Prod.snd (variant_source_scans n).2
  · exact congrArg Prod.snd (variant_middle_scans n).2
  · rfl
  · simp only [variantSource,List.length_append,repeatWord_length]
    change 5+4*n+2=4*n+7
    omega
  · simp only [variantMiddle,List.length_append,List.length_replicate]
    change 5+(4*n+2)=4*n+7
    omega

/-- These finite cap-pair diagnostics do not assert an infinite clock
or a physical whole-row lift. The third displayed successor pair is
16,17 rather than the stabilized joint pair16,16. -/
theorem finite_variant_pair_diagnostics (n : Nat) :
    let U:=(Charge.step 12 (Charge.step 6 variantFinal).2).2
    let V:=(Charge.step 12 (Charge.step 6 U).2).2
    (variantSource n).getD 1 0=12 ∧ (variantSource n).getD 2 0=9 ∧
    variantFinal.getD 1 0=13 ∧ variantFinal.getD 2 0=5 ∧
    U.getD 1 0=14 ∧ U.getD 2 0=8 ∧ V.getD 1 0=16 ∧ V.getD 2 0=17 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms exact_variant_scans
#print axioms variant_growing_absorption
#print axioms finite_variant_pair_diagnostics
end NeutralNineCap.LocalResetAbsorptionVariant
