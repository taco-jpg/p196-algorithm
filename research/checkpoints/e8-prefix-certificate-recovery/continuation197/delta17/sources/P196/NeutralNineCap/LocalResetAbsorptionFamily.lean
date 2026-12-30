import P196.Core.OuterCharge

/-! A parameter-uniform finite absorption family for the original cap map.
The original global-clock projections are 0,1,0. The growing step absorbs
an arbitrarily long terminal block which is itself the preceding flat
image. No indefinite alternating trajectory or actual196 entry is claimed. -/
namespace NeutralNineCap.LocalResetAbsorptionFamily
open P196.Agent3
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def repeatWord (w : List Nat) : Nat→List Nat
  | 0 => []
  | n+1 => w ++ repeatWord w n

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

private theorem zip_four_blocks (n : Nat) (xs ys : List Nat) :
    List.zipWith (fun x y=>x+y)
      (repeatWord [1,2,2,1] n ++ xs)
      (repeatWord [2,1,1,2] n ++ ys)=
      List.replicate (4*n) 3 ++ List.zipWith (fun x y=>x+y) xs ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 3::3::3::3::
        List.zipWith (fun x y=>x+y)
          (repeatWord [1,2,2,1] n ++ xs) (repeatWord [2,1,1,2] n ++ ys)=
      List.replicate (4*(n+1)) 3 ++ List.zipWith (fun x y=>x+y) xs ys
    rw [ih,show 4*(n+1)=4+4*n by omega,replicate_split]
    rfl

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

def sourceCap (n : Nat) : List Nat :=
  [8,12,9,0] ++ repeatWord [11,11,1,1] n ++ [11,11,1]

def middleCap (n : Nat) : List Nat :=
  [17,4,9,2] ++ List.replicate (4*n+3) 3

def finalCap : List Nat := [8,12,13,11,5]

private theorem source_scans (n : Nat) :
    Charge.normalize (sourceCap n) 0=
      ([8,2,0,1] ++ repeatWord [1,2,2,1] n ++ [1,2,2],0) ∧
    Charge.normalize (sourceCap n).reverse 0=
      ([1,1,2] ++ repeatWord [2,1,1,2] n ++ [1,9,2,9],0) := by
  have hl:=normalize_repeat [11,11,1,1] [1,2,2,1] 0 n (by rfl)
  have hr:=normalize_repeat [1,1,11,11] [2,1,1,2] 1 n (by rfl)
  constructor
  · simp only [sourceCap,List.append_assoc,normalize_append,hl,Charge.normalize]
  · simp only [sourceCap,List.reverse_append,repeatWord_reverse,List.append_assoc]
    simp only [normalize_append,hr,Charge.normalize]

private theorem middle_scans (n : Nat) :
    Charge.normalize (middleCap n) 0=
      ([7,5,9,2] ++ List.replicate (4*n+3) 3,0) ∧
    Charge.normalize (middleCap n).reverse 1=
      (4 :: List.replicate (4*n+2) 3 ++ [2,9,4,7],1) := by
  constructor
  · simp only [middleCap,normalize_append,normalize_threes,Charge.normalize]
  · rw [middleCap,List.reverse_append,List.reverse_replicate]
    change Charge.normalize
      (List.replicate ((4*n+2)+1) 3 ++ [2,9,4,17]) 1=_
    simp only [List.replicate_succ,List.cons_append,Charge.normalize,
      normalize_append,normalize_threes]

private theorem flat_raw (n : Nat) :
    Charge.rawZero 6 0 (sourceCap n)=middleCap n ++ [12] := by
  have hs:=source_scans n
  simp only [Charge.rawZero,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([8,2,0,1] ++ repeatWord [1,2,2,1] n ++ [1,2,2]) ++ [6])
      (([1,1,2] ++ repeatWord [2,1,1,2] n ++ [1,9,2,9]).reverse ++ [6])=
    middleCap n ++ [12]
  simp only [List.reverse_append,repeatWord_reverse,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change [17,4,9,2] ++
      List.zipWith (fun x y=>x+y)
        (repeatWord [1,2,2,1] n ++ [1,2,2,6])
        (repeatWord [2,1,1,2] n ++ [2,1,1,6])=
    middleCap n ++ [12]
  rw [zip_four_blocks]
  simp [middleCap,replicate_split,List.append_assoc,List.zipWith]

private theorem growing_raw (n : Nat) :
    Charge.rawOne 12 1 (middleCap n)=
      finalCap ++ List.replicate (4*n+3) 6 := by
  have hs:=middle_scans n
  simp only [Charge.rawOne,hs.1,hs.2]
  change List.zipWith (fun x y=>x+y)
      (([7,5,9,2] ++ List.replicate (4*n+3) 3) ++ [2])
      (1 :: (4 :: List.replicate (4*n+2) 3 ++ [2,9,4,7]).reverse)=
    finalCap ++ List.replicate (4*n+3) 6
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  change finalCap ++
      List.zipWith (fun x y=>x+y)
        (List.replicate (4*n+2) 3 ++ [2])
        (List.replicate (4*n+2) 3 ++ [4])=
    finalCap ++ List.replicate ((4*n+2)+1) 6
  rw [zip_replicate]
  simp [replicate_split,List.append_assoc,List.zipWith]

private theorem middle_trim (n : Nat) :
    Charge.trim 12 (middleCap n)=middleCap n := by
  have he : middleCap n=
      ([17,4,9,2] ++ List.replicate (4*n+2) 3) ++ [3] := by
    simp [middleCap,show 4*n+3=(4*n+2)+1 by omega,
      replicate_split,List.append_assoc]
  rw [he,trim_keep_last 12 3 _ (by omega)]

private theorem flat_stage (n : Nat) :
    Charge.step 6 (sourceCap n)=(12,middleCap n) := by
  have hg : (Charge.normalize (sourceCap n).reverse 0).2=0 :=
    congrArg Prod.snd (source_scans n).2
  calc
    Charge.step 6 (sourceCap n)=
        (12,Charge.trim 12 (Charge.rawZero 6 0 (sourceCap n))) := by
      simp [Charge.step,Charge.rawZero,hg]
    _=(12,middleCap n) := by
      rw [flat_raw,trim_snoc,middle_trim]

private theorem growing_stage (n : Nat) :
    Charge.step 12 (middleCap n)=(6,finalCap) := by
  have hg : (Charge.normalize (middleCap n).reverse 1).2=1 :=
    congrArg Prod.snd (middle_scans n).2
  calc
    Charge.step 12 (middleCap n)=
        (6,Charge.trim 6 (Charge.rawOne 12 1 (middleCap n))) := by
      simp [Charge.step,Charge.rawOne,hg]
    _=(6,finalCap) := by
      rw [growing_raw,trim_replicate]
      rfl

private theorem repeatWord_length (w : List Nat) (n : Nat) :
    (repeatWord w n).length=w.length*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [repeatWord,ih,Nat.mul_succ,Nat.add_comm]

/-- The four complete original scans are available for a separate
physical-row lift. Their exits give the actual clocks once that lift
uses the local resetting-band identification. -/
theorem exact_family_scans (n : Nat) :
    (Charge.normalize (sourceCap n) 0=
      ([8,2,0,1] ++ repeatWord [1,2,2,1] n ++ [1,2,2],0) ∧
     Charge.normalize (sourceCap n).reverse 0=
      ([1,1,2] ++ repeatWord [2,1,1,2] n ++ [1,9,2,9],0)) ∧
    (Charge.normalize (middleCap n) 0=
      ([7,5,9,2] ++ List.replicate (4*n+3) 3,0) ∧
     Charge.normalize (middleCap n).reverse 1=
      (4 :: List.replicate (4*n+2) 3 ++ [2,9,4,7],1)) :=
  ⟨source_scans n,middle_scans n⟩

/-- The source cap and its flat image have the same length. The raw
flat image has one extra cell, so it trims one cell. The raw growing
image has length4*n+8 and trims4*n+3 cells to the fixed five-cell cap.
This is a finite010 family, not an indefinitely alternating example. -/
theorem arbitrary_growing_absorption (n : Nat) :
    Charge.step 6 (sourceCap n)=(12,middleCap n) ∧
    Charge.step 12 (middleCap n)=(6,finalCap) ∧
    (Charge.normalize (sourceCap n).reverse 0).2=0 ∧
    (Charge.normalize (middleCap n).reverse 1).2=1 ∧
    (Charge.normalize finalCap.reverse 0).2=0 ∧
    (sourceCap n).length=4*n+7 ∧
    (middleCap n).length=4*n+7 ∧ finalCap.length=5 := by
  refine ⟨flat_stage n,growing_stage n,?_,?_,?_,?_,?_,rfl⟩
  · exact congrArg Prod.snd (source_scans n).2
  · exact congrArg Prod.snd (middle_scans n).2
  · rfl
  · simp only [sourceCap,List.length_append,repeatWord_length]
    change 4+4*n+3=4*n+7
    omega
  · simp only [middleCap,List.length_append,List.length_replicate]
    change 4+(4*n+3)=4*n+7
    omega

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

/-- Literal coefficient bounds and positive leading coefficients for
the separate original symmetric-row construction. -/
theorem family_bounds (n : Nat) :
    (∀ x,x∈sourceCap n→x≤18) ∧
    (∀ x,x∈middleCap n→x≤18) ∧
    (∀ x,x∈finalCap→x≤18) ∧
    (sourceCap n).headD 0=8 ∧
    (middleCap n).headD 0=17 ∧ finalCap.headD 0=8 := by
  have hb:=repeatWord_bounded [11,11,1,1] n (by
    intro x hx
    simp at hx
    omega)
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · intro x hx
    by_cases hmem : x∈repeatWord [11,11,1,1] n
    · exact hb x hmem
    · simp [sourceCap,hmem] at hx
      omega
  · intro x hx
    by_cases he : x=3
    · omega
    · simp [middleCap,List.mem_replicate,he] at hx
      omega
  · intro x hx
    simp [finalCap] at hx
    omega

#print axioms exact_family_scans
#print axioms arbitrary_growing_absorption
#print axioms family_bounds
end NeutralNineCap.LocalResetAbsorptionFamily
