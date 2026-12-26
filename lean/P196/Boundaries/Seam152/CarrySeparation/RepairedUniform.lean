import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry
import P196.Boundaries.Seam152.CarrySeparation.RenewalPrefixBarrier
namespace N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N152CarrySeparation NeutralRunInverse LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- One arbitrary constant block between two fixed complete words. -/
def pad (P : List Nat) (a n : Nat) (S : List Nat) : List Nat :=
  P ++ (List.replicate n a ++ S)

theorem digits_rep (a c n : Nat) (h : (a+c)/10=c) :
    digits (List.replicate n a) c = List.replicate n ((a+c)%10) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,digits,h,ih]

theorem exit_rep (a c n : Nat) (h : (a+c)/10=c) :
    exitCarry (List.replicate n a) c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,exitCarry,h,ih]

theorem digits_pad (P S : List Nat) (a c n : Nat)
    (h : (a+exitCarry P c)/10=exitCarry P c) :
    digits (pad P a n S) c = digits P c ++
      (List.replicate n ((a+exitCarry P c)%10) ++ digits S (exitCarry P c)) := by
  unfold pad
  rw [digits_append,digits_append,digits_rep a _ n h,exit_rep a _ n h]

theorem exit_pad (P S : List Nat) (a c n : Nat)
    (h : (a+exitCarry P c)/10=exitCarry P c) :
    exitCarry (pad P a n S) c = exitCarry S (exitCarry P c) := by
  unfold pad
  rw [exit_append,exit_append,exit_rep a _ n h]

theorem pad_reverse (P S : List Nat) (a n : Nat) :
    (pad P a n S).reverse=pad S.reverse a n P.reverse := by
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc]

theorem rep_slide (a n : Nat) (S : List Nat) :
    List.replicate n a ++ (a::S) = a::(List.replicate n a ++ S) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem zip_pad (P R S T : List Nat) (a b n : Nat) (h : P.length=R.length) :
    List.zipWith (·+·) (pad P a n S) (pad R b n T) =
      pad (List.zipWith (·+·) P R) (a+b) n (List.zipWith (·+·) S T) := by
  unfold pad
  rw [List.zipWith_append h,List.zipWith_append (by simp),List.zipWith_replicate']

theorem bounded_pad (P S : List Nat) (a n : Nat)
    (hp : bounded P) (hs : bounded S) (ha : a≤18) : bounded (pad P a n S) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hp x hx
  · rcases List.mem_append.mp hx with hx|hx
    · exact (List.mem_replicate.mp hx).2 ▸ ha
    · exact hs x hx

def W7 (n : Nat) : List Nat := pad [8,11,10,6,10,7,9,6,15,9,9,9,9] 9 (2*n) [9,9,9,9,7,15,10,5,7,15,9,7,11,7,4,1,2,3,9,10,4,5]
def W8 (n : Nat) : List Nat := pad [3,1,14,0,15,18,13,10,9,9,9,9] 9 (2*n) [9,9,9,9,16,11,1,11,15,10,9,16,2,15,8,2,4,7,9,0,9,10,10]
def W9 (n : Nat) : List Nat := pad [11,4,6,5,6,15,13,5,1,0,0,0,0] 0 (2*n) [0,0,0,7,9,3,3,8,7,1,7,9,8,14,10,6,11,16,9,10,0,2]
def W10 (n : Nat) : List Nat := pad [3,9,12,10,13,11,7,11,2,0,0,0,0] 0 (2*n) [0,0,0,14,18,6,6,16,14,2,14,18,17,9,1,14,3,14,0,1,1,4]
def W11 (n : Nat) : List Nat := pad [9,13,2,4,5,6,9,9,4,2,0,0,0,0] 0 (2*n) [0,0,5,14,15,12,13,12,7,7,14,17,7,11,6,8,8,5,1,2,5]
def W12 (n : Nat) : List Nat := pad [0,7,5,8,10,12,18,18,8,4,0,0,0,0] 0 (2*n) [0,0,11,9,12,6,8,5,15,15,9,15,16,2,13,16,16,10,2,4,10]
def W13 (n : Nat) : List Nat := pad [2,7,12,13,9,4,12,18,17,12,4,0,0,0,0] 0 (2*n) [0,2,2,3,9,14,13,11,12,6,6,13,9,6,11,14,8,3,6,5]
def W14 (n : Nat) : List Nat := pad [4,15,5,7,9,10,5,18,16,5,9,0,0,0,0] 0 (2*n) [0,4,4,7,9,9,8,4,5,13,13,6,9,14,3,9,17,6,12,10]
def W15 (n : Nat) : List Nat := pad [11,10,11,12,17,0,6,14,16,12,14,9,0,0,0,0] 0 (2*n) [4,8,11,16,18,17,12,9,9,8,10,16,4,8,13,7,14,9,4]
def W16 (n : Nat) : List Nat := pad [2,4,6,15,1,13,9,14,6,9,9,1,0,0,0] 0 (2*n) [8,17,3,14,18,16,5,9,9,18,1,13,9,17,6,16,8,9,9,10]

theorem low7 (n : Nat) : digits (W7 n) 0 = pad [8,1,1,7,0,8,9,6,5,0,0,0,0] 0 (2*n) [0,0,0,0,8,5,1,6,7,5,0,8,1,8,4,1,2,3,9,0,5,5] := by
  unfold W7
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit7 (n : Nat) : exitCarry (W7 n) 0 = 0 := by
  unfold W7
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high7 (n : Nat) : (digits (W7 n).reverse 0).reverse = pad [9,2,0,7,0,7,9,7,5,9,9,9,9] 9 (2*n) [9,9,9,9,8,6,0,5,8,5,9,8,1,7,4,1,2,4,0,0,4,5] := by
  unfold W7
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit7 (n : Nat) : exitCarry (W7 n).reverse 0 = 0 := by
  unfold W7
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window7 (n : Nat) : frameWindow f7 (W7 n) =
    [17] ++ W8 n ++ [] := by
  unfold frameWindow window
  simp only [f7]
  change List.zipWith (·+·) (digits (W7 n) 0 ++ _) (_ ++ ((digits (W7 n).reverse 0).reverse ++ _)) = _
  rw [low7,high7,lowExit7,highExit7]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([8,1,1,7,0,8,9,6,5,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,0,8,5,1,6,7,5,0,8,1,8,4,1,2,3,9,0,5,5,5]))
    ([9,2,0,7,0,7,9,7,5,9,9,9,9] ++ (List.replicate (2*n) 9 ++ [9,9,9,9,8,6,0,5,8,5,9,8,1,7,4,1,2,4,0,0,4,5,5])) = _
  change List.zipWith (·+·) (pad [8,1,1,7,0,8,9,6,5,0,0,0,0] 0 (2*n) [0,0,0,0,8,5,1,6,7,5,0,8,1,8,4,1,2,3,9,0,5,5,5])
    (pad [9,2,0,7,0,7,9,7,5,9,9,9,9] 9 (2*n) [9,9,9,9,8,6,0,5,8,5,9,8,1,7,4,1,2,4,0,0,4,5,5]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W8,pad,List.append_assoc]
  rfl

theorem edge7 (n : Nat) : Accept f7 (W7 n) (W8 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window7 n,?_⟩
  · change (if exitCarry (W7 n).reverse 0=0 then _ else _)=true
    rw [highExit7]; decide
  · change (if exitCarry (W7 n) 0=0 then _ else _)=true
    rw [lowExit7]; decide


theorem low8 (n : Nat) : digits (W8 n) 1 = pad [4,1,4,1,5,9,4,1,0,0,0,0] 0 (2*n) [0,0,0,0,7,2,2,1,6,1,0,7,3,5,9,2,4,7,9,0,9,0,1] := by
  unfold W8
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit8 (n : Nat) : exitCarry (W8 n) 1 = 1 := by
  unfold W8
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high8 (n : Nat) : (digits (W8 n).reverse 0).reverse = pad [3,2,4,1,6,9,4,1,0,0,0,0] 0 (2*n) [0,0,0,0,7,1,2,2,6,1,0,6,3,5,8,2,4,7,9,1,0,1,0] := by
  unfold W8
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit8 (n : Nat) : exitCarry (W8 n).reverse 0 = 0 := by
  unfold W8
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window8 (n : Nat) : frameWindow f8 (W8 n) =
    [] ++ W9 n ++ [5] := by
  unfold frameWindow window
  simp only [f8]
  change List.zipWith (·+·) (digits (W8 n) 1 ++ _) (_ ++ ((digits (W8 n).reverse 0).reverse ++ _)) = _
  rw [low8,high8,lowExit8,highExit8]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([4,1,4,1,5,9,4,1,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,0,7,2,2,1,6,1,0,7,3,5,9,2,4,7,9,0,9,0,1,5]))
    ([7,3,2,4,1,6,9,4,1,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,0,7,1,2,2,6,1,0,6,3,5,8,2,4,7,9,1,0,1,0])) = _
  rw [rep_slide 0 (2*n) [0,0,0,7,2,2,1,6,1,0,7,3,5,9,2,4,7,9,0,9,0,1,5]]
  change List.zipWith (·+·) (pad [4,1,4,1,5,9,4,1,0,0,0,0,0] 0 (2*n) [0,0,0,7,2,2,1,6,1,0,7,3,5,9,2,4,7,9,0,9,0,1,5])
    (pad [7,3,2,4,1,6,9,4,1,0,0,0,0] 0 (2*n) [0,0,0,0,7,1,2,2,6,1,0,6,3,5,8,2,4,7,9,1,0,1,0]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W9,pad,List.append_assoc]
  rfl

theorem edge8 (n : Nat) : Accept f8 (W8 n) (W9 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window8 n,?_⟩
  · change (if exitCarry (W8 n).reverse 0=0 then _ else _)=true
    rw [highExit8]; decide
  · change (if exitCarry (W8 n) 1=0 then _ else _)=true
    rw [lowExit8]; decide


theorem low9 (n : Nat) : digits (W9 n) 1 = pad [2,5,6,5,6,5,4,6,1,0,0,0,0] 0 (2*n) [0,0,0,7,9,3,3,8,7,1,7,9,8,4,1,7,1,7,0,1,1,2] := by
  unfold W9
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit9 (n : Nat) : exitCarry (W9 n) 1 = 0 := by
  unfold W9
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high9 (n : Nat) : (digits (W9 n).reverse 0).reverse = pad [1,4,6,5,7,6,3,5,1,0,0,0,0] 0 (2*n) [0,0,0,7,9,3,3,8,7,1,7,9,9,5,0,7,2,7,0,0,0,2] := by
  unfold W9
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit9 (n : Nat) : exitCarry (W9 n).reverse 0 = 1 := by
  unfold W9
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window9 (n : Nat) : frameWindow f1 (W9 n) =
    [] ++ W10 n ++ [10] := by
  unfold frameWindow window
  simp only [f1]
  change List.zipWith (·+·) (digits (W9 n) 1 ++ _) (_ ++ ((digits (W9 n).reverse 0).reverse ++ _)) = _
  rw [low9,high9,lowExit9,highExit9]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([2,5,6,5,6,5,4,6,1,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,7,9,3,3,8,7,1,7,9,8,4,1,7,1,7,0,1,1,2,5]))
    ([1,4,6,5,7,6,3,5,1,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,7,9,3,3,8,7,1,7,9,9,5,0,7,2,7,0,0,0,2,5])) = _
  change List.zipWith (·+·) (pad [2,5,6,5,6,5,4,6,1,0,0,0,0] 0 (2*n) [0,0,0,7,9,3,3,8,7,1,7,9,8,4,1,7,1,7,0,1,1,2,5])
    (pad [1,4,6,5,7,6,3,5,1,0,0,0,0] 0 (2*n) [0,0,0,7,9,3,3,8,7,1,7,9,9,5,0,7,2,7,0,0,0,2,5]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W10,pad,List.append_assoc]
  rfl

theorem edge9 (n : Nat) : Accept f1 (W9 n) (W10 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window9 n,?_⟩
  · change (if exitCarry (W9 n).reverse 0=0 then _ else _)=true
    rw [highExit9]; decide
  · change (if exitCarry (W9 n) 1=0 then _ else _)=true
    rw [lowExit9]; decide


theorem low10 (n : Nat) : digits (W10 n) 0 = pad [3,9,2,1,4,2,8,1,3,0,0,0,0] 0 (2*n) [0,0,0,4,9,7,6,6,5,3,4,9,8,0,2,4,4,4,1,1,1,4] := by
  unfold W10
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit10 (n : Nat) : exitCarry (W10 n) 0 = 0 := by
  unfold W10
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high10 (n : Nat) : (digits (W10 n).reverse 1).reverse = pad [4,0,3,1,4,1,8,1,2,0,0,0,0] 0 (2*n) [0,0,1,5,8,6,7,7,4,3,5,9,7,9,2,4,4,4,0,1,1,5] := by
  unfold W10
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit10 (n : Nat) : exitCarry (W10 n).reverse 1 = 0 := by
  unfold W10
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window10 (n : Nat) : frameWindow f10 (W10 n) =
    [] ++ W11 n ++ [5] := by
  unfold frameWindow window
  simp only [f10]
  change List.zipWith (·+·) (digits (W10 n) 0 ++ _) (_ ++ ((digits (W10 n).reverse 1).reverse ++ _)) = _
  rw [low10,high10,lowExit10,highExit10]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([3,9,2,1,4,2,8,1,3,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,0,4,9,7,6,6,5,3,4,9,8,0,2,4,4,4,1,1,1,4,0]))
    ([6,4,0,3,1,4,1,8,1,2,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,1,5,8,6,7,7,4,3,5,9,7,9,2,4,4,4,0,1,1,5])) = _
  rw [rep_slide 0 (2*n) [0,0,4,9,7,6,6,5,3,4,9,8,0,2,4,4,4,1,1,1,4,0]]
  change List.zipWith (·+·) (pad [3,9,2,1,4,2,8,1,3,0,0,0,0,0] 0 (2*n) [0,0,4,9,7,6,6,5,3,4,9,8,0,2,4,4,4,1,1,1,4,0])
    (pad [6,4,0,3,1,4,1,8,1,2,0,0,0,0] 0 (2*n) [0,0,1,5,8,6,7,7,4,3,5,9,7,9,2,4,4,4,0,1,1,5]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W11,pad,List.append_assoc]
  rfl

theorem edge10 (n : Nat) : Accept f10 (W10 n) (W11 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window10 n,?_⟩
  · change (if exitCarry (W10 n).reverse 1=0 then _ else _)=true
    rw [highExit10]; decide
  · change (if exitCarry (W10 n) 0=0 then _ else _)=true
    rw [lowExit10]; decide


theorem low11 (n : Nat) : digits (W11 n) 1 = pad [0,4,3,4,5,6,9,9,4,2,0,0,0,0] 0 (2*n) [0,0,5,4,6,3,4,3,8,7,4,8,8,1,7,8,8,5,1,2,5] := by
  unfold W11
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit11 (n : Nat) : exitCarry (W11 n) 1 = 0 := by
  unfold W11
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high11 (n : Nat) : (digits (W11 n).reverse 0).reverse = pad [0,3,2,4,5,6,9,9,4,2,0,0,0,0] 0 (2*n) [0,0,6,5,6,3,4,2,7,8,5,7,8,1,6,8,8,5,1,2,5] := by
  unfold W11
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit11 (n : Nat) : exitCarry (W11 n).reverse 0 = 1 := by
  unfold W11
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window11 (n : Nat) : frameWindow f1 (W11 n) =
    [] ++ W12 n ++ [10] := by
  unfold frameWindow window
  simp only [f1]
  change List.zipWith (·+·) (digits (W11 n) 1 ++ _) (_ ++ ((digits (W11 n).reverse 0).reverse ++ _)) = _
  rw [low11,high11,lowExit11,highExit11]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([0,4,3,4,5,6,9,9,4,2,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,5,4,6,3,4,3,8,7,4,8,8,1,7,8,8,5,1,2,5,5]))
    ([0,3,2,4,5,6,9,9,4,2,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,6,5,6,3,4,2,7,8,5,7,8,1,6,8,8,5,1,2,5,5])) = _
  change List.zipWith (·+·) (pad [0,4,3,4,5,6,9,9,4,2,0,0,0,0] 0 (2*n) [0,0,5,4,6,3,4,3,8,7,4,8,8,1,7,8,8,5,1,2,5,5])
    (pad [0,3,2,4,5,6,9,9,4,2,0,0,0,0] 0 (2*n) [0,0,6,5,6,3,4,2,7,8,5,7,8,1,6,8,8,5,1,2,5,5]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W12,pad,List.append_assoc]
  rfl

theorem edge11 (n : Nat) : Accept f1 (W11 n) (W12 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window11 n,?_⟩
  · change (if exitCarry (W11 n).reverse 0=0 then _ else _)=true
    rw [highExit11]; decide
  · change (if exitCarry (W11 n) 1=0 then _ else _)=true
    rw [lowExit11]; decide


theorem low12 (n : Nat) : digits (W12 n) 0 = pad [0,7,5,8,0,3,9,9,9,4,0,0,0,0] 0 (2*n) [0,0,1,0,3,7,8,5,5,6,0,6,7,3,3,7,7,1,3,4,0] := by
  unfold W12
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit12 (n : Nat) : exitCarry (W12 n) 0 = 1 := by
  unfold W12
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high12 (n : Nat) : (digits (W12 n).reverse 1).reverse = pad [0,7,5,9,1,3,9,8,8,4,0,0,0,0] 0 (2*n) [0,1,2,0,2,6,8,6,6,6,0,6,6,3,4,7,7,0,2,5,1] := by
  unfold W12
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit12 (n : Nat) : exitCarry (W12 n).reverse 1 = 0 := by
  unfold W12
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window12 (n : Nat) : frameWindow RenewalPrefixBarrier.f12 (W12 n) =
    [] ++ W13 n ++ [2] := by
  unfold frameWindow window
  simp only [RenewalPrefixBarrier.f12]
  change List.zipWith (·+·) (digits (W12 n) 0 ++ _) (_ ++ ((digits (W12 n).reverse 1).reverse ++ _)) = _
  rw [low12,high12,lowExit12,highExit12]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([0,7,5,8,0,3,9,9,9,4,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,0,1,0,3,7,8,5,5,6,0,6,7,3,3,7,7,1,3,4,0,1]))
    ([2,0,7,5,9,1,3,9,8,8,4,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,1,2,0,2,6,8,6,6,6,0,6,6,3,4,7,7,0,2,5,1])) = _
  rw [rep_slide 0 (2*n) [0,1,0,3,7,8,5,5,6,0,6,7,3,3,7,7,1,3,4,0,1]]
  change List.zipWith (·+·) (pad [0,7,5,8,0,3,9,9,9,4,0,0,0,0,0] 0 (2*n) [0,1,0,3,7,8,5,5,6,0,6,7,3,3,7,7,1,3,4,0,1])
    (pad [2,0,7,5,9,1,3,9,8,8,4,0,0,0,0] 0 (2*n) [0,1,2,0,2,6,8,6,6,6,0,6,6,3,4,7,7,0,2,5,1]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W13,pad,List.append_assoc]
  rfl

theorem edge12 (n : Nat) : Accept RenewalPrefixBarrier.f12 (W12 n) (W13 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window12 n,?_⟩
  · change (if exitCarry (W12 n).reverse 1=0 then _ else _)=true
    rw [highExit12]; decide
  · change (if exitCarry (W12 n) 0=0 then _ else _)=true
    rw [lowExit12]; decide


theorem low13 (n : Nat) : digits (W13 n) 0 = pad [2,7,2,4,0,5,2,9,8,3,5,0,0,0,0] 0 (2*n) [0,2,2,3,9,4,4,2,3,7,6,3,0,7,1,5,9,3,6,5] := by
  unfold W13
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit13 (n : Nat) : exitCarry (W13 n) 0 = 0 := by
  unfold W13
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high13 (n : Nat) : (digits (W13 n).reverse 0).reverse = pad [2,8,3,3,9,5,3,9,8,2,4,0,0,0,0] 0 (2*n) [0,2,2,4,0,5,4,2,2,6,7,3,9,7,2,4,8,3,6,5] := by
  unfold W13
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit13 (n : Nat) : exitCarry (W13 n).reverse 0 = 0 := by
  unfold W13
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window13 (n : Nat) : frameWindow RenewalPrefixBarrier.f13 (W13 n) =
    [] ++ W14 n ++ [4] := by
  unfold frameWindow window
  simp only [RenewalPrefixBarrier.f13]
  change List.zipWith (·+·) (digits (W13 n) 0 ++ _) (_ ++ ((digits (W13 n).reverse 0).reverse ++ _)) = _
  rw [low13,high13,lowExit13,highExit13]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([2,7,2,4,0,5,2,9,8,3,5,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,2,2,3,9,4,4,2,3,7,6,3,0,7,1,5,9,3,6,5,2]))
    ([2,8,3,3,9,5,3,9,8,2,4,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,2,2,4,0,5,4,2,2,6,7,3,9,7,2,4,8,3,6,5,2])) = _
  change List.zipWith (·+·) (pad [2,7,2,4,0,5,2,9,8,3,5,0,0,0,0] 0 (2*n) [0,2,2,3,9,4,4,2,3,7,6,3,0,7,1,5,9,3,6,5,2])
    (pad [2,8,3,3,9,5,3,9,8,2,4,0,0,0,0] 0 (2*n) [0,2,2,4,0,5,4,2,2,6,7,3,9,7,2,4,8,3,6,5,2]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W14,pad,List.append_assoc]
  rfl

theorem edge13 (n : Nat) : Accept RenewalPrefixBarrier.f13 (W13 n) (W14 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window13 n,?_⟩
  · change (if exitCarry (W13 n).reverse 0=0 then _ else _)=true
    rw [highExit13]; decide
  · change (if exitCarry (W13 n) 0=0 then _ else _)=true
    rw [lowExit13]; decide


theorem low14 (n : Nat) : digits (W14 n) 0 = pad [4,5,6,7,9,0,6,8,7,6,9,0,0,0,0] 0 (2*n) [0,4,4,7,9,9,8,4,5,3,4,7,9,4,4,9,7,7,2,1] := by
  unfold W14
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit14 (n : Nat) : exitCarry (W14 n) 0 = 1 := by
  unfold W14
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high14 (n : Nat) : (digits (W14 n).reverse 0).reverse = pad [5,5,5,8,0,0,6,9,6,5,9,0,0,0,0] 0 (2*n) [0,4,4,7,9,9,8,4,6,4,3,7,0,4,4,0,7,7,3,0] := by
  unfold W14
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit14 (n : Nat) : exitCarry (W14 n).reverse 0 = 0 := by
  unfold W14
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window14 (n : Nat) : frameWindow RenewalPrefixBarrier.f14 (W14 n) =
    [] ++ W15 n ++ [5] := by
  unfold frameWindow window
  simp only [RenewalPrefixBarrier.f14]
  change List.zipWith (·+·) (digits (W14 n) 0 ++ _) (_ ++ ((digits (W14 n).reverse 0).reverse ++ _)) = _
  rw [low14,high14,lowExit14,highExit14]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([4,5,6,7,9,0,6,8,7,6,9,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,4,4,7,9,9,8,4,5,3,4,7,9,4,4,9,7,7,2,1,5]))
    ([7,5,5,5,8,0,0,6,9,6,5,9,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [0,4,4,7,9,9,8,4,6,4,3,7,0,4,4,0,7,7,3,0])) = _
  rw [rep_slide 0 (2*n) [4,4,7,9,9,8,4,5,3,4,7,9,4,4,9,7,7,2,1,5]]
  change List.zipWith (·+·) (pad [4,5,6,7,9,0,6,8,7,6,9,0,0,0,0,0] 0 (2*n) [4,4,7,9,9,8,4,5,3,4,7,9,4,4,9,7,7,2,1,5])
    (pad [7,5,5,5,8,0,0,6,9,6,5,9,0,0,0,0] 0 (2*n) [0,4,4,7,9,9,8,4,6,4,3,7,0,4,4,0,7,7,3,0]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W15,pad,List.append_assoc]
  rfl

theorem edge14 (n : Nat) : Accept RenewalPrefixBarrier.f14 (W14 n) (W15 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window14 n,?_⟩
  · change (if exitCarry (W14 n).reverse 0=0 then _ else _)=true
    rw [highExit14]; decide
  · change (if exitCarry (W14 n) 0=0 then _ else _)=true
    rw [lowExit14]; decide


theorem low15 (n : Nat) : digits (W15 n) 0 = pad [1,1,2,3,8,1,6,4,7,3,5,0,1,0,0,0] 0 (2*n) [4,8,1,7,9,8,3,0,0,9,0,7,5,8,3,8,4,0,5] := by
  unfold W15
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl
theorem lowExit15 (n : Nat) : exitCarry (W15 n) 0 = 0 := by
  unfold W15
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl
theorem high15 (n : Nat) : (digits (W15 n).reverse 0).reverse = pad [2,1,2,3,7,0,7,5,7,3,4,9,0,0,0,0] 0 (2*n) [4,9,2,7,9,8,2,9,9,9,1,6,4,9,3,8,4,9,4] := by
  unfold W15
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc]
  rfl
theorem highExit15 (n : Nat) : exitCarry (W15 n).reverse 0 = 1 := by
  unfold W15
  rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
  rfl

theorem window15 (n : Nat) : frameWindow RenewalPrefixBarrier.f15 (W15 n) =
    [3] ++ W16 n ++ [] := by
  unfold frameWindow window
  simp only [RenewalPrefixBarrier.f15]
  change List.zipWith (·+·) (digits (W15 n) 0 ++ _) (_ ++ ((digits (W15 n).reverse 0).reverse ++ _)) = _
  rw [low15,high15,lowExit15,highExit15]
  simp only [pad,List.append_assoc]
  change List.zipWith (·+·) ([1,1,2,3,8,1,6,4,7,3,5,0,1,0,0,0] ++ (List.replicate (2*n) 0 ++ [4,8,1,7,9,8,3,0,0,9,0,7,5,8,3,8,4,0,5,5]))
    ([2,1,2,3,7,0,7,5,7,3,4,9,0,0,0,0] ++ (List.replicate (2*n) 0 ++ [4,9,2,7,9,8,2,9,9,9,1,6,4,9,3,8,4,9,4,5])) = _
  change List.zipWith (·+·) (pad [1,1,2,3,8,1,6,4,7,3,5,0,1,0,0,0] 0 (2*n) [4,8,1,7,9,8,3,0,0,9,0,7,5,8,3,8,4,0,5,5])
    (pad [2,1,2,3,7,0,7,5,7,3,4,9,0,0,0,0] 0 (2*n) [4,9,2,7,9,8,2,9,9,9,1,6,4,9,3,8,4,9,4,5]) = _
  rw [zip_pad _ _ _ _ _ _ _ (by decide)]
  simp only [W16,pad,List.append_assoc]
  rfl

theorem edge15 (n : Nat) : Accept RenewalPrefixBarrier.f15 (W15 n) (W16 n) := by
  refine ⟨bounded_pad _ _ _ _ (by simp [bounded]) (by simp [bounded]) (by decide),?_,window15 n,?_⟩
  · change (if exitCarry (W15 n).reverse 0=0 then _ else _)=true
    rw [highExit15]; decide
  · change (if exitCarry (W15 n) 0=0 then _ else _)=true
    rw [lowExit15]; decide


def NineEdges (Q7 : List Nat) : Prop :=
  ∃ Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat,
    Accept f7 Q7 Q8 ∧ Accept f8 Q8 Q9 ∧ Accept f1 Q9 Q10 ∧
    Accept f10 Q10 Q11 ∧ Accept f1 Q11 Q12 ∧
    Accept RenewalPrefixBarrier.f12 Q12 Q13 ∧ Accept RenewalPrefixBarrier.f13 Q13 Q14 ∧
    Accept RenewalPrefixBarrier.f14 Q14 Q15 ∧ Accept RenewalPrefixBarrier.f15 Q15 Q16

theorem large_edges (n : Nat) : NineEdges (W7 n) := by
  exact ⟨W8 n,W9 n,W10 n,W11 n,W12 n,W13 n,W14 n,W15 n,W16 n,
    edge7 n,edge8 n,edge9 n,edge10 n,edge11 n,edge12 n,edge13 n,edge14 n,edge15 n⟩

theorem grow_nines (S : List Nat) (n : Nat) :
    TwoColumnJoin.grow [9,9] S n = List.replicate (2*n) 9 ++ S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TwoColumnJoin.grow,ih,show 2*(n+1)=2+2*n by omega,← List.replicate_append_replicate (n:=2) (m:=2*n)]
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]

theorem Q7_large (n : Nat) : RepairedEntry.Q7 (n+4)=W7 n := by
  unfold RepairedEntry.Q7 RepairedEntry.rest7
  rw [grow_nines]
  rw [show 2*(n+4)=4+(2*n+4) by omega,← List.replicate_append_replicate (n:=4) (m:=2*n+4),← List.replicate_append_replicate (n:=2*n) (m:=4)]
  simp only [W7,pad,WidthEighteenRepair.tile7,RepairedEntry.suffix7,List.append_assoc]
  rfl

theorem base0 : NineEdges (RepairedEntry.Q7 0) := by
  refine ⟨[3,1,14,0,15,18,13,10,16,11,1,11,15,10,9,16,2,15,8,2,4,7,9,0,9,10,10],[11,4,6,5,6,15,13,5,8,9,3,3,8,7,1,7,9,8,14,10,6,11,16,9,10,0,2],[3,9,12,10,13,11,7,11,16,18,6,6,16,14,2,14,18,17,9,1,14,3,14,0,1,1,4],[9,13,2,4,5,6,9,9,9,16,15,12,13,12,7,7,14,17,7,11,6,8,8,5,1,2,5],[0,7,5,8,10,13,9,9,9,13,12,6,8,5,15,15,9,15,16,2,13,16,16,10,2,4,10],[2,7,12,13,9,5,4,0,0,4,7,9,14,13,11,12,6,6,13,9,6,11,14,8,3,6,5],[4,15,5,7,9,11,8,0,0,8,15,9,9,8,4,5,13,13,6,9,14,3,9,17,6,12,10],[11,10,11,12,17,1,10,8,0,8,14,5,9,18,12,9,9,8,10,16,4,8,13,7,14,9,4],[2,4,6,15,4,0,17,0,17,8,12,9,17,5,9,9,18,1,13,9,17,6,16,8,9,9,10],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Accept,bounded,frameWindow,window,f7,f8,f1,f10,RenewalPrefixBarrier.f12,RenewalPrefixBarrier.f13,RenewalPrefixBarrier.f14,RenewalPrefixBarrier.f15,RepairedEntry.Q7,RepairedEntry.rest7,RepairedEntry.suffix7,WidthEighteenRepair.tile7,TwoColumnJoin.grow,digits,exitCarry]
theorem base1 : NineEdges (RepairedEntry.Q7 1) := by
  refine ⟨[3,1,14,0,15,18,13,10,9,9,16,11,1,11,15,10,9,16,2,15,8,2,4,7,9,0,9,10,10],[11,4,6,5,6,15,13,5,1,0,7,9,3,3,8,7,1,7,9,8,14,10,6,11,16,9,10,0,2],[3,9,12,10,13,11,7,11,2,0,14,18,6,6,16,14,2,14,18,17,9,1,14,3,14,0,1,1,4],[9,13,2,4,5,6,9,9,4,2,5,14,15,12,13,12,7,7,14,17,7,11,6,8,8,5,1,2,5],[0,7,5,8,10,12,18,18,8,4,11,9,12,6,8,5,15,15,9,15,16,2,13,16,16,10,2,4,10],[2,7,12,13,9,4,12,18,17,12,6,2,3,9,14,13,11,12,6,6,13,9,6,11,14,8,3,6,5],[4,15,5,7,9,10,5,18,16,5,13,4,7,9,9,8,4,5,13,13,6,9,14,3,9,17,6,12,10],[11,10,11,12,17,0,6,14,16,12,9,8,11,16,18,17,12,9,9,8,10,16,4,8,13,7,14,9,4],[2,4,6,15,1,13,9,14,5,9,18,3,14,18,16,5,9,9,18,1,13,9,17,6,16,8,9,9,10],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Accept,bounded,frameWindow,window,f7,f8,f1,f10,RenewalPrefixBarrier.f12,RenewalPrefixBarrier.f13,RenewalPrefixBarrier.f14,RenewalPrefixBarrier.f15,RepairedEntry.Q7,RepairedEntry.rest7,RepairedEntry.suffix7,WidthEighteenRepair.tile7,TwoColumnJoin.grow,digits,exitCarry]
theorem base2 : NineEdges (RepairedEntry.Q7 2) := by
  refine ⟨[3,1,14,0,15,18,13,10,9,9,9,9,16,11,1,11,15,10,9,16,2,15,8,2,4,7,9,0,9,10,10],[11,4,6,5,6,15,13,5,1,0,0,0,7,9,3,3,8,7,1,7,9,8,14,10,6,11,16,9,10,0,2],[3,9,12,10,13,11,7,11,2,0,0,0,14,18,6,6,16,14,2,14,18,17,9,1,14,3,14,0,1,1,4],[9,13,2,4,5,6,9,9,4,2,0,0,5,14,15,12,13,12,7,7,14,17,7,11,6,8,8,5,1,2,5],[0,7,5,8,10,12,18,18,8,4,0,0,11,9,12,6,8,5,15,15,9,15,16,2,13,16,16,10,2,4,10],[2,7,12,13,9,4,12,18,17,12,4,0,2,2,3,9,14,13,11,12,6,6,13,9,6,11,14,8,3,6,5],[4,15,5,7,9,10,5,18,16,5,9,0,4,4,7,9,9,8,4,5,13,13,6,9,14,3,9,17,6,12,10],[11,10,11,12,17,0,6,14,16,12,14,9,4,8,11,16,18,17,12,9,9,8,10,16,4,8,13,7,14,9,4],[2,4,6,15,1,13,9,14,6,9,9,9,17,3,14,18,16,5,9,9,18,1,13,9,17,6,16,8,9,9,10],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Accept,bounded,frameWindow,window,f7,f8,f1,f10,RenewalPrefixBarrier.f12,RenewalPrefixBarrier.f13,RenewalPrefixBarrier.f14,RenewalPrefixBarrier.f15,RepairedEntry.Q7,RepairedEntry.rest7,RepairedEntry.suffix7,WidthEighteenRepair.tile7,TwoColumnJoin.grow,digits,exitCarry]
theorem base3 : NineEdges (RepairedEntry.Q7 3) := by
  refine ⟨[3,1,14,0,15,18,13,10,9,9,9,9,9,9,16,11,1,11,15,10,9,16,2,15,8,2,4,7,9,0,9,10,10],[11,4,6,5,6,15,13,5,1,0,0,0,0,0,7,9,3,3,8,7,1,7,9,8,14,10,6,11,16,9,10,0,2],[3,9,12,10,13,11,7,11,2,0,0,0,0,0,14,18,6,6,16,14,2,14,18,17,9,1,14,3,14,0,1,1,4],[9,13,2,4,5,6,9,9,4,2,0,0,0,0,5,14,15,12,13,12,7,7,14,17,7,11,6,8,8,5,1,2,5],[0,7,5,8,10,12,18,18,8,4,0,0,0,0,11,9,12,6,8,5,15,15,9,15,16,2,13,16,16,10,2,4,10],[2,7,12,13,9,4,12,18,17,12,4,0,0,0,2,2,3,9,14,13,11,12,6,6,13,9,6,11,14,8,3,6,5],[4,15,5,7,9,10,5,18,16,5,9,0,0,0,4,4,7,9,9,8,4,5,13,13,6,9,14,3,9,17,6,12,10],[11,10,11,12,17,0,6,14,16,12,14,9,0,0,4,8,11,16,18,17,12,9,9,8,10,16,4,8,13,7,14,9,4],[2,4,6,15,1,13,9,14,6,9,9,1,0,8,17,3,14,18,16,5,9,9,18,1,13,9,17,6,16,8,9,9,10],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Accept,bounded,frameWindow,window,f7,f8,f1,f10,RenewalPrefixBarrier.f12,RenewalPrefixBarrier.f13,RenewalPrefixBarrier.f14,RenewalPrefixBarrier.f15,RepairedEntry.Q7,RepairedEntry.rest7,RepairedEntry.suffix7,WidthEighteenRepair.tile7,TwoColumnJoin.grow,digits,exitCarry]

/-- Every natural loop count admits all nine complete literal edges.
The proof covers arbitrary block length symbolically; four finite bases
handle the short transition region. No temporal return is asserted. -/
theorem all_nine_edges (n : Nat) : NineEdges (RepairedEntry.Q7 n) := by
  by_cases hn : n<4
  · have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact base0
    · exact base1
    · exact base2
    · exact base3
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
    rw [Q7_large]
    exact large_edges m

#print axioms digits_rep
#print axioms exit_rep
#print axioms digits_pad
#print axioms exit_pad
#print axioms zip_pad
#print axioms large_edges
#print axioms Q7_large
#print axioms all_nine_edges
end N152CarrySeparation.TerminalPrefixProduct.RepairedUniform

