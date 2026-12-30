import P196.Bands.Interfaces.InterfaceSymmetry.Velocity

/-! Literal interface cores and exact placement in the paired template. -/

namespace PaperInterfaceSymmetry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def interfaceProfile (c : Nat) (A : Word) (hc : c≤18) (hn : c≠9)
    (hA : Bounded A) : Profile where
  row:=fun i=>if i<0 then c else if i<(A.length:Int) then extend A i else 18-c
  bounded:=fun i=>by
    split
    · exact hc
    · split
      · exact extend_bound A hA i
      · omega
  lo:=0
  hi:=A.length
  ordered:=by omega
  low:=c
  high:=18-c
  low_non9:=hn
  high_non9:=by omega
  left_tail:=fun i hi=>by simp [hi]
  right_tail:=fun i hi=>by
    simp [show ¬i<0 by omega,show ¬i<(A.length:Int) by omega]

theorem extend_append_left (A B : Word) (i : Int) (hi : i<(A.length:Int)) :
    extend (A++B) i=extend A i := by
  by_cases hi0 : i<0
  · rw [extend_negative _ _ hi0,extend_negative _ _ hi0]
  · simp only [extend,if_pos (show 0≤i by omega),
      List.getElem?_append_left (show i.toNat<A.length by omega)]

theorem extend_append_right (A B : Word) (i : Int) (hi : (A.length:Int)≤i) :
    extend (A++B) i=extend B (i-(A.length:Int)) := by
  have he : (i-(A.length:Int)).toNat=i.toNat-A.length := by omega
  simp only [extend,if_pos (show 0≤i by omega),if_pos (show 0≤i-(A.length:Int) by omega),
    List.getElem?_append_right (show A.length≤i.toNat by omega),he]

theorem extend_block (A B C : Word) (i : Int)
    (hlo : (A.length:Int)≤i) (hhi : i<(A.length:Int)+B.length) :
    extend (A++B++C) i=extend B (i-(A.length:Int)) := by
  rw [List.append_assoc,extend_append_right A _ i hlo,extend_append_left _ _ _ (by omega)]

theorem extend_repeat (n s : Nat) (i : Int) (hlo : 0≤i) (hhi : i<(n:Int)) :
    extend (List.replicate n s) i=s := by
  simp only [extend,if_pos hlo,List.getElem?_replicate_of_lt (show i.toNat<n by omega),Option.getD_some]

theorem paired_template_length (c : Nat) (P A Z : Word) (G H : Nat) :
    (template c P A Z G H).length=2*P.length+2*G+2*A.length+2*H+Z.length := by
  simp only [template,List.length_append,List.length_replicate,List.length_reverse]
  omega

/-- The core's origin is the end of the unchanged cap and first run.
The equality covers the entirety of the two adjacent reset runs. -/
theorem paired_template_window (c : Nat) (P A Z : Word) (G H : Nat)
    (hc : c≤18) (hn : c≠9) (hA : Bounded A) (i : Int)
    (hlo : (P.length:Int)≤i)
    (hhi : i<(P.length:Int)+G+A.length+H) :
    ((interfaceProfile c A hc hn hA).shift ((P.length:Int)+G)).row i=
      extend (template c P A Z G H) i := by
  let v : Int:=(P.length:Int)+G
  change (if i-v<0 then c else if i-v<(A.length:Int) then extend A (i-v) else 18-c)=_
  by_cases hi : i<v
  · rw [if_pos (show i-v<0 by omega)]
    have he:=extend_block P (List.replicate G c)
      (A++List.replicate H (18-c)++Z++List.replicate H (18-c)++A.reverse++List.replicate G c++P.reverse)
      i hlo (by simp only [List.length_replicate]; dsimp [v] at hi; exact hi)
    have hs:=extend_repeat G c (i-(P.length:Int)) (by omega) (by dsimp [v] at hi; omega)
    rw [hs] at he
    simpa only [template,List.append_assoc] using he.symm
  · rw [if_neg (show ¬i-v<0 by omega)]
    by_cases hj : i<v+(A.length:Int)
    · rw [if_pos (show i-v<(A.length:Int) by omega)]
      have he:=extend_block (P++List.replicate G c) A
        (List.replicate H (18-c)++Z++List.replicate H (18-c)++A.reverse++List.replicate G c++P.reverse)
        i (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; dsimp [v] at hi; omega)
        (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; exact hj)
      simpa only [template,List.append_assoc,List.length_append,List.length_replicate,Int.natCast_add,v] using he.symm
    · rw [if_neg (show ¬i-v<(A.length:Int) by omega)]
      have he:=extend_block (P++List.replicate G c++A) (List.replicate H (18-c))
        (Z++List.replicate H (18-c)++A.reverse++List.replicate G c++P.reverse)
        i (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; dsimp [v] at hj; omega)
        (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; exact hhi)
      have hs:=extend_repeat H (18-c) (i-((P++List.replicate G c++A).length:Int))
        (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; dsimp [v] at hj; omega)
        (by simp only [List.length_append,List.length_replicate,Int.natCast_add]; omega)
      rw [hs] at he
      simpa only [template,List.append_assoc] using he.symm

/-- One stable-tail column on either side, plus both complete cores,
suffices to recover the entire two-sided equality from a finite window. -/
theorem rows_equal_from_window (u v : Profile) (a b : Int) (h : Agree u v a b)
    (hual : a<u.lo) (hval : a<v.lo) (hurb : u.hi<b) (hvrb : v.hi<b) : u.row=v.row := by
  have hab : a<b := by have ho:=u.ordered; omega
  have hlow : u.low=v.low := by
    have he:=h a (by omega) hab
    rwa [u.left_tail a hual,v.left_tail a hval] at he
  have hhigh : u.high=v.high := by
    have he:=h (b-1) (by omega) (by omega)
    rwa [u.right_tail (b-1) (by omega),v.right_tail (b-1) (by omega)] at he
  funext i
  by_cases hi : i<a
  · rw [u.left_tail i (by omega),v.left_tail i (by omega),hlow]
  · by_cases hj : b≤i
    · rw [u.right_tail i (by omega),v.right_tail i (by omega),hhigh]
    · exact h i (by omega) (by omega)

theorem unshift_equality (u v : Row) (p q : Int)
    (h : shiftRow p u=shiftRow q v) : u=shiftRow (q-p) v := by
  funext i
  have he:=congrArg (fun w : Row=>w (i+p)) h
  simp only [shiftRow,Int.add_sub_cancel] at he ⊢
  rwa [show i+p-q=i-(q-p) by omega] at he

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.paired_template_window
#print axioms PaperInterfaceSymmetry.paired_template_length
#print axioms PaperInterfaceSymmetry.rows_equal_from_window
