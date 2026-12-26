import P196.DigitCarry.Flux.Physical101.Moments
import P196.DigitCarry.Charges.FoldedWordsMod11.Rooted

/-! Exact fifteen-site insertion and the independent mod-four phase
classes of the published B34/W9/U3 folded templates. -/

namespace PaperPhysical101

abbrev copies := LatticeBand.rp

@[simp] theorem copies_succ (U : List Nat) (k : Nat) :
    copies U (k+1)=U++copies U k := rfl

theorem copies_add (U : List Nat) (k l : Nat) : copies U (k+l)=copies U k++copies U l := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    simp only [Nat.succ_add,LatticeBand.rp_succ,ih,List.append_assoc]

theorem copies_length (U : List Nat) (k : Nat) : (copies U k).length=U.length*k :=
  LatticeBand.length_rp U k

theorem insert_moment (A B C : List Nat) :
    moment (A++B++C)=addM (moment (A++C))
      (subM (addM (rotate A.length (moment B)) (rotate (A.length+B.length) (moment C)))
        (rotate A.length (moment C))) := by
  simp only [moment_append,List.length_append,addM,subM]
  congr 1 <;> omega

theorem five_copy_moment (A U D : List Nat) (hU : U.length=3) (k : Nat) :
    moment (A++copies U (k+5)++D)=addM (moment (A++copies U k++D))
      (subM (addM (rotate (A.length+3*k) (moment (copies U 5)))
        (rotate (A.length+3*k+15) (moment D))) (rotate (A.length+3*k) (moment D))) := by
  rw [copies_add,←List.append_assoc A]
  have h := insert_moment (A++copies U k) (copies U 5) D
  simpa only [List.length_append,copies_length,hU] using h

theorem five_copy_compact (A U D : List Nat) (hU : U.length=3) (k : Nat) :
    moment (A++copies U (k+5)++D)=addM (moment (A++copies U k++D))
      (rotate (A.length+3*k)
        ((moment (copies U 5)).1+(moment D).2-(moment D).1,
         (moment (copies U 5)).2-(moment D).1-(moment D).2)) := by
  rw [five_copy_moment A U D hU k,rotate_add (A.length+3*k) 15 (moment D),
    ←rotate_addM,←rotate_subM]
  congr 2
  simp [rotate,addM,subM]
  omega

theorem motif_five_moment (a : Nat) (ha : a≤18) :
    moment (copies [9,a,18-a] 5)=((a:Int)-9,(a:Int)) := by
  have hs : ((18-a:Nat):Int)=18-(a:Int) := by omega
  simp only [copies,LatticeBand.rp,List.nil_append,List.cons_append,moment,hs]
  congr 1 <;> omega

theorem four_copies_zero (U : List Nat) (hU : U.length%2=1) :
    moment (copies U 4)=(0,0) := by
  have hm : U.length%4=1 ∨ U.length%4=3 := by omega
  rcases hm with hm|hm <;>
    simp [copies,LatticeBand.rp,moment_append,moment,rotate_mod,hm,rotate,addM] <;>
    omega

theorem copies_moment_period (U : List Nat) (hU : U.length%2=1) (k : Nat) :
    moment (copies U (k+4))=moment (copies U k) := by
  rw [copies_add,moment_append,four_copies_zero U hU,rotate_zero]
  simp [addM]

theorem copies_moment_mod (U : List Nat) (hU : U.length%2=1) (k : Nat) :
    moment (copies U k)=moment (copies U (k%4)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k<4
    · rw [Nat.mod_eq_of_lt hk]
    · have he : k=(k-4)+4 := by omega
      have hm : (k-4)%4=k%4 := by omega
      calc
        _=moment (copies U ((k-4)+4)) := congrArg (fun j=>moment (copies U j)) he
        _=moment (copies U (k-4)) := copies_moment_period U hU (k-4)
        _=moment (copies U ((k-4)%4)) := ih (k-4) (by omega)
        _=_ := by rw [hm]

def halfWord (B W J U D : List Nat) (q k : Nat) : List Nat :=
  B++copies W q++J++copies U k++D

theorem half_length (B W J U D : List Nat) (q k : Nat) :
    (halfWord B W J U D q k).length=B.length+W.length*q+J.length+U.length*k+D.length := by
  simp only [halfWord,List.length_append,copies_length]

theorem half_moment_classes (B W J U D : List Nat) (hW : W.length=9) (hU : U.length=3)
    (q k : Nat) :
    moment (halfWord B W J U D q k)=moment (halfWord B W J U D (q%4) (k%4)) := by
  have hw : W.length%2=1 := by omega
  have hu : U.length%2=1 := by omega
  simp only [halfWord,moment_append,List.length_append,copies_length,
    copies_moment_mod W hw,copies_moment_mod U hu,rotate_mod,Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem half_length_classes (B W J U D : List Nat) (q k : Nat) :
    (halfWord B W J U D q k).length%4=(halfWord B W J U D (q%4) (k%4)).length%4 := by
  simp only [half_length,Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem rooted_insertion_position (J : List Nat) (q k : Nat) :
    (PaperMod11.B34++copies PaperMod11.W9 q++J).length+3*k=
      34+9*q+J.length+3*k := by
  simp only [List.length_append,copies_length,PaperMod11.published_root_facts.1,
    PaperMod11.published_root_facts.2.1]

theorem rooted_position_class (J : List Nat) (q k : Nat) :
    ((PaperMod11.B34++copies PaperMod11.W9 q++J).length+3*k)%4=
      (2+q+J.length+3*k)%4 := by
  rw [rooted_insertion_position]
  omega

end PaperPhysical101
