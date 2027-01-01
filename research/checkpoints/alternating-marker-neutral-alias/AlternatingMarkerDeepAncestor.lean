import MultiwallCutMacro
import NeutralSwitchNumeric
namespace Fusion196.AlternatingMarkerDeepAncestor
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase check check_sound)
open Fusion196.MultiwallCutMacro (raw state segment labels endState extra)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases:List Phase:=[
⟨"=86B105;978B170B2801;97039?751821B6B105;978B170B2801;97039?751821B6B10>979>1>979>17",none,";G8AL10@EM7CL17;L280<EM70>:I75182<LAL10@EM7CL17;L280<EM70>:I75182<LAL1;HMB:H<HMB:H17",1⟩,
⟨"4<>?:1571A?A:879;:8131A73=5=<69:3:??:1571A?A:879;:8131A73=5=<69:3:??:154AA4664AA468",some 14,"0:NNND000:NNND0::ND000:D0:D:ND::D:NNND000:NNND0::ND000:D0:D:ND::D:NNND00:ND000:ND00:",0⟩,
⟨"95:<13:>3?<@1A?931A263>?76<75>9081<<13:>3?<@1A?931A263>?76<75>9081<<13:9??9<<9??9<A",some 8,"00:ND0:ND:NND:NDD0:D00:ND0:D0:DD00:ND0:ND:NND:NDD0:D00:ND0:D0:DD00:ND0:NNNNNNNNNNNND",0⟩,
⟨"B;1537198;6=4?;973>5<79;?=4?;891@35537198;6=4?;973>5<79;?=4?;891@3553710<<0660<<06?",some 18,";WE153719CEAG?TEM7>H@FB:PTG?TE89<J3553719CEAG?TEM7>H@FB:PTG?TE89<J355371;QF066;QF0AT",1⟩,
⟨"9;368:8:A:8:8:81A:8:8:A18:8:8:A:8:8:8:8:A:8:8:81A:8:8:A18:8:8:A:8:8:8:813636<63636<?",none,";:E36CDCOVDCDCD8<VDCDCOK1CDCDCOVDCDCDCDCOVDCDCD8<VDCDCOK1CDCDCOVDCDCDCD81363AF6363AQT",1⟩,
⟨":159>9999999999999999999999999999999999999999999999999999999999999999999499999999999",some 12,";D1@:HMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMM?:::::::::::",1⟩,
⟨"126?44999999999999999999999999999999999999999999999999999999999999999999>>99999999992",none,"000:D0:::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::::NDDDDDDDDDDD0",0⟩,
⟨"24=:999999999999999999999999999999999999999999999999999999999999999999999999999999995",none,"00:NDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDD0",0⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def copies (s:List Nat):Nat→List Nat
  |0=>[]
  |n+1=>s++copies s n

theorem copy_walk (s:State)(a b:List Nat)(h:Walk s s a b)(n:Nat):Walk s s (copies a n) (copies b n):=by
  induction n with
  |zero=>exact Walk.nil _
  |succ n ih=>exact appendWalk h ih

def row (t u v:Nat):Word:=
  let p:=phase t
  ⟨segment p 0 6++copies (segment p 6 38) u++segment p 38 74++
    copies (segment p 74 80) v++(raw p).drop 80,p.center⟩

def Valid (p q:Phase):Prop:=
  p.g≤1 ∧
  check (initial p.g) (state p 6) (segment p 0 6) (segment q 0 6) (labels p 0 6)=true ∧
  state p 6=state p 38 ∧
  check (state p 6) (state p 38) (segment p 6 38) (segment q 6 38) (labels p 6 38)=true ∧
  check (state p 38) (state p 74) (segment p 38 74) (segment q 38 74) (labels p 38 74)=true ∧
  state p 74=state p 80 ∧
  check (state p 74) (state p 80) (segment p 74 80) (segment q 74 80) (labels p 74 80)=true ∧
  check (state p 80) (endState p) ((raw p).drop 80) (((raw q).take (raw p).length).drop 80) ((Fusion196.MultiwallCutMacro.ports p).drop 81)=true ∧
  Terminal (endState p) p.center ∧
  ((raw q).take (raw p).length).drop 80++extra p=(raw q).drop 80 ∧
  terminalCenter (endState p) p.center=q.center
instance (p q:Phase):Decidable (Valid p q):=by unfold Valid;infer_instance

theorem physical (t u v:Nat)(h:Valid (phase t) (phase (t+1))):CompleteStep (row t u v) (row (t+1) u v):=by
  let p:=phase t;let q:=phase (t+1)
  obtain ⟨hg,hP,hAeq,hA,hM,hBeq,hB,hS,hT,hOut,hC⟩:=h
  have P:=check_sound _ _ _ _ _ hP
  have A:=check_sound _ _ _ _ _ hA
  have M:=check_sound _ _ _ _ _ hM
  have B:=check_sound _ _ _ _ _ hB
  have S:=check_sound _ _ _ _ _ hS
  have Aloop:Walk (state p 6) (state p 6) (segment p 6 38) (segment q 6 38):=by
    simpa only [←hAeq] using A
  have Bloop:Walk (state p 74) (state p 74) (segment p 74 80) (segment q 74 80):=by
    simpa only [←hBeq] using B
  have M':Walk (state p 6) (state p 74) (segment p 38 74) (segment q 38 74):=by rw [hAeq];exact M
  have S':Walk (state p 74) (endState p) ((raw p).drop 80) (((raw q).take (raw p).length).drop 80):=by rw [hBeq];exact S
  let out:=segment q 0 6++copies (segment q 6 38) u++segment q 38 74++copies (segment q 74 80) v++(((raw q).take (raw p).length).drop 80)
  refine ⟨p.g,endState p,out,hg,?_,hT,?_,hC⟩
  · simpa only [row,List.append_assoc,out,p,q] using appendWalk (appendWalk (appendWalk (appendWalk P (copy_walk _ _ _ Aloop u)) M') (copy_walk _ _ _ Bloop v)) S'
  · simp only [row,out,List.append_assoc,p,q];change _ ++ (_ ++ (_ ++ (_ ++ (_ ++ extra (phase t))))) = _;rw [hOut]

theorem valid0:Valid (phase 0) (phase 1):=by decide +kernel
theorem valid1:Valid (phase 1) (phase 2):=by decide +kernel
theorem valid2:Valid (phase 2) (phase 3):=by decide +kernel
theorem valid3:Valid (phase 3) (phase 4):=by decide +kernel
theorem valid4:Valid (phase 4) (phase 5):=by decide +kernel
theorem valid5:Valid (phase 5) (phase 6):=by decide +kernel
theorem valid6:Valid (phase 6) (phase 7):=by decide +kernel
theorem all_steps (t u v:Nat)(ht:t<7):CompleteStep (row t u v) (row (t+1) u v):=by
  apply physical
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6
  · rw [h0];exact valid0
  · rw [h1];exact valid1
  · rw [h2];exact valid2
  · rw [h3];exact valid3
  · rw [h4];exact valid4
  · rw [h5];exact valid5
  · rw [h6];exact valid6

theorem repSum (a b x:Nat):List.replicate (a+b) x=List.replicate a x++List.replicate b x:=by
  induction a with
  |zero=>simp
  |succ a ih=>rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih];rfl

theorem copies_nine (k n:Nat):copies (List.replicate k 9) n=List.replicate (k*n) 9:=by
  induction n with
  |zero=>simp [copies]
  |succ n ih=>simp only [copies,ih,Nat.mul_succ];rw [show k*n+k=k+k*n by omega,repSum]

theorem repJoin (a b:Nat)(s:List Nat):
   List.replicate a 9++(List.replicate b 9++s)=List.replicate (a+b) 9++s:=by rw [←List.append_assoc,←repSum]

theorem final_shape (u v:Nat):row 7 u v=⟨[2,4,13,10]++List.replicate (42+32*u+6*v) 9++[5],none⟩:=by
  have hP:segment (phase 7) 0 6=[2,4,13,10]++List.replicate 2 9:=by decide +kernel
  have hA:segment (phase 7) 6 38=List.replicate 32 9:=by decide +kernel
  have hM:segment (phase 7) 38 74=List.replicate 36 9:=by decide +kernel
  have hB:segment (phase 7) 74 80=List.replicate 6 9:=by decide +kernel
  have hS:(raw (phase 7)).drop 80=List.replicate 4 9++[5]:=by decide +kernel
  have hC:(phase 7).center=none:=by decide +kernel
  simp only [row,hP,hA,hM,hB,hS,hC,copies_nine,List.append_assoc,repJoin]
  congr 1
  rw [show 2+32*u+36+(6*v+4)=42+32*u+6*v by omega]

theorem safe_row (t u v:Nat)(ht:t≤7):
    (∃x∈(row t u v).pairs,9<x) ∧ (row t u v).pairs.head?≠some 11:=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7
  · subst t
    have hp:segment (phase 0) 0 6=[13, 8, 6, 18, 1, 0]:=by decide +kernel
    exact ⟨⟨13,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 1) 0 6=[4, 12, 14, 15, 10, 1]:=by decide +kernel
    exact ⟨⟨12,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 2) 0 6=[9, 5, 10, 12, 1, 3]:=by decide +kernel
    exact ⟨⟨10,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 3) 0 6=[18, 11, 1, 5, 3, 7]:=by decide +kernel
    exact ⟨⟨18,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 4) 0 6=[9, 11, 3, 6, 8, 10]:=by decide +kernel
    exact ⟨⟨11,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 5) 0 6=[10, 1, 5, 9, 14, 9]:=by decide +kernel
    exact ⟨⟨10,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 6) 0 6=[1, 2, 6, 15, 4, 4]:=by decide +kernel
    exact ⟨⟨15,by simp [row,hp],by decide⟩,by simp [row,hp]⟩
  · subst t
    have hp:segment (phase 7) 0 6=[2, 4, 13, 10, 9, 9]:=by decide +kernel
    exact ⟨⟨13,by simp [row,hp],by decide⟩,by simp [row,hp]⟩

theorem actual_safe (u v:Nat):∃ n,0<n∧
    (∀t,t≤7→Realizes (Lychrel196.orbit n t) (row t u v))∧
    (∀t,t≤7→¬Lychrel196.Palindrome (Lychrel196.orbit n (t+1))):=by
  obtain ⟨n,hn,h0⟩:=complete_numeric_realization (all_steps 0 u v (by decide))
  have h:∀t,t≤7→Realizes (Lychrel196.orbit n t) (row t u v):=by
    intro t
    induction t with
    |zero=>intro _;exact h0
    |succ t ih=>
      intro ht
      exact complete_numeric_step (all_steps t u v (by omega)) _ (ih (by omega))
  exact ⟨n,hn,h,fun t ht=>real_high_head_safe _ _ (h t ht) (safe_row t u v ht).1 (safe_row t u v ht).2⟩

#print axioms final_shape
#print axioms actual_safe
#print axioms all_steps
end Fusion196.AlternatingMarkerDeepAncestor
