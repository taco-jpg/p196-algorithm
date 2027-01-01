import MultiwallCutMacro

namespace Fusion196.BlockCutMacro
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase vals decode check check_sound)
set_option autoImplicit false
set_option warningAsError true

open Fusion196.MultiwallCutMacro (raw ports state segment labels endState extra)

def stretch (p:Phase) (a:Nat) (n:Nat→Nat):List (Nat×Nat)→List Nat
  | []=>(raw p).drop a
  | (b,m)::bs=>segment p a b++copies (segment p b (b+m)) (n b)++stretch p b n bs

def outStretch (p q:Phase) (a:Nat) (n:Nat→Nat):List (Nat×Nat)→List Nat
  | []=>((raw q).take (raw p).length).drop a
  | (b,m)::bs=>segment q a b++copies (segment q b (b+m)) (n b)++outStretch p q b n bs

def word (p:Phase) (n:Nat→Nat) (cs:List (Nat×Nat)):Word:=⟨stretch p 0 n cs,p.center⟩

def CutCheck (p q:Phase) (a:Nat) (s:State):List (Nat×Nat)→Prop
  | []=>check s (endState p) ((raw p).drop a)
        (((raw q).take (raw p).length).drop a) ((ports p).drop (a+1))=true ∧
      ((raw q).take (raw p).length).drop a++extra p=(raw q).drop a
  | (b,m)::bs=>check s (state p b) (segment p a b) (segment q a b) (labels p a b)=true ∧
      check (state p b) (state p b) (segment p b (b+m)) (segment q b (b+m)) (labels p b (b+m))=true ∧
      CutCheck p q b (state p b) bs

def cutDecidable (p q:Phase) (a:Nat) (s:State) : (cs:List (Nat×Nat))→Decidable (CutCheck p q a s cs)
  | []=>by unfold CutCheck;infer_instance
  | (b,m)::bs=>by
    unfold CutCheck
    letI:=cutDecidable p q b (state p b) bs
    infer_instance
instance (p q:Phase) (a:Nat) (s:State) (cs:List (Nat×Nat)):Decidable (CutCheck p q a s cs):=cutDecidable p q a s cs

theorem cut_walk (p q:Phase) (a:Nat) (s:State) (n:Nat→Nat) (cs:List (Nat×Nat))
    (h:CutCheck p q a s cs):
    Walk s (endState p) (stretch p a n cs) (outStretch p q a n cs) ∧
    outStretch p q a n cs++extra p=stretch q a n cs:=by
  induction cs generalizing a s with
  |nil=>
    exact ⟨check_sound _ _ _ _ _ h.1,h.2⟩
  |cons b bs ih=>
    rcases b with ⟨b,m⟩
    obtain ⟨hP,hT,hR⟩:=h
    obtain ⟨hW,hOut⟩:=ih b (state p b) hR
    refine ⟨appendWalk (appendWalk (check_sound _ _ _ _ _ hP)
        (repeatWalk (check_sound _ _ _ _ _ hT) (n b))) hW,?_⟩
    simp only [stretch,outStretch,List.append_assoc,hOut]

def Valid (p q:Phase) (cs:List (Nat×Nat)):Prop:=
  p.g≤1 ∧ CutCheck p q 0 (initial p.g) cs ∧
    Terminal (endState p) p.center ∧ terminalCenter (endState p) p.center=q.center
instance (p q:Phase) (cs:List (Nat×Nat)):Decidable (Valid p q cs):=by
  unfold Valid;infer_instance

theorem step_of_valid (p q:Phase) (cs:List (Nat×Nat)) (n:Nat→Nat)
    (h:Valid p q cs):CompleteStep (word p n cs) (word q n cs):=by
  obtain ⟨hg,hK,hT,hC⟩:=h
  obtain ⟨hW,hOut⟩:=cut_walk p q 0 (initial p.g) n cs hK
  exact ⟨p.g,endState p,_,hg,hW,hT,hOut,hC⟩

#print axioms cut_walk
#print axioms step_of_valid
end Fusion196.BlockCutMacro
