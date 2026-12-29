from pathlib import Path
import json
p=Path(__file__).resolve().parent; D=json.loads((p/'profile-special-data.json').read_text());N=len(D['node']);C=len(D['cells']);ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(imp): return f'import {imp}\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding\nopen NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def end():return f'end {ns}\n'
def v(x):
 if x is None:return 'none'
 if isinstance(x,bool):return str(x).lower()
 return str(x)
def tup(x):return '('+','.join(map(v,x))+')'
def ar(x):return '#['+','.join(map(v,x))+']'
def art(x):return '#['+','.join(map(tup,x))+']'
def chunk(name,R,extra,body,chunk=20):
 ss='';parts=[]
 for i in range(0,R,chunk):
  k=min(chunk,R-i);n=f'{name}_chunk{i}';parts.append(n)
  ss+=f'theorem {n} : ∀ (a : Fin {k}) {extra}, let i : Fin {R} := ⟨a.val+{i},by have := a.isLt; omega⟩; {body} := by decide +kernel\n#print axioms {n}\n'
 return ss,parts

def aggregate(name,R,extra,args,body,parts,chunk=20):
 # Use interval split, no large kernel evaluation.
 s=f'theorem {name} : ∀ (i : Fin {R}) {extra}, {body} := by\n  intro i {args}\n  have hbound := i.isLt\n'
 for j,i in enumerate(range(0,R,chunk)):
  k=min(chunk,R-i);ind='  '+'  '*j
  if i+k<R:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
  else:s+=ind
  s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin {R})=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨i.val-{i},hh⟩ {args})\n'
  if i+k<R:s+=ind[:-2]+'·\n'
 return s+f'#print axioms {name}\n'
# Small witness graph. Source and target use full exact original join, not an inferred compact table.
s=head('SparseFiberRank')+f'''def profile226 : DFA (223*4) := join compact min1
def profileProject (x : Fin (223*4)) : Fin 223 := (unpack min1.positive x).1
abbrev ProfileNodes := {N}
abbrev ProfileCells := {C}
def profileNodeData : Array (JointCell (223*4)) := {art(D['node'])}
def profileParentData : Array (Fin ProfileNodes × Nat × Nat) := {art(D['parent'])}
def profileMarkedData : Array Bool := {ar(D['marked'])}
def profilePredData : Array (Fin ProfileNodes × Nat × Nat) := {art(D['pred'])}
def profileNode (i : Fin ProfileNodes) := profileNodeData[i.val]!
def profileParent (i : Fin ProfileNodes) := profileParentData[i.val]!
def profileMarked (i : Fin ProfileNodes) := profileMarkedData[i.val]!
def profilePred (i : Fin ProfileNodes) := profilePredData[i.val]!
def profileArc (a b : JointCell (223*4)) (q o : Nat) : Prop := q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ profile226.step a.2.1 q=b.2.1 ∧ profile226.step a.2.2 o=b.2.2
instance decProfileArc (a b : JointCell (223*4)) (q o : Nat) : Decidable (profileArc a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ profile226.step a.2.1 q=b.2.1 ∧ profile226.step a.2.2 o=b.2.2))
def profileReachCheck (i : Fin ProfileNodes) : Prop := i.val=0 ∨ ((profileParent i).1.val<i.val ∧ profileArc (profileNode (profileParent i).1) (profileNode i) (profileParent i).2.1 (profileParent i).2.2)
instance decProfileReachCheck (i : Fin ProfileNodes) : Decidable (profileReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ ((profileParent i).1.val<i.val ∧ profileArc (profileNode (profileParent i).1) (profileNode i) (profileParent i).2.1 (profileParent i).2.2)))
def profilePredCheck (i : Fin ProfileNodes) : Prop := profileMarked i=true → profileMarked (profilePred i).1=true ∧ profileArc (profileNode (profilePred i).1) (profileNode i) (profilePred i).2.1 (profilePred i).2.2
instance decProfilePredCheck (i : Fin ProfileNodes) : Decidable (profilePredCheck i) := inferInstanceAs (Decidable (profileMarked i=true → profileMarked (profilePred i).1=true ∧ profileArc (profileNode (profilePred i).1) (profileNode i) (profilePred i).2.1 (profilePred i).2.2))
theorem profile_origin : profileNode 0 = TerminalGraph.origin profile226 := by decide +kernel
#print axioms profile_origin
'''
for name,body in [('profile_reach_cert','profileReachCheck i'),('profile_pred_cert','profilePredCheck i')]:
 ss,parts=chunk(name,N,'',body,15);s+=ss+aggregate(name,N,'','',body,parts,15)
s+='''theorem profile_arc_succ {a b : JointCell (223*4)} {q o : Nat} (h : profileArc a b q o) : b ∈ TerminalGraph.succ profile226 a :=
  (TerminalGraph.succ_iff profile226 a b).2 ⟨q,h.1,(b.1.val,o),h.2.1,rfl,h.2.2.1,h.2.2.2⟩
theorem profile_node_reachable (i : Fin ProfileNodes) : TerminalGraph.Reach profile226 (profileNode i) := by
  have H : ∀ n : Nat, ∀ a : Fin ProfileNodes, a.val=n → TerminalGraph.Reach profile226 (profileNode a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases profile_reach_cert a with hz|⟨hp,ha⟩
      · have hz' : a=0 := Fin.ext hz
        rw [hz',profile_origin]
        exact ProductTest.Saturate.Walk.start
      · exact ProductTest.Saturate.Walk.more (ih _ (by omega) _ rfl) (decide_eq_true (profile_arc_succ ha))
  exact H i.val i rfl
theorem profile_node_cofinal (i : Fin ProfileNodes) (hi : profileMarked i=true) : Cofinal profile226 (profileNode i) := by
  let P : JointCell (223*4) → Prop := fun a => ∃ j, profileMarked j=true ∧ profileNode j=a
  apply cofinal_of_predecessor profile226 P
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact profile_node_reachable j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨hm,hp⟩ := profile_pred_cert j hj
    exact ⟨profileNode (profilePred j).1,⟨(profilePred j).1,hm,rfl⟩,profile_arc_succ hp⟩
  · exact ⟨i,hi,rfl⟩
#print axioms profile_arc_succ
#print axioms profile_node_reachable
#print axioms profile_node_cofinal
'''
(p/'ProfileSpecialNodes.lean').write_text(s+end())
# path cell lookup, every edge selected, exact output terminal positions.
edgeExpr='#['+','.join(f'({i},{n},'+('none' if e is None else f'some {e}')+f',{c})' for i,n,e,c in D['edges'])+']'
s=head('ProfileSpecialNodes')+f'''def profileCellData : Array (FinalCell (223*4)) := {art(D['cells'])}
def profileEdgeData : Array (Fin ProfileCells × Fin ProfileNodes × Option Nat × Fin 11) := {edgeExpr}
def profileCell (i : Fin ProfileCells) := profileCellData[i.val]!
def profileEdge (i : Fin ProfileCells) := profileEdgeData[i.val]!
def profileNext (i : Fin ProfileCells) := (profileEdge i).1
def profileTermNode (i : Fin ProfileCells) := (profileEdge i).2.1
def profileExtra (i : Fin ProfileCells) := (profileEdge i).2.2.1
def profileSlot (i : Fin ProfileCells) := (profileEdge i).2.2.2
def profilePathCheck (i : Fin ProfileCells) : Prop := allowed profile226 (profileCell i)=false ∨
  ((profileNext i).val<i.val ∧ profileMarked (profileTermNode i)=true ∧
    (profileNode (profileTermNode i)).2.1=(profileCell i).1 ∧
    FinishRow.mk (profileExtra i) (profileSlot i).val ∈ finishRows (profileNode (profileTermNode i)).1.val (profileCell i).2.val ∧
    (profile226.run (profileNode (profileTermNode i)).2.2 (profileExtra i).toList,profileSlot i)=profileCell (profileNext i))
instance decProfilePathCheck (i : Fin ProfileCells) : Decidable (profilePathCheck i) := inferInstanceAs (Decidable (allowed profile226 (profileCell i)=false ∨
  ((profileNext i).val<i.val ∧ profileMarked (profileTermNode i)=true ∧
    (profileNode (profileTermNode i)).2.1=(profileCell i).1 ∧
    FinishRow.mk (profileExtra i) (profileSlot i).val ∈ finishRows (profileNode (profileTermNode i)).1.val (profileCell i).2.val ∧
    (profile226.run (profileNode (profileTermNode i)).2.2 (profileExtra i).toList,profileSlot i)=profileCell (profileNext i))))
'''
ss,parts=chunk('profile_path_cert',C,'','profilePathCheck i',15);s+=ss+aggregate('profile_path_cert',C,'','','profilePathCheck i',parts,15)
s+='''theorem profile_path_bad (i : Fin ProfileCells) : CofinalBad profile226 (profileCell i) := by
  have H : ∀ n : Nat, ∀ a : Fin ProfileCells, a.val=n → CofinalBad profile226 (profileCell a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases profile_path_cert a with hb|⟨hl,hm,hin,hfin,hout⟩
      · exact CofinalBad.denied hb
      · have hco := cofinal_terminal profile226 (profileNode (profileTermNode a))
          (profile_node_cofinal (profileTermNode a) hm) (profileCell a).2
          ⟨profileExtra a,(profileSlot a).val⟩ hfin (profileSlot a).isLt
        change CofinalLink profile226 ((profileNode (profileTermNode a)).2.1,(profileCell a).2)
          (profile226.run (profileNode (profileTermNode a)).2.2 (profileExtra a).toList,profileSlot a) at hco
        rw [hin,hout] at hco
        exact CofinalBad.prior hco (ih _ (by omega) _ rfl)
  exact H i.val i rfl
#print axioms profile_path_bad
'''
for k in [25,26,27,89,91]:
 tab=[i for x,z,i in D['special'] if x==k];assert len(tab)==11
 s+=f'def profileSpecial{k} : Array (Fin ProfileCells) := {ar(tab)}\ntheorem profile_special{k}_cell (z : Fin 11) : profileCell profileSpecial{k}[z.val]! = ({k},z) := by revert z; decide +kernel\n#print axioms profile_special{k}_cell\ntheorem profile_special{k}_bad (z : Fin 11) : CofinalBad profile226 ({k},z) := by rw [←profile_special{k}_cell z]; exact profile_path_bad _\n#print axioms profile_special{k}_bad\n'
(p/'ProfileSpecialPaths.lean').write_text(s+end())
# Fiber proof use concrete base step/observer step; special rows hard-coded.
a=[ar[0] for ar in D['fiber']]
s=head('ProfileSpecialPaths')+f'''def profileFiberDefault : Array (Fin 4) := {ar(a)}
def profileFiber (a : Fin 223) : List (Fin 4) := if a=6 then [1,2,3] else if a=22 then [1,3] else [profileFiberDefault[a.val]!]
def profileFiberCheck (a : Fin 223) (q : Fin 19) : Prop := ∀ b : Fin 4, b∈profileFiber a → min1.step b q.val∈profileFiber (compact.step a q.val)
instance decProfileFiberCheck (a : Fin 223) (q : Fin 19) : Decidable (profileFiberCheck a q) := inferInstanceAs (Decidable (∀ b : Fin 4, b∈profileFiber a → min1.step b q.val∈profileFiber (compact.step a q.val)))
theorem profile_fiber_init : min1.start∈profileFiber compact.start := by decide +kernel
#print axioms profile_fiber_init
'''
(p/'ProfileFiberData.lean').write_text(s+end())
ss,parts=chunk('profile_fiber_cert',223,'(q : Fin 19)','profileFiberCheck i q',10)
# split chunks into batches to permit fair queue, no giant source compile.
import re
bits=re.findall(r'theorem .*?\n#print axioms .*?\n',ss,re.S)
for i in range(0,len(bits),4):
 (p/f'ProfileFiberChecks{i//4+1}.lean').write_text(head('ProfileFiberData')+''.join(bits[i:i+4])+end())
imports=''.join(f'import ProfileFiberChecks{i+1}\n' for i in range((len(bits)+3)//4));s=head('ProfileFiberChecks1').replace('import ProfileFiberChecks1\n',imports)+aggregate('profile_fiber_cert',223,'(q : Fin 19)','q','profileFiberCheck i q',parts,10)
s+='''theorem profile_fiber_step (a : Fin 223) (b : Fin 4) (q : Nat) (h : b∈profileFiber a) :
    min1.step b q∈profileFiber (compact.step a q) := by
  by_cases hq : q<19
  · exact profile_fiber_cert a ⟨q,hq⟩ b h
  · change arrStep (by decide : 0<4) minTr1 1 b q∈profileFiber (arrStep (by decide : 0<223) compactTr 1 a q)
    simp only [arrStep,if_neg hq]
    decide +kernel

theorem profile_fiber_run (a : Fin 223) (b : Fin 4) (xs : List Nat) (h : b∈profileFiber a) :
    min1.run b xs ∈ profileFiber (compact.run a xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (profile_fiber_step a b q h)

theorem profile_real_pairs (x : FinalCell (223*4)) (h : RealizedCell profile226 x) :
    ∃ a : Fin 223, ∃ b : Fin 4, x.1=pack a b ∧ b∈profileFiber a := by
  obtain ⟨xs,he⟩ := h
  refine ⟨compact.run compact.start xs,min1.run min1.start xs,?_,profile_fiber_run _ _ xs profile_fiber_init⟩
  rw [←he]
  exact (congrArg (fun s => profile226.run s xs) (join_start compact min1)).trans (join_run compact min1 _ _ xs)

def profileSpecial (x : FinalCell (223*4)) : Prop := profileProject x.1=6 ∨ profileProject x.1=22

theorem profile_special_bad (x : FinalCell (223*4)) (hr : RealizedCell profile226 x) (hs : profileSpecial x) : CofinalBad profile226 x := by
  obtain ⟨a,b,he,hb⟩ := profile_real_pairs x hr
  have hp : profileProject x.1=a := by rw [he]; exact congrArg Prod.fst (unpack_pack min1.positive a b)
  unfold profileSpecial at hs
  rw [hp] at hs
  rcases hs with rfl|rfl
  · have H : b=1 ∨ b=2 ∨ b=3 := by simpa [profileFiber] using hb
    rcases H with rfl|rfl|rfl
    · exact (show x=(25,x.2) from Prod.ext he rfl) ▸ profile_special25_bad x.2
    · exact (show x=(26,x.2) from Prod.ext he rfl) ▸ profile_special26_bad x.2
    · exact (show x=(27,x.2) from Prod.ext he rfl) ▸ profile_special27_bad x.2
  · have H : b=1 ∨ b=3 := by simpa [profileFiber] using hb
    rcases H with rfl|rfl
    · exact (show x=(89,x.2) from Prod.ext he rfl) ▸ profile_special89_bad x.2
    · exact (show x=(91,x.2) from Prod.ext he rfl) ▸ profile_special91_bad x.2

theorem profile_unique (x y : FinalCell (223*4)) (hx : RealizedCell profile226 x) (hy : RealizedCell profile226 y)
    (hs : ¬ profileSpecial x) (he : cellProject profileProject x=cellProject profileProject y) : x=y := by
  obtain ⟨a,b,hx1,hb⟩ := profile_real_pairs x hx
  obtain ⟨a',b',hy1,hb'⟩ := profile_real_pairs y hy
  have hp : profileProject x.1=a := by rw [hx1]; exact congrArg Prod.fst (unpack_pack min1.positive a b)
  have hp' : profileProject y.1=a' := by rw [hy1]; exact congrArg Prod.fst (unpack_pack min1.positive a' b')
  have ha : a=a' := hp.symm.trans ((congrArg Prod.fst he).trans hp')
  rw [←ha] at hy1 hb'
  have hz : x.2=y.2 := congrArg (fun z : FinalCell 223 => z.2) he
  unfold profileSpecial at hs
  rw [hp] at hs
  have h6 : a≠6 := fun h => hs (Or.inl h)
  have h22 : a≠22 := fun h => hs (Or.inr h)
  have hbb : b=b' := by
    simp [profileFiber,h6,h22] at hb hb'
    exact hb.trans hb'.symm
  apply Prod.ext
  · rw [hx1,hy1,hbb]
  · exact hz

#print axioms profile_fiber_step
#print axioms profile_fiber_run
#print axioms profile_real_pairs
#print axioms profile_special_bad
#print axioms profile_unique
'''
# explicit substitution equality use rw instead of dependent transport.
s=s.replace('exact (show x=(25,x.2) from Prod.ext he rfl) ▸ profile_special25_bad x.2','rw [show x=(25,x.2) from Prod.ext he rfl]; exact profile_special25_bad _')
for k in [26,27,89,91]:s=s.replace(f'exact (show x=({k},x.2) from Prod.ext he rfl) ▸ profile_special{k}_bad x.2',f'rw [show x=({k},x.2) from Prod.ext he rfl]; exact profile_special{k}_bad _')
(p/'ProfileFiberExact.lean').write_text(s+end())
