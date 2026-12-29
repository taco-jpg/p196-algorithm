"""Generate compressed exact cross eligibility (head1 class14 × center2).
Scalar BFS is proposal only; Lean checks all class transitions and mask gates.
"""
from pathlib import Path
import json
from collections import defaultdict,deque
p=Path(__file__).resolve().parent;H=json.loads((p/'head1-table-data.json').read_text())['miniTr'];C=json.loads((p/'center-tables-data.json').read_text())['2']['minTransitions'];s={(0,0)};q=deque(s);fib=defaultdict(set)
while q:
 a,b=q.popleft();fib[a].add(b)
 for j in range(19):
  v=H[a][j],C[b][j]
  if v not in s:s.add(v);q.append(v)
uniq=list(dict.fromkeys(tuple(sorted(fib[i])) for i in range(29)));mp=[uniq.index(tuple(sorted(fib[i]))) for i in range(29)];rep={}
for i,k in enumerate(mp):rep.setdefault(k,i)
tr=[[mp[H[rep[k]][q]] for q in range(19)] for k in range(len(uniq))];assert all(tr[mp[i]][q]==mp[H[i][q]] for i in range(29) for q in range(19));masks=[sum(1<<c for c in xs) for xs in uniq];assert len(uniq)==14 and sum(map(len,uniq))==373
D={'headClass':mp,'classTr':tr,'crossMembers':uniq,'masks':masks,'rawPairs':len(s)};(p/'combined-cross-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(ims):return ''.join('import '+i+'\n' for i in ims)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 40000\n'
def write(n,s):(p/(n+'.lean')).write_text(s+f'end {ns}\n')
def ar(x):return '#['+','.join(map(str,x))+']'
s=header(['Center2CofinalResult'])+f'''def crossClassMapData : Array Nat := {ar(mp)}
def crossClassMap : Fin 29 → Fin 14 := arrMap (by decide) crossClassMapData
def crossClassTr : Array (Array Nat) := #[\n{','.join(map(ar,tr))}\n]
def crossClassDFA : DFA 14 where
  positive := by decide
  step := arrStep (by decide) crossClassTr 1
  final _ _ := true
def crossMembersData : Array (List (Fin 145)) := #[\n{','.join('['+','.join(map(str,x))+']' for x in uniq)}\n]
def crossMembers (k : Fin 14) : List (Fin 145) := crossMembersData[k.val]!
def crossMasks : Array Nat := {ar(masks)}
def crossMask (k : Fin 14) : Nat := crossMasks[k.val]!
def crossAllowed (k : Fin 14) (c : Fin 145) : Bool := (crossMask k).testBit c.val

def crossMaskOf : List (Fin 145) → Nat
  | [] => 0
  | c::cs => (2^c.val) ||| crossMaskOf cs

theorem crossMaskOf_mem (xs : List (Fin 145)) (c : Fin 145) :
    (crossMaskOf xs).testBit c.val=true ↔ c∈xs := by
  induction xs with
  | nil => simp [crossMaskOf]
  | cons b bs ih =>
    simp only [crossMaskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩ Iff.rfl

theorem crossMask_exact : ∀ (k : Fin 14), crossMask k=crossMaskOf (crossMembers k) := by decide +kernel

theorem crossAllowed_iff (k : Fin 14) (c : Fin 145) : crossAllowed k c=true ↔ c∈crossMembers k := by
  unfold crossAllowed
  rw [crossMask_exact]
  exact crossMaskOf_mem _ _

theorem cross_class_init : crossClassMap fullHead29.start=crossClassDFA.start := by decide +kernel
theorem cross_class_empty : crossClassMap 1=1 := by decide +kernel
theorem cross_class_step_small : ∀ (a : Fin 29) (q : Fin 19),
    crossClassMap (fullHead29.step a q.val)=crossClassDFA.step (crossClassMap a) q.val := by decide +kernel

theorem cross_class_step (a : Fin 29) (q : Nat) :
    crossClassMap (fullHead29.step a q)=crossClassDFA.step (crossClassMap a) q := by
  by_cases hq : q<19
  · exact cross_class_step_small a ⟨q,hq⟩
  · change crossClassMap (arrStep (by decide : 0<29) fullHeadTr 1 a q)=arrStep (by decide : 0<14) crossClassTr 1 (crossClassMap a) q
    simp only [arrStep,if_neg hq,cross_class_empty]

def crossClassQuotient : SelectorQuotient fullHead29 crossClassDFA where
  map := crossClassMap
  initial := cross_class_init
  step := cross_class_step
  final _ _ := rfl

def crossTransitionMask (k : Fin 14) (q : Fin 19) : Nat :=
  crossMaskOf ((crossMembers k).map (fun c => c2Min.step c q.val))

def CrossMaskGate (k : Fin 14) (q : Fin 19) : Prop :=
  let m := crossTransitionMask k q
  m &&& crossMask (crossClassDFA.step k q.val)=m
instance decCrossMaskGate (k : Fin 14) (q : Fin 19) : Decidable (CrossMaskGate k q) :=
  inferInstanceAs (Decidable (crossTransitionMask k q &&& crossMask (crossClassDFA.step k q.val)=crossTransitionMask k q))

/-- One exact bitmask inclusion verifies ALL center2 members of one
    cross-fiber class for this input symbol. -/
theorem crossMaskGate_sound (k : Fin 14) (q : Fin 19) (c : Fin 145)
    (hg : CrossMaskGate k q) (hc : crossAllowed k c=true) :
    crossAllowed (crossClassDFA.step k q.val) (c2Min.step c q.val)=true := by
  have hm : c2Min.step c q.val∈(crossMembers k).map (fun x => c2Min.step x q.val) :=
    List.mem_map.mpr ⟨c,(crossAllowed_iff k c).1 hc,rfl⟩
  have ht : (crossTransitionMask k q).testBit (c2Min.step c q.val).val=true :=
    (crossMaskOf_mem _ _).2 hm
  have hh := congrArg (fun n : Nat => n.testBit (c2Min.step c q.val).val) hg
  change (crossTransitionMask k q &&& crossMask (crossClassDFA.step k q.val)).testBit (c2Min.step c q.val).val = (crossTransitionMask k q).testBit (c2Min.step c q.val).val at hh
  rw [Nat.testBit_and,ht] at hh
  simpa [crossAllowed] using hh

#print axioms crossMaskOf_mem
#print axioms crossMask_exact
#print axioms crossAllowed_iff
#print axioms cross_class_init
#print axioms cross_class_empty
#print axioms cross_class_step_small
#print axioms cross_class_step
#print axioms crossMaskGate_sound
'''
write('CombinedCrossData',s);mods=[];parts=[]
# Small singleton class / q ranges. Dense class11 uses 2 letters per proof;
# other classes >=40 members 4 letters, small classes all19. All no large scans.
for k,x in enumerate(uniq):
 chunk=2 if len(x)>=100 else 4 if len(x)>=40 else 19
 for q in range(0,19,chunk):
  m=min(chunk,19-q);n=f'cross_mask_gate_{k}_{q}';parts.append((k,q,m,n));name=f'CombinedCrossGate{k}Q{q}';mods.append(name)
  write(name,header(['CombinedCrossData'])+f'theorem {n} : ∀ (a : Fin {m}), let q : Fin 19 := ⟨a.val+{q},by have := a.isLt; omega⟩; CrossMaskGate {k} q := by decide +kernel\n#print axioms {n}\n')
s=header(mods)+'theorem cross_mask_gate_all : ∀ (k : Fin 14) (q : Fin 19), CrossMaskGate k q := by\n  intro k q\n  have hk := k.isLt\n'
for j in range(14):
 ind='  '+'  '*j
 if j<13:s+=f'{ind}by_cases hh{j} : k.val<{j+1}\n';ind+='  ';s+=ind[:-2]+'· '
 else:s+=ind
 s+=f'have he : k=({j}:Fin 14) := Fin.ext (by omega)\n{ind}rw [he]\n{ind}have hq := q.isLt\n'
 ps=[(o,m,n) for k,o,m,n in parts if k==j]
 for u,(o,m,n) in enumerate(ps):
  ii=ind+'  '*u
  if o+m<19:s+=f'{ii}by_cases hq{o} : q.val<{o+m}\n';ii+='  ';s+=ii[:-2]+'· '
  else:s+=ii
  s+=f'have hh : q.val-{o}<{m} := by omega\n{ii}have heq : (⟨(q.val-{o})+{o},by omega⟩ : Fin 19)=q := Fin.ext (by change q.val-{o}+{o}=q.val; omega)\n{ii}simpa only [heq] using ({n} ⟨q.val-{o},hh⟩)\n'
  if o+m<19:s+=ii[:-2]+'·\n'
 if j<13:s+=ind[:-2]+'·\n'
s+='''#print axioms cross_mask_gate_all

theorem cross_allowed_start : crossAllowed (crossClassMap fullHead29.start) c2Min.start=true := by decide +kernel

theorem cross_allowed_step (h : Fin 29) (c : Fin 145) (q : Nat)
    (hc : crossAllowed (crossClassMap h) c=true) :
    crossAllowed (crossClassMap (fullHead29.step h q)) (c2Min.step c q)=true := by
  rw [cross_class_step]
  by_cases hq : q<19
  · exact crossMaskGate_sound _ ⟨q,hq⟩ c (cross_mask_gate_all _ ⟨q,hq⟩) hc
  · change crossAllowed (arrStep (by decide : 0<14) crossClassTr 1 (crossClassMap h) q) (arrStep (by decide : 0<145) c2Tr 1 c q)=true
    simp only [arrStep,if_neg hq]
    decide

theorem cross_allowed_run (h : Fin 29) (c : Fin 145) (xs : List Nat)
    (hc : crossAllowed (crossClassMap h) c=true) :
    crossAllowed (crossClassMap (fullHead29.run h xs)) (c2Min.run c xs)=true := by
  induction xs generalizing h c with
  | nil => exact hc
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (cross_allowed_step h c q hc)

theorem cross_allowed_reached (xs : List Nat) :
    crossAllowed (crossClassMap (fullHead29.run fullHead29.start xs)) (c2Min.run c2Min.start xs)=true :=
  cross_allowed_run _ _ xs cross_allowed_start

#print axioms cross_allowed_start
#print axioms cross_allowed_step
#print axioms cross_allowed_run
#print axioms cross_allowed_reached
''';write('CombinedCrossExact',s);(p/'combined-cross-modules.txt').write_text('\n'.join(['CombinedCrossData']+mods+['CombinedCrossExact'])+'\n');print('cross gate modules',len(mods),'data bytes',len(D['masks']))
