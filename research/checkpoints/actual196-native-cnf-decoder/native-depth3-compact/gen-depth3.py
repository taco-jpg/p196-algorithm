from pathlib import Path
import os,json,gzip,base64
outdir=Path(__file__).resolve().parent
os.chdir(outdir.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
def pipeline(rej,d):
 V,F=head_target(rej); data=[]
 for n in range(d):
  pre=gen_pre(V,F,cap=1500)
  assert pre is not None
  rows,U,G=pre;V,F,part,reps=mincert(U,G)
  data.append({'rows':rows,'raw_trans':U,'raw_final':G,'trans':V,'final':F,'map':part,'repr':reps})
  print('layer',n+1,'raw',len(U),'min',len(V))
 return data
layers=json.loads(json.dumps(pipeline({12},3)))
def ary(rows):
 return '#[\n'+',\n'.join('#['+','.join(('true' if x else 'false') if isinstance(x,bool) else str(x) for x in r)+']' for r in rows)+'\n]'
def rowary(rows):
 return '#[\n'+',\n'.join('['+','.join(f'({i},{m})' for i,m in s)+']' for s in rows)+'\n]'
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(imports,ns=ns):
 return ''.join('import '+m+'\n' for m in imports)+f'''namespace {ns}
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
'''
def end(ns=ns):return f'end {ns}\n'
def chunks(name,R,Q,body,chunk=10):
 # use kernel checks over small finite ranges, not a monolithic reduction
 txt=''; names=[]
 for i in range(0,R,chunk):
  k=min(chunk,R-i);nm=f'{name}_chunk{i}';names.append(nm)
  txt+=f'''theorem {nm} : ∀ (a : Fin {k}) (q : Fin {Q}),
    let i : Fin {R} := ⟨a.val+{i},by have := a.isLt; omega⟩
    {body} := by decide +kernel
'''
 txt+=f'''theorem {name} : ∀ (i : Fin {R}) (q : Fin {Q}), {body} := by
  intro i q
  have hbound := i.isLt
'''
 for j,i in enumerate(range(0,R,chunk)):
  k=min(chunk,R-i);p='  '+'  '*j
  if i+k<R:
   txt+=f'{p}by_cases hh{i} : i.val<{i+k}\n';p+='  ';txt+=p[:-2]+'· '
  else:txt+=p
  txt+=f'have hh : i.val-{i}<{k} := by omega\n'
  txt+=p+f'have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin {R}) = i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n'
  txt+=p+f'simpa only [he] using ({name}_chunk{i} ⟨i.val-{i},hh⟩ q)\n'
  if i+k<R:txt+=p[:-2]+'·\n'
 return txt,names
K=3;P='head12'
for n,lay in enumerate(layers,1):
 R=len(lay['rows']);L=len(lay['trans']);e=lay['rows'].index([]);m=lay['map'][e]
 txt=header(['HeadDepth3' if n==1 else f'Head12Layer{n-1}'])
 if n==1:
  txt+='def head12 : DFA 3 := headProbe (some 12)\n'
  # imported HeadDepth3 doesn't import FiniteHeadSignature, headProbe lives there; define own finite DFA
  txt=txt.replace('def head12 : DFA 3 := headProbe (some 12)','''def head12 : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if q=12 then 1 else 2 else a
  final a _ := decide (a.val ≠ 1)''')
 txt+=f'''
def rows{n}Data : Array (List (PreCell {K})) := {rowary(lay['rows'])}
def rawTr{n} : Array (Array Nat) := {ary(lay['raw_trans'])}
def rawRows{n} (a : Fin {R}) : List (PreCell {K}) := rows{n}Data[a.val]!
def rawStep{n} : Fin {R} → Nat → Fin {R} := arrStep (by decide) rawTr{n} {e}
theorem init{n} : rawRows{n} 0 = [init {P}] := by decide +kernel
theorem empty{n} : rawRows{n} {e} = [] := by decide +kernel
'''
 ch,nms=chunks(f'exact{n}',R,19,f'rawRows{n} (rawStep{n} i q.val) = nextSet {P} (rawRows{n} i) q.val',chunk=12)
 # aggregation nested by_cases via indentation above
 txt+=ch
 txt+=f'''def cert{n} : TableCert {P} {R} := tableOfArrays {P} (by decide) rawRows{n} rawStep{n} {e}
  init{n} empty{n} exact{n} (fun i q h => by simp [rawStep{n},arrStep,h])
def raw{n} : DFA {R} := filter {P} cert{n}
def minTr{n} : Array (Array Nat) := {ary(lay['trans'])}
def minFinal{n} : Array (Array Bool) := {ary(lay['final'])}
def min{n} : DFA {L} := arrDFA (by decide) minTr{n} minFinal{n} {m}
def map{n}Data : Array Nat := #[{','.join(map(str,lay['map']))}]
def map{n} : Fin {R} → Fin {L} := arrMap (by decide) map{n}Data
theorem map{n}_init : map{n} raw{n}.start = min{n}.start := by decide +kernel
theorem map{n}_empty : map{n} {e} = ({m} : Fin {L}) := by decide +kernel
'''
 for nm,Q,body in [(f'map{n}_step',19,f'map{n} (raw{n}.step i q.val) = min{n}.step (map{n} i) q.val'),(f'map{n}_final',11,f'raw{n}.final i (slotCenter q.val) = min{n}.final (map{n} i) (slotCenter q.val)')]:
  ch,cn=chunks(nm,R,Q,body,chunk=12);txt+=ch;nms+=cn
 txt+=f'''def quotient{n} : SelectorQuotient raw{n} min{n} :=
  quotientOfTables {P} cert{n} min{n} map{n} map{n}_init map{n}_step
    (fun a q h => by
      change map{n} (rawStep{n} a q) = arrStep (by decide : 0<{L}) minTr{n} {m} (map{n} a) q
      simp [rawStep{n},arrStep,h,map{n}_empty]) map{n}_final
    (fun a c h => by change arrFinal minFinal{n} a c = true; simp [arrFinal,h])
theorem selector{n}_exact (w : Word) : min{n}.accepts w ↔ ∀ v, Link w v → {P}.accepts v :=
  quotient_filter_exact {P} cert{n} min{n} quotient{n} w
'''
 for nm in [f'init{n}',f'empty{n}',f'exact{n}',f'map{n}_init',f'map{n}_empty',f'map{n}_step',f'map{n}_final',f'selector{n}_exact']+nms:txt+=f'#print axioms {nm}\n'
 (outdir/f'Head12Layer{n}.lean').write_text(txt+end());P=f'min{n}';K=L
# Reachable product order: base, depth3, depth2.
V=layers[2]['trans']; W=layers[1]['trans']; ids={(0,0,0):0};todo=deque(ids);rows=[];tr=[]
while todo:
 a,b,c=todo.popleft();rows.append((a,b,c));r=[]
 for q in range(19):
  t=T[a][q],V[b][q],W[c][q]
  if t not in ids:ids[t]=len(ids);todo.append(t)
  r.append(ids[t])
 tr.append(r)
K=len(rows);e=ids[(1,layers[2]['map'][layers[2]['rows'].index([])],layers[1]['map'][layers[1]['rows'].index([])])]
F=[A[a] for a,b,c in rows]
print('compact',K,'empty',e,rows[e])
g=graph(tr,F,cap=25000)
print('graph',g[0],len(g[1]),len(g[2]),g[3])
for x,y in zip(g[3],g[3][1:]):print(g[1][x,y])
win,wout=g[1][g[3][-2],g[3][-1]]
# Original NFA row path corresponding to exact scalar witness.
p=[(0,[])]
state=0
for q,o in zip(win[0],wout[0]):
 state=tr[state][q]
 p=[(j,ps+[(j,state)]) for i,ps in p for j,oo in stepRows(i,q) if oo==o]
paths=[ps for i,ps in p for extra,c in finishRows(i,win[1]) if extra is None and c==wout[1]]
print('counter path',paths)
assert paths
data={'layers':layers,'compactRows':rows,'compactTr':tr,'compactFinal':F,'empty':e,'chain':g[3],'witness':[win,wout],'path':paths[0]}
raw=json.dumps(data,separators=(',',':')).encode(); (outdir/'depth3-data.json.gz.b64').write_text(base64.b64encode(gzip.compress(raw,mtime=0)).decode()+'\n')
txt=header(['Head12Layer3'])
txt+=f'def compactRows : Array (Fin 54 × Fin 55 × Fin 11) := #[{",".join(f"({a},{b},{c})" for a,b,c in rows)}]\n'
txt+=f'def compactTr : Array (Array Nat) := {ary(tr)}\n'
txt+=f'''def decode (a : Fin {K}) : Fin 54 × Fin 55 × Fin 11 := compactRows[a.val]!
def compact : DFA {K} where
  positive := by decide
  step := arrStep (by decide) compactTr {e}
  final a c := learner54.final (decode a).1 c
theorem compact_init : decode compact.start = (learner54.start,min3.start,min2.start) := by decide +kernel
theorem compact_empty : decode {e} = {rows[e]} := by decide +kernel
#print axioms compact_init
#print axioms compact_empty
'''
(outdir/'Depth3CompactData.lean').write_text(txt+end())
# Chunk module generation: separate batches of at most 8 chunks, each 10 rows.
body='decode (compact.step i q.val) = (learner54.step (decode i).1 q.val,min3.step (decode i).2.1 q.val,min2.step (decode i).2.2 q.val)'
ch,nms=chunks('compact_step_small',K,19,body,chunk=10)
# split before final aggregate
aggreg=ch[ch.index('theorem compact_step_small :'):]
units=ch[:ch.index('theorem compact_step_small :')].split('theorem ')[1:]
for b in range(0,len(units),8):
 j=b//8+1;txt=header(['Depth3CompactData' if j==1 else f'Depth3CompactChunks{j-1}'])
 for u in units[b:b+8]:
  txt+='theorem '+u+f'#print axioms {u.split()[0]}\n'
 (outdir/f'Depth3CompactChunks{j}.lean').write_text(txt+end())
txt=header([f'Depth3CompactChunks{(len(units)+7)//8}'])+aggreg
m3,m2=rows[e][1:]
txt+=f'''theorem compact_step_all (a : Fin {K}) (q : Nat) :
    decode (compact.step a q) = (learner54.step (decode a).1 q,min3.step (decode a).2.1 q,min2.step (decode a).2.2 q) := by
  by_cases h : q<19
  · exact compact_step_small a ⟨q,h⟩
  · change decode (arrStep (by decide : 0<{K}) compactTr {e} a q) =
      (step54 (decode a).1 q,arrStep (by decide : 0<55) minTr3 {m3} (decode a).2.1 q,
        arrStep (by decide : 0<11) minTr2 {m2} (decode a).2.2 q)
    simp [arrStep,step54,h,compact_empty]
def compact_base_quotient : SelectorQuotient compact learner54 where
  map a := (decode a).1
  initial := congrArg Prod.fst compact_init
  step a q := congrArg Prod.fst (compact_step_all a q)
  final _ _ := rfl
theorem compact_language (w : Word) : compact.accepts w ↔ learner54.accepts w :=
  quotient_accepts compact learner54 compact_base_quotient w
theorem compact_decode_run (a : Fin {K}) (xs : List Nat) :
    decode (compact.run a xs) =
      (learner54.run (decode a).1 xs,min3.run (decode a).2.1 xs,min2.run (decode a).2.2 xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,DFA.run_cons,ih,compact_step_all]
theorem compact_profile (xs : List Nat) :
    decode (compact.run compact.start xs) =
      (learner54.run learner54.start xs,min3.run min3.start xs,min2.run min2.start xs) := by
  rw [compact_decode_run,compact_init]
#print axioms compact_step_small
#print axioms compact_step_all
#print axioms compact_language
#print axioms compact_decode_run
#print axioms compact_profile
'''
(outdir/'Depth3CompactExact.lean').write_text(txt+end())
