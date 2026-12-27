"""Pure source serialization of the retained selected220 certificate data.

No transition evaluator, model, query, Lean compiler, or old finite predicate
is executed. Every new ground proof remains an uninvoked Lean obligation.
"""
from pathlib import Path
import json,hashlib,re,math,shutil
R=Path('/workspace/scratch/494839441414');P=R/'semantic_third79_certificate_preparation'
O=P/'generated_late_delta_attempt01';assert not O.exists();O.mkdir()
S=O/'source/P196/W20ScalarT240';S.mkdir(parents=True)
N='Terminal53Stronger79LateDelta';NS='W20ScalarT240.'+N;M='P196.W20ScalarT240.'
OLD='Terminal53PersistentThreeColumnLateCut';CON='Terminal53Stronger79'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,obj):
    t=json.dumps(obj,ensure_ascii=False,indent=2)+'\n';(O/n).write_text(t);return pin(t)
raw=(P/'late_delta_selection/RESULT.json').read_bytes();data=json.loads(raw)
assert pin(raw)['git_blob']=='c4e8eae2dc74ce73e13fe28b4125b9f800bf3eec'
levels={x['phase']:x for x in data['levels']};assert set(levels)==set(range(53,66))
rows={s:levels[s]['rows'] for s in levels}
for s,qs in rows.items():
    assert qs==sorted(qs) and len(qs)==len({tuple(q) for q in qs})
    assert all(len(q)==levels[s]['depth'] and all(0<=v<=18 for v in q) for q in qs)
assert sum(map(len,rows.values()))==5313 and len(rows[53])==220 and all(not rows[s] for s in range(62,66))
def lit(q):return '['+','.join(map(str,q))+']'
def listlit(qs):return '['+',\n  '.join(lit(q) for q in qs)+']'
def tree(qs):
    if not qs:return '.empty'
    k=len(qs)//2
    return f'(.node {tree(qs[:k])} {lit(qs[k])} {tree(qs[k+1:])})'
def append_right(xs):
    assert xs
    return xs[0] if len(xs)==1 else xs[0]+' ++ ('+append_right(xs[1:])+')'
def combine(s,names,theorems,dst,guard):
    assert len(names)==len(theorems)>0
    if len(names)==1:return theorems[0]
    return f'append_sources {s} {names[0]} ({append_right(names[1:])}) {dst} ({guard})\n    ({theorems[0]}) ({combine(s,names[1:],theorems[1:],dst,guard)})'
sources=[];parts=[];groups=[];tree_data=[]
header='open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
def module(suffix,imports,body):
    name=N+suffix;text=''.join('import '+M+x+'\n' for x in imports)+'\nnamespace '+NS+'\n'+header+body+'\nend '+NS+'\n'
    path=S/(name+'.lean.txt');path.write_text(text)
    commands=re.findall(r'^#print axioms (.+)$',text,re.M)
    sources.append({'module':M+name,'path':str(path.relative_to(O)),**pin(text),'imports':[M+x for x in imports],'namespace':NS,'axiom_commands':[NS+'.'+x for x in commands],'source_print_commands':['#print axioms '+x for x in commands],'status':'NOT_INVOKED'})
    return name,text
module('Guards',[OLD+'Finite','Terminal53Stronger79ForestConsumer'],
    'def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal53Stronger79.terminalGuard s q\n\n'
    'theorem targetGuard_implies_old_head (s : Nat) (q : List Nat)\n'
    '    (h : targetGuard s q=true) :\n'
    '    Terminal53PersistentThreeColumnLateCut.headGuard s q=true := by\n'
    '  have hparts := Bool.and_eq_true.mp h\n'
    '  exact hparts.1\n\n#print axioms targetGuard_implies_old_head\n')
for s in range(53,66):
    name,text=module(f'Tree{s}',[N+'Guards'],
      f'def deltaTree{s} : PrefixTree :=\n  {tree(rows[s])}\n\n'
      f'def deltaAt{s} : List (List Nat) := members deltaTree{s}\n\n'
      f'def joined{s} : Forest :=\n  .join (.leaf {OLD}.tree{s}) (.leaf deltaTree{s})\n')
    tree_data.append({'phase':s,'depth':levels[s]['depth'],'rows':rows[s],'module':M+name,'source':pin(text),'old_tree_module':M+OLD+f'Tree{s}'})
for s in range(53,65):
    chunks=[rows[s][i:i+32] for i in range(0,len(rows[s]),32)];groupnames=[];groupproofs=[];groupmodules=[]
    for g,k in enumerate(range(0,len(chunks),8)):
        body='';pnames=[];pproofs=[]
        for p in range(k,min(k+8,len(chunks))):
            pn=f'partRows{s}_{p:03}';pt=f'partStep{s}_{p:03}';pnames.append(pn);pproofs.append(pt)
            block=f'def {pn} : List (List Nat) :=\n  {listlit(chunks[p])}\n\n'
            block+=f'theorem {pt} :\n    forestStepClaim {s} {pn} joined{s+1} (targetGuard {s+1}) := by\n  unfold forestStepClaim\n  decide +kernel\n\n#print axioms {pt}\n\n'
            body+=block;parts.append({'phase':s,'part':p,'source_rows':chunks[p],'row_count':len(chunks[p]),'both_actual_inlets':'Fin2','full_block':block,'block_pin':pin(block),'target':f'joined{s+1}','guard':f'targetGuard {s+1}','full_predicate':'partialEdgeB -> targetGuard -> forestContains','status':'NOT_INVOKED'})
        gn=f'groupRows{s}_{g:03}';gt=f'groupStep{s}_{g:03}';groupnames.append(gn);groupproofs.append(gt)
        body+=f'def {gn} : List (List Nat) :=\n  {append_right(pnames)}\n\n'
        body+=f'theorem {gt} :\n    forestStepClaim {s} {gn} joined{s+1} (targetGuard {s+1}) := by\n  exact {combine(s,pnames,pproofs,f"joined{s+1}",f"targetGuard {s+1}")}\n\n#print axioms {gt}\n'
        mod,text=module(f'Group{s}_{g:03}',[N+f'Tree{s+1}'],body);groupmodules.append(mod)
        groups.append({'phase':s,'group':g,'parts':list(range(k,min(k+8,len(chunks)))),'rows_name':gn,'step_name':gt,'append_expression':append_right(pnames),'explicit_right_association':True,'module':M+mod,'source':pin(text)})
    if chunks:
        body=f'theorem partition{s} : deltaAt{s}=\n    {append_right(groupnames)} := by\n  decide +kernel\n\n'
        body+=f'theorem deltaStep{s} :\n    forestStepClaim {s} deltaAt{s} joined{s+1} (targetGuard {s+1}) := by\n  rewrite [partition{s}]\n  exact {combine(s,groupnames,groupproofs,f"joined{s+1}",f"targetGuard {s+1}")}\n\n#print axioms partition{s}\n#print axioms deltaStep{s}\n\n'
    else:
        body=f'theorem deltaStep{s} :\n    forestStepClaim {s} deltaAt{s} joined{s+1} (targetGuard {s+1}) := by\n  intro c\n  rfl\n\n#print axioms deltaStep{s}\n\n'
    body+=f'theorem step{s} :\n    forestStepClaim {s} (forestMembers joined{s}) joined{s+1} (targetGuard {s+1}) := by\n'
    body+=f'  have oldTreeStep := from_tree_step {s} {OLD}.at{s} {OLD}.tree{s+1}\n    ({OLD}.headGuard {s+1}) {OLD}.step{s}\n'
    body+=f'  have oldGuardStep := {CON}.forest_step_strengthen_guard {s} {OLD}.at{s}\n    (.leaf {OLD}.tree{s+1}) ({OLD}.headGuard {s+1})\n    (targetGuard {s+1}) (targetGuard_implies_old_head {s+1}) oldTreeStep\n'
    body+=f'  have oldExtended := extend_right {s} {OLD}.at{s} (.leaf {OLD}.tree{s+1})\n    (.leaf deltaTree{s+1}) (targetGuard {s+1}) oldGuardStep\n'
    body+=f'  exact append_sources {s} {OLD}.at{s} deltaAt{s} joined{s+1}\n    (targetGuard {s+1}) oldExtended deltaStep{s}\n\n#print axioms step{s}\n'
    module(f'Step{s}',[N+f'Tree{s}',N+f'Tree{s+1}']+groupmodules,body)
module('Seeds',[N+'Tree53'],
    'def selected53 : List (List Nat) :=\n  '+listlit(rows[53])+'\n\n'
    'theorem selected53_eq : selected53=deltaAt53 := by\n  decide +kernel\n\n'
    'theorem selected53_length : selected53.length=220 := by\n  decide +kernel\n\n'
    'theorem selected53_mem (q : List Nat) (hq : q∈selected53) :\n    q∈forestMembers joined53 := by\n  rewrite [selected53_eq] at hq\n  exact List.mem_append.mpr (Or.inr hq)\n\n'
    '#print axioms selected53_eq\n#print axioms selected53_length\n#print axioms selected53_mem\n')
body='def forests : Nat → Forest\n'+''.join(f'  | {s} => joined{s}\n' for s in range(53,66))+'  | _ => .leaf .empty\n\n'
body+='theorem empty65 : forestMembers (forests 65)=[] := by\n  rfl\n\n'
body+='theorem steps (s : Nat) (hs0 : 53≤s) (hs64 : s≤64) :\n    forestStepClaim s (forestMembers (forests s)) (forests (s+1))\n      (Terminal53Stronger79.terminalGuard (s+1)) := by\n'
body+='  have hphase : '+' ∨ '.join(f's={s}' for s in range(53,65))+' := by omega\n'
body+='  rcases hphase with '+' | '.join('rfl' for _ in range(12))+'\n'
body+=''.join(f'  · exact step{s}\n' for s in range(53,65))
body+='\n#print axioms empty65\n#print axioms steps\n'
module('Finite',[N+f'Step{s}' for s in range(53,65)]+[N+'Seeds'],body)
module('Actual',[N+'Finite'],
    '/-- A concrete necessary restriction at the actual phase53 row. Upstream\n'
    'incoming and carry-context membership is not assumed or manufactured here. -/\n'
    'theorem caps_selected53_excluded\n'
    '    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n'
    '    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width) :\n'
    '    (rows.getD (b+53) []).take 7 ∉ selected53 := by\n'
    '  intro h\n'
    '  have impossible := Terminal53Stronger79.caps_late_negative_forest_excluded\n'
    '    width rows hc b hb hw15 forests steps empty65\n'
    '  exact impossible (selected53_mem _ h)\n\n#print axioms caps_selected53_excluded\n')
assert len(parts)==170 and len(groups)==24 and len(sources)==53
assert sum(x['row_count'] for x in parts)==5313
known={x['module']:i for i,x in enumerate(sources)}
for i,x in enumerate(sources):
    assert all(m not in known or known[m]<i for m in x['imports'])
shutil.copyfile(__file__,O/'generate_late_delta_sources.py')
index=save('SOURCE_INDEX.json',{'schema':'p196-stronger79-late-delta-source-index-v1','namespace':NS,'sources':sources,'build_order':[x['module'] for x in sources],'source_count':len(sources),'print_count':sum(len(x['axiom_commands']) for x in sources),'subject_status':'NOT_INVOKED','input_selection':pin(raw),'old_tree_steps_reproved':0,'query_calls':0,'native_calls':0})
partition=save('PARTITIONS.json',{'parts':parts,'groups':groups,'explicit_right_association':True,'saved_data_rows_exact':5313,'native_calls':0})
trees=save('TREES.json',{'records':tree_data,'physical_rows':5313,'old_tree_rows_reused':8118,'new_empty_from_phase':62,'old_and_new_terminal_empty_phase':65})
status=save('SOURCE_STATUS.json',{'status':'AUTHOR_SOURCE_FROZEN_PENDING_INDEPENDENT_REVIEW_AND_NATIVE','source_count':53,'finite_parts':170,'group_count':24,'new_rows':5313,'new_bit_obligations':10626,'selected_phase53':220,'old_tree_target_links':64,'whole_source_index':index,'partition_records':partition,'trees':trees,'current_forest_adapter':'d61c982b003c8807c2896e6b47460eea72e40b19','forest_adapter_peer':'11aaeecc8504135fde12064b56807b8d0168b5b7','pending_inherited_risk':'The old63 group/step append-combination source templates have the same unparenthesized-left-conjunction pattern as the recovered Step30 diagnostic. Native65 acceptance is unobserved here; no old source was altered. All new append expressions and append_sources combinations have explicit matching association.','upstream_original15_obligation':data['early_context_qualification'],'query_calls':0,'native_calls':0,'old_finite_predicates_evaluated':0})
print(json.dumps({'source_index':index,'partitions':partition,'trees':trees,'status':status,'sources':len(sources),'parts':len(parts),'groups':len(groups),'prints':sum(len(x['axiom_commands']) for x in sources)},indent=2))
