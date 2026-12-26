from pathlib import Path
import hashlib,json,re

ROOT=Path('/workspace/scratch/494839441414')
SUB=ROOT/'semantic_terminal79_finite_preparation/generated_attempt01'
OUT=Path(__file__).resolve().parent
count=0
def ck(v,label):
 global count
 count+=1
 if not v: raise AssertionError(label)
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def rd(n):return json.loads((SUB/n).read_text())

idx=rd('SOURCE_INDEX.json');decl=rd('DECLARATIONS.json')['records'];api=rd('PUBLIC_API.json');ph=rd('PHASE_ROWS.json');parts=rd('PARTITIONS.json')
raw=json.loads((ROOT/'semantic_terminal79_execution/RESULT_DATA.json').read_text())
ck(raw['complete'] is True,'complete original')
ck(pin((ROOT/'semantic_terminal79_execution/RESULT_DATA.json').read_bytes())['git_blob']=='87fdda6fbeb1a099f25bee6136ca2c890f34ff43','exact original')
ck(len(idx['files'])==126 and len(decl)==1659 and api['count']==67,'scope counts')
ns='W20ScalarT240.Terminal65FourPrefixThrough79'
byname={d['name']:d for d in decl};ck(len(byname)==len(decl),'no duplicate declarations')
files={f['module']:f for f in idx['files']};content={};reviewed=[]
seen={d['module'] for d in idx['dependencies']}
for module in idx['build_order']:
 f=files[module];b=(SUB/f['path']).read_bytes();s=b.decode();content[module]=s
 ck(pin(b)=={k:f[k] for k in ['git_blob','bytes','sha256']},'source identity '+module)
 im=re.findall(r'^import\s+(\S+)',s,re.M);ck(im==f['imports'] and all(x in seen for x in im),'full import order '+module)
 ck(s.count('namespace '+ns+'\n')==1 and s.rstrip().endswith('end '+ns),'namespace '+module)
 ck(not re.search(r'\b(sorry|admit|native_decide)\b',s),'no placeholders '+module)
 ck(not re.search(r'^\s*(axiom|constant)\s+',s,re.M),'no new axiom '+module)
 prints=re.findall(r'^#print axioms (.+)$',s,re.M)
 ck(['#print axioms '+n for n in prints]==f['print_commands'],'all print commands '+module)
 ck([ns+'.'+n for n in prints]==f['printed_declarations'],'full print names '+module)
 seen.add(module);reviewed.append({'module':module,'pin':pin(b),'declarations':sum(d['module']==module for d in decl),'prints':len(prints)})
ck(sum(x['prints'] for x in reviewed)==1020,'all1020 print obligations')
for d in decl:
 b=content[d['module']].encode();tag=d['qualified_name']
 ck(d['qualified_name']==ns+'.'+d['name'],'qualified declaration '+tag)
 ck(pin(b)==d['source'],'declaration source '+tag)
 ck(b[d['start_byte']:d['end_byte']].decode()==d['full'],'complete declaration interval '+tag)
 for k in ['type','body','full']:ck(pin(d[k])==d[k+'_pin'],k+' pin '+tag)
for d in api['records']:ck(d==byname[d['name']],'complete public interface '+d['name'])

phase_map={x['phase']:x for x in ph['phases']}
dead_count=0
for layer in raw['layers']:
 s=layer['phase'];dead=sorted(q for q,l in zip(layer['rows'],layer['live']) if not l)
 ck(phase_map[s]['rows']==dead,'all negative rows '+str(s))
 d=byname['deadTree'+str(s)]
 literals=[json.loads(q) for q in re.findall(r'\[(?:\d+,)*\d+\]',d['body'])]
 ck(literals==dead,'all literal tree values '+str(s))
 ck(d['body'].count('.node')==len(dead) and d['body'].count('.empty')==len(dead)+1,'binary tree shape '+str(s))
 ck(byname['deadAt'+str(s)]['body'].strip()=='members deadTree'+str(s),'tree membership alias '+str(s))
 dead_count+=len(dead)
live=sorted(r['prefix'] for r in raw['roots'] if r['feasible'])
ck(ph['live65']==live and len(live)==45,'exact live45 set')
ck([json.loads(q) for q in re.findall(r'\[(?:\d+,)*\d+\]',byname['liveTree65']['body'])]==live,'literal live tree')
ck(byname['live65']['body'].strip()=='members liveTree65','live membership alias')
ck(dead_count==16868,'all dead-state total')
for s in range(65,79):
 ps=[p for p in parts['parts'] if p['phase']==s];gs=[g for g in parts['groups'] if g['phase']==s]
 ck([q for p in ps for q in p['rows']]==phase_map[s]['rows'],'complete part coverage '+str(s))
 ck([q for g in gs for q in g['rows']]==phase_map[s]['rows'],'complete group coverage '+str(s))
 for p in ps:
  ck(1<=len(p['rows'])<=32,'bounded part '+p['source'])
  ck(json.loads(byname[p['source']]['body'].strip())==p['rows'],'literal part '+p['source'])
  expected=f"theorem {p['theorem']} :\n    treeStepClaim {s} {p['source']} deadTree{s+1} (headGuard {s+1})"
  ck(byname[p['theorem']]['type']==expected,'exact closed part statement '+p['theorem'])
  ck(byname[p['theorem']]['body'].strip()=='unfold treeStepClaim\n  decide +kernel','kernel-only complete part '+p['theorem'])
 for g in gs:
  selected=[p for p in ps if p['part'] in g['parts']]
  ck(byname[g['source']]['body'].strip()==' ++ '.join(p['source'] for p in selected),'exact group concatenation '+g['source'])
  ck([q for p in selected for q in p['rows']]==g['rows'],'exact group partition '+g['source'])
  expected=f"theorem {g['theorem']} :\n    treeStepClaim {s} {g['source']} deadTree{s+1} (headGuard {s+1})"
  ck(byname[g['theorem']]['type']==expected,'exact group claim '+g['theorem'])
 ck(byname['partition'+str(s)]['body'].strip() in ['decide +kernel','rfl'],'closed phase partition '+str(s))
 ck('treeStepClaim '+str(s)+' deadAt'+str(s)+' deadTree'+str(s+1)+' (headGuard '+str(s+1)+')' in byname['step'+str(s)]['type'],'exact phase step '+str(s))

ck(len(parts['coverage_cells'])==361,'complete19x19 coverage')
ck({(c['x'],c['y']) for c in parts['coverage_cells']}=={(x,y) for x in range(19) for y in range(19)},'all fixed coverage cells')
for c in parts['coverage_cells']:
 d=byname[c['theorem']];x,y=c['x'],c['y']
 q=f'[5,{x},{y},z.val]'
 ck(d['type']==f"theorem {c['theorem']} : ∀ z : Fin 19,\n    (contains {q} deadTree65 || contains {q} liveTree65) = true",'full Fin19 coverage claim '+c['theorem'])
 ck(d['body'].strip()=='decide +kernel','kernel-only coverage '+c['theorem'])
ck(byname['empty79']['type']=='theorem empty79 : members (deadTree 79)=[]' and byname['empty79']['body'].strip()=='rfl','explicit empty terminal')
ck('65≤s' in byname['allSteps']['type'] and 's≤78' in byname['allSteps']['type'],'all14 source phase bounds')
ck('q∈universe65' in byname['coverage65']['type'] and 'q∈deadAt65 ∨ q∈live65' in byname['coverage65']['type'],'whole initial cover statement')
for n in ['caps_phase65_retained_four_prefix','caps_phase65_excluded_dead_four_prefix']:
 d=byname[n];ck('4≤width' in d['type'] and 'b=0 ∨ b=80 ∨ b=160' in d['type'] and 'capsB width rows=true' in d['type'],'literal actual premises '+n)
 ck('allSteps empty79' in d['body'],'finite actual instantiation '+n)
ck(phase_map[79]['rows']==[],'no dead terminal roots')

report={'schema':'P196.terminal79-finite-independent-source-comparison.v1','status':'PASS_SOURCE_ONLY','checks':count,'files':reviewed,'declarations':1659,'complete_public_interfaces':67,'source_files':126,'prints':1020,'parts':532,'groups':74,'cover_cells':361,'dead_states':16868,'dead_source_bit_obligations':33736,'dead65':6814,'live65':45,'underlying_data_peer':'0c345584e7e24d25673ca7ea0c68c071ef3ac0c2','independent_edge_equations_repeated':0,'query_invocations':0,'Lean_invocations':0,'qualification':'All exact finite source bodies and declaration intervals checked against the closed saved-data result. New Lean sources remain uncompiled; graph/API review is not compiler acceptance.'}
(OUT/'COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'PASS_SOURCE_ONLY','checks':count,'comparison':pin((OUT/'COMPARISON.json').read_bytes())}))
