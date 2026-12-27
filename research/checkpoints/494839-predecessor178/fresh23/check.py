"""Static source/API/literal review; no Lean, recurrence, edge or classifier calls."""
import hashlib,json,re
from pathlib import Path
BASE=Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
F=BASE/'fresh_binding';OUT=Path('/dev/shm/root_fresh23_review');OUT.mkdir(exist_ok=True)
checks=[]
def C(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 if not ok:raise AssertionError(name)
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
idx=read(F/'SOURCE_INDEX.json')
C('index pin',pin((F/'SOURCE_INDEX.json').read_bytes())['git_blob']=='625d4358c52de1db60385b98d114376c63d9816a')
C('generator pin',pin((BASE/'generate_fresh_binding.py').read_bytes())==idx['generator'])
texts={};sources={}
for x in idx['sources']:
 b=(F/x['path']).read_bytes();s=b.decode();m=x['module']
 C('source '+m,pin(b)==x['pin'])
 C('imports '+m,re.findall(r'^import (\S+)$',s,re.M)==x['imports'])
 C('namespace '+m,'namespace W20ScalarT240.Terminal22Selected16InitialFresh\n' in s and s.endswith('end W20ScalarT240.Terminal22Selected16InitialFresh\n'))
 clean=re.sub(r'/\-.*?\-/','',s,flags=re.S);clean=re.sub(r'--[^\n]*','',clean)
 C('no holes '+m,not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\s',clean,re.M))
 C('prints '+m,['W20ScalarT240.Terminal22Selected16InitialFresh.'+n for n in re.findall(r'^#print axioms (\S+)',s,re.M)]==x['printed_declarations'])
 texts[m]=s;sources[m]=x
C('23 modules',len(texts)==len(idx['sources'])==23)
C('build order',idx['build_order']==list(texts))
for m,x in sources.items():
 for dep in x['imports']:
  if dep in texts:C('topological '+m+' <- '+dep,idx['build_order'].index(dep)<idx['build_order'].index(m))
api=read(F/'DECLARATIONS.json')
C('API full pin',pin((F/'DECLARATIONS.json').read_bytes())=={'git_blob':'ed5768ed9b0ae08968ad6003cffd54cffebb4bf0','bytes':4748080,'sha256':'ca7e7ff5197baac597880b46f0504bc454036b0ebfa42da14201d7ecebda8d07'})
records={r['name']:r for r in api['records']}
C('1628 unique declarations',len(records)==len(api['records'])==1628)
for r in api['records']:
 C('declaration '+r['name'],r['source']==sources[r['module']]['pin'] and texts[r['module']].encode()[r['start_byte']:r['end_byte']]==r['full'].encode() and r['type']+r['separator']+r['body']==r['full'] and all(pin(r[k])==r[k+'_pin'] for k in ['full','type','body']))
 C('qualified name '+r['name'],r['qualified_name']=='W20ScalarT240.Terminal22Selected16InitialFresh.'+r['name'])
C('declaration inventory',sum(len(re.findall(r'^(?:private )?(?:def|theorem|lemma) \w+',s,re.M)) for s in texts.values())==1628)
binding=read(F/'SAVED_LITERAL_BINDING.json');parts=read(F/'PARTITIONS.json')['records']
C('binding full pin',pin((F/'SAVED_LITERAL_BINDING.json').read_bytes())==idx['literal_binding'])
C('partitions full pin',pin((F/'PARTITIONS.json').read_bytes())==idx['partitions'])
cases={x['case']:x for x in read(BASE/'generated/LITERAL_DATA.json')['cases']}
for label,key,length in [('Two','pending_two',14),('Third','pending_third',15)]:
 for c in range(7):
  body=records['pending'+label+str(c)]['body']
  C('literal grammar '+label+str(c),not re.sub(r'\[\d+(?:,\d+)*\]|\s|\(|\)|\.node|\.empty','',body))
  qs=[list(map(int,x.split(','))) for x in re.findall(r'\[(\d+(?:,\d+)*)\]',body)]
  C('pending literal '+label+str(c),qs==binding[key].get(str(c),[]) and len(qs)==len({tuple(q) for q in qs}) and all(len(q)==length and all(0<=d<=18 for d in q) for q in qs))
 sel=records['pending'+label+'Tree']['full']
 C('selector '+label,all('  | '+str(c)+' => pending'+label+str(c)+'\n' in sel for c in range(7)) and '  | _ => .empty\n' in sel)
C('exact candidate boolean',records['candidateAccept']['full']=='def candidateAccept (code : Nat) (q : List Nat) : Bool :=\n  contains (q.take 14) (pendingTwoTree code) ||\n    (contains q (Terminal22Selected16Fresh.forcedTree 22 code) || contains q (pendingThirdTree code))\n')
C('two retains earlier',records['initialTwoForest']['full']=='def initialTwoForest (code : Nat) : Forest :=\n  .join Terminal22Preimage171Earlier.twoTree22 (.leaf (pendingTwoTree code))\n')
C('three retains residual',records['initialThreeForest']['full']=='def initialThreeForest (residual : PrefixTree) (code : Nat) : Forest :=\n  .join (.leaf (Terminal22Selected16Fresh.forcedTree 22 code))\n    (.join (.leaf (pendingThirdTree code)) (.leaf residual))\n')
selections={0:[2,3,4,5],1:[0,1,4,5],2:[1,2,5,6],3:[1,2,5,6]};chunks={}
for i in range(4):
 chunks[i]=sorted((name,json.loads(r['body'].strip())) for name,r in records.items() if name.startswith('candidateChunk_'+str(i)+'_'))
 C('exact chunks '+str(i),[q for _,qs in chunks[i] for q in qs]==cases[i]['candidate_rows'])
 C('chunk bounds '+str(i),all(0<len(qs)<=64 for _,qs in chunks[i]))
 C('chunk equality '+str(i),records['candidate_chunks_'+str(i)]['body'].strip()=='by\n  rfl')
for p in parts:
 i,c,j=p['case'],p['code'],p['chunk'];name=p['name'].rsplit('.',1)[1];r=records[name]
 C('finite part '+name,c in selections[i] and p['status']=='NOT_EVALUATED' and p['row_count']==len(p['rows']) and p['rows']==chunks[i][j][1] and r['full']=='theorem '+name+' :\n    ('+chunks[i][j][0]+'.all (candidateAccept '+str(c)+'))=true := by\n  decide +kernel\n')
C('1232 finite parts',len(parts)==len({p['name'] for p in parts})==1232)
C('78200 candidate occurrences',sum(p['row_count'] for p in parts)==78200)
for i,codes in selections.items():
 for c in codes:
  z=str(i)+'_'+str(c);u=records['universal_membership_'+z];a=records['caps_initial_fresh_'+z];cover=records['candidate_cover_'+z];mem=records['candidate_mem_'+z]
  C('universal witnesses '+z,'∀ u v w : Fin 19, ∀ eta : Fin 2,' in u['type'] and u['type'].count('eta.val')==4 and '(u.val+(v.val+(w.val+eta.val)/10)/10)/10=caseCarry ('+str(i)+':Fin 4)' in u['type'] and u['type'].count('sourcePrefix ('+str(i)+':Fin 4)++[u.val,v.val,w.val]')==3)
  C('universal source '+z,'(Terminal22Selected16InitialCoverage.incoming_membership_'+str(i)+' u v w eta hlinked) candidate_mem_'+z in u['body'])
  C('universal destinations '+z,'oneTree22' in u['type'] and '(initialTwoForest '+str(c)+')' in u['type'] and '(initialThreeForest Terminal22Selected16InitialCoverage.residualTree'+str(i)+' '+str(c)+')' in u['type'])
  C('actual same caps/base '+z,'(hc : capsB width rows=true)' in a['type'] and '(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)' in a['type'] and '(hcase : CaseFacts rows b ('+str(i)+':Fin 4))' in a['type'] and a['type'].count('(rows.getD (b+22) [])')==3)
  C('actual transport '+z,a['body'].strip().startswith('by\n  exact Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15') and 'universal_membership_'+z in a['body'])
  C('cover all chunks '+z,all('candidate_part_'+z+'_'+str(j).zfill(3) in cover['body'] for j in range(len(chunks[i]))) and 'simpa only [candidate_chunks_'+str(i)+',List.all_append,Bool.and_eq_true] using combined' in cover['body'])
  C('all elimination '+z,mem['body'].strip()=='by\n  exact List.all_eq_true.mp candidate_cover_'+z+' q hq')
C('1301 prints',sum(len(x['printed_declarations']) for x in idx['sources'])==1301)
C('pending/residual retained counts',sum(map(len,binding['pending_two'].values()))==1234 and sum(map(len,binding['pending_third'].values()))==1488 and sum(x['residual_count'] for x in cases.values())==2740)
result={'schema':'p196-selected16-fresh23-root-independent-static-review-v1','status':'STATIC_PASS_SOURCE_ONLY_NATIVE_NOT_INVOKED','source_index':pin((F/'SOURCE_INDEX.json').read_bytes()),'checks':checks,'checks_total':len(checks),'source_count':23,'declarations':1628,'finite_parts':1232,'prints':1301,'candidate_occurrences':78200,'residual_rows_retained':2740,'pending_two_pairs':1234,'pending_third_pairs':1488,'actions':{'source_hash_and_span_checks':True,'literal_array_comparisons':True,'recurrence_evaluations':0,'edge_evaluations':0,'classifier_queries':0,'Lean_invocations':0,'generator_reruns':0},'limits':'Source statements and exact saved literals only; no finite Lean term, shorter exclusion, residual exclusion or global P196 claim is established.'}
(OUT/'COMPARISON.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
