from pathlib import Path
import hashlib,json,re,itertools
P=Path('/home/agent/uniform_eight49_next_source_0001/packet')
OUT=Path('/workspace/scratch/f86b97150128/root_eight49_source_review')
OLD=Path('/workspace/scratch/f86b97150128/root_eight42_activation')
checks=[]
def need(p,m):
 checks.append({'check':m,'passed':bool(p)})
 if not p:raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def j(n):return json.loads((P/n).read_text())
tree=json.loads((OUT/'ACTUAL_PACKET_TREE.json').read_text());readbacks=json.loads((OUT/'REMOTE_FULL_READBACKS.json').read_text())
rows={v['path']:v for v in tree['tree'] if v['type']=='blob'}
need(tree['sha']=='75ca92f927069dfa6f7354907e62801c0bc5e2ca' and not tree['truncated'] and len(rows)==82,'complete exact82 actual Git packet')
local={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file()}
need(local==set(rows)==set(readbacks),'exact82 local and independent remote path coverage')
bindings={}
for name,row in rows.items():
 b=(P/name).read_bytes();need(len(b)==row['size'] and git(b)==row['sha'] and row['mode']=='100644','actual Git body '+name)
 need(readbacks[name]=={'sha':row['sha'],'bytes':row['size'],'mode':'100644','complete':True},'complete independent remote body '+name)
 bindings[name]={'bytes':len(b),'sha256':sha(b),'git_blob':git(b),'mode':row['mode']}
manifest=j('SOURCE_MANIFEST.json')
for row in manifest['files']:
 name=row['file'];need(all(bindings[name][k]==row[k] for k in ['bytes','sha256','git_blob','mode']),'declared source manifest identity '+name)
need(len(manifest['files'])==80,'80 self-nonrecursive manifest declarations')
unlisted=set(rows)-{v['file'] for v in manifest['files']};need(unlisted=={'SOURCE_MANIFEST.json','BODY_BINDINGS.json'},'exact nonrecursive manifest exclusions')
source=(P/'draft/OuterElevenTenEightFourNineNext.lean.txt').read_text();audit=(P/'FullTypeAudit.lean.txt').read_text()
need(len(source.encode())==51477 and sha(source.encode())=='72bbe4350a57783304fdcbcba420078723afb37e4e5529f848e6191bc1010f20','frozen source')
need(len(audit.encode())==3528 and sha(audit.encode())=='f956eb5278430cd5e40943ce81867596d200cda689c0bce9311ca3cc453113d6','frozen full audit')
module='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext';short='actual196_0001000_ten_eight_four_nine_next';endpoint=module+'.'+short
ep=j('ENDPOINTS.json');literal=source.split('theorem '+short,1)[1].split(' := by',1)[0];aliteral=re.split(r'(?m)^example\b',audit)[1].split(' :=',1)[0]
compact=lambda s:re.sub(r'\s','',s)
need(compact(literal)==compact(aliteral)==compact(ep['literal_type']),'complete literal source/audit/endpoint agreement')
need(re.findall(r'(?m)^theorem\s+(\w+)',source)==[short],'one public theorem')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[endpoint] and len(re.findall(r'(?m)^example\b',audit))==1,'one complete imported example and exact axiom print')
need(not re.search(r'\b(sorry|admit|native_decide|unsafe|ofReduceBool|implemented_by)\b|(?m:^\s*(axiom|constant|opaque|partial)\b)',source),'no proof escape')
telescope=literal.split('columnSum d L 4 = 9 →',1)[0]
old_ep=json.loads((OLD/'ENDPOINTS.json').read_text())['endpoints'][0]['literal_type'].split('columnSum d L 4 = 9 →',1)[0]
need(compact(telescope)==compact(old_ep),'unchanged original17/14 telescope')
binders=re.findall(r'\(([A-Za-z_][A-Za-z_0-9]*)\s*:',telescope)
need(len(binders)==17 and len([b for b in binders if b not in ['t','d','L']])==14,'actual binder and premise counts')
need(ep['binders']==17 and ep['premises']==14 and ep['new_public_premises']==0,'declared original telescope counts')
need('intro hUfour hUfive hUseven hUeight' in source,'four branch conditions are introduced from conclusion')
imports=lambda s:re.findall(r'(?m)^import\s+(\S+)\s*$',s)
need(imports(source)==['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'] and imports(audit)==[module],'exact accepted sole source dependency')
for name in ['ACCEPTED42_HANDOFF.json','ACCEPTED_INPUTS42.json','ACCEPTED_SOURCE_IDENTITIES.json']:
 need((P/'authority'/name).read_bytes()==(OLD/'source_packet'/name).read_bytes(),'unchanged independently owned42 authority '+name)
accepted=j('authority/ACCEPTED_INPUTS42.json')['imports'];ids=j('authority/ACCEPTED_SOURCE_IDENTITIES.json')['accepted_sources']
need(len(accepted)==len(ids)==42,'42 accepted inputs and source identities')
manifest_by={v['module']:v for v in accepted};graph={}
for v in ids:
 b=(P/v['file']).read_bytes();rec=manifest_by[v['module']]
 need(len(b)==v['bytes'] and sha(b)==v['sha256']==rec['source']['sha256'] and git(b)==v['git_blob'],'accepted source identity '+v['module'])
 expected=(OLD/'source_packet'/v['file']).read_bytes();need(b==expected,'independently retained accepted source '+v['module'])
 im=imports(b.decode());need(im==rec['imports'],'literal accepted imports '+v['module']);graph[v['module']]=im
graph[module]=imports(source);cl=j('SOURCE_CLOSURE.json')
need(graph==cl['graph'] and cl['accepted_inputs']==42 and cl['total_nodes']==43 and cl['new_modules']==cl['endpoints']==1,'complete literal43-node closure')
need(sum(x in graph for vs in graph.values() for x in vs)==79 and sum(x=='Std' for vs in graph.values() for x in vs)==5,'exact79 project and5 Std edges')
need(all(x in graph or x=='Std' for vs in graph.values() for x in vs),'no missing or pending import')
seen=set();active=set()
def visit(n):
 need(n not in active,'acyclic graph '+n)
 if n in seen:return
 active.add(n)
 for v in graph[n]:
  if v!='Std':visit(v)
 active.remove(n);seen.add(n)
visit(module);need(len(seen)==43,'every graph node actually reachable')
need(cl['pending_imports']==[] and cl['new_object'] is None and cl['new_source_acceptance'] is None,'honest uncompiled target')
def decl(text,name):
 m=re.search(r'^private (?:structure|theorem|def|abbrev) '+re.escape(name)+r'\b',text,re.M);assert m,name
 e=re.search(r'^(?:private )?(?:structure|theorem|def|abbrev) ',text[m.end():],re.M)
 return text[m.start():m.end()+e.start() if e else len(text)].rstrip()+'\n\n'
reuse=j('EXACT_REUSED_SPANS.json')
refs={'e38454022a8ffc08819593ca56689a5f80ebeb09':(P/'reference/SourceOnlyEight42.lean.txt').read_text(),'57d61d9d688d08fa6fc237f01ba82e4919822b03':(P/'reference/SourceOnlyOriginal35.lean.txt').read_text()}
for row in reuse['spans']:
 original=decl(refs[row['origin']],row['name']);need(len(original.encode())==row['bytes'] and sha(original.encode())==row['sha256'] and git(original.encode())==row['git_blob'],'declared exact inherited span '+row['name'])
 need(original in source,'literal inherited span in target '+row['name'])
need(len(reuse['spans'])==17,'exact17 inherited spans')
need(reuse['copied_pending_source_is_new_code_not_an_accepted_import'] is True,'copied private proofs remain new compilation obligations')
def edge(p,bit,grow=False):
 low=[0]
 for v in p:low.append((v+low[-1])//10)
 incoming=[0]*11;incoming[10]=bit
 for i in range(9,-1,-1):incoming[i]=(p[i]+incoming[i+1])//10
 if grow:return [(p[0]+low[0])%10+1]+[(p[i]+low[i])%10+(p[i-1]+incoming[i])%10 for i in range(1,10)]
 return [(p[i]+low[i])%10+(p[i]+incoming[i+1])%10 for i in range(10)]
allowed={(9,z,9) for z in [9,14,17]}|{(9,16,q) for q in [9,10,11,14,15,16]}|{(10,z,0) for z in [9,14]}|{(10,17,q) for q in [0,1,2,4]}|{(10,18,q) for q in [5,6,7,9,10,11]}
need(len(allowed)==21,'21 explicitly specified correlated cases')
survivors=[]
for z in range(19):
 for bits in itertools.product(range(2),repeat=6):
  row=[1,7,15,10,9,8,3,4,9,z]
  for b in bits[:3]:row=edge(row,b)
  qrow=row[:];terminal=edge(edge(edge(row,bits[3],True),bits[4]),bits[5])
  ok=all(v<=9 for v in terminal)
  condition=(qrow[6:9]==[9,9,9] or qrow[6:9]==[10,0,0]) and (qrow[6],z,qrow[9]) in allowed
  need(not ok or condition,'guarded finite row z='+str(z)+' bits='+''.join(map(str,bits)))
  if ok:survivors.append({'z':z,'bits':list(bits),'q':qrow,'terminal':terminal})
data=j('FINITE_DATA_CHECK.json')
need(survivors==data['future_survivors'] and len(survivors)==119,'all119 exact complete future survivors')
joint=sorted({(v['q'][6],v['z'],v['q'][9]) for v in survivors})
need(joint==sorted(allowed) and [list(v) for v in joint]==data['joint_Q6_U9_Q9'],'exact21 correlations independently recomputed')
need(sorted({v['z'] for v in survivors})==[9,14,16,17,18]==data['U9_support'],'exact five next-column values')
for z in range(19):
 block=decl(source,'next_row_'+str(z))
 need('∀ (a b c d e f : Fin 2)' in block and 'nextCheck ('+str(z)+') (qModel ('+str(z)+') a.val b.val c.val)' in block and 'terminalModel ('+str(z)+') a.val b.val c.val d.val e.val f.val' in block,'exact six-bit Boolean leaf specification '+str(z))
 need('simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]' in block and 'all_goals rfl' in block,'ordinary kernel-rfl certificate '+str(z))
need(len(re.findall(r'private theorem next_row_\d+',source))==19,'all19 Boolean rows')
incoming=[]
for a in range(19):
 for b,c in itertools.product(range(2),repeat=2):
  p=(a+1)%10+(11+(a+b)//10)%10;u=p%10+(1+(p+c)//10)%10
  need(u!=9 or (p==8 and a in [6,15]),'same incoming scalar '+str((a,b,c)))
  if u==9:incoming.append({'A8':a,'a_cut':b,'P8':p,'p_cut':c,'U8':u})
need(incoming==data['incoming_survivors'] and len(incoming)==8,'all8 exact incoming witnesses out of76')
next_in=[]
for p in range(5,17):
 for b in range(2):
  z=p%10+(8+(p+b)//10)%10
  good=(z!=9 or p==10) and (z!=14 or p in [6,15]) and (z!=16 or p==8) and (z!=17 or (p==9 and b==0)) and (z!=18 or (p==9 and b==1))
  need(good,'same next incoming scalar '+str((p,b)))
  if z in [9,14,16,17,18]:next_in.append({'U9':z,'P9':p,'P_cut_W_minus_10':b})
need(next_in==data['next_incoming_survivors'] and len(next_in)==10,'all10 exact next incoming witnesses out of24')
for V,i,left,right in [(8,1,16,9),(9,2,11,9),(10,4,7,2),(11,4,7,9),(12,5,2,9),(13,5,2,11),(14,6,9,11)]:
 A={1:16,2:11,4:7,5:2,6:9,7:11};need(A[i]==left and A[V-1-i]==right and left!=right,'SAME grandpredecessor symmetry excludes width'+str(V))
for item in ['hAP 8 (by omega)','hPU 8 (by omega)','hAP 9 (by omega)','hPU 9 (by omega)','carry P (W - 10)','let a : Fin 2 := ⟨carry U (L - 10)','let d : Fin 2 := ⟨carry (Q U L) (L - 10)','let e : Fin 2 := ⟨carry B ((L + 1) - 10)','let f : Fin 2 := ⟨carry C ((L + 1) - 10)','hcanQ','hpal7','exact ⟨a,p,V,W,ha,hp,hVfifteen,hWV,hLW,hGrowA,hGrowP,hAP,hPU,']:
 need(item in source,'SAME actual witness/clock binding '+item)
need(data['native_processes']==0 and data['actual_word_realizability_asserted'] is False,'author data claims qualified')
report={'schema':1,'status':'PASS_UNCOMPILED','reviewer':'root64, independent of author uniform_gluing; prior Eight42 source/control reviewer and original collector disclosed','candidate':{'commit':'c2da06e98eeb635d6d8e996296760785c8999696','tree':'e8302ff06eaf19b09002002ffd07a572b418dc8f','root':'research/checkpoints/f86-ten-eight-four-nine-next-source-20261225','subtree':tree['sha']},'source':{'file':'draft/OuterElevenTenEightFourNineNext.lean.txt',**bindings['draft/OuterElevenTenEightFourNineNext.lean.txt']},'audit':{'file':'FullTypeAudit.lean.txt',**bindings['FullTypeAudit.lean.txt']},'exact_source_scope':{'accepted_inputs':42,'new_modules':1,'endpoints':1},'endpoint':endpoint,'original_public_binders':17,'original_telescope_premises':14,'literal_full_public_type':literal,'literal_imported_example_type':aliteral,'literal_type_sha256':sha(literal.encode()),'accepted_graph':{'nodes':43,'project_edges':79,'standard_edges':5,'sole_direct_import':imports(source)[0]},'independent_checks':len(checks),'finite_check':{'assignments':1216,'survivors':119,'correlated_cases':21,'U9_support':[9,14,16,17,18],'incoming_assignments':76,'incoming_survivors':8,'next_incoming_assignments':24,'next_incoming_survivors':10},'mathematical_review':['The unchanged original17/14 telescope implies the four branch conditions only in the conclusion.','Both canonical A/P witnesses and both actual growing-edge equalities come from one accepted EightContinuation application and are returned unchanged.','Symmetry of that SAME A excludes widths8 through14, so V>=15 is derived and all incoming columns are in range.','A7=11 bounds P8<=11; P7=1 and U8=9 then force P8=8, and A8 is6 or15. The next actual A emission gives5<=P9<=16; actual P emission fixes P9 and its W-10 carry conditional on U9.','All six future cuts are the actual carries of their own SAME rows; all ten terminal bounds come from canonical transports and the original t+7 palindrome.','Nineteen closed Boolean rows use ordinary kernel rfl. Independent arithmetic reconstruction checks all1216 assignments, including every false guard; no model realization is claimed.'],'qualification':['Source-only static review is not Lean acceptance. All copied private proofs are new compilation obligations.','Historical source-only labels on prior31/Eight42 references are preserved. Eight42 has since been independently accepted at03e8e2d5, but this candidate does not import it.','No source/controller/helper execution, Lean/checker run, provider acquisition or ref mutation occurred during this review.'],'native_processes_started':0,'old_compiles':0,'old_replays':0}
(OUT/'INDEPENDENT_SOURCE_REVIEW.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
b={'schema':1,'candidate':report['candidate'],'actual_tree':tree,'full_remote_readbacks':readbacks,'all_body_bindings':bindings,'checks':checks,'independent_future_survivors':survivors,'independent_incoming_survivors':incoming,'independent_next_incoming_survivors':next_in}
(OUT/'INDEPENDENT_BINDINGS.json').write_text(json.dumps(b,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'files':len(bindings),'source_sha256':report['source']['sha256'],'audit_sha256':report['audit']['sha256'],'future_survivors':len(survivors),'correlations':len(joint),'review_bytes':(OUT/'INDEPENDENT_SOURCE_REVIEW.json').stat().st_size,'bindings_bytes':(OUT/'INDEPENDENT_BINDINGS.json').stat().st_size}))
