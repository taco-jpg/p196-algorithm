"""Pure byte/JSON/source-contract DATA checks. Does not import or execute Lean/project code."""
from pathlib import Path
import sys,json,hashlib,re
P=Path(sys.argv[1]).resolve()
checks=[]
def ck(name,value):
 checks.append({'name':name,'pass':bool(value)})
def raw(p): return (P/p).read_bytes()
def text(p): return raw(p).decode('utf-8')
def obj(p): return json.loads(text(p))
def identity(b):
 if isinstance(b,str): b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def bind(label,p,r):
 ck(label+'.exists',(P/p).is_file())
 h=identity(raw(p))
 for k in ['bytes','sha256','git_blob_sha1','mode']:
  if k in r: ck(label+'.'+k,h[k]==r[k])
def declaration(s,name):
 m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M)
 if not m: raise ValueError(name)
 n=re.search(r'^(?:(?:private )?(?:theorem|def)|#print|end )',s[m.end():],re.M)
 return s[m.start():m.end()+n.start() if n else len(s)].rstrip()+'\n\n'
C=obj('SOURCE_CONTRACT.json');S=text(C['source']['file']);A=text(C['audit']['file'])
bind('current.source',C['source']['file'],C['source']);bind('current.audit',C['audit']['file'],C['audit'])
short=C['module'].split('.')[-1];endpoint=C['endpoint'].split('.')[-1]
T=obj('PUBLIC_TYPES.json');prior='prior_fifteenth/'
oldshort='OuterElevenTenEightSeventeenFourteenFourFifteenthSupport'
oldendpoint='actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support'
oldS=text(prior+oldshort+'.lean');oldA=text(prior+'AUDIT_'+oldshort+'.lean')
stype=S[S.index('theorem '+endpoint)+len('theorem '+endpoint):S.index(' := by\n',S.index('theorem '+endpoint))]
atype=A[A.index('example\n')+len('example'):A.index(' :=\n',A.index('example\n'))]
oldtype=oldS[oldS.index('theorem '+oldendpoint)+len('theorem '+oldendpoint):oldS.index(' := by\n',oldS.index('theorem '+oldendpoint))]
oldatype=oldA[oldA.index('example\n')+len('example'):oldA.index(' :=\n',oldA.index('example\n'))]
cut='columnSum d L 9 = 17 →\n'
newtail='\n    ) ∧\n    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →\n      1 ≤ columnSum d L 15)'
for label,current,old in [('source',stype,oldtype),('audit',atype,oldatype)]:
 before,conclusion=old.split(cut,1)
 ck(label+'.exact_old_telescope_and_conclusion',current==before+cut+'    (\n'+conclusion+newtail)
 ck(label+'.seventeen_binders',len(re.findall(r'\(([A-Za-z_]\w*)\s*:',before))==17)
 branch=before[before.index('    columnSum d L 4 = 9 →'):]+cut
 ck(label+'.five_implications',branch.count('→')==5)
 ck(label+'.leading_LF',current.startswith('\n'))
ck('source.exact_type_record',stype==T['source_type']==C['complete_source_type'])
ck('audit.exact_type_record',atype==T['literal_audit_type']==C['complete_literal_audit_type'])
ck('source.exact_historical_type',oldtype==T['old_source_type'])
ck('audit.exact_historical_type',oldatype==T['old_literal_audit_type'])
ck('public.single_endpoint',re.findall(r'^theorem (\w+)',S,re.M)==[endpoint])
ck('source.only_prior_import',re.findall(r'^import (\S+)',S,re.M)==['P196.Actual196NongrowthAdjacency.'+oldshort])
ck('audit.only_target_import',re.findall(r'^import (\S+)',A,re.M)==[C['module']])
ck('audit.direct_application',A[A.index(' :=\n',A.index('example\n')):].startswith(' :=\n  '+C['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n'))
for label,s in [('source',S),('audit',A)]:
 ck(label+'.one_axiom_report',len(re.findall(r'^#print axioms ',s,re.M))==1)
 for forbidden in ['sorry','admit','native_decide','by_contra']:
  ck(label+'.no_'+forbidden,re.search(r'\b'+forbidden+r'\b',s) is None)
 for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000']:
  ck(label+'.option.'+option,option in s)
 ck(label+'.no_warning_suppression','set_option linter' not in s)
names=re.findall(r'^(?:private )?(?:theorem|def) (\w+)',S,re.M)
ck('declarations.unique_names',len(names)==len(set(names)))
copies=obj('COPIED_PRIVATE_SPANS.json')['copies'];ck('copy.count27',len(copies)==27)
for r in copies:
 name=r['name'];provider=raw(r['provider']['file']);b=r['body'].encode()
 bind('copy.provider.'+name,r['provider']['file'],r['provider'])
 ck('copy.origin_exact.'+name,provider[r['start_utf8']:r['start_utf8']+len(b)]==b)
 ck('copy.target_exact.'+name,S.encode()[r['target_utf8_offset']:r['target_utf8_offset']+len(b)]==b)
 ck('copy.sha.'+name,hashlib.sha256(b).hexdigest()==r['sha256'])
 ck('copy.local_declaration.'+name,re.match(r'private (?:theorem|def) '+re.escape(name)+r'\b',r['body']) is not None)
 ck('copy.assembly_exact.'+name,r['assembly_text'] in S)
for r in obj('INCOMING_ADAPTATIONS.json')['adaptations']:
 name=r['after_name'];origin=text(r['origin']['file'])
 ck('adaptation.before.'+name,declaration(origin,r['before_name'])==r['before'])
 ck('adaptation.after.'+name,declaration(S,name)==r['after'])
 ck('adaptation.before_identity.'+name,identity(r['before'])==r['before_identity'])
 ck('adaptation.after_identity.'+name,identity(r['after'])==r['after_identity'])
for r in obj('API_BINDINGS.json')['headers']:
 p=r['provider_file'];h=r['header'].encode();label='api.'+r['name']
 bind(label+'.provider',p,r['provider'])
 ck(label+'.header_bytes',raw(p)[r['utf8_offset']:r['utf8_offset']+len(h)]==h)
 ck(label+'.header_identity',identity(h)==r['header_identity'])
 ck(label+'.exact_name',re.match(r'(?:theorem|def) '+re.escape(r['name'])+r'\b',r['header']) is not None)
reuse=obj('EXACT_PRIOR_REUSE.json');ck('reuse.complete42',len(reuse['rows'])==42)
for r in reuse['rows']: bind('prior.'+r['file'],r['file'],r)
cat=obj('ACCEPTED_INPUTS51.json');oldcat=obj(prior+'authority/accepted_source_inputs51.json')
ck('accepted_manifest.exact_bytes',raw('ACCEPTED_INPUTS51.json')==raw(prior+'authority/accepted_source_inputs51.json'))
ck('accepted_manifest.count51',len(cat['imports'])==51)
for r,old in zip(cat['imports'],oldcat['imports']):
 label='accepted.'+r['module']
 ck(label+'.whole_record',r==old)
 ck(label+'.source_descriptor',r['source']==old['source'])
 ck(label+'.object_descriptor',r['object']==old['object'])
g=obj('EXACT_SOURCE_CLOSURE.json');oldg=obj(prior+'EXACT_SOURCE_CLOSURE.json');graph=g['graph'];order=g['topological_order']
ck('graph.counts',[g['accepted_inputs'],g['pending_inputs'],g['new_modules'],g['total_nodes'],g['project_edges'],g['standard_edges']]==[51,3,1,55,91,5])
ck('graph.old_preserved',{k:graph[k] for k in oldg['graph']}==oldg['graph'])
ck('graph.one_new_edge',graph[C['module']]==['P196.Actual196NongrowthAdjacency.'+oldshort])
ck('graph.topological_complete',len(order)==len(set(order))==len(graph) and set(order)==set(graph))
ck('graph.project_edge_count',sum(d in graph for ds in graph.values() for d in ds)==91)
ck('graph.std_edge_count',sum(d not in graph for ds in graph.values() for d in ds)==5)
for mod,deps in graph.items():
 for dep in deps:
  ck('edge.'+mod+'<-'+dep,order.index(dep)<order.index(mod) if dep in graph else dep.startswith('Std'))
for r in cat['imports']:
 ck('graph.accepted_imports.'+r['module'],graph[r['module']]==r['imports'])
pending=obj('PENDING_DEPENDENCIES.json')['dependencies'];ck('pending.count3',len(pending)==3)
for r in pending:
 label='pending.'+r['module']
 for k in ['source','audit','genuine_source_review']: bind(label+'.'+k,r[k]['file'],r[k])
 ck(label+'.no_object',r['object'] is None and r['native_acceptance'] is None)
 ck(label+'.actual_import',re.findall(r'^import (\S+)',text(r['source']['file']),re.M)==graph[r['module']])
 review=obj(r['genuine_source_review']['file'])
 ck(label+'.genuine_source_only',review['status']=='PASS_UNCOMPILED')
 ck(label+'.genuine_source_pin',review['source']['sha256']==r['source']['sha256'])
 ck(label+'.genuine_audit_pin',review['audit']['sha256']==r['audit']['sha256'])
origins=obj('SOURCE_ORIGINS.json')
for n,r in origins['origins'].items():
 bind('origin.'+n,r['file'],r)
 if 'accepted_record_module' in r:
  match=[x for x in cat['imports'] if x['module']==r['accepted_record_module']]
  ck('origin.accepted.'+n,len(match)==1 and match[0]['source']==r['accepted_source_descriptor'] and match[0]['source']['sha256']==r['sha256'])
bind('nineteen.admission',origins['nineteen_admission']['file'],origins['nineteen_admission'])
for key,needle in {
 'same_single_incoming_witness':'a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP',
 'incoming_P1':'(hP1 : P 1 = 6)',
 'incoming_zero14':'matched_zero_step P W 14 4',
 'incoming_zero15':'matched_zero_step P W 15 0',
 'width_boundary':'have hW16 : W = 16',
 'width_result':'17 ≤ W ∧ U 16 ≤ 10',
 'correct_B_start_index':'have hind : (L + 1) - 11 = L - 10',
 'initial_nine_impossibility':'companion_cut_zero (Q U L) L 10',
 'actual_C15_lower':'have hC15Lower : 9 ≤ C 15',
 'Q15_zero_case':'have hB15Zero : B 15 = 0',
 'Q15_nine_case':'have hB15Nine : B 15 = 9',
 'Q16_forced18':'have hQ16Eighteen : Q U L 16 = 18',
 'future_B16':'have hB16Eight : B 16 = 8',
 'future_C16':'have hC16Bounds : 17 ≤ C 16 ∧ C 16 ≤ 18',
 'future_D16':'have hSmall := hsmall 16',
}.items(): ck('proof_structure.'+key,needle in S)
ck('no_external_private_nine_API','NineteenSupport.growth_nine_impossible' not in S)
ck('no_external_private_growing_API','Pruning.actual_growing_data' not in S)
ck('one_global_nine_forbidden_use',S.count('False.elim (growth_nine_impossible')==1)
for r in obj('BODY_BINDINGS.json')['files']: bind('current_body.'+r['file'],r['file'],r)
final=obj('FINAL_STATUS.json')
for k in ['native_processes_started','model_evaluations','original_requests','ref_mutations']: ck('scope.zero.'+k,final[k]==0)
ck('scope.uncompiled',final['status']=='SOURCE_ONLY_UNCOMPILED')
ck('scope.no_self_approval',final['genuine_current_source_review'] is None)
ck('scope.early_bytes',identity(raw(C['source']['file']))['sha256']=='f8d99cb243431d1c37eb85a8f74c0736bec891e7122cddf6bfb750520bdb02c5' and identity(raw(C['audit']['file']))['sha256']=='f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a')
report={'schema':1,'kind':'AUTHOR_DATA_ONLY','status':'PASS' if all(x['pass'] for x in checks) else 'FAIL','check_count':len(checks),'failed':sum(not x['pass'] for x in checks),'checks':checks,'qualification':'Exact bytes, source contracts, graph, public header and copied-span checks only. No Lean elaboration, model, project helper, native process, provider request or ref action. Mathematical correctness still requires independent review and original compilation.'}
out=Path(sys.argv[2]);out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'check_count':report['check_count'],'failed':report['failed'],'failed_names':[x['name'] for x in checks if not x['pass']]}))
if report['failed']: sys.exit(1)
