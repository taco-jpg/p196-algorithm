from pathlib import Path
import json,re,hashlib,shutil

root=Path('/workspace/scratch/f86b97150128');base=root/'current-recovery/fourteen-three-zero-cut';p=base/'audit-corrected-source';out=base/'source-context';out.mkdir(exist_ok=True)
def read(n):return json.loads(Path(n).read_text())
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,j):(out/n).write_text(json.dumps(j,ensure_ascii=False,indent=2)+'\n')
old_manifest=root/'current-recovery/three-f3/accepted_imports.json';old_closure=root/'current-recovery/three-f3-custody-packet/text/ORIGINAL_EXACT_SOURCE_CLOSURE.json';receipt=root/'current-recovery/three-f3-acceptance/ROOT_NATIVE_ACCEPTANCE.json'
old=read(old_manifest);cl=read(old_closure);ad=read(receipt);types=read(p/'PUBLIC_TYPES.json')
assert len(old['imports'])==51 and ad['accepted_modules']==ad['accepted_endpoints']==3 and len(ad['targets'])==3
assert fp(receipt.read_bytes())['sha256']=='a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8'
g=dict(cl['graph']);assert len(g)==54 and cl['project_edges']==90 and cl['standard_edges']==5
generic='P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut';specialized=types['module'];s=(p/'GenericMirrorTail.lean.txt').read_text();a=(p/'GenericMirrorTailAudit.lean.txt').read_text();current=(p/'OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt').read_text();audit=(p/'FullTypeAudit.lean.txt').read_text()
imports=lambda t:re.findall(r'^import\s+(\S+)\s*$',t,re.M)
assert imports(s)==['P196.Foundations.LychrelDigitSums']
assert imports(current)==['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport',generic]
generic_name='growing_nine_mirror_boundary_forces_high_output_cut';generic_type=s.split('theorem '+generic_name,1)[1].split(' := by',1)[0];generic_audit_type=a.split('\nexample',1)[1].split(' := by',1)[0];assert generic_type==generic_audit_type
assert fp(s)['git_blob_sha1']=='65c2c085d655f63545e42b883d2e317446b351ed' and fp(a)['git_blob_sha1']=='c9da75aa8798f39737708c65852a9930d4707720'
targets=[{'label':'GenericMirrorTail','module':generic,'endpoint':generic+'.'+generic_name,'source_file':'GenericMirrorTail.lean.txt','audit_file':'GenericMirrorTailAudit.lean.txt','source':fp(s),'audit':fp(a),'source_imports':imports(s),'audit_imports':imports(a),'complete_source_type':generic_type,'complete_literal_audit_type':generic_audit_type,'explicit_arguments':16,'proof_premises':11,'conclusion_implications':0,'source_author':179,'genuine_independent_review_index':'27edb8612aa9e6896ab2b0ec86d7556f6573decf','genuine_independent_review_qualification':'The original independent review covers this generic and a separate original18 consumer. Its recorded failed f2aad dependency is absent from this Foundation-only generic closure. The original combined review remains unchanged.'},{'label':'ThreeZeroCut','module':specialized,'endpoint':types['endpoint'],'source_file':'OuterElevenTenEightSeventeenFourteenThreeZeroCut.lean.txt','audit_file':'FullTypeAudit.lean.txt','source':fp(current),'audit':fp(audit),'source_imports':imports(current),'audit_imports':imports(audit),'complete_source_type':types['source_type'],'complete_literal_audit_type':types['literal_audit_type'],'explicit_arguments':17,'proof_premises':14,'conclusion_implications':5,'source_author':64,'genuine_independent_review_index':None,'genuine_independent_review_qualification':'Current corrected source82c264 is awaiting bounded public composition review; no approval or native admission is prefilled.'}]
for t in targets:assert t['module'] not in g;g[t['module']]=t['source_imports']
assert len(g)==56 and all(x in g or x.startswith(('Std','Init','Lean')) for ys in g.values() for x in ys)
project=sum(x in g for ys in g.values() for x in ys);standard=sum(x not in g for ys in g.values() for x in ys);assert project==93 and standard==5
seen=set();order=[]
def visit(n,stack):
 assert n not in stack,('cycle',n)
 if n in seen:return
 for d in g[n]:
  if d in g:visit(d,stack|{n})
 seen.add(n);order.append(n)
for n in g:visit(n,set())
assert all('Source35OriginalRowIdentification' not in x for x in g)
for n,src in [('ORIGINAL_ACCEPTED51_MANIFEST.json',old_manifest),('ORIGINAL_ACCEPTED54_CLOSURE.json',old_closure),('ACCEPTED_THREE_ORIGINAL_RECEIPT.json',receipt)]:shutil.copyfile(src,out/n)
accepted=[{'module':r['module'],'imports':r['imports'],'source':r['source'],'object':r['object'],'historical_record_index':i,'authority':'ORIGINAL_ACCEPTED51_MANIFEST.json'} for i,r in enumerate(old['imports'])]
for t in ad['targets']:accepted.append({'module':t['module'],'imports':t['source_imports'],'source':t['source'],'audit':t['audit'],'object':t['object'],'authority_commit':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','authority_file':'ACCEPTED_THREE_ORIGINAL_RECEIPT.json','full_original_endpoint':t['endpoints'][0],'trace_sha256':t['trace_sha256'],'canonical_replay_key':t['canonical_replay_key']})
assert len(accepted)==54 and len({x['module'] for x in accepted})==54
put('CURRENT_SOURCE_CLOSURE.json',{'schema':1,'status':'SOURCE_CONTEXT54_ACCEPTED_TWO_UNCOMPILED','accepted_inputs':54,'pending_admission_inputs':0,'new_modules':2,'endpoints':2,'explicit_arguments':33,'native_stages':6,'total_nodes':56,'project_edges':project,'standard_edges':standard,'accepted_graph':cl['graph'],'target_graph':[[t['module'],t['source_imports']] for t in targets],'graph':list(g.items()),'topological_order':order,'targets':targets,'accepted_records':accepted,'source_candidate':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9','accepted51_original_native_source':'cfda06fa3779c6067bacbcefa00816abbfbdb824','accepted_three_admission':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','native_execution':False,'native_acceptance':False})
put('CONTEXT_BINDINGS.json',{'schema':1,'source_candidate':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9','native_task':'p196-r64-fourteen-three-zero-cut-native-54-2-2','native_owner':64,'native_fence':1,'generic_delegation_event':9935,'unchanged_current_source':fp(current),'corrected_current_audit':fp(audit),'generic_source':fp(s),'generic_audit':fp(a),'inherited_context':[{'file':n,**fp((out/n).read_bytes())} for n in ['ORIGINAL_ACCEPTED51_MANIFEST.json','ORIGINAL_ACCEPTED54_CLOSURE.json','ACCEPTED_THREE_ORIGINAL_RECEIPT.json']],'resource_limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},'original_provider_acquisitions':0,'native_executions':0,'P196':'UNDECIDED'})
shutil.copyfile(__file__,out/'BUILD_SOURCE_CONTEXT.py')
print(json.dumps({'status':'SOURCE_CONTEXT_READY_FOR_REVIEW','accepted':54,'new':2,'nodes':56,'project_edges':93,'standard_edges':5,'explicit_arguments':33,'files':len(list(out.iterdir()))}))
