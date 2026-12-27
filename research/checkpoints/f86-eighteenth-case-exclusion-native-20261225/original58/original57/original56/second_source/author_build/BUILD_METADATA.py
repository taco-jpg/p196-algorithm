from pathlib import Path
import json,hashlib,re,shutil,copy

R=Path(__file__).resolve().parent.parent
OLD=Path('/workspace/scratch/f86b97150128/current-recovery/audit-three-fifteenth/packet')
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(n):return (R/n).read_text()
def get(n):return json.loads(read(n))
def put(n,x):
 p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')

t=get('PUBLIC_TYPES.json'); prior=get('reference/Prior_EXACT_SOURCE_CLOSURE.json')
for n in ['authority/ACCEPTED_THREE_ORIGINAL_RECEIPT.json','authority/ORIGINAL_ACCEPTED51_MANIFEST.json','authority/ORIGINAL_ACCEPTED54_CLOSURE.json','authority/PRIOR_SOURCE_CONTEXT_CLOSURE.json','pending/GENERIC_INDEPENDENT_INDEX.json','pending/GenericMirrorTail.lean.txt','pending/GenericMirrorTailAudit.lean.txt','prior/ThreeZeroCut.lean.txt','prior/ThreeZeroCutAudit.lean.txt','prior/ThreeZeroCut_PUBLIC_TYPES.json','reference/Fifth.lean.txt','reference/FifthAudit.lean.txt','reference/core/NatBasic.lean.txt','reference/core/NatDivBasic.lean.txt']:
 dest=R/'historical_a42'/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(OLD/n,dest)
shutil.copyfile(OLD/'authority/ACCEPTED_THREE_ORIGINAL_RECEIPT.json',R/'ACCEPTED_THREE_ORIGINAL_RECEIPT.json')
old_pending=copy.deepcopy(prior['pending_targets'])
locs=[('historical_a42/pending/GenericMirrorTail.lean.txt','historical_a42/pending/GenericMirrorTailAudit.lean.txt'),('historical_a42/prior/ThreeZeroCut.lean.txt','historical_a42/prior/ThreeZeroCutAudit.lean.txt')]
for x,(s,a) in zip(old_pending,locs):
 x['historical_source_file']=x['source_file'];x['historical_audit_file']=x['audit_file'];x['source_file']=s;x['audit_file']=a
 x['current_native_admission_in_this_packet']=None;x['object_in_this_packet']=None
 x['status_qualification']='Historical source-only descriptors preserved; Root reports successful native stages, but an actual admission receipt is not bound in this freeze.'
old_target=copy.deepcopy(prior['current_target'])
old_target.update({'label':'ThreeFifteenth','source_commit':'a42a05cb5db71675306a6ff5761b034103b013a8','source_root':'research/checkpoints/f86-fourteen-three-fifteenth-support-source-20261225','source_file':'reference/Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt','audit_file':'reference/Prior_FullTypeAudit.lean.txt','genuine_source_review_commit':'c5af71e85a981f36c2637736b7a00b943dac03da','genuine_source_review_file':'authority/PriorThreeFifteenth_INDEPENDENT_SOURCE_REVIEW.json','native_admission':None,'object':None,'status':'SOURCE_ONLY_UNCOMPILED'})
pending=old_pending+[old_target]
graph=copy.deepcopy(prior['graph'])+[[t['module'],[old_target['module']]]]
assert len(graph)==58
project=sum(1 for _,ds in graph for d in ds if d.startswith('P196.'))
standard=sum(1 for _,ds in graph for d in ds if not d.startswith('P196.'))
assert (project,standard)==(95,5)
target={'module':t['module'],'endpoint':t['endpoint'],'source_file':t['source']['file'],'audit_file':t['audit']['file'],'source':t['source'],'audit':t['audit'],'status':'SOURCE_ONLY_UNCOMPILED','object':None,'native_admission':None}
closure={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','accepted_inputs':54,'pending_dependencies':3,'new_modules':1,'endpoints':1,'total_nodes':58,'project_edges':95,'standard_edges':5,'accepted_graph':prior['accepted_graph'],'graph':graph,'topological_order':prior['topological_order']+[t['module']],'accepted_records':prior['accepted_records'],'pending_targets':pending,'current_target':target,'historical_prior_graph':{'file':'reference/Prior_EXACT_SOURCE_CLOSURE.json',**fp(read('reference/Prior_EXACT_SOURCE_CLOSURE.json'))},'native_execution':0,'native_acceptance':None,'qualification':'Original 54 accepted records are exact. Historical pending records and current whole-body carrier paths are distinguished. No accepted target is rerun; later Root admission must be bound separately.'}
put('EXACT_SOURCE_CLOSURE.json',closure)
put('PENDING_DEPENDENCIES.json',{'schema':1,'pending':pending,'count':3,'new_target':target,'all_new_objects_in_this_packet':None})
put('INPUT_BINDINGS.json',{'schema':1,'accepted_records':prior['accepted_records'],'accepted_count':54,'provider_descriptors_unchanged':True,'original_modes_and_null_fields_preserved':True,'prior_full_binding':{'file':'reference/Prior_INPUT_BINDINGS.json',**fp(read('reference/Prior_INPUT_BINDINGS.json'))},'local_authority_resolution':{'ACCEPTED_THREE_ORIGINAL_RECEIPT.json':{'commit':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','file':'ACCEPTED_THREE_ORIGINAL_RECEIPT.json',**fp(read('ACCEPTED_THREE_ORIGINAL_RECEIPT.json'))}},'accepted_source_bodies_read_in_this_preparation':['reference/Foundation.lean.txt','reference/OuterElevenSupport.lean.txt','reference/EightContinuation.lean.txt','reference/Fourth.lean.txt','reference/Pruning.lean.txt','reference/Profiles.lean.txt'],'qualification':'Original authority strings and provider descriptors are historical immutable records, not new filesystem locations. No new 54-object physical rehash is claimed by this source-only preparation.'})
put('SOURCE_SCOPE.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source_author':'/root/uniform_gluing','module':t['module'],'endpoint':t['endpoint'],'source':t['source'],'audit':t['audit'],'exact_source_scope':{'new_modules':1,'endpoints':1},'original_binders':17,'original_premises':14,'conclusion_implications':5,'scope':{'accepted_inputs':54,'pending_dependencies':3,'new_modules':1,'endpoints':1,'nodes':58,'project_edges':95,'standard_edges':5},'source_ownership_file':'authority/SOURCE_OWNERSHIP.json','coordination':{'root_reported_read_through':9974,'root_reported_scope_post':9975,'qualification':'These room numbers are Root coordination statements; this lane did not borrow a session or make a separate Serotine claim.'},'complete_prior_conclusion_preserved':True,'new_public_premises':0,'model_executions':0,'native_executions':0,'original_acquisitions':0,'ref_mutations':0,'genuine_current_source_review':None,'P196':'UNDECIDED'})
put('NATIVE_STATUS_QUALIFICATION.json',{'schema':1,'current_target':'SOURCE_ONLY_UNCOMPILED','prior_three_fifteenth':'Genuine source approval c5af71e8; uncompiled pending dependency.','generic_and_three_zero_cut':'Root reported all six actual native stages passed on run52024986989. The exact admission receipt is pending in this source freeze; no accepted-provider promotion or object identity is fabricated.','accepted_inputs':54,'pending_dependencies':3,'historical_bodies_unchanged':True})

def declarations(s):
 hits=list(re.finditer(r'^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)',s,re.M));out={}
 for i,h in enumerate(hits):
  end=hits[i+1].start() if i+1<len(hits) else len(s)
  text=s[h.start():end].rstrip()+'\n'
  if '\n#print axioms' in text:text=text.split('\n#print axioms',1)[0].rstrip()+'\n'
  out[h.group(1)]={'start':h.start(),'text':text}
 return out
source=read(t['source']['file']);old=read('reference/Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt')
curds=declarations(source);oldds=declarations(old)
incoming=read('author_build/IncomingPrefix.lean.part')
names=list(declarations(incoming))
exact=[]
for n in names:
 if n=='actual_incoming_three_seed':continue
 a=curds[n]['text'];b=oldds[n]['text'];assert a==b,n
 exact.append({'name':n,'provider_file':'reference/Prior_OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt','provider_commit':'a42a05cb5db71675306a6ff5761b034103b013a8','provider_status':'SOURCE_ONLY_GENUINELY_REVIEWED','declaration':fp(a)})
prune=declarations(read('reference/Pruning.lean.txt'))
for n in ['seven_index','actual_growing_data']:
 assert curds[n]['text']==prune[n]['text'],n
 exact.append({'name':n,'provider_file':'reference/Pruning.lean.txt','provider_commit':'995217f497f6863b875322cf1db2f0be5c6da6e3','provider_acceptance':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','provider_status':'ACCEPTED_ORIGINAL_NATIVE','declaration':fp(curds[n]['text'])})
adapt=get('author_build/COPY_ADAPTATION.json')
before=oldds['actual_incoming_three_seed']['text'];after=curds['actual_incoming_three_seed']['text']
v=before
for d in adapt['groups']:
 assert v.count(d['before'])==1;v=v.replace(d['before'],d['after'])
assert v==after
new_names=[n for n in curds if n not in names+['seven_index','actual_growing_data']]
put('SOURCE_COMPOSITION.json',{'schema':1,'exact_copies':exact,'exact_copy_count':len(exact),'adapted_declaration':{'name':'actual_incoming_three_seed','before':fp(before),'after':fp(after),'groups':adapt['groups'],'reason':adapt['purpose']},'new_declarations':new_names,'new_declaration_count':len(new_names),'total_theorem_headers':len(curds),'full_prior_source_type_preserved':True,'full_prior_literal_audit_type_preserved':True,'no_generic_tail_induction_duplicated':True})
api_names=['carry_bounded','folded_carry_transition','folded_emission_no_overflow','folded_emission_overflow','folded_delay_update','canonical_next_no_overflow','canonical_next_overflow','canonical_three_nongrowth_small','canonical_admissible','admissible_next']
foundation=read('reference/Foundation.lean.txt');apis=[]
for name in api_names:
 provider_file='reference/Profiles.lean.txt' if name=='canonical_three_nongrowth_small' else 'reference/Foundation.lean.txt'
 provider=read(provider_file)
 matches=list(re.finditer(r'^(?:private )?theorem '+re.escape(name)+r'\b',provider,re.M))
 assert len(matches)==1,(name,len(matches));start=matches[0].start();end=provider.index(':=',start)
 header=provider[start:end];apis.append({'name':name,'provider_file':provider_file,'provider_identity':fp(provider),'provider_utf8_start':len(provider[:start].encode()),'header':header,'header_identity':fp(header)})
put('API_BINDINGS.json',{'schema':1,'headers':apis,'count':len(apis),'qualification':'These exact complete declaration headers come from the preserved accepted Foundation and Profiles bodies. Other copied declarations retain their reviewed imported API context; no private theorem is called across a module boundary.'})
put('ENDPOINT_CONTRACT.json',{'schema':1,'module':t['module'],'endpoint':t['endpoint'],'source':t['source'],'audit':t['audit'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'complete_source_type':t['complete_source_type'],'complete_literal_audit_type':t['complete_literal_audit_type'],'new_appendix':t['new_appendix'],'no_extra_public_premises':True,'prior_conclusion_status':'Retained byte-exact inside a new conjunction; its predicates are fully expanded in the literal audit.'})
put('FINAL_STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_COMPLETE_PROVENANCE','supersedes_early_metadata_pending_note':True,'early_commit':'917ff58e383d9d813633401afdb558680c36b4ab','early_source_audit_types_claim_unchanged':True,'source':t['source'],'audit':t['audit'],'independent_source_review':None,'native_execution':0,'model_execution':0,'original_acquisition':0,'ref_mutation':0})
print(json.dumps({'nodes':len(graph),'project_edges':project,'standard_edges':standard,'exact_copies':len(exact),'two_span_adaptation':True,'new_declarations':len(new_names),'headers':len(curds),'api_headers':len(apis)}))
