#!/usr/bin/env python3
"""Whole GrowingZero source/native metadata reproduction; never invokes proofs or decoders."""
from pathlib import Path
import argparse,hashlib,json,re
B=Path(__file__).resolve().parent
OUT=B/'packet'
MODULE='P196.Actual196OneGrowthFirstHitGrowingZero'
NS=MODULE.split('.')[-1]
PARENT='P196.Actual196OneGrowthFirstHitPreimage'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def enc(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def decls(text,ns):
 matches=list(re.finditer(r'^(?:(private)\s+)?(def|theorem|structure)\s+(\w+)\b',text,re.M))
 stop=text.index('\n#print axioms ')
 rows=[]
 for i,m in enumerate(matches):
  end=matches[i+1].start() if i+1<len(matches) else stop
  span=text[m.start():end];delimiter=' where' if m[2]=='structure' else ' :='
  header=span[:span.index(delimiter)]
  rows.append({'name':m[3],'qualified_name':ns+'.'+m[3],'kind':m[2],'visibility':'private' if m[1] else 'public',
    'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:end].encode()),
    'complete_header':header,'complete_span':span,'header_identity':pin(header.encode()),'span_identity':pin(span.encode())})
 return rows
def build(raw):
 ids={k:pin(v.encode()) for k,v in raw.items()}
 j=lambda k:json.loads(raw[k])
 src=raw['source'];ds=decls(src,NS);by={d['name']:d for d in ds}
 c=j('closure');r=j('attempt002/result.json');plan=j('attempt002/plan.json');eps=j('endpoints')
 parent=j('parent_complete_api');peer=j('current_parent_root_peer');physical=j('reports/current-physical-readback.json')
 receipt=j('reports/new-object-encoding-receipt.json');pub=j('object_publication_readback')
 old=j('attempt001/result.json');repair=j('complete_repair002');oldds=decls(raw['attempt001_source'],NS)
 checks=[]
 def ck(label,ok):checks.append({'check':label,'status':'PASS' if ok else 'FAIL'})
 ck('whole candidate source bound in native, plan and executed closure',ids['source']==r['source']==plan['source']==c['candidate_source'])
 ck('exact current module',r['module']==plan['module']==c['candidate_module']==MODULE)
 ck('current plan, closure and driver exact',ids['attempt002/plan.json']==r['plan'] and ids['closure']==plan['input_closure'] and ids['driver']==r['driver'])
 ck('strict same-object replay and imported audit closed',r['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and r['attempt']==plan['attempt']==2)
 ck('all five original input pairs unchanged',r['input_modules']==len(c['rows'])==5 and r['inputs_unchanged'] is True and r['same_object_unchanged'] is True)
 ck('nine full declarations and five public theorems',len(ds)==9 and len([x for x in ds if x['kind']=='theorem' and x['visibility']=='public'])==5)
 ck('five exact endpoint orders',eps==r['endpoints']==plan['endpoints']==[NS+'.'+x for x in re.findall(r'^#print axioms (\w+)$',src,re.M)]==[x['qualified_name'] for x in ds if x['kind']=='theorem' and x['visibility']=='public'])
 ck('both actual axiom maps exact',r['strict_axioms']==r['imported_axioms'] and list(r['imported_axioms'])==eps)
 ck('single exact direct project import',re.findall(r'^import (\S+)$',src,re.M)==plan['imports']==c['candidate_imports']==[PARENT])
 ck('no axiom admission or native decision mechanism',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',src,re.M))
 ck('strict warning policy retained',all('-DwarningAsError=true' in x['command'] for x in r['stages'] if x['name']!='official-replay'))
 ck('zero accepted rebuilding or old replay',r['accepted_rebuilds']==plan['accepted_rebuilds']==plan['historical_proof_replays']==c['accepted_rebuilds']==c['historical_proof_replays']==0)
 ck('zero new input decodes',c['new_decodes']==0)
 ck('runtime exact pinned current closure',plan['compiler']==c['compiler'] and plan['checker']==c['checker'])
 ck('bounded whole native limits',all(x['limits']==c['limits'] for x in r['stages']))
 for k in ['source','frozen_source']:
  ck('physical '+k+' exact',physical['current_files'][k]['pin']==r['source'])
 for k in ['object','importable_object']:
  ck('physical '+k+' exact readonly',physical['current_files'][k]['pin']==r['object'] and physical['current_files'][k]['writable_bits']==0)
 ck('physical source reading invoked no proof or decoder',physical['status']=='PASS' and physical['native_result']==ids['attempt002/result.json'] and physical['proof_invocations']==physical['object_decodes']==physical['object_encodings']==0)
 for name in ['compiler','checker']:
  ck('physical exact '+name,physical['current_files'][name]['pin']['sha256']==c[name]['sha256'])
 docs=list(parent['complete_input_defining_sources'])+[{'module':parent['module'],'source':parent['source'],'object':parent['object'],'complete_source_text':parent['complete_source_text'],'imports':parent['complete_current_closure']['candidate_imports']}]
 ck('five whole defining documents',len(docs)==5 and [x['module'] for x in docs]==[x['module'] for x in c['rows']])
 edges=[];std=[]
 for row,doc,obs in zip(c['rows'],docs,physical['input_rows']):
  m=row['module'];text=doc['complete_source_text']
  ck('whole defining source '+m,pin(text.encode())==doc['source']==row['source']==obs['source']['pin'])
  ck('whole existing object '+m,doc['object']==row['object']==obs['object']['pin'] and obs['object']['writable_bits']==0)
  imports=re.findall(r'^import (\S+)$',text,re.M)
  ck('full imports '+m,imports==row['imports']==doc['imports'])
  for imp in imports:(edges if imp.startswith('P196.') else std).append([m,imp])
 edges.append([MODULE,PARENT])
 ck('all complete project and standard edges',edges==c['project_edges'] and std==c['standard_edges'] and len(edges)==5 and len(std)==1)
 ck('all pair/member/node/source/object totals',c['expected_input_pairs']==5 and c['expected_input_members']==10 and c['project_nodes_with_candidate']==6 and c['source_bytes']==sum(x['source']['bytes'] for x in c['rows'])==263436 and c['object_bytes']==sum(x['object']['bytes'] for x in c['rows'])==17755000)
 ck('actual current parent reviewer',peer['reviewer']=='/root' and peer['status']=='COMPLETE_CURRENT_SOURCE_REVIEW_PASS')
 pr=next(x for x in peer['modules'] if x['module']==PARENT)
 ck('actual Root parent source/object/native binding',pr['source']==parent['source'] and pr['object']==parent['object'] and pr['gate']==c['parent_native'])
 ck('executed closure retains actual parent review pin',ids['current_parent_root_peer']==c['current_parent_source_review'])
 ck('historical parent uncompiled Criterion zero credit retained',parent['scope']['dedup_boundary']['old_criterion_status']['verification_credit']==0)
 ck('complete nongrowing History010 Profiles identity retained',ids['historical_History010_Profiles']['sha256']==parent['scope']['dedup_boundary']['checked_history010_modules']['Profiles']['source_sha256'])
 ck('complete History010 Basic identity retained',ids['historical_History010_Basic']['sha256']==parent['scope']['dedup_boundary']['checked_history010_modules']['Basic']['source_sha256'])
 for i,name in enumerate(['strict','official-replay','imported-axioms']):
  s=j('attempt002/'+name+'.json')
  ck(name+' complete stage exact',s==r['stages'][i])
  ck(name+' complete log identity',ids['attempt002/'+name+'.log']==s['log_pin'])
  ck(name+' success with no timeout',s['status']=='PASS' and s['exit_code']==0 and s['wall_timeout'] is False)
 for ep,a in r['imported_axioms'].items():
  ck('exact allowed axiom subset '+ep,isinstance(a,list) and all(isinstance(x,str) for x in a) and len(a)==len(set(a)) and set(a)<={'propext','Classical.choice','Quot.sound'})
 ck('exact imported audit source','import '+MODULE in raw['attempt002/ImportedAudit.lean'] and [x for x in re.findall(r'^#print axioms (\S+)$',raw['attempt002/ImportedAudit.lean'],re.M)]==eps)
 for row in ds:
  span=src.encode()[row['start_byte']:row['end_byte']]
  ck('whole byte span '+row['name'],span.decode()==row['complete_span'] and pin(span)==row['span_identity'])
  ck('whole public/private header '+row['name'],row['complete_span'].startswith(row['complete_header']) and pin(row['complete_header'].encode())==row['header_identity'])
 ck('all headers unchanged by observed repair',[(x['name'],x['complete_header']) for x in ds]==[(x['name'],x['complete_header']) for x in oldds])
 changed=[new['name'] for oldd,new in zip(oldds,ds) if oldd['complete_span']!=new['complete_span']]
 ck('only exact scalar and final same-row proofs changed',changed==['zero_residues_scalar','first_hit_k1_isolated_nine_predecessor_nongrowing'])
 ck('failed source fully retained',repair['old_source']['text']==raw['attempt001_source'] and repair['old_source']['pin']==ids['attempt001_source']==old['source'])
 ck('repaired source fully retained',repair['new_source']['text']==src and repair['new_source']['pin']==ids['source'])
 ck('failed native record and log fully retained',repair['full_failed_gate']==old and repair['failed_gate']==ids['attempt001/result.json'] and repair['full_failed_log']==raw['attempt001/strict.log'])
 ck('first attempt is not passed',old['attempt']==1 and old['status']!='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and old['stages'][0]['exit_code']!=0)
 ck('original failed plan and driver exact',old['plan']==ids['attempt001/plan.json'] and old['driver']==ids['attempt001_driver'] and j('attempt001/plan.json')['input_closure']==ids['attempt001_closure'])
 ck('complete old and current driver retained',repair['old_driver']['text']==raw['attempt001_driver'] and repair['old_driver']['pin']==ids['attempt001_driver'] and repair['new_driver']==ids['driver'])
 ck('driver only descriptive schema rename',raw['attempt001_driver'].replace('p196.orbit.global-k1-preimage','p196.orbit.global-k1-growing-zero')==raw['driver'])
 ck('whole old and current closure retained',repair['old_closure']['text']==raw['attempt001_closure'] and repair['old_closure']['pin']==ids['attempt001_closure'] and repair['new_closure']==ids['closure'])
 ck('five closure input rows unchanged by repair',j('attempt001_closure')['rows']==c['rows'])
 ck('failed outputs excluded from current axiom map','sorryAx' in raw['attempt001/strict.log'] and all('sorryAx' not in x for x in r['imported_axioms'].values()))
 ck('new object encoded exactly once',receipt['status']=='PASS_ENCODED_NEW_OBJECT_ONCE' and receipt['successful_encoding_operations']==1 and receipt['object_decode_operations']==receipt['parent_objects_encoded']==0)
 ck('encoder/source/object/native identities complete',receipt['encoder']==ids['object_encoder'] and receipt['source']==r['source'] and receipt['raw_object']==r['object'] and receipt['native_result']==ids['attempt002/result.json'])
 ck('new opaque transport physically published exact',pub['status']=='PUBLISHED_EXACT_READBACK' and pub['pin']==receipt['physical_transport']==physical['current_files']['new_transport']['pin'])
 scope={'author':'/root/orbit_route','native_complete':True,'independent_current_peer':None,'canonical_adoption':None,
   'source_changes_after_final_strict':[],'accepted_rebuilds':0,'historical_proof_replays':0,'object_decodes':0,
   'new_object_encoding_operations':1,'original_raw_windows_reopened':False,'actual196_resolved':False,
   'complete_k1_exclusion':False,'fourteen_entrance':False,'residual_growing_high_nine_case_open':True,
   'complete_current_parent_peer':ids['current_parent_root_peer'],'complete_parent_peer_qualification':ids['current_parent_root_qualification'],
   'parent_creation_time_labels_retained':True,'historical_word_scope':parent['scope']['dedup_boundary'],
   'new_dedup_scope':'History010 Profiles classifies the isolated 0,9,0 pattern for nongrowing predecessors. The new theorem excludes that output pattern for a growing predecessor under actual carry and admissibility constraints. Bounded search is not a global absence claim.'}
 closure={'schema':'p196.orbit.growing-zero.current-complete-defining-closure.v1','candidate_module':MODULE,
   'candidate_source':ids['source'],'candidate_object':r['object'],'candidate_imports':plan['imports'],
   'complete_input_rows':c['rows'],'complete_project_edges':edges,'complete_standard_edges':std,
   'counts':{'input_pairs':5,'input_members':10,'nodes_with_candidate':6,'project_edges':5,'standard_edges':1,'input_source_bytes':263436,'input_object_bytes':17755000},
   'complete_executed_closure':c,'native_executed_closure':ids['closure'],'current_native_result':ids['attempt002/result.json'],
   'complete_current_parent_review':peer,'scope':scope}
 api={'schema':'p196.orbit.growing-zero.complete-source-api.v1','module':MODULE,'source':ids['source'],'object':r['object'],
   'complete_source_text':src,'complete_declarations':ds,'endpoints':eps,'axioms':r['imported_axioms'],
   'complete_input_defining_sources':docs,'complete_current_closure':closure,'scope':scope}
 parentby={d['name']:d for d in parent['complete_declarations']}
 nine=next(x for x in docs if x['module']=='P196.Actual196OneGrowthFirstHitNine')
 word=next(x for x in docs if x['module']=='P196.Actual196OneGrowthFirstHitWord')
 nineby={d['name']:d for d in decls(nine['complete_source_text'],'Actual196OneGrowthFirstHitNine')}
 wordby={d['name']:d for d in decls(word['complete_source_text'],'Actual196OneGrowthFirstHitWord')}
 descriptions=[
  'Two zero flanks in a genuine growing output force the same middle coefficient into {0,1,2,10}. Admissibility excludes zero boundary flanks; the original actual carries determine both quotients.',
  'An additional supplied middle nine contradicts that complete four-value restriction. No independent carry variables or arbitrary target row are selected.',
  'For a complete LowGrowthWord growing output, every nine retains the high-neighbor alternative and both actual incoming carries are one. The isolated-nine alternative alone is excluded.',
  'The original FirstHitSegment returns one exact IncomingPredecessor with all canonical rows, widths, every pointwise column, first-hit guards and both incoming modes retained. Its growing mode implies the complete HighNineWord on the same original g.',
  'A supplied isolated zero-nine-zero neighborhood in the original g excludes that same predecessor growing arm and returns its existing NongrowingEarlier arm. This is not a global first-hit exclusion.'
 ]
 contract={'schema':'p196.orbit.growing-zero.complete-source-native-contract.v1','source':ids['source'],'object':r['object'],
   'complete_api':pin(enc(api)),'complete_current_closure':closure,'complete_native_result':r,
   'complete_original_first_hit_segment':nineby['FirstHitSegment'],'complete_original_entry_restrictions':nineby['EntryRestrictions'],
   'complete_parent_word_entry':wordby['CompleteWordEntry'],'complete_original_incoming_predecessor':parentby['IncomingPredecessor'],
   'complete_original_growing_mode':parentby['GrowingEarlier'],'complete_original_nongrowing_mode':parentby['NongrowingEarlier'],
   'complete_new_predicate':by['HighNineWord'],'complete_new_returned_record':by['IncomingWithGrowingNines'],
   'complete_public_endpoints':[x for x in ds if x['kind']=='theorem' and x['visibility']=='public'],
   'complete_private_helpers':[x for x in ds if x['visibility']=='private'],
   'author_mathematical_dispositions':[{'endpoint':ep,'disposition':s} for ep,s in zip(eps,descriptions)],'scope':scope}
 hkeys=['initial_source','attempt001_source','attempt001_closure','attempt001_driver','attempt001/plan.json',
        'attempt001/result.json','attempt001/strict.json','attempt001/strict.log','complete_repair002',
        'patch_preparation_history','bounded_dedup_context','historical_History010_Basic','historical_History010_Profiles']
 history={'schema':'p196.orbit.growing-zero.complete-author-history.v1','complete_original_artifacts':{k:{'identity':ids[k],'complete_text':raw[k]} for k in hkeys},
   'changed_current_declaration_spans':changed,'public_statement_changes':[],'strict_attempts':[1,2],
   'rejected_attempt_has_no_acceptance_credit':True,'current_parent_review_is_additive':True,'old_creation_labels_unchanged':True}
 transport={'schema':'p196.orbit.growing-zero.new-object-physical-transport-manifest.v1','module':MODULE,
   'source':ids['source'],'raw_object':r['object'],'native_result':ids['attempt002/result.json'],
   'physical_transport':receipt['physical_transport'],'encoding':receipt['encoding'],
   'complete_encoding_receipt':receipt,'complete_physical_publication':pub,'whole_physical_readback':ids['reports/current-physical-readback.json'],
   'raw_object_is_logical_identity':True,'raw_object_standalone_fetch_not_required':True,
   'successful_encoding_operations':1,'object_decode_operations':0,'historical_objects_reencoded':0,
   'future_recovery_requirement':'Fetch exact physical text, verify all encoded identity fields, decompress once in an authorized restoration and compare complete raw object SHA256, Git blob identity and byte count.'}
 audit={'schema':'p196.orbit.growing-zero.complete-author-data-audit.v1','status':'PASS' if all(x['status']=='PASS' for x in checks) else 'FAIL',
   'checks':checks,'counts':{'DATA':len(checks),'author_math_dispositions':5,'failures':sum(x['status']!='PASS' for x in checks),'complete_inputs':len(raw)},
   'current_api':pin(enc(api)),'current_contract':pin(enc(contract)),'physical_readback':ids['reports/current-physical-readback.json'],'scope':scope}
 return {'complete-source-api.json':enc(api),'complete-source-contract.json':enc(contract),
   'current-import-closure.json':enc(closure),'complete-author-history.json':enc(history),
   'new-object-transport-manifest.json':enc(transport),'author-audit.json':enc(audit)}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--reproduce',action='store_true');args=ap.parse_args()
 raw=json.loads((OUT/'author-inputs.json').read_bytes());outputs=build(raw)
 audit=json.loads(outputs['author-audit.json'])
 if audit['status']!='PASS':
  path=OUT/'author-preparation-failed-audit.json'
  if not path.exists():path.write_bytes(outputs['author-audit.json'])
  raise AssertionError([x for x in audit['checks'] if x['status']=='FAIL'])
 if args.reproduce:
  index=json.loads((OUT/'author-input-index.json').read_bytes())
  checks=[{'check':'whole input '+k,'ok':pin(v.encode())==index['inputs'][k]} for k,v in raw.items()]
  checks += [{'check':'whole output '+k,'ok':v==(OUT/k).read_bytes() and pin(v)==index['outputs'][k]} for k,v in outputs.items()]
  checks += [{'check':'complete helper identity','ok':pin(Path(__file__).read_bytes())==index['helper']}]
  report={'schema':'p196.orbit.growing-zero.complete-standalone-reproduction.v1','status':'PASS' if all(x['ok'] for x in checks) else 'FAIL',
    'complete_inputs':len(raw),'whole_outputs':len(outputs),'checks':checks,'check_count':len(checks),
    'new_proof_invocations':0,'object_encodings':0,'object_decodes':0}
  p=OUT/'standalone-reproduction.json';b=enc(report)
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  assert report['status']=='PASS'
  print(json.dumps({k:report[k] for k in ['status','complete_inputs','whole_outputs','check_count']}))
 else:
  for name,b in outputs.items():
   p=OUT/name
   if p.exists():assert p.read_bytes()==b
   else:p.write_bytes(b)
  index={'schema':'p196.orbit.growing-zero.complete-author-input-output-index.v1',
    'inputs':{k:pin(v.encode()) for k,v in raw.items()},'outputs':{k:pin(v) for k,v in outputs.items()},
    'helper':pin(Path(__file__).read_bytes()),'complete_raw_input_capture':pin((OUT/'author-inputs.json').read_bytes())}
  p=OUT/'author-input-index.json';b=enc(index)
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  print(json.dumps({'status':'PASS','counts':audit['counts'],'outputs':index['outputs']}))
if __name__=='__main__':main()
