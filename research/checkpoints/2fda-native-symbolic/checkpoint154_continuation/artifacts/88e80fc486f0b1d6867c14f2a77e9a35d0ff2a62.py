#!/usr/bin/env python3
"""Reproduce complete Preimage source/native metadata without invoking proofs."""
from pathlib import Path
import argparse,hashlib,json,re
B=Path(__file__).resolve().parent
MODULE='P196.Actual196OneGrowthFirstHitPreimage'
NS=MODULE.split('.')[-1]
A=B/'attempt001'
OUT=B/'packet'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def enc(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def decls(text,ns):
 matches=list(re.finditer(r'^(?:(private)\s+)?(def|theorem|structure)\s+(\w+)\b',text,re.M))
 stop=text.index('\n#print axioms ')
 result=[]
 for i,m in enumerate(matches):
  end=matches[i+1].start() if i+1<len(matches) else stop
  span=text[m.start():end];delimiter=' where' if m[2]=='structure' else ' :='
  head=span[:span.index(delimiter)]
  result.append({'name':m[3],'qualified_name':ns+'.'+m[3],'kind':m[2],'visibility':'private' if m[1] else 'public','start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:end].encode()),'complete_header':head,'complete_span':span,'header_identity':pin(head.encode()),'span_identity':pin(span.encode())})
 return result
def paths():
 p={'source':B/'sources/P196/Actual196OneGrowthFirstHitPreimage.lean',
    'frozen_source':A/'Actual196OneGrowthFirstHitPreimage.lean','new_object':A/'candidate.olean',
    'plan':A/'plan.json','result':A/'result.json','imported_audit_source':A/'ImportedAudit.lean',
    'driver':B/'run_gate.py','closure':B/'reports/import-closure.json',
    'original_closure':B/'reports/original-unexecuted-closure.json',
    'endpoints':B/'reports/current-endpoints.json',
    'materialization':B/'reports/restoration-result001.json',
    'materialization_adapter':B/'restore_four_pairs.py',
    'materialization_intent':B/'reports/restoration-intent001.json',
    'old_source_only_checkpoint':B/'reports/unexecuted-gate-checkpoint.json',
    'old_source_only_index':B/'reports/source-only-physical-index.json',
    'old_source_only_contract':B/'reports/complete-source-contract.json',
    'complete_source_delta':B/'reports/static-source-correction.json',
    'parent_word_api':B/'reports/word-complete-source-api.json',
    'parent_word_peer':B/'reports/current-word-parent-review.json',
    'authority_recovery':B/'reports/localgrammar-authority-recovery.json',
    'preparation_history':B/'reports/author-preparation-history.json'}
 for stage in ['strict','official-replay','imported-axioms']:
  p[stage+'_receipt']=A/(stage+'.json');p[stage+'_log']=A/(stage+'.log')
 c=json.loads(p['closure'].read_bytes())
 for row in c['rows']:
  for kind in ['source','object']:p['input_'+kind+':'+row['module']]=Path(row[kind+'_path'])
 return p
def build(raw):
 ids={k:pin(v) for k,v in raw.items()}
 data=lambda key:json.loads(raw[key])
 src=raw['source'].decode();d=decls(src,NS)
 c=data('closure');oldc=data('original_closure');r=data('result');p=data('plan');eps=data('endpoints')
 parent=data('parent_word_api');peer=data('parent_word_peer');rest=data('materialization')
 checks=[]
 def ck(name,value):checks.append({'check':name,'status':'PASS' if value else 'FAIL'})
 ck('source full frozen equality',raw['source']==raw['frozen_source'])
 ck('plan/result/current source exact',ids['source']==p['source']==r['source']==c['candidate_source'])
 ck('single attempt001',r['attempt']==p['attempt']==1)
 ck('whole plan and driver bound',ids['plan']==r['plan'] and ids['driver']==r['driver'])
 ck('full current closure bound',ids['closure']==p['input_closure']==rest['closure'])
 ck('exact native success',r['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
 ck('new object same raw identity',ids['new_object']==r['object'] and r['same_object_unchanged'] is True)
 ck('all existing imports unchanged',r['inputs_unchanged'] is True)
 ck('four import pairs',len(c['rows'])==r['input_modules']==rest['pairs']==4)
 ck('all six public endpoint names',eps==p['endpoints']==r['endpoints']==[NS+'.'+x for x in re.findall(r'^#print axioms (\w+)$',src,re.M)]==[x['qualified_name'] for x in d if x['kind']=='theorem' and x['visibility']=='public'] and len(eps)==6)
 ck('six strict/imported maps exact',r['strict_axioms']==r['imported_axioms'] and list(r['imported_axioms'])==eps)
 ck('actual source import exact',re.findall(r'^import (\S+)$',src,re.M)==p['imports']==c['candidate_imports']==['P196.Actual196OneGrowthFirstHitWord'])
 ck('twelve whole declarations',len(d)==12)
 ck('no prohibited proof mechanisms',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',src,re.M))
 ck('strict warnings preserved',all('-DwarningAsError=true' in s['command'] for s in r['stages'] if s['name']!='official-replay'))
 ck('no accepted proof rebuild',r['accepted_rebuilds']==p['accepted_rebuilds']==rest['parent_rebuilds']==0)
 ck('no historical replay',p['historical_proof_replays']==rest['parent_replays']==0)
 ck('fresh restoration distinct from original raw windows',rest['original_raw_verification_windows_reopened'] is False and rest['old_exporter_decodes']==0 and rest['new_recovery_transport_materializations']==2)
 ck('runtime exact pinned checks',rest['runtime_hashes_checked'] is True and rest['compiler']==c['compiler']==p['compiler'] and rest['checker']==c['checker']==p['checker'])
 ck('unexecuted checkpoint remains exact history',data('old_source_only_checkpoint')['native']['strict']=='NOT_INVOKED')
 ck('original path closure retained',ids['original_closure']==c['original_unexecuted_closure'])
 ck('fresh path derivative retains full input pins',[{k:x[k] for k in ['module','source','object','imports']} for x in c['rows']]==[{k:x[k] for k in ['module','source','object','imports']} for x in oldc['rows']])
 ck('original pending labels remain historical',c['descriptive_historical_pending_labels_preserved'] is True)
 edges=[];std=[];docs=[]
 for row in c['rows']:
  name=row['module']
  for kind in ['source','object']:ck('full '+kind+' input '+name,ids['input_'+kind+':'+name]==row[kind])
  text=raw['input_source:'+name].decode()
  imports=re.findall(r'^import (\S+)$',text,re.M)
  ck('complete defining imports '+name,imports==row['imports'])
  for imp in imports:(edges if imp.startswith('P196.') else std).append([name,imp])
  docs.append({'module':name,'source':row['source'],'object':row['object'],'complete_source_text':text,'imports':imports})
 edges.append([MODULE,'P196.Actual196OneGrowthFirstHitWord'])
 ck('all actual project/std edges',edges==c['project_edges'] and std==c['standard_edges'])
 ck('parent complete Word source reused',parent['source']==c['rows'][-1]['source'] and parent['complete_source_text']==raw['input_source:P196.Actual196OneGrowthFirstHitWord'].decode())
 ck('all three inherited defining documents exact',parent['complete_input_defining_sources']==docs[:3])
 ck('actual additive Root parent peer',peer['reviewer']=='/root' and peer['status']=='PASS_CURRENT_SOURCE_AND_STATED_CONTRACT')
 wordpeer=next(x for x in peer['modules'] if x['module']=='P196.Actual196OneGrowthFirstHitWord')
 ck('Root peer source/object exact',wordpeer['source']==c['rows'][-1]['source'] and wordpeer['object']==c['rows'][-1]['object'])
 ck('parent historical Criterion zero credit',parent['scope']['dedup_boundary']['old_criterion_status']['verification_credit']==0)
 ck('bounded LocalGrammar absence only',data('authority_recovery')['status']=='BOUNDED_SEARCH_NO_DEFINING_LOCALGRAMMAR_RECOVERED' and 'not a universal absence claim' in data('authority_recovery')['scope'])
 for i,stage in enumerate(['strict','official-replay','imported-axioms']):
  s=data(stage+'_receipt')
  ck(stage+' full receipt',s==r['stages'][i])
  ck(stage+' whole log',ids[stage+'_log']==s['log_pin'])
  ck(stage+' passed bounded',s['status']=='PASS' and s['exit_code']==0 and not s['wall_timeout'] and s['limits']==c['limits'])
 for ep,axioms in r['imported_axioms'].items():ck('exact allowed axiom subset '+ep,len(axioms)==len(set(axioms)) and set(axioms)<={'propext','Classical.choice','Quot.sound'})
 for row in d:
  b=raw['source'][row['start_byte']:row['end_byte']]
  ck('whole declaration '+row['qualified_name'],b.decode()==row['complete_span'] and pin(b)==row['span_identity'])
  ck('whole header '+row['qualified_name'],row['complete_span'].startswith(row['complete_header']) and pin(row['complete_header'].encode())==row['header_identity'])
 scope={'author':'/root/orbit_route','native_complete':True,'source_changes_after_final_strict':[],'independent_current_peer':None,'canonical_adoption':None,'actual196_resolved':False,'complete_k1_exclusion':False,'fourteen_entrance':False,'parent_rebuilds':0,'parent_replays':0,'original_raw_windows_reopened':False,'fresh_recovery_transport_materializations':2,'parent_current_review':ids['parent_word_peer'],'parent_creation_time_pending_labels_retained':True,'dedup_boundary':parent['scope']['dedup_boundary'],'bounded_authority_recovery':ids['authority_recovery']}
 closure={'schema':'p196.orbit.preimage.current-complete-defining-closure.v1','candidate_module':MODULE,'candidate_source':ids['source'],'candidate_object':ids['new_object'],'candidate_imports':p['imports'],'complete_rows':c['rows'],'complete_project_edges':edges,'complete_standard_edges':std,'native_executed_closure':ids['closure'],'original_unexecuted_closure':ids['original_closure'],'exact_materialization':ids['materialization'],'current_parent_review':ids['parent_word_peer']}
 api={'schema':'p196.orbit.preimage.complete-source-api.v1','module':MODULE,'source':ids['source'],'object':ids['new_object'],'complete_source_text':src,'complete_declarations':d,'endpoints':eps,'axioms':r['imported_axioms'],'complete_current_closure':closure,'complete_input_defining_sources':docs,'scope':scope}
 nine=decls(raw['input_source:P196.Actual196OneGrowthFirstHitNine'].decode(),'Actual196OneGrowthFirstHitNine')
 nineby={x['name']:x for x in nine};wordby={x['name']:x for x in parent['complete_declarations']}
 dispositions=[
 'The actual nongrowing head balance retains the same reverse port; high output forces original head5..9 and first carry0.',
 'The actual growing outer equation forces source head9, target head10, first carry0, outer reverse carry1 and width at least2.',
 'A second source9 propagates through the same finite target NineWord; the terminal zero carry contradicts actual growth. No independently selected ports occur.',
 'The surviving genuine growing preimage has second coefficient10..18, second carry1 and exact target second q1-10. Its remaining ports stay unrestricted unless stated.',
 'Canonical existence, representation_next and uniqueness return the actual t-2 row while retaining CompleteWordEntry, every map, exact width and both incoming modes.',
 'A supplied non-ten middle head excludes only the growing earlier mode and returns the complete same-witness IncomingPredecessor record.'
 ]
 contract={'schema':'p196.orbit.preimage.complete-native-mathematics-contract.v1','source':ids['source'],'object':ids['new_object'],'complete_source_api':pin(enc(api)),'complete_current_closure':closure,'complete_native_result':r,'complete_original_first_hit_segment':nineby['FirstHitSegment'],'complete_original_entry_restrictions':nineby['EntryRestrictions'],'complete_parent_word_entry':wordby['CompleteWordEntry'],'complete_new_returned_records':[x for x in d if x['kind']=='structure'],'complete_public_endpoints':[x for x in d if x['kind']=='theorem' and x['visibility']=='public'],'author_mathematical_dispositions':[{'endpoint':ep,'disposition':s} for ep,s in zip(eps,dispositions)],'whole_additive_parent_root_peer':peer,'scope':scope}
 history={k:{'identity':ids[k],'complete_text':raw[k].decode()} for k in ['old_source_only_checkpoint','old_source_only_index','old_source_only_contract','original_closure','complete_source_delta','preparation_history','authority_recovery','materialization_intent']}
 audit={'schema':'p196.orbit.preimage.complete-author-data-audit.v1','status':'PASS' if all(x['status']=='PASS' for x in checks) else 'FAIL','checks':checks,'counts':{'DATA':len(checks),'author_math_dispositions':len(dispositions),'failures':sum(x['status']!='PASS' for x in checks),'whole_inputs':len(raw)},'api':pin(enc(api)),'contract':pin(enc(contract)),'scope':scope}
 return {'complete-source-api.json':enc(api),'mathematical-contract.json':enc(contract),'author-audit.json':enc(audit),'current-import-closure.json':enc(closure),'complete-history.json':enc(history)}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--reproduce',action='store_true');a=ap.parse_args()
 ps=paths();raw={k:p.read_bytes() for k,p in ps.items()};out=build(raw);OUT.mkdir(exist_ok=True)
 audit=json.loads(out['author-audit.json']);assert audit['status']=='PASS',[x for x in audit['checks'] if x['status']=='FAIL']
 if a.reproduce:
  index=json.loads((OUT/'complete-input-index.json').read_bytes())
  checks=[{'check':'whole input '+k,'ok':pin(v)==index['inputs'][k]['pin']} for k,v in raw.items()]
  checks += [{'check':'whole output '+k,'ok':v==(OUT/k).read_bytes() and pin(v)==index['outputs'][k]} for k,v in out.items()]
  checks += [{'check':'complete builder identity','ok':pin(Path(__file__).read_bytes())==index['builder']}]
  report={'schema':'p196.orbit.preimage.complete-standalone-reproduction.v1','status':'PASS' if all(x['ok'] for x in checks) else 'FAIL','inputs':len(raw),'whole_outputs':len(out),'check_count':len(checks),'checks':checks,'new_proof_invocations':0,'object_decodes':0,'object_encodings':0}
  b=enc(report);p=OUT/'reproduction.json'
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  assert report['status']=='PASS';print(json.dumps({k:report[k] for k in ['status','inputs','whole_outputs','check_count']}))
 else:
  for name,b in out.items():
   p=OUT/name
   if p.exists():assert p.read_bytes()==b
   else:p.write_bytes(b)
  index={'schema':'p196.orbit.preimage.complete-author-input-index.v1','inputs':{k:{'path':str(ps[k]),'pin':pin(v),'logical_binary_only':k=='new_object' or k.startswith('input_object:')} for k,v in raw.items()},'outputs':{k:pin(v) for k,v in out.items()},'builder':pin(Path(__file__).read_bytes())}
  b=enc(index);p=OUT/'complete-input-index.json'
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  print(json.dumps({'status':audit['status'],'counts':audit['counts'],'outputs':index['outputs']}))
if __name__=='__main__':main()
