#!/usr/bin/env python3
"""Independent complete current source/contract binding review. No proof or codec invocation."""
from pathlib import Path
import argparse,hashlib,json,re
B=Path(__file__).resolve().parent
MODULE='P196.Actual196OneGrowthFirstHitNineProfiles'
NS=MODULE.split('.')[-1]
PARENT='P196.Actual196OneGrowthFirstHitNongrowingNine'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def enc(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def decls(text,ns):
 ms=list(re.finditer(r'^(?:(private)\s+)?(theorem|def|structure)\s+(\w+)\b',text,re.M))
 stop=text.index('\n#print axioms ') if '\n#print axioms ' in text else text.rfind('\nend ')
 out=[]
 for i,m in enumerate(ms):
  end=ms[i+1].start() if i+1<len(ms) else stop;span=text[m.start():end]
  if m[2]=='theorem':
   sep=re.search(r'\s*:=\s*by\b',span);assert sep is not None;split=sep.start()
  else:split=span.index(' where' if m[2]=='structure' else ' :=')
  head=span[:split]
  out.append({'name':m[3],'qualified_name':ns+'.'+m[3],'kind':m[2],'visibility':'private' if m[1] else 'public',
   'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:end].encode()),'complete_header':head,'complete_span':span,
   'header_identity':pin(head.encode()),'span_identity':pin(span.encode()),'header_rule':'theorem := by; structure where; definition outer :='})
 return out
def review(raw):
 ids={k:pin(v.encode()) for k,v in raw.items()};j=lambda k:json.loads(raw[k])
 ix=j('author_index');a=j('author_contract');c=j('closure');g=j('attempt001/result.json');plan=j('attempt001/plan.json')
 ph=j('physical_readback');parent=j('parent_complete_api');oldpeer=j('closed_parent_review');oldbind=j('closed_parent_bindings')
 rootpeer=j('current_root_preimage_peer');dedup=j('author_dedup');transport=j('transport001/manifest.json')
 src=raw['source'];ds=decls(src,NS);by={d['name']:d for d in ds};eps=j('endpoints');checks=[]
 def ck(name,ok):checks.append({'check':name,'status':'PASS' if ok else 'FAIL'})
 ck('whole current source everywhere',ids['source']==ix['source']==a['source']==g['source']==plan['source']==c['candidate_source'])
 ck('frozen entire source exact',raw['source']==raw['frozen_source']==a['complete_source'])
 ck('module and imports',c['candidate_module']==g['module']==plan['module']==MODULE and c['candidate_imports']==plan['imports']==re.findall(r'^import (\S+)$',src,re.M)==[PARENT])
 ck('single successful native attempt',g['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and g['attempt']==plan['attempt']==1)
 ck('complete native/plan/driver/closure pins',ids['attempt001/result.json']==ix['native']==a['current_native_gate'] and ids['attempt001/plan.json']==g['plan'] and ids['driver']==g['driver'] and ids['closure']==plan['input_closure'])
 ck('author embeds whole executed closure',a['complete_input_closure']==c)
 ck('creation label retained and qualified',c['status']=='CANDIDATE_NOT_INVOKED' and 'pre-execution' in a['executed_closure_creation_status'])
 ck('four whole endpoint orders',eps==ix['endpoints']==g['endpoints']==plan['endpoints']==[x['endpoint'] for x in a['contracts']]==[NS+'.'+x for x in re.findall(r'^#print axioms (\w+)$',src,re.M)] and len(eps)==4)
 ck('seven declarations one private helper',len(ds)==7 and len([x for x in ds if x['visibility']=='private'])==1)
 ck('four public theorems',eps==[x['qualified_name'] for x in ds if x['kind']=='theorem' and x['visibility']=='public'])
 ck('no admissions or native proof shortcut',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',src,re.M))
 ck('same object everywhere',g['object']==ix['logical_object']==a['current_object']==transport['object'])
 ck('all native inputs and object unchanged',g['inputs_unchanged'] is True and g['same_object_unchanged'] is True)
 ck('all actual axiom maps',g['strict_axioms']==g['imported_axioms']==a['allowed_axioms'] and list(g['imported_axioms'])==eps)
 ck('warnings remain fatal','set_option warningAsError false' not in src and all('-DwarningAsError=true' in x['command'] for x in g['stages'] if x['name']!='official-replay'))
 ck('no inherited rebuild or replay',g['accepted_rebuilds']==plan['accepted_rebuilds']==plan['historical_proof_replays']==c['accepted_rebuilds']==c['parent_proof_replays']==0)
 ck('six complete parents',len(c['rows'])==g['input_modules']==c['counts']['input_pairs']==6 and c['counts']['input_members']==12 and c['counts']['project_nodes_with_candidate']==7)
 docs=list(parent['complete_input_defining_sources'])+[{'module':parent['module'],'source':parent['source'],'object':parent['object'],'complete_source_text':parent['complete_source_text'],'imports':parent['complete_current_closure']['candidate_imports']}]
 docs.append({'module':PARENT,'source':oldpeer['source'],'object':oldpeer['object'],'complete_source_text':oldbind['complete_source'],'imports':['P196.Actual196OneGrowthFirstHitPreimage']})
 ck('whole defining document order',[x['module'] for x in docs]==[x['module'] for x in c['rows']]==[x['module'] for x in ph['input_rows']])
 edges=[];std=[]
 for row,doc,actual in zip(c['rows'],docs,ph['input_rows']):
  name=row['module'];imports=re.findall(r'^import (\S+)$',doc['complete_source_text'],re.M)
  ck('full source '+name,pin(doc['complete_source_text'].encode())==doc['source']==row['source']==actual['source']['pin'])
  ck('full object '+name,doc['object']==row['object']==actual['object']['pin'] and actual['object']['writable_bits']==0)
  ck('imports '+name,imports==row['imports']==doc['imports'])
  for imp in imports:(edges if imp.startswith('P196.') else std).append([name,imp])
 edges.append([MODULE,PARENT])
 ck('complete project and Std graph',edges==c['project_edges'] and std==c['standard_edges'] and len(edges)==6 and len(std)==1)
 ck('whole input byte totals',sum(x['source']['bytes'] for x in c['rows'])==c['counts']['source_bytes']==269984 and sum(x['object']['bytes'] for x in c['rows'])==c['counts']['object_bytes']==18996392)
 ck('actual immediate parent peer',oldpeer['reviewer']=='/root/orbit_route' and oldpeer['status']=='PASS' and oldpeer['source']==c['rows'][-1]['source'] and oldpeer['object']==c['rows'][-1]['object'])
 ck('whole parent bindings identity',ids['closed_parent_bindings']==oldpeer['complete_bindings'])
 ck('prior resolved metadata history retained',oldpeer['metadata_findings'][0]['status']=='RESOLVED_ADDITIVELY' and oldpeer['source_changes']==[])
 ck('Root Preimage authority separate',rootpeer['reviewer']=='/root' and rootpeer['status']=='COMPLETE_CURRENT_SOURCE_REVIEW_PASS' and ids['current_root_preimage_peer']==c['current_parent_peer'])
 pre=next(x for x in rootpeer['modules'] if x['module']==parent['module'])
 ck('Root parent exact source/object',pre['source']==parent['source'] and pre['object']==parent['object'])
 for k in ['current_source','frozen_source']:ck('physical '+k,ph['files'][k]['pin']==g['source'])
 for k in ['new_object','importable_object']:ck('physical '+k,ph['files'][k]['pin']==g['object'] and ph['files'][k]['writable_bits']==0)
 ck('independent physical observation no proof/codec',ph['status']=='PASS' and ph['native']==ids['attempt001/result.json'] and ph['proof_invocations']==ph['object_encodings']==ph['object_decodes']==0)
 for k in ['compiler','checker']:ck('exact runtime '+k,ph['files'][k]['pin']['sha256']==c[k]['sha256'] and plan[k]==c[k])
 for i,name in enumerate(['strict','official-replay','imported-axioms']):
  s=j('attempt001/'+name+'.json')
  ck(name+' whole receipt',s==g['stages'][i])
  ck(name+' whole log',ids['attempt001/'+name+'.log']==s['log_pin'])
  ck(name+' bounded success',s['status']=='PASS' and s['exit_code']==0 and s['wall_timeout'] is False and s['limits']==c['limits'])
  ck(name+' original search path',s['LEAN_PATH'].endswith('/recovered154-nine-profiles/lib') and s['PATH_compiler_prefix']==str(Path(c['compiler']['path']).parent))
 ck('official checker exact module',g['stages'][1]['command']==[c['checker']['path'],MODULE])
 ck('driver retains object and input guards',"assert pin(obj.read_bytes())==result['object']" in raw['driver'] and "check_inputs();result['inputs_unchanged']=True" in raw['driver'])
 ck('exact imported audit',re.findall(r'^#print axioms (\S+)$',raw['attempt001/ImportedAudit.lean'],re.M)==eps and raw['attempt001/ImportedAudit.lean'].startswith('import '+MODULE+'\n'))
 for ep,vals in g['imported_axioms'].items():ck('allowed axiom subset '+ep,isinstance(vals,list) and all(isinstance(x,str) for x in vals) and len(set(vals))==len(vals) and set(vals)<={'propext','Classical.choice','Quot.sound'})
 for row in ds:
  span=src.encode()[row['start_byte']:row['end_byte']]
  ck('complete span '+row['name'],span.decode()==row['complete_span'] and pin(span)==row['span_identity'])
  ck('complete proof-aware header '+row['name'],row['complete_span'].startswith(row['complete_header']) and pin(row['complete_header'].encode())==row['header_identity'])
 ck('previous record retained','previous : IncomingWithNines t W L g d p K' in by['IncomingWithNineProfiles']['complete_span'])
 ck('whole profile conditional on same NG mode','complete_profiles : NongrowingEarlier W K p g' in by['IncomingWithNineProfiles']['complete_span'])
 ck('both physical neighbor guards','(0 < i → q (i - 1) = 0 ∨ q (i - 1) = 4)' in by['nongrowing_preimage_zero_port_nine']['complete_header'] and '(i + 1 < K → q (i + 1) = 0 ∨ q (i + 1) = 4)' in by['nongrowing_preimage_zero_port_nine']['complete_header'])
 ck('same q actual carry profile','AsymmetricNineBridge q K i' in by['NinePreimageProfile']['complete_span'] and 'carry q (K - 1 - i)' in by['NinePreimageProfile']['complete_span'])
 ck('one-port result has no added word hypothesis','hword' not in by['nongrowing_preimage_one_port_nine']['complete_header'])
 ck('original first-hit segment premise','(hseg : FirstHitSegment t W L g d)' in by['first_hit_k1_complete_incoming_nines']['complete_header'])
 ck('full historical dedup identity',ids['author_dedup']==a['dedup'])
 ck('exact old Basic and Profiles',ids['historical_basic']==dedup['read_historical_sources']['Basic'] and ids['historical_profiles']==dedup['read_historical_sources']['Profiles'])
 ck('bounded prior-work qualification',dedup['new_proof_claims_from_search']==0 and any('bounded' in x for x in dedup['findings']))
 ck('uncompiled Criterion zero credit',parent['scope']['dedup_boundary']['old_criterion_status']['verification_credit']==0)
 ck('full existing opaque transport',ph['files']['opaque_transport']['pin']==transport['physical_transport']==ix['object_transport']==a['current_object_transport'])
 ck('one author encoding, no decoder',transport['new_encodings']==1 and transport['decodes']==0 and transport['status']=='ENCODED_ONCE' and transport['source_unchanged'] is True and transport['object_unchanged'] is True)
 ck('encoder/source/object/native complete binding',transport['encoder']==ids['encoder'] and transport['source']==g['source'] and transport['object']==g['object'] and transport['native_gate']==ids['attempt001/result.json'])
 mapping={'RootNineProfilesSource001':'source','RootNineProfilesClosure':'closure','RootNineProfilesDriver':'driver','RootNineProfilesEndpoints':'endpoints','RootNineProfilesGate':'attempt001/result.json','RootNineProfilesEncoder':'encoder','RootNineProfilesObjectManifest':'transport001/manifest.json','RootNineProfilesDedup':'author_dedup','RootNineProfilesAuthorContract':'author_contract'}
 for item in ix['artifacts']:
  role=item['role'];expected={k:item[k] for k in ['blob','sha256','bytes']}
  actual=ph['files']['opaque_transport']['pin'] if role=='RootNineProfilesObjectTransport' else ids[mapping.get(role,role)]
  ck('whole indexed artifact '+role,actual==expected)
 math=[
 {'endpoint':eps[0],'status':'PASS','basis':'The private right-neighbor helper uses actual forward carry0 and the reverse next quotient0. Source9 emits18. If its target neighbor is9, the exact emission and binary reverse bit force source4. Otherwise the complete ordinary digitWeight inequality against weight18=9 forces target0 and then source0. Reflection on the same admissible q supplies the left case. Both neighbor-existence guards remain; no unconditional interior or isolated-zero claim occurs.'},
 {'endpoint':eps[1],'status':'PASS','basis':'Actual carry0 at each physical boundary excludes either end for a source9 with incoming ports11. The two adjacent actual quotient transitions equal1 with binary previous bits, so both source neighbors are at least9. Both residues of9+1 are0. These elementary transition consequences retain prior attribution.'},
 {'endpoint':eps[2],'status':'PASS','basis':'Actual binary carries split into equal00, equal11 and unequal. The equal cases invoke the two checked endpoints. Unequal ports emit9 and reuse the exact closed asymmetric-neighbor theorem on the same q,K,i and complete target language. All three alternatives retain their explicit original ports and are exhaustive; none introduces independently selected bits.'},
 {'endpoint':eps[3],'status':'PASS','basis':'The closed predecessor existential is invoked once. Its exact p,K and entire IncomingWithNines are returned. Admissibility comes from its original earlier canonical row; the whole-word language changes width only through NongrowingEarlier.width. The first-hit/no-earlier-palindrome premises, time bounds, canonical witnesses, all pointwise maps, both actual modes and adjacent-nine restrictions remain in previous.'}
 ]
 scope=[
 'Complete current-source mathematics covers the private helper, four public proofs, complete profile and returned record, and every stated author contract.',
 'All six inherited source/object identities are checked. Their closed proofs and accepted reviews are reused; no new full inherited proof audit is claimed.',
 'History010 inverse labels and isolated-target Profiles, the immediately preceding asymmetric theorem, and elementary11 carry arithmetic retain their attribution.',
 'The zero-port neighbors{0,4}, exhaustive same-word profile and exact prior-row composition are reviewed with bounded dedup coverage; no repository-wide novelty claim.',
 'The executed closure keeps its pre-execution status as immutable creation history, with the successful current native gate bound separately.',
 'The immediate parent actual peer remains Orbit176. The Root Head18/Preimage source review is separate and neither is relabeled as the author of this module.',
 'This review invokes no compiler, replay, decoder, encoder or original raw/log window. The existing opaque object transport is read only as complete text.',
 'Canonical adoption, complete k=1 exclusion, universal Fourteen entrance and Decimal196Conjecture remain separate and are not claimed.'
 ]
 api={'schema':'p196.orbit.nine-profiles.complete-current-reviewed-api.v1','module':MODULE,'source':g['source'],'object':g['object'],
  'complete_source_text':src,'complete_declarations':ds,'complete_input_defining_sources':docs,'complete_input_closure':c,
  'endpoints':eps,'axioms':g['imported_axioms'],'actual_reviewer':'/root/orbit_route','canonical_adoption':None}
 pd={x['name']:x for x in decls(oldbind['complete_source'],'Actual196OneGrowthFirstHitNongrowingNine')}
 pr={x['name']:x for x in decls(parent['complete_source_text'],'Actual196OneGrowthFirstHitPreimage')}
 nine=next(x for x in docs if x['module']=='P196.Actual196OneGrowthFirstHitNine')
 nd={x['name']:x for x in decls(nine['complete_source_text'],'Actual196OneGrowthFirstHitNine')}
 bindings={'schema':'p196.orbit.nine-profiles.complete-independent-bindings.v1','reviewer':'/root/orbit_route',
  'source':g['source'],'object':g['object'],'complete_source':src,'complete_declarations':ds,'complete_current_api':pin(enc(api)),
  'complete_author_contract':a,'complete_executed_closure':c,'complete_native_result':g,'complete_physical_readback':ph,
  'whole_profile':by['NinePreimageProfile'],'whole_returned_record':by['IncomingWithNineProfiles'],
  'whole_original_first_hit_segment':nd['FirstHitSegment'],'whole_original_incoming_predecessor':pr['IncomingPredecessor'],
  'whole_parent_incoming_with_nines':pd['IncomingWithNines'],'whole_asymmetric_bridge':pd['AsymmetricNineBridge'],
  'actual_direct_parent_peer':ids['closed_parent_review'],'full_direct_parent_peer':oldpeer,
  'root_preimage_peer':ids['current_root_preimage_peer'],'full_author_dedup':dedup,
  'historical_basic':ids['historical_basic'],'historical_profiles':ids['historical_profiles'],
  'math':math,'scope':scope,'candidate_findings':[],'candidate_changes':[]}
 audit={'schema':'p196.orbit.nine-profiles.complete-independent-audit.v1',
  'status':'PASS' if all(x['status']=='PASS' for x in checks) else 'FAIL','checks':checks,
  'counts':{'DATA':len(checks),'failed':sum(x['status']!='PASS' for x in checks),'mathematics':4,'scope':len(scope),'input_roles':len(raw)}}
 report={'schema':'p196.orbit.nine-profiles.complete-current-source-peer.v1','reviewer':'/root/orbit_route','author':'/root',
  'status':audit['status'],'source':g['source'],'object':g['object'],'native':ids['attempt001/result.json'],
  'complete_current_api':pin(enc(api)),'complete_bindings':pin(enc(bindings)),'audit':pin(enc(audit)),
  'counts':audit['counts'],'total_dispositions':len(checks)+4+len(scope),'math':math,'scope':scope,
  'candidate_findings':[],'candidate_changes':[],'canonical_adoption':'SEPARATE','original_author_labels_preserved':True}
 return {'complete-api.json':enc(api),'bindings.json':enc(bindings),'audit.json':enc(audit),'review.json':enc(report)}
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--reproduce',action='store_true');args=ap.parse_args()
 raw=json.loads((B/'complete-inputs.json').read_bytes());out=review(raw);audit=json.loads(out['audit.json'])
 if audit['status']!='PASS':
  p=B/'reviewer-preparation-failed-audit.json'
  if not p.exists():p.write_bytes(out['audit.json'])
  raise AssertionError([x for x in audit['checks'] if x['status']=='FAIL'])
 if args.reproduce:
  index=json.loads((B/'review-input-index.json').read_bytes())
  checks=[{'check':'whole input '+k,'ok':pin(v.encode())==index['inputs'][k]} for k,v in raw.items()]
  checks += [{'check':'whole independent output '+k,'ok':v==(B/k).read_bytes() and pin(v)==index['outputs'][k]} for k,v in out.items()]
  checks += [{'check':'complete review helper','ok':pin(Path(__file__).read_bytes())==index['helper']}]
  r={'schema':'p196.orbit.nine-profiles.complete-independent-reproduction.v1',
   'status':'PASS' if all(x['ok'] for x in checks) else 'FAIL','input_roles':len(raw),'whole_outputs':len(out),
   'check_count':len(checks),'checks':checks,'proof_invocations':0,'object_encodings':0,'object_decodes':0}
  b=enc(r);p=B/'reproduction.json'
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  assert r['status']=='PASS';print(json.dumps({k:r[k] for k in ['status','input_roles','whole_outputs','check_count']}))
 else:
  for name,b in out.items():
   p=B/name
   if p.exists():assert p.read_bytes()==b
   else:p.write_bytes(b)
  index={'schema':'p196.orbit.nine-profiles.complete-review-input-index.v1',
   'inputs':{k:pin(v.encode()) for k,v in raw.items()},'outputs':{k:pin(v) for k,v in out.items()},
   'helper':pin(Path(__file__).read_bytes()),'input_capture':pin((B/'complete-inputs.json').read_bytes())}
  b=enc(index);p=B/'review-input-index.json'
  if p.exists():assert p.read_bytes()==b
  else:p.write_bytes(b)
  print(json.dumps({'status':'PASS','counts':audit['counts'],'outputs':index['outputs']}))
if __name__=='__main__':main()
