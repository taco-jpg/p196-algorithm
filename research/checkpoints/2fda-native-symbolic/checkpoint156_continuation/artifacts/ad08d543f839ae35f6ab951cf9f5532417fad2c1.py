#!/usr/bin/env python3
"""Complete source/API/closure metadata construction only. No native, network, or codec calls."""
import copy,hashlib,json,re,sys
from pathlib import Path

def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def imports(s):return re.findall(r'^import (\S+)\s*$',s,re.M)
def declarations(text,namespace,source):
 matches=list(re.finditer(r'^(private )?(def|theorem|structure) ([A-Za-z0-9_]+)\b',text,re.M));rows=[]
 for i,m in enumerate(matches):
  end=matches[i+1].start() if i+1<len(matches) else len(text)
  for stop in re.finditer(r'^(?:/--|/-!|#print |end(?:\s|$)|namespace )',text[m.end():end],re.M):
   end=m.end()+stop.start();break
  span=text[m.start():end].rstrip()+'\n';end=m.start()+len(span)
  if m[2]=='theorem':
   delimiter=re.search(r':=\s+by\b',span)
   if delimiter is None:raise ValueError('Missing complete proof delimiter: '+m[3])
   split=delimiter.start()
  elif m[2]=='structure':
   delimiter=re.search(r'\bwhere\b',span)
   if delimiter is None:raise ValueError('Missing structure delimiter: '+m[3])
   split=delimiter.start()
  else:split=span.index(':=')
  header=span[:split].rstrip()
  rows.append({'name':m[3],'qualified_name':namespace+'.'+m[3],'kind':m[2],'visibility':'private' if m[1] else 'public','source':source,'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:end].encode()),'complete_header':header,'complete_span':span,'header_identity':pin(header),'span_identity':pin(span)})
 return rows

def build(raw,cfg):
 ids={k:pin(v) for k,v in raw.items()};J=lambda k:json.loads(raw[k]);checks=[]
 def ck(label,ok):checks.append({'id':label,'passed':bool(ok)})
 def eq(label,a,b):
  r={'id':label,'passed':a==b}
  if a!=b:r.update(actual=a,expected=b)
  checks.append(r)
 def ident(label,t,p):
  a=pin(t)
  for k in ['blob','sha256','bytes']:eq(label+':'+k,a[k],p[k])
 eq('all_input_roles',sorted(raw),sorted(cfg['input_pins']))
 for k,p in cfg['input_pins'].items():ident('input:'+k,raw[k],p)
 c=J('native:input-closure.json');g=J('native:attempt002-result.json');plan=J('native:attempt002-plan.json');oldg=J('native:attempt001-result.json');oldplan=J('native:attempt001-plan.json');ix=J('native:native-index.json');repair=J('native:repair002.json');driver=J('native:driver-derivative.json');cp=J('native:parent-materialization.json');tm=J('native:object-transport-manifest.json')
 pa=J('parent:complete-source-api.json');pc=J('parent:complete-source-contract.json');pi=J('parent:final-intake.json');pp=J('actual_parent_root_peer')
 src=raw['native:source002.lean'];oldsrc=raw['native:source001.lean'];module=cfg['module'];namespace=cfg['namespace'];ds=declarations(src,namespace,pin(src));old_ds=declarations(oldsrc,namespace,pin(oldsrc));by={d['name']:d for d in ds};oldby={d['name']:d for d in old_ds}
 eps=[d['qualified_name'] for d in ds if d['kind']=='theorem' and d['visibility']=='public']
 eq('module',g['module'],module);eq('current_source',g['source'],pin(src));eq('plan_current_source',plan['source'],pin(src));eq('initial_source',oldg['source'],pin(oldsrc));eq('executed_closure_historical_initial_source',c['candidate_source'],pin(oldsrc))
 eq('plan_exact_input_closure',plan['input_closure'],ids['native:input-closure.json']);eq('native_exact_plan',g['plan'],ids['native:attempt002-plan.json']);eq('native_exact_driver',g['driver'],ids['native:run_gate.py'])
 eq('current16_declarations',len(ds),16);eq('private6',sum(d['visibility']=='private' for d in ds),6);eq('public8',len(eps),8);eq('definitions2',sum(d['kind'] in ['def','structure'] for d in ds),2)
 eq('mathematical_disposition_order',[d['name'] for d in ds],[d['name'] for d in cfg['mathematics']]);eq('single_import',imports(src),[cfg['parent_module']]);eq('plan_imports',plan['imports'],imports(src));eq('closure_imports',c['candidate_imports'],imports(src))
 eq('print_order',[namespace+'.'+s for s in re.findall(r'^#print axioms (\S+)\s*$',src,re.M)],eps);eq('native_endpoint_order',g['endpoints'],eps);eq('plan_endpoint_order',plan['endpoints'],eps);eq('separate_endpoint_file',J('native:endpoints.json'),eps)
 ck('strict_source_options',all(s in src for s in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 15000','set_option maxHeartbeats 1000000']))
 ck('no_source_bypass',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',src,re.M))
 changed=[]
 for d in ds:
  n=d['name'];o=oldby[n]
  eq('header_unchanged:'+n,d['complete_header'],o['complete_header']);eq('declaration_kind_unchanged:'+n,(d['kind'],d['visibility']),(o['kind'],o['visibility']))
  if d['complete_span']!=o['complete_span']:changed.append(n)
  else:eq('whole_unchanged_body:'+n,d['complete_span'],o['complete_span'])
  eq('source_span:'+n,src.encode()[d['start_byte']:d['end_byte']].decode(),d['complete_span']);ident('span_pin:'+n,d['complete_span'],d['span_identity']);ident('header_pin:'+n,d['complete_header'],d['header_identity'])
 eq('one_changed_proof_region',changed,['growing_nine_mixed_ports_neighbor_cases']);eq('37_added_bytes',len(src.encode())-len(oldsrc.encode()),37)
 e=repair['edit'];eq('repair_original_occurrence',oldsrc.count(e['before']),e['occurrences']);eq('repair_current_occurrence',src.count(e['after']),e['occurrences']);eq('repair_offset',oldsrc.index(e['before']),e['offset']);eq('whole_source_forward',oldsrc.replace(e['before'],e['after']),src);eq('whole_source_reverse',src.replace(e['after'],e['before']),oldsrc);eq('repair_before_pin',repair['before'],pin(oldsrc));eq('repair_after_pin',repair['after'],pin(src))
 eq('first_attempt_strict_failed',oldg['status'],'STRICT_FAILED');eq('first_attempt_only_strict',len(oldg['stages']),1);eq('first_attempt_exit',oldg['stages'][0]['exit_code'],1);ck('failed_sorryAx_rejected','sorryAx' in raw['native:attempt001-strict.log']);eq('first_attempt_has_no_object','object' in oldg,False)
 eq('driver_complete_after',driver['complete_after'],raw['native:run_gate.py']);ident('driver_original',driver['complete_before'],driver['before']);ident('driver_current',driver['complete_after'],driver['after']);forward=driver['complete_before']
 for i,e in enumerate(driver['edits']):eq('driver_edit_count:'+str(i),forward.count(e['before']),e['count']);forward=forward.replace(e['before'],e['after'])
 eq('whole_driver_forward',forward,driver['complete_after']);reverse=driver['complete_after']
 for i,e in reversed(list(enumerate(driver['edits']))):eq('driver_reverse_count:'+str(i),reverse.count(e['after']),e['count']);reverse=reverse.replace(e['after'],e['before'])
 eq('whole_driver_reverse',reverse,driver['complete_before'])

 # Inherited source texts are retained whole. Selected actual interfaces use a
 # proof-delimiter-aware current view, including the parent's additive let fix.
 docs=copy.deepcopy(pa['complete_input_defining_sources'])+[{'module':pa['module'],'source':pa['source'],'object':pa['object'],'complete_source_text':pa['complete_source_text'],'imports':pa['complete_current_closure']['candidate_imports']}]
 eq('all_six_defining_documents',len(docs),6);eq('whole_document_order',[d['module'] for d in docs],[r['module'] for r in c['rows']]);eq('first_five_documents_exact',docs[:-1],pa['complete_input_defining_sources'])
 project=[];standard=[];selected=[]
 for d,r in zip(docs,c['rows']):
  m=d['module'];text=d['complete_source_text'];ident('defining_source:'+m,text,r['source']);eq('defining_source_pin:'+m,d['source'],r['source']);eq('existing_object_pin:'+m,d['object'],r['object']);eq('full_imports:'+m,imports(text),r['imports']);eq('recorded_imports:'+m,d['imports'],r['imports'])
  for imp in r['imports']:(project if imp.startswith('P196.') else standard).append([m,imp])
  if m in cfg['selected_interfaces']:
   declmap={x['name']:x for x in declarations(text,m.split('.')[-1],d['source'])}
   for name in cfg['selected_interfaces'][m]:
    x=declmap[name];selected.append({'module':m,**x});eq('selected_complete_span:'+m+'.'+name,text.encode()[x['start_byte']:x['end_byte']].decode(),x['complete_span']);ident('selected_header:'+m+'.'+name,x['complete_header'],x['header_identity'])
 project.append([module,cfg['parent_module']]);eq('whole_project_edges',project,c['project_edges']);eq('whole_standard_edges',standard,c['standard_edges']);eq('edge_count',len(project),6);eq('standard_count',len(standard),1)
 eq('source_total',sum(r['source']['bytes'] for r in c['rows']),c['source_bytes']);eq('object_total',sum(r['object']['bytes'] for r in c['rows']),c['object_bytes']);eq('six_twelve_seven',(c['expected_input_pairs'],c['expected_input_members'],c['project_nodes_with_candidate']),(6,12,7))
 eq('actual_parent_intake',ids['parent:final-intake.json'],c['parent_complete_intake']);eq('actual_parent_review',ids['actual_parent_root_peer'],c['actual_parent_root_peer']);eq('parent_reviewer',pp['reviewer'],'/root');eq('parent_review_status',pp['status'],'PASS_WITH_ADDITIVE_METADATA_CORRECTION');eq('parent_source',pp['source'],pa['source']);eq('parent_object',pp['object'],pa['object']);eq('parent_native',pp['native'],c['parent_native']);eq('whole_parent_contract_pin',pp['contract'],ids['parent:complete-source-contract.json'])
 zero=next(d for d in selected if d['name']=='zero_residues_scalar');eq('additive_parent_let_header',zero['complete_header'],pp['metadata_qualification']['correct_complete_header']);eq('additive_parent_header_pin',zero['header_identity'],pp['metadata_qualification']['correct_header_identity'])
 parent_adj=next(d for d in declarations(pa['complete_source_text'],pa['module'].split('.')[-1],pa['source']) if d['name']=='adjacent_residues')
 eq('attributed_parent_helper_complete_body',by['adjacent_residues']['complete_span'],parent_adj['complete_span']);eq('attributed_parent_helper_complete_header',by['adjacent_residues']['complete_header'],parent_adj['complete_header'])
 eq('native_current_status',g['status'],'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT');eq('native_attempt',g['attempt'],2);eq('native_input_modules',g['input_modules'],6);eq('native_input_unchanged',g['inputs_unchanged'],True);eq('native_same_object',g['same_object_unchanged'],True);eq('native_accepted_rebuilds',g['accepted_rebuilds'],0)
 eq('same_strict_imported_axioms',g['strict_axioms'],g['imported_axioms']);eq('axiom_endpoint_order',list(g['strict_axioms']),eps)
 for name,ax in g['strict_axioms'].items():ck('allowed_axioms:'+name,set(ax)<= {'propext','Classical.choice','Quot.sound'});eq('unique_axioms:'+name,len(ax),len(set(ax)))
 for i,(name,receipt,log) in enumerate([('strict','attempt002-strict.json','attempt002-strict.log'),('official-replay','attempt002-official-replay.json','attempt002-official-replay.log'),('imported-axioms','attempt002-imported-axioms.json','attempt002-imported-axioms.log')]):
  s=g['stages'][i];eq('stage:'+name+':whole',s,J('native:'+receipt));eq('stage:'+name+':label',s['name'],name);eq('stage:'+name+':exit',s['exit_code'],0);eq('stage:'+name+':status',s['status'],'PASS');eq('stage:'+name+':timeout',s['wall_timeout'],False);eq('stage:'+name+':limits',s['limits'],c['limits']);ident('stage:'+name+':log',raw['native:'+log],s['log_pin'])
  if name!='official-replay':ck('stage:'+name+':warning_strict','-DwarningAsError=true' in s['command'] and '-j1' in s['command'])
  eq('stage:'+name+':compiler_PATH',s['PATH_compiler_prefix'],str(Path(c['compiler']['path']).parent))
 eq('three_current_native_stages',len(g['stages']),3);eq('official_replay_command',g['stages'][1]['command'],[c['checker']['path'],module]);eq('empty_replay_log',raw['native:attempt002-official-replay.log'],'')
 pat=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
 for name,key in [('attempt002-strict.log','strict_axioms'),('attempt002-imported-axioms.log','imported_axioms')]:
  text=raw['native:'+name];rows=[(m[1],[v.strip() for v in (m[2] or '').split(',') if v.strip()]) for m in re.finditer(pat,text)]
  eq('whole_log_consumed:'+name,re.sub(pat,'',text).strip(),'');eq('parsed_axiom_map:'+name,dict(rows),g[key]);eq('parsed_endpoint_order:'+name,[n for n,a in rows],eps)
 for k in ['compiler','checker','limits']:eq('plan_closure:'+k,plan[k],c[k])
 eq('pinned_compiler',c['compiler']['sha256'],'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023');eq('pinned_checker',c['checker']['sha256'],'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9');eq('limits',c['limits'],{'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1})
 eq('parent_materialization_status',cp['status'],'PASS_EXACT_12_READONLY_MEMBERS');eq('parent_materialization_count',len(cp['rows']),12)
 for r in c['rows']:
  for kind in ['source','object']:
   found=[x for x in cp['rows'] if x['module']==r['module'] and x['kind']==kind];eq('materialization_single:'+r['module']+':'+kind,len(found),1)
   if found:eq('materialization_identity:'+r['module']+':'+kind,found[0]['pin'],r[kind]);eq('materialization_exact:'+r['module']+':'+kind,found[0]['exact'],True)
 for key in ['decodes','rebuilds','proof_invocations']:eq('materialization:'+key,cp[key],0)
 eq('transport_source',tm['source'],pin(src));eq('transport_object',tm['raw_object'],g['object']);eq('transport_gate',tm['native_gate'],ids['native:attempt002-result.json']);eq('once_encoding',tm['encode_invocations'],1);eq('zero_decoding',tm['decode_invocations'],0);eq('zero_old_codec',tm['prior_object_codec_invocations'],0)
 eq('opaque_packet_identity',pin(raw['native:new-object.gzip.b64']),tm['logical_encoded_text']);eq('one_physical_transport',len(tm['literal_parts']),1);eq('transport_literal_pin',{k:tm['literal_parts'][0][k] for k in ['blob','sha256','bytes']},pin(raw['native:new-object.gzip.b64']));ck('transport_ASCII',raw['native:new-object.gzip.b64'].isascii());ck('transport_final_LF',raw['native:new-object.gzip.b64'].endswith('\n'))
 for name,p in ix['physical_artifacts'].items():
  if 'native:'+name in raw:ident('closed_native_publication:'+name,raw['native:'+name],p)
 eq('closed_native_index_current_source',ix['current_source'],pin(src));eq('closed_native_index_current_object',ix['current_raw_object'],g['object']);eq('closed_native_index_gate',ix['native_gate'],ids['native:attempt002-result.json'])
 scope={'author':cfg['author'],'native_complete':True,'independent_current_peer':None,'canonical_adoption':None,'source_changes_after_final_strict':[],'accepted_rebuilds':0,'historical_proof_replays':0,'object_decodes':0,'object_reencodings':0,'new_object_encoding_operations_already_closed':1,'actual196_resolved':False,'complete_k1_exclusion':False,'complete_preimage_converse':False,'universal_two_growth_exclusion':False,'fourteen_entrance':False,'current_actual_parent_root_peer':ids['actual_parent_root_peer'],'historical_parent_scope':pa['scope'],'dispositions':cfg['scope']}
 current_closure=copy.deepcopy(c);current_closure.update(schema='Orbit.GrowingNineProfiles.CurrentCompleteClosure.v1',status='NATIVE8_CLOSED_INDEPENDENT_PEER_PENDING',candidate_source=pin(src),candidate_object=g['object'],current_native_gate=ids['native:attempt002-result.json'],complete_current_parent_root_peer=pp,complete_original_executed_closure=c,original_executed_closure_identity=ids['native:input-closure.json'],scope=scope)
 eq('current_closure_all_six_whole_rows',current_closure['rows'],c['rows']);eq('current_closure_all_project_edges',current_closure['project_edges'],c['project_edges']);eq('current_closure_all_standard_edges',current_closure['standard_edges'],c['standard_edges'])
 # Whole reverse derivation changes only the explicitly listed additive fields.
 restored=copy.deepcopy(current_closure)
 for k in ['candidate_object','current_native_gate','complete_current_parent_root_peer','complete_original_executed_closure','original_executed_closure_identity']:restored.pop(k)
 for k in ['schema','status','candidate_source','scope']:restored[k]=c[k]
 eq('whole_closure_reverse',restored,c)
 api={'schema':'Orbit.GrowingNineProfiles.CompleteSourceAPI.v1','module':module,'namespace':namespace,'source':pin(src),'object':g['object'],'complete_source_text':src,'complete_declarations':ds,'public_endpoints':eps,'strict_axioms':g['strict_axioms'],'complete_input_defining_sources':docs,'complete_selected_inherited_interfaces':selected,'complete_current_closure':current_closure,'complete_original_parent_API':ids['parent:complete-source-api.json'],'complete_parent_header_qualification':pp['metadata_qualification'],'scope':scope}
 selected_by={d['module']+'.'+d['name']:d for d in selected}
 def selected_named(mod,name):return selected_by[mod+'.'+name]
 contract={'schema':'Orbit.GrowingNineProfiles.CompleteSourceNativeContract.v1','author':cfg['author'],'requested_independent_reviewer':cfg['requested_independent_reviewer'],'source':pin(src),'object':g['object'],'complete_API':pin(enc(api)),'complete_current_closure':current_closure,'complete_native_result':g,'complete_current_declarations':ds,'complete_public_endpoints':[d for d in ds if d['kind']=='theorem' and d['visibility']=='public'],'complete_private_helpers':[d for d in ds if d['visibility']=='private'],'complete_new_predicate':by['GrowingSourceNineProfile'],'complete_returned_record':by['IncomingWithGrowingNineProfiles'],'complete_original_first_hit_segment':selected_named('P196.Actual196OneGrowthFirstHitNine','FirstHitSegment'),'complete_original_incoming_predecessor':selected_named('P196.Actual196OneGrowthFirstHitPreimage','IncomingPredecessor'),'complete_original_growing_mode':selected_named('P196.Actual196OneGrowthFirstHitPreimage','GrowingEarlier'),'complete_original_nongrowing_mode':selected_named('P196.Actual196OneGrowthFirstHitPreimage','NongrowingEarlier'),'complete_previous_record':selected_named(cfg['parent_module'],'IncomingWithGrowingNines'),'complete_whole_word_language':selected_named('P196.Actual196OneGrowthFirstHitWord','LowGrowthWord'),'complete_adjacent_weight':selected_named('P196.Actual196OneGrowthFirstHitWord','digitWeight'),'complete_high_nine_condition':selected_named(cfg['parent_module'],'HighNineWord'),'complete_actual_parent_root_peer':pp,'exact_attributed_private_copy':{'current':by['adjacent_residues'],'parent':parent_adj,'source_changes':0,'qualification':'Full body/header identity, excluding following documentary comments. Parent whole-proof authority is reused.'},'mathematical_dispositions':cfg['mathematics'],'scope':scope}
 history={'schema':'Orbit.GrowingNineProfiles.CompletePreservedHistory.v1','complete_initial_source':oldsrc,'complete_current_source':src,'complete_source_only_checkpoint':J('native:source-only-checkpoint.json'),'complete_original_executed_closure':c,'complete_original_plan':oldplan,'complete_failed_result':oldg,'complete_failed_receipt':J('native:attempt001-strict.json'),'complete_failed_log':raw['native:attempt001-strict.log'],'complete_repair':repair,'complete_driver_derivative':driver,'complete_parent_history':J('parent:complete-author-history.json'),'complete_parent_root_peer':pp,'complete_parent_closed_author_reproduction':J('parent:standalone-reproduction.json'),'closed_native_publication_index':ix,'old_label_qualification':'Original pre-execution source pins/status and creation-time pending labels remain immutable history; current source/object/gate and actual parent peer are bound additively.','bounded_overlap':'Reuse complete inherited History010 overlap and prior unresolved LocalGrammar/History110 lookup. No repeated search and no old Criterion verification credit.','new_native_or_codec_invocations':0,'source_statement_changes':0}
 delta={'schema':'Orbit.GrowingNineProfiles.CompleteReversibleDirections.v1','directions':8,'source':{'before':oldsrc,'after':src,'before_pin':pin(oldsrc),'after_pin':pin(src),'edit':repair['edit']},'driver':{'before':driver['complete_before'],'after':driver['complete_after'],'before_pin':driver['before'],'after_pin':driver['after'],'edits':driver['edits']},'documents':{'before':pa['complete_input_defining_sources'],'after':docs,'appended':docs[-1],'before_pin':pin(enc(pa['complete_input_defining_sources'])),'after_pin':pin(enc(docs))},'closure':{'before':c,'after':current_closure,'before_pin':ids['native:input-closure.json'],'after_pin':pin(enc(current_closure)),'additive_keys':['candidate_object','current_native_gate','complete_current_parent_root_peer','complete_original_executed_closure','original_executed_closure_identity'],'replaced_keys':['schema','status','candidate_source','scope']}}
 eq('whole_documents_reverse',docs[:-1],pa['complete_input_defining_sources'])
 evidence={n:{'identity':ids['native:'+n],'complete_text':raw['native:'+n]} for n in ['attempt002-plan.json','attempt002-strict.json','attempt002-strict.log','attempt002-official-replay.json','attempt002-official-replay.log','attempt002-imported-axioms.json','attempt002-imported-axioms.log','attempt002-ImportedAudit.lean','object-encode-start.json','object-transport-manifest.json']}
 native={'schema':'Orbit.GrowingNineProfiles.CompleteNativeBindings.v1','complete_current_result':g,'complete_current_plan':plan,'complete_executed_closure':c,'complete_current_closure':current_closure,'complete_input_materialization':cp,'complete_evidence_texts':evidence,'complete_once_only_transport_manifest':tm,'opaque_transport_identity':ids['native:new-object.gzip.b64'],'no_new_native_or_codec_invocation':True,'current_independent_peer':None,'canonical_adoption':None}
 failures=[r for r in checks if not r['passed']]
 audit={'schema':'Orbit.GrowingNineProfiles.AuthorAudit.v1','status':'PASS' if not failures else 'FAIL','counts':{'DATA':len(checks),'failed':len(failures),'mathematics':16,'scope':16,'current_declarations':16,'public_endpoints':8,'complete_defining_documents':6,'selected_inherited_interfaces':len(selected),'input_pairs':6,'project_nodes':7,'project_edges':6,'standard_edges':1,'directions':8},'checks':checks,'failures':failures}
 outputs={'current_source':src,'complete_API':enc(api),'complete_contract':enc(contract),'current_closure':enc(current_closure),'complete_history':enc(history),'complete_delta':enc(delta),'native_bindings':enc(native),'scope':enc(scope),'audit':enc(audit)}
 return {'outputs':outputs,'objects':{'complete_API':api,'complete_contract':contract,'current_closure':current_closure,'native_bindings':native}}

if __name__=='__main__':
 if len(sys.argv)!=4:raise SystemExit('usage: build.py INPUTS.json CONFIGURATION.json OUTPUT_DIRECTORY')
 r=json.loads(Path(sys.argv[1]).read_text())['inputs'];cfg=json.loads(Path(sys.argv[2]).read_text());result=build(r,cfg);out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
 for role,text in result['outputs'].items():(out/(role+('.lean' if role=='current_source' else '.json'))).write_text(text)
 print(enc({'counts':json.loads(result['outputs']['audit'])['counts'],'outputs':{k:pin(v) for k,v in result['outputs'].items()},'returned_objects':list(result['objects'])}))
