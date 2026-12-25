"""Source/evidence assembly only. No compiler, checker, query, or intake."""
from pathlib import Path
import hashlib, importlib.util, json, re, sys, zipfile, ast
sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
PROV=Path('/workspace/scratch/ffba608bf883/provenance')
OLD=Path('/tmp/p196_completion26_source_preparation/frozen')
INPUT=HERE/'inputs'
TERM=INPUT/'context'
PREFIX='P196.UniformCapLeftTailDynamics.'
CORE_SHA='fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def read(path,pin=None):
    b=Path(path).read_bytes();b.decode('utf-8');need(pin is None or sha(b)==pin,'Pin differs: '+str(path));return b
def js(path,pin=None):return json.loads(read(path,pin))
parser_path=PROV/'accepted311_intake_preparation/frozen/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
read(parser_path,'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
spec=importlib.util.spec_from_file_location('completion27_lexer',parser_path);lexer=importlib.util.module_from_spec(spec);spec.loader.exec_module(lexer)
core_raw=read(TERM/'accepted394_core.json',CORE_SHA);core=json.loads(core_raw);accepted={x['module']:x for x in core['pairs']};need(len(accepted)==394,'Core count')
old_raw=read(OLD/'manifest.json','fc33d29aeb0463d512b9a7e66a254ebbb6741a7f54e890cbc1c672d65bad0d52');old=json.loads(old_raw);old_rows={x['module']:x for x in old['targets']}
gate_raw=read(TERM/'completion26_gate.json','7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a');gate=json.loads(gate_raw)
files={};targets=[];coverage={};reviews={};source_origins={}
def put(name,b):
    b.decode('utf-8');need(name not in files or files[name]==b,'Conflicting output '+name);files[name]=b;return name
def cp(path,name,pin=None):return put(name,read(path,pin))
def review(path,pin,name):
    b=read(path,pin);j=json.loads(b);field=next((k for k in ['verdict','status'] if str(j.get(k,'')).startswith('PASS')),None);need(field is not None,'Review status '+str(path));verdict=j[field];n=put('reviews/'+name,b)
    reviews[n]={'sha256':sha(b),'bytes':len(b),'status':verdict,'original_status_field':field,'original_path':str(path)};return n
def audit_names(text,endpoints):
    scopes=[];result=[]
    for line in lexer.strip(text).splitlines():
        n=re.match(r'^\s*namespace\s+([A-Za-z0-9_\.]+)\s*$',line)
        if n:scopes.append(n.group(1));continue
        if re.match(r'^\s*section(?:\s+[A-Za-z0-9_\.]+)?\s*$',line):scopes.append(None);continue
        if re.match(r'^\s*end(?:\s+[A-Za-z0-9_\.]+)?\s*$',line):
            need(bool(scopes),'Unbalanced lexical namespace');scopes.pop();continue
        n=re.match(r'^\s*#print\s+axioms\s+([A-Za-z0-9_\.\']+)\s*$',line)
        if n:
            name=n.group(1);prefix='.'.join(x for x in scopes if x)
            qualified=prefix+'.'+name if prefix else name
            result.append(name if name in endpoints else qualified)
    return result
def add(module,path,pin,endpoints,provenance,review_paths):
    need(module not in accepted and module not in {x['module'] for x in targets},'Accepted/duplicate target '+module)
    b=read(path,pin);text=b.decode();imports=lexer.imports(text);need(not list(lexer.banned_matches(lexer.strip(text))),'Forbidden proof escape '+module)
    printed=audit_names(text,endpoints)
    need(set(printed)==set(endpoints) and len(printed)==len(endpoints),'Audit endpoints '+module)
    rel=module.replace('.','/')+'.lean';src='source_text/'+rel+'.txt';put(src,b)
    row={'module':module,'source_path':src,'target_source_path':rel,'source_sha256':sha(b),'source_utf8_bytes':len(b),'imports':imports,'endpoints':endpoints,'provenance':provenance}
    targets.append(row);coverage[module]=review_paths;source_origins[module]=str(path);return row

plan=js(HERE/'selection_plan.json')
module_count=len(plan['previous_targets'])+len(plan['new_targets'])
endpoint_count=sum(len(old_rows[e['module']]['endpoints']) for e in plan['previous_targets'])+sum(len(e['endpoints']) for e in plan['new_targets'])
need(plan['accepted394_core_sha256']==CORE_SHA,'Selection core differs')
old_aggregate=js(OLD/'source_interface_review.json')
old_coverage={r['module']:r['reviews'] for r in old_aggregate['module_review_coverage']}
nonpasses=[r for r in gate['targets'] if r['status']!='PASSED']
need(len(nonpasses)==14 and gate['new_objects_checked']==14 and gate['endpoint_audits_checked']==24,'Actual Completion26 partition differs')
need(sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)==6,'Six actual failures required')
repaired_count=sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)
blocked_count=sum(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' for r in nonpasses)
preventive_count=sum(bool(r.get('preventive_delta')) for r in plan['previous_targets'])
unchanged_blocked_count=blocked_count-preventive_count
need(blocked_count==8,'Eight actual blocked sources required')
need({r['module'] for r in plan['previous_targets']}=={r['module'] for r in nonpasses},'Original nonpass selection differs')
record_by_module={r['module']:r for r in nonpasses}
# Original failed bytes were recovered from exact immutable evidence, not by a new download.

def preserve_failed(entry,record,before):
    module=entry['module'];short=module.rsplit('.',1)[1]
    for f in entry['history_files']:cp(f['path'],'lineage/actual_failure_repairs/'+short+'/'+f['archive_path'],f['sha256'])
    evidence=INPUT/'failures26'/short
    receipt=read(evidence/'receipt.json',record['builder_receipt_sha256']);r=json.loads(receipt)
    need(r['source_sha256']==before['source_sha256'] and r['passed'] is False,'Failed receipt classification differs')
    source=read(evidence/'source.lean',before['source_sha256'])
    need(source==read(OLD/before['source_path'],before['source_sha256']),'Failed source differs from original selected bytes')
    put('lineage/actual_failures/'+short+'/receipt.json',receipt)
    put('lineage/actual_failures/'+short+'/source.before.lean.txt',source)
    step=next(x for x in r['steps'] if x['name']=='compile')
    log=read(evidence/'compile.log',step['log_sha256'])
    put('lineage/actual_failures/'+short+'/compile.log',log)
    return sha(receipt)

for entry in plan['previous_targets']:
    module=entry['module'];short=module.rsplit('.',1)[1];record=record_by_module[module];before=old_rows[module]
    adopted=[review(OLD/r['path'],r['sha256'],'original26_'+Path(r['path']).name) for r in old_coverage[module]]
    repaired=record['status']=='FAILED_NOT_ACCEPTED'
    preventive=bool(entry.get('preventive_delta'))
    need(not(repaired and preventive),'Actual failure misclassified as preventive')
    provenance={'scope':'repaired_actual_failure' if repaired else 'preventive_original_blocked_target' if preventive else 'unchanged_original_blocked_target','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','original_completion26_status':record['status'],'original_source_sha256':before['source_sha256'],'original_source_commit':plan['original_completion26_source_commit'],'original_gate_sha256':sha(gate_raw),'original_module_origin':before['provenance']}
    if repaired:
        need(entry['source_sha256']!=before['source_sha256'],'Unchanged failed source selected')
        need(lexer.imports(read(entry['source_path'],entry['source_sha256']).decode())==before['imports'],'Repair imports differ')
        for r in entry['reviews']:adopted.append(review(r['path'],r['sha256'],short+'_repair_'+r['sha256'][:8]+'.json'))
        provenance['actual_builder_receipt_sha256']=preserve_failed(entry,record,before)
        provenance['repair_origin']=entry['origin']
    elif preventive:
        need(record['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS','Preventive source was not originally blocked')
        need(entry['source_sha256']!=before['source_sha256'],'Preventive delta is empty')
        need(lexer.imports(read(entry['source_path'],entry['source_sha256']).decode())==before['imports'],'Preventive imports differ')
        for r in entry['reviews']:adopted.append(review(r['path'],r['sha256'],short+'_preventive_'+r['sha256'][:8]+'.json'))
        for f in entry['history_files']:cp(f['path'],'lineage/preventive_blocked/'+short+'/'+f['archive_path'],f['sha256'])
        put('lineage/preventive_blocked/'+short+'/original_blocked_record.json',enc(record))
        put('lineage/preventive_blocked/'+short+'/source.before.lean.txt',read(OLD/before['source_path'],before['source_sha256']))
        provenance['preventive_origin']=entry['origin']
        provenance['observed_own_compile_failure']=False
        provenance['missing_imports_at_original_attempt']=record['missing_imports']
    else:
        need(entry['source_sha256']==before['source_sha256'],'Blocked source changed')
        provenance['missing_imports_at_original_attempt']=record['missing_imports']
    add(module,entry['source_path'],entry['source_sha256'],before['endpoints'],provenance,adopted)

for entry in plan['new_targets']:
    adopted=[review(r['path'],r['sha256'],'new_'+r['sha256'][:14]+'.json') for r in entry['reviews']]
    provenance={'scope':entry['scope'],'status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','origin':entry['origin']}
    add(entry['module'],entry['source_path'],entry['source_sha256'],entry['endpoints'],provenance,adopted)
for f in plan['lineage_files']:cp(f['path'],'lineage/'+f['archive_path'],f['sha256'])
need(len(targets)==module_count and sum(len(r['endpoints']) for r in targets)==endpoint_count,'Actual selected source/endpoint scope differs')
need(not(set(accepted)&{r['module'] for r in targets}),'Accepted source selected')

available=set(accepted);ordered=[];remaining=list(targets)
while remaining:
    ready=[r for r in remaining if all(not i.startswith('P196.') or i in available for i in r['imports'])]
    need(ready,'Unclosed source imports: '+str([(r['module'],r['imports']) for r in remaining]))
    for r in ready:ordered.append(r);available.add(r['module']);remaining.remove(r)
targets=ordered;selected={r['module'] for r in targets}
direct=sorted({i for r in targets for i in r['imports'] if i.startswith('P196.') and i not in selected})
external=sorted({i for r in targets for i in r['imports'] if not i.startswith('P196.')})
roots=sorted(selected-{i for r in targets for i in r['imports'] if i in selected})
# Metadata continuity only. No accepted object is copied or executed.
prior=json.loads(read(OLD/'accepted380_core.json','3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'))
prior_rows={r['module']:r for r in prior['pairs']}
need(core['pairs'][:380]==prior['pairs'],'Prior ordered380 tuple prefix differs')
root_expected=js(TERM/'root_expected394_pairs.json')
need(sorted(core['pairs'],key=lambda r:r['module'])==sorted(root_expected,key=lambda r:r['module']),'Independent Root394 tuples differ')
need(len(prior_rows)==380 and all(accepted.get(m)==r for m,r in prior_rows.items()),'Original380 tuples changed')
new_passes=[r for r in gate['targets'] if r['status']=='PASSED']
need(len(new_passes)==14 and set(accepted)-set(prior_rows)=={r['module'] for r in new_passes},'Accepted15 union differs')
for r in new_passes:
    row=accepted[r['module']];before=old_rows[r['module']]
    need(row['source_sha256']==r['source_sha256']==before['source_sha256'] and row['object_sha256']==r['object_sha256'],'Original accepted14 tuple differs')
    need(row['imports']==before['imports'],'Original accepted14 import order differs')
for module in direct:
    row=accepted[module]
    need(all(re.fullmatch('[0-9a-f]{64}',row[k]) for k in ['source_sha256','object_sha256']),'Malformed accepted tuple')
    need(isinstance(row['imports'],list),'Malformed accepted import list')
need(all(coverage.get(r['module']) for r in targets),'Missing independent review coverage')
for r in targets:need(any(r['source_sha256'] in files[n].decode() for n in coverage[r['module']]),'Current source hash absent from adopted reviews: '+r['module'])
for module,names in coverage.items():
    for name in names:need(name in reviews and sha(files[name])==reviews[name]['sha256'],'Review binding differs')

# Verbatim declaration headers make the reviewed endpoint scope directly inspectable.
endpoint_headers=[]
for r in targets:
    text=files[r['source_path']].decode()
    for endpoint in r['endpoints']:
        short=endpoint.rsplit('.',1)[1]
        pattern=r'(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\s+'+re.escape(short)+r'(?=\s|:)'
        matches=list(re.finditer(pattern,text));need(len(matches)==1,'Endpoint declaration not unique: '+endpoint)
        start=matches[0].start();end=-1;depth=0
        for pos in range(matches[0].end(),len(text)-1):
            ch=text[pos]
            if ch in '([{⟨':depth+=1
            elif ch in ')]}⟩':depth-=1
            if depth==0 and text[pos:pos+2]==':=':
                end=pos;break
        need(end>=start,'Endpoint declaration boundary missing: '+endpoint)
        header=text[start:end+2]
        endpoint_headers.append({'module':r['module'],'endpoint':endpoint,'source_sha256':r['source_sha256'],'verbatim_header':header,'header_sha256':sha(header.encode())})
old_headers={r['endpoint']:r['verbatim_header'] for r in js(OLD/'endpoint_statements.json')['endpoints']}
for h in endpoint_headers:
    if h['module'] in old_rows:need(h['verbatim_header']==old_headers[h['endpoint']],'Original endpoint type changed: '+h['endpoint'])
put('endpoint_statements.json',enc({'schema':'p196-completion27-verbatim-endpoint-statements/v1','endpoint_count':len(endpoint_headers),'scope':'Exact source text only; no elaboration or proof acceptance claimed.','endpoints':endpoint_headers}))

bindings_raw=read(TERM/'completion26_original_bindings.json','023afd4fd4687dd6bb56a7e4dad3e8ccc2faea1c113f6bb7aaf56774637eb26b')
library_raw=read(TERM/'original26_library_preservation_receipt.json','af864933f23abefd6deb6ba3adacd32cd03333b49c99f2124bbf27bd0a4ae758')
put('accepted394_core.json',core_raw)
put('context/completion26_gate.json',gate_raw)
put('context/root_expected394_pairs.json',read(TERM/'root_expected394_pairs.json'))
put('context/completion26_original_bindings.json',bindings_raw)
put('context/original26_library_preservation_receipt.json',library_raw)
put('context/selection_plan.json',enc(plan))
put('context/source_assembly_binding.json',read(HERE/'context_binding.json'))
put('context/root_original_evidence_review.json',read(TERM/'root_original_evidence_review.json','62f1595d37080cfd8c1c6ee5983f68bebae5f20e772923996461a105234d44fe'))
for name in ['manifest.json','registry.json','source_interface_review.json','inventory.json']:
    put('context/original26_source_'+name,read(OLD/name))
put('source_transport/assemble.py',read(__file__))
put('source_transport/build_selection_plan.py',read(HERE/'build_selection_plan.py'))
put('source_transport/derive_assembly.py',read(HERE/'derive_assembly.py'))
for optional_name in ['blocked_preventive_sources.json','optional_reviewed_sources.json']:
    if (HERE/optional_name).exists():put('context/'+optional_name,read(HERE/optional_name))
predecessor={'schema':'p196-completion27-immutable-predecessor-bindings/v1','source26_commit':plan['original_completion26_source_commit'],'source26_manifest_sha256':sha(old_raw),'source26_full_files_preserved_in_original_artifact_and_intake_history':True,'source26_packet_not_duplicated_here':True,'original_artifact':17822782833,'original_artifact_sha256':'7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0','original_gate_sha256':sha(gate_raw),'accepted394_core_sha256':CORE_SHA,'original_passes':14,'original_endpoint_audits':24,'original_failed':6,'original_blocked':8,'selected_original_nonpasses':[r['module'] for r in nonpasses],'selected_accepted14':[]}
put('context/immutable_predecessor_bindings.json',enc(predecessor))
accepted_context={'accepted394_core_sha256':CORE_SHA,'completion26':{'previous_accepted_count':380,'new_original_passes':14,'new_original_endpoint_audits':24,'original_run':51719063285,'original_job':159881058905,'original_artifact':17822782833,'original_gate_sha256':sha(gate_raw),'whole_original_gate_passed':False},'native_prepare_calls':0,'native_read_intake_calls':0,'all_selected_proof_checks':'PENDING'}
reg={'Completion27':{'modules':[r['module'] for r in targets],'endpoints':[e for r in targets for e in r['endpoints']],'endpoint_modules':{e:r['module'] for r in targets for e in r['endpoints']}}}
need(len(reg['Completion27']['endpoint_modules'])==endpoint_count,'Duplicate endpoint')
put('registry.json',enc(reg))
review_rows=[{'path':n,'sha256':v['sha256'],'utf8_bytes':v['bytes']} for n,v in sorted(reviews.items())]
manifest={'schema':'p196-source-only-completion27-v1','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','accepted_count':394,'accepted394_core_sha256':CORE_SHA,'accepted_context':accepted_context,'new_module_count':module_count,'endpoint_audit_count':endpoint_count,'total_module_count':len(accepted)+module_count,'scope':{'remaining_completion26_targets':len(nonpasses),'repaired_actual_failures':repaired_count,'previously_blocked_targets':blocked_count,'unchanged_blocked_targets':unchanged_blocked_count,'reviewed_preventive_blocked_deltas':preventive_count,'reviewed_new_sources':len(plan['new_targets']),'accepted14_selected':0,'same_original_returning_family':True,'scalar_counterexample_endpoint_is_not_a_return_witness':True,'word_algebra_only_endpoint_is_not_a_return_witness':True,'local_head_controls_are_not_physical_return_witnesses':True},'targets':targets,'accepted_direct_dependencies':[accepted[n] for n in direct],'external_toolchain_imports':external,'independent_reviews':review_rows,'review_files':sorted(reviews),'lineage_files':sorted(n for n in files if n.startswith('lineage/')),'endpoint_statements_path':'endpoint_statements.json'}
manifest['scope']['reviewed_preventive_new_sources']=sum(r['provenance']['scope']=='reviewed_preventive_new_source' for r in targets)
put('manifest.json',enc(manifest))

validation={'schema':'p196-completion27-source-transport-validation/v1','status':'PASS_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE','accepted394_core_sha256':CORE_SHA,'source_modules':module_count,'endpoint_audits':endpoint_count,'source_utf8_bytes':sum(r['source_utf8_bytes'] for r in targets),'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'source_hashes_and_sizes_exact':True,'all_imports_parsed_with_approved_lexer':True,'topological_import_closure_exact':True,'all_print_axiom_targets_mapped':True,'all_review_chain_hashes_exact':True,'actual_failure_sources_receipts_logs_preserved':repaired_count,'reviewed_preventive_blocked_deltas':preventive_count,'accepted_direct_tuple_validation':'Exact394 core; prior380 continuity plus original accepted14 gate/source/import tuples. No accepted object copying or proof execution.','original26_packet_duplicated':False,'accepted14_sources_selected':0,'all_new_proof_checks':'PENDING','manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'source_mathematics_rederived':False,'p196_decided':False}
validation.update({'accepted_object_reads':0,'approved_lexer_sha256':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764','independent_root394_tuple_map_exact':True,'prior380_order_and_original14_source_object_import_tuples_exact':True,'all_original_audited_headers_unchanged':True,'all_current_source_hashes_in_adopted_reviews':True,'all_original_blocked_sources_byte_unchanged':unchanged_blocked_count,'preventive_new_sources':sum(r['provenance']['scope']=='reviewed_preventive_new_source' for r in targets)})
put('validation.json',enc(validation))
coverage_rows=[{'module':r['module'],'source_sha256':r['source_sha256'],'reviews':[{'path':n,'sha256':reviews[n]['sha256'],'utf8_bytes':reviews[n]['bytes'],'status':reviews[n]['status'],'role':'ADOPTED_MATHEMATICS_OR_EXACT_SOURCE_DELTA'} for n in coverage[r['module']]]} for r in targets]
aggregate={'schema':'p196-completion27-source-interface-review/v1','status':'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING','reviewer':'left_cap_formalization','source_packet':'completion27-source-20261224','source_commit_binding':'PENDING_IMMUTABLE_PUBLICATION','scope':{'accepted_pairs':394,'new_modules':module_count,'new_endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'external_toolchain_imports':external,'accepted_proofs_selected':0,'source_mathematics_rederived_for_package':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0},'accepted394_core_sha256':CORE_SHA,'accepted_context':accepted_context,'original_completion26_bindings_sha256':sha(bindings_raw),'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'validation_sha256':sha(files['validation.json']),'source_bindings':[{**{k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},'scope':r['provenance']['scope']} for r in targets],'accepted_direct_dependencies':[accepted[n] for n in direct],'adopted_review_bindings':review_rows,'module_review_coverage':coverage_rows,'findings':[f'Only the fourteen original Completion26 nonpasses and {len(plan["new_targets"])} independently reviewed new sources are selected.','All six actual failed sources, full original diagnostics and reviewed proof-only successors are retained.',f'The original blocked set contains {unchanged_blocked_count} unchanged sources and {preventive_count} explicitly reviewed preventive deltas. No own compilation failure is invented for a blocked source.','The fourteen original successes are supplied exclusively through exact394; no accepted source is scheduled for a new proof.','Every selected import closes over exact394 and the topologically ordered new sources. The full154-file predecessor packet remains immutable.','Head, closing-prefix and late-prefix consumers retain the SAME original Q, genuine widths, guard directions and actual shared-column carries.','The three local head controls and conditional word-algebra helpers do not assert physical-cap or full-return existence.','Historical template08b3 has its separate original acceptance receipt; it is not inserted into the actual dependency closure.'],'limitations':'Source transport and existing review adoption only. All selected strict compilations, official same-object replays and imported endpoint audits remain pending. Generic and root-specific endpoints keep their actual original return premises; no full-cap or P196 conclusion is claimed.','p196_decided':False}
aggregate['findings']=['The fourteen original nonpasses are selected: six reviewed actual-failure successors, seven unchanged blocked sources and one reviewed preventive blocked successor.', 'Fourteen reviewed new sources join the same actual physical trace, including the original head14 terminal16 factor and its same-C reverse-carry contradiction.', 'The fourteen original accepted modules are supplied through exact394. No accepted source is selected for a new proof.', 'The three preventive new-source deltas preserve their original source-only history and have no invented compilation failure.', 'Every selected ordered import closes over exact394 and the new topological source order. All original endpoint headers are unchanged.', 'Word-only controls retain their explicit scope. All own strict compilations, same-object replay and endpoint audits remain pending.']
put('source_interface_review.json',enc(aggregate))
put('README.md',enc_text := (f"# Completion27 source-only packet\n\n{module_count} selected modules / {endpoint_count} endpoint audits: {repaired_count} repaired actual failures, {unchanged_blocked_count} unchanged blocked targets, {preventive_count} reviewed preventive blocked deltas and {len(plan['new_targets'])} independently reviewed new modules. Exact394 supplies accepted dependencies; no accepted proof is selected again.\n\nAll original failures and reviews remain preserved. Every physical consumer retains its original same-Q return and actual shared-prefix premises. Scalar or conditional word-algebra endpoints do not assert physical-cap existence. All selected strict proof checks remain pending. No compiler, checker, numerical query or intake was run.\n").encode())


inventory={'schema':'p196-completion27-source-file-inventory/v1','status':'SOURCE_ONLY_PENDING_IMMUTABLE_TREE_BINDING','self_path':'inventory.json','self_excluded_from_files':True,'file_count_excluding_self':len(files),'packet_file_count_including_self':len(files)+1,'total_utf8_bytes_excluding_self':sum(len(b) for b in files.values()),'accepted394_core_sha256':CORE_SHA,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'source_interface_review_sha256':sha(files['source_interface_review.json']),'files':{n:{'sha256':sha(b),'utf8_bytes':len(b)} for n,b in sorted(files.items())}}
put('inventory.json',enc(inventory))
out=HERE/'frozen';need(not out.exists(),'Fresh packet directory required');out.mkdir(parents=True)
for n,b in sorted(files.items()):
 p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);need(p.read_bytes()==b,'Local exact readback '+n)
prefix='research/checkpoints/ffba-left-tail-verified52/completion27-source-20261224'
entries=[{'path':prefix+'/'+n,'mode':'100644','type':'blob','content':b.decode('utf-8')} for n,b in sorted(files.items())]
(HERE/'tree_elements.json').write_bytes(enc(entries))
handoff={'schema':'p196-completion27-source-handoff/v1','status':aggregate['status'],'directory':str(out),'prefix':prefix,'files':len(files),'utf8_bytes':sum(len(b) for b in files.values()),'selected_modules':module_count,'endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'root_modules':roots,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'aggregate_review_sha256':sha(files['source_interface_review.json']),'inventory_sha256':sha(files['inventory.json']),'validation_sha256':sha(files['validation.json']),'tree_elements_sha256':sha(enc(entries)),'accepted394_core_sha256':CORE_SHA,'compiler_calls':0,'checker_calls':0,'queries':0,'intake_calls':0,'publication':'NOT_STARTED'}
(HERE/'handoff.json').write_bytes(enc(handoff));print(json.dumps(handoff,indent=2))
