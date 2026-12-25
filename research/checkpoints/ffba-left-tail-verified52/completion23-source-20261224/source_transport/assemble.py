"""Source/evidence assembly only. No compiler, checker, query, or intake."""
from pathlib import Path
import hashlib, importlib.util, json, re, sys, zipfile, ast
sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
PROV=HERE.parent
OLD=PROV/'completion22_source_preparation/frozen'
INPUT=HERE/'inputs'
TERM=INPUT/'context'
PREFIX='P196.UniformCapLeftTailDynamics.'
CORE_SHA='bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def read(path,pin=None):
    b=Path(path).read_bytes();b.decode('utf-8');need(pin is None or sha(b)==pin,'Pin differs: '+str(path));return b
def js(path,pin=None):return json.loads(read(path,pin))
parser_path=PROV/'accepted311_intake_preparation/frozen/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
read(parser_path,'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
spec=importlib.util.spec_from_file_location('completion23_lexer',parser_path);lexer=importlib.util.module_from_spec(spec);spec.loader.exec_module(lexer)
core_raw=read(TERM/'accepted337_core.json',CORE_SHA);core=json.loads(core_raw);accepted={x['module']:x for x in core['pairs']};need(len(accepted)==337,'Core count')
old_raw=read(OLD/'manifest.json','aceb78c006bd73d417ffc90df49daba74bc1ac5b1cc8c46bac1e08d5fc891d42');old=json.loads(old_raw);old_rows={x['module']:x for x in old['targets']}
gate_raw=read(TERM/'completion22_gate.json','b2fa6bff658023f511cccaff90cc4e2a86923f4dd42e8b30ecaef7d7d8885a55');gate=json.loads(gate_raw)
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
need(plan['accepted337_core_sha256']==CORE_SHA,'Selection core differs')
old_aggregate=js(OLD/'source_interface_review.json')
old_coverage={r['module']:r['reviews'] for r in old_aggregate['module_review_coverage']}
nonpasses=[r for r in gate['targets'] if r['status']!='PASSED']
need(len(nonpasses)==16 and gate['new_objects_checked']==9 and gate['endpoint_audits_checked']==20,'Actual Completion22 partition differs')
need(sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)==5,'Five actual failures required')
repaired_count=sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)
blocked_count=sum(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' for r in nonpasses)
need(blocked_count==11,'Eleven actual blocked sources required')
need({r['module'] for r in plan['previous_targets']}=={r['module'] for r in nonpasses},'Original nonpass selection differs')
record_by_module={r['module']:r for r in nonpasses}
# Original failed bytes were recovered from exact immutable evidence, not by a new download.

def preserve_failed(entry,record,before):
    module=entry['module'];short=module.rsplit('.',1)[1]
    for f in entry['history_files']:cp(f['path'],'lineage/actual_failure_repairs/'+short+'/'+f['archive_path'],f['sha256'])
    evidence=INPUT/'failures22'/short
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
    adopted=[review(OLD/r['path'],r['sha256'],'original22_'+Path(r['path']).name) for r in old_coverage[module]]
    repaired=record['status']=='FAILED_NOT_ACCEPTED'
    provenance={'scope':'repaired_actual_failure' if repaired else 'unchanged_original_blocked_target','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','original_completion22_status':record['status'],'original_source_sha256':before['source_sha256'],'original_source_commit':plan['original_completion22_source_commit'],'original_gate_sha256':sha(gate_raw),'original_module_origin':before['provenance']}
    if repaired:
        need(entry['source_sha256']!=before['source_sha256'],'Unchanged failed source selected')
        need(lexer.imports(read(entry['source_path'],entry['source_sha256']).decode())==before['imports'],'Repair imports differ')
        for r in entry['reviews']:adopted.append(review(r['path'],r['sha256'],short+'_repair_'+r['sha256'][:12]+'.json'))
        provenance['actual_builder_receipt_sha256']=preserve_failed(entry,record,before)
        provenance['repair_origin']=entry['origin']
    else:
        need(entry['source_sha256']==before['source_sha256'],'Blocked source changed')
        provenance['missing_imports_at_original_attempt']=record['missing_imports']
    add(module,entry['source_path'],entry['source_sha256'],before['endpoints'],provenance,adopted)

for entry in plan['new_targets']:
    adopted=[review(r['path'],r['sha256'],'new_'+r['sha256'][:16]+'.json') for r in entry['reviews']]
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
# Exact accepted import tuples are inherited from the separately verified337 core.
# No accepted object is copied, compiled or replayed by this source assembler.
prior=json.loads(read(OLD/'accepted328_core.json','9eaa66c62331421b8e5930c1e83f231de44b4463a40aa9219f51ecdfdaf953a4'))
prior_rows={r['module']:r for r in prior['pairs']}
need(len(prior_rows)==328 and all(accepted.get(m)==r for m,r in prior_rows.items()),'Original328 tuples changed')
new_passes=[r for r in gate['targets'] if r['status']=='PASSED']
need(len(new_passes)==9 and set(accepted)-set(prior_rows)=={r['module'] for r in new_passes},'Accepted9 union differs')
for r in new_passes:
    row=accepted[r['module']];before=old_rows[r['module']]
    need(row['source_sha256']==r['source_sha256']==before['source_sha256'] and row['object_sha256']==r['object_sha256'],'Original accepted9 tuple differs')
    need(row['imports']==before['imports'],'Original accepted9 import order differs')
for module in direct:
    row=accepted[module]
    need(all(re.fullmatch('[0-9a-f]{64}',row[k]) for k in ['source_sha256','object_sha256']),'Malformed accepted tuple')
    need(isinstance(row['imports'],list),'Malformed accepted import list')
need(all(coverage.get(r['module']) for r in targets),'Missing independent review coverage')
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
put('endpoint_statements.json',enc({'schema':'p196-completion23-verbatim-endpoint-statements/v1','endpoint_count':len(endpoint_headers),'scope':'Exact source text only; no elaboration or proof acceptance claimed.','endpoints':endpoint_headers}))

bindings_raw=read(TERM/'completion22_original_bindings.json','6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866')
library_raw=read(INPUT/'root94d/completion22-terminal-51696466392-20261224/library_preservation_receipt.json','7b5ed7690198316ec4e5a5376afc1c32ce2e87ea80d125980793428061379efe')
put('accepted337_core.json',core_raw)
put('context/completion22_gate.json',gate_raw)
put('context/completion22_original_bindings.json',bindings_raw)
put('context/accepted9_library_preservation_receipt.json',library_raw)
put('context/selection_plan.json',enc(plan))
for name in ['manifest.json','registry.json','source_interface_review.json','inventory.json']:
    put('context/original22_source_'+name,read(OLD/name))
put('source_transport/assemble.py',read(__file__))
put('source_transport/build_selection_plan.py',read(HERE/'build_selection_plan.py'))
put('source_transport/derive_assembly.py',read(HERE/'derive_assembly.py'))
put('source_transport/stage_inputs.py',read(HERE/'stage_inputs.py'))
predecessor={'schema':'p196-completion23-immutable-predecessor-bindings/v1','source22_commit':plan['original_completion22_source_commit'],'source22_manifest_sha256':sha(old_raw),'source22_full_files_preserved_in_original_artifact_and_intake_history':True,'source22_packet_not_duplicated_here':True,'original_artifact':17813351885,'original_artifact_sha256':'d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5','original_gate_sha256':sha(gate_raw),'accepted337_core_sha256':CORE_SHA,'original_passes':9,'original_endpoint_audits':20,'original_failed':5,'original_blocked':11,'selected_original_nonpasses':[r['module'] for r in nonpasses],'selected_accepted9':[]}
put('context/immutable_predecessor_bindings.json',enc(predecessor))
accepted_context={'accepted337_core_sha256':CORE_SHA,'completion22':{'previous_accepted_count':328,'new_original_passes':9,'new_original_endpoint_audits':20,'original_run':51696466392,'original_job':159807220276,'original_artifact':17813351885,'original_gate_sha256':sha(gate_raw),'whole_original_gate_passed':False},'native_prepare_calls':0,'native_read_intake_calls':0,'all_selected_proof_checks':'PENDING'}
reg={'Completion23':{'modules':[r['module'] for r in targets],'endpoints':[e for r in targets for e in r['endpoints']],'endpoint_modules':{e:r['module'] for r in targets for e in r['endpoints']}}}
need(len(reg['Completion23']['endpoint_modules'])==endpoint_count,'Duplicate endpoint')
put('registry.json',enc(reg))
review_rows=[{'path':n,'sha256':v['sha256'],'utf8_bytes':v['bytes']} for n,v in sorted(reviews.items())]
manifest={'schema':'p196-source-only-completion23-v1','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','accepted_count':337,'accepted337_core_sha256':CORE_SHA,'accepted_context':accepted_context,'new_module_count':module_count,'endpoint_audit_count':endpoint_count,'total_module_count':len(accepted)+module_count,'scope':{'remaining_completion22_targets':len(nonpasses),'repaired_actual_failures':repaired_count,'previously_blocked_targets':blocked_count,'reviewed_new_sources':len(plan['new_targets']),'accepted9_selected':0,'same_original_returning_family':True,'scalar_counterexample_endpoint_is_not_a_return_witness':True,'word_algebra_only_endpoint_is_not_a_return_witness':True,'ten_ten_whole_prefix_follow_on_selected':True},'targets':targets,'accepted_direct_dependencies':[accepted[n] for n in direct],'external_toolchain_imports':external,'independent_reviews':review_rows,'review_files':sorted(reviews),'lineage_files':sorted(n for n in files if n.startswith('lineage/')),'endpoint_statements_path':'endpoint_statements.json'}
put('manifest.json',enc(manifest))

validation={'schema':'p196-completion23-source-transport-validation/v1','status':'PASS_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE','accepted337_core_sha256':CORE_SHA,'source_modules':module_count,'endpoint_audits':endpoint_count,'source_utf8_bytes':sum(r['source_utf8_bytes'] for r in targets),'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'source_hashes_and_sizes_exact':True,'all_imports_parsed_with_approved_lexer':True,'topological_import_closure_exact':True,'all_print_axiom_targets_mapped':True,'all_review_chain_hashes_exact':True,'actual_failure_sources_receipts_logs_preserved':repaired_count,'accepted_direct_tuple_validation':'Exact337 core; prior328 continuity plus original accepted9 gate/source/import tuples. No accepted object copying or proof execution.','original22_packet_duplicated':False,'accepted9_sources_selected':0,'all_new_proof_checks':'PENDING','manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'source_mathematics_rederived':False,'p196_decided':False}
put('validation.json',enc(validation))
coverage_rows=[{'module':r['module'],'source_sha256':r['source_sha256'],'reviews':[{'path':n,'sha256':reviews[n]['sha256'],'utf8_bytes':reviews[n]['bytes'],'status':reviews[n]['status'],'role':'ADOPTED_MATHEMATICS_OR_EXACT_SOURCE_DELTA'} for n in coverage[r['module']]]} for r in targets]
aggregate={'schema':'p196-completion23-source-interface-review/v1','status':'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING','reviewer':'left_cap_formalization','source_packet':'completion23-source-20261224','source_commit_binding':'PENDING_IMMUTABLE_PUBLICATION','scope':{'accepted_pairs':337,'new_modules':module_count,'new_endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'external_toolchain_imports':external,'accepted_proofs_selected':0,'source_mathematics_rederived_for_package':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0},'accepted337_core_sha256':CORE_SHA,'accepted_context':accepted_context,'original_completion22_bindings_sha256':sha(bindings_raw),'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'validation_sha256':sha(files['validation.json']),'source_bindings':[{**{k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},'scope':r['provenance']['scope']} for r in targets],'accepted_direct_dependencies':[accepted[n] for n in direct],'adopted_review_bindings':review_rows,'module_review_coverage':coverage_rows,'findings':['Only the sixteen original Completion22 nonpasses and fifteen independently reviewed new sources are selected.','All five actual failure histories and their reviewed successors are retained; the original OOM log does not identify a particular declaration or tactic.','The nine original successes are supplied exclusively through exact337, with no accepted source scheduled for a new proof.','Every selected import closes over exact337 and the ordered new sources. The full121-file predecessor source packet remains immutable.','The same-Q j17 and j18 relays, paired seventh ports and fifth-four whole-prefix consequences retain actual carries, full words and widths. No freely chosen port or changed returning word is introduced.','The scalar counterexample, nineteen-value word algebra and conditional head helper do not assert physical-cap or returning-word existence.'],'limitations':'Source transport and existing review adoption only. All selected strict compilations, official same-object replays and imported endpoint audits remain pending. Generic and root-specific endpoints keep their actual original return premises; no full-cap or P196 conclusion is claimed.','p196_decided':False}
put('source_interface_review.json',enc(aggregate))
put('README.md',enc_text := (f"# Completion23 source-only packet\n\n{module_count} selected modules / {endpoint_count} endpoint audits: {repaired_count} repaired actual failures, {blocked_count} unchanged blocked targets and {len(plan['new_targets'])} independently reviewed new modules. Exact337 supplies accepted dependencies; no accepted proof is selected again.\n\nAll original failures and reviews remain preserved. Every physical consumer retains its original same-Q return and actual shared-prefix premises. Scalar or conditional word-algebra endpoints do not assert physical-cap existence. All selected strict proof checks remain pending. No compiler, checker, numerical query or intake was run.\n").encode())


inventory={'schema':'p196-completion23-source-file-inventory/v1','status':'SOURCE_ONLY_PENDING_IMMUTABLE_TREE_BINDING','self_path':'inventory.json','self_excluded_from_files':True,'file_count_excluding_self':len(files),'packet_file_count_including_self':len(files)+1,'total_utf8_bytes_excluding_self':sum(len(b) for b in files.values()),'accepted337_core_sha256':CORE_SHA,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'source_interface_review_sha256':sha(files['source_interface_review.json']),'files':{n:{'sha256':sha(b),'utf8_bytes':len(b)} for n,b in sorted(files.items())}}
put('inventory.json',enc(inventory))
out=HERE/'frozen';need(not out.exists(),'Fresh packet directory required');out.mkdir(parents=True)
for n,b in sorted(files.items()):
 p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);need(p.read_bytes()==b,'Local exact readback '+n)
prefix='research/checkpoints/ffba-left-tail-verified52/completion23-source-20261224'
entries=[{'path':prefix+'/'+n,'mode':'100644','type':'blob','content':b.decode('utf-8')} for n,b in sorted(files.items())]
(HERE/'tree_elements.json').write_bytes(enc(entries))
handoff={'schema':'p196-completion23-source-handoff/v1','status':aggregate['status'],'directory':str(out),'prefix':prefix,'files':len(files),'utf8_bytes':sum(len(b) for b in files.values()),'selected_modules':module_count,'endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'root_modules':roots,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'aggregate_review_sha256':sha(files['source_interface_review.json']),'inventory_sha256':sha(files['inventory.json']),'validation_sha256':sha(files['validation.json']),'tree_elements_sha256':sha(enc(entries)),'accepted337_core_sha256':CORE_SHA,'compiler_calls':0,'checker_calls':0,'queries':0,'intake_calls':0,'publication':'NOT_STARTED'}
(HERE/'handoff.json').write_bytes(enc(handoff));print(json.dumps(handoff,indent=2))
