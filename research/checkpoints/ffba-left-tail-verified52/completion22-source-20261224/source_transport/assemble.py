"""Source/evidence assembly only. No compiler, checker, query, or intake."""
from pathlib import Path
import hashlib, importlib.util, json, re, sys, zipfile, ast
sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
PROV=HERE.parent
OLD=PROV/'completion21_source_preparation/frozen'
TERM=PROV/'completion21_terminal_51691953119'
PREFIX='P196.UniformCapLeftTailDynamics.'
CORE_SHA='9eaa66c62331421b8e5930c1e83f231de44b4463a40aa9219f51ecdfdaf953a4'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def read(path,pin=None):
    b=Path(path).read_bytes();b.decode('utf-8');need(pin is None or sha(b)==pin,'Pin differs: '+str(path));return b
def js(path,pin=None):return json.loads(read(path,pin))
parser_path=PROV/'accepted311_intake_preparation/frozen/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
read(parser_path,'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
spec=importlib.util.spec_from_file_location('completion22_lexer',parser_path);lexer=importlib.util.module_from_spec(spec);spec.loader.exec_module(lexer)
core_raw=read(TERM/'accepted328_core.json',CORE_SHA);core=json.loads(core_raw);accepted={x['module']:x for x in core['pairs']};need(len(accepted)==328,'Core count')
old_raw=read(OLD/'manifest.json','7ed475dbae87c4b836537870a942cb7a7a7fe77f697f8370846fa5d1bc71e252');old=json.loads(old_raw);old_rows={x['module']:x for x in old['targets']}
gate_raw=read(TERM/'original_metadata/new_target_gate/receipt.json','7bf3f168f1e6d93d5b3c18fe2648b3025e51d099e760798c6332aa3a5452095d');gate=json.loads(gate_raw)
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
need(plan['accepted328_core_sha256']==CORE_SHA,'Selection core differs')
old_aggregate=js(OLD/'source_interface_review.json')
old_coverage={r['module']:r['reviews'] for r in old_aggregate['module_review_coverage']}
nonpasses=[r for r in gate['targets'] if r['status']!='PASSED']
need(len(nonpasses)==17 and gate['new_objects_checked']==7 and gate['endpoint_audits_checked']==13,'Actual Completion21 partition differs')
need(sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)==5,'Five actual failures required')
repaired_count=sum(r['status']=='FAILED_NOT_ACCEPTED' for r in nonpasses)
blocked_count=sum(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' for r in nonpasses)
need(blocked_count==12,'Twelve actual blocked sources required')
need({r['module'] for r in plan['previous_targets']}=={r['module'] for r in nonpasses},'Original nonpass selection differs')
record_by_module={r['module']:r for r in nonpasses}
original_zip=TERM/'transport/P196_Completion21_Original_51691953119.zip'

def preserve_failed(archive,entry,record,before):
    module=entry['module'];short=module.rsplit('.',1)[1]
    for f in entry['history_files']:cp(f['path'],'lineage/actual_failure_repairs/'+short+'/'+f['archive_path'],f['sha256'])
    member=record['builder_receipt'].split('/lean/',1)[1]
    receipt=archive.read('lean/'+member)
    need(sha(receipt)==record['builder_receipt_sha256'],'Original builder receipt differs')
    r=json.loads(receipt)
    need(r['source_sha256']==before['source_sha256'] and r['passed'] is False,'Failed receipt classification differs')
    put('lineage/actual_failures/'+short+'/receipt.json',receipt)
    put('lineage/actual_failures/'+short+'/source.before.lean.txt',read(OLD/before['source_path'],before['source_sha256']))
    step=next(s for s in r['steps'] if s['name']=='compile')
    log=archive.read('lean/'+step['log'].split('/lean/',1)[1])
    need(sha(log)==step['log_sha256'],'Original compile log differs')
    put('lineage/actual_failures/'+short+'/compile.log',log)
    return sha(receipt)

with zipfile.ZipFile(original_zip) as archive:
    for entry in plan['previous_targets']:
        module=entry['module'];short=module.rsplit('.',1)[1];record=record_by_module[module];before=old_rows[module]
        adopted=[review(OLD/r['path'],r['sha256'],'original21_'+Path(r['path']).name) for r in old_coverage[module]]
        repaired=record['status']=='FAILED_NOT_ACCEPTED'
        provenance={'scope':'repaired_actual_failure' if repaired else 'unchanged_original_blocked_target','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','original_completion21_status':record['status'],'original_source_sha256':before['source_sha256'],'original_source_commit':plan['original_completion21_source_commit'],'original_gate_sha256':sha(gate_raw),'original_module_origin':before['provenance']}
        if repaired:
            need(entry['source_sha256']!=before['source_sha256'],'Unchanged failed source selected')
            need(lexer.imports(read(entry['source_path'],entry['source_sha256']).decode())==before['imports'],'Repair imports differ')
            for r in entry['reviews']:adopted.append(review(r['path'],r['sha256'],short+'_repair_'+r['sha256'][:12]+'.json'))
            provenance['actual_builder_receipt_sha256']=preserve_failed(archive,entry,record,before)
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
with zipfile.ZipFile(original_zip) as archive:
    for module in direct:
        row=accepted[module];b=archive.read('lean/'+module.replace('.','/')+'.lean')
        need(sha(b)==row['source_sha256'],'Accepted direct source differs: '+module)
        need(lexer.imports(b.decode())==row['imports'],'Accepted direct imports differ: '+module)
        ob=archive.read('lean/'+module.replace('.','/')+'.olean')
        need(sha(ob)==row['object_sha256'],'Accepted direct object differs: '+module)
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
put('endpoint_statements.json',enc({'schema':'p196-completion22-verbatim-endpoint-statements/v1','endpoint_count':len(endpoint_headers),'scope':'Exact source text only; no elaboration or proof acceptance claimed.','endpoints':endpoint_headers}))

bindings_raw=read(TERM/'completion21_original_bindings.json','395c36b489793e76e0fd9e3cdcbf697642e0790c4433e2397961acd249709591')
library_raw=read(TERM/'increment/library_preservation_receipt.json','4b575fc48e1ff7d78a0ce4ea07f01ffd64c894b496ba242f039cf020ac10782a')
put('accepted328_core.json',core_raw)
put('context/completion21_gate.json',gate_raw)
put('context/completion21_original_bindings.json',bindings_raw)
put('context/accepted7_library_preservation_receipt.json',library_raw)
put('context/selection_plan.json',enc(plan))
for name in ['manifest.json','registry.json','source_interface_review.json','inventory.json']:
    put('context/original21_source_'+name,read(OLD/name))
put('source_transport/assemble.py',read(__file__))
put('source_transport/build_selection_plan.py',read(HERE/'build_selection_plan.py'))
predecessor={'schema':'p196-completion22-immutable-predecessor-bindings/v1','source21_commit':plan['original_completion21_source_commit'],'source21_manifest_sha256':sha(old_raw),'source21_full_files_preserved_in_original_artifact_and_intake_history':True,'source21_packet_not_duplicated_here':True,'original_artifact':17811232309,'original_artifact_sha256':'3c234a434de1d22c3c1b88eddc077a2c8de55a66315cebec059c03d944e48763','original_gate_sha256':sha(gate_raw),'accepted328_core_sha256':CORE_SHA,'original_passes':7,'original_endpoint_audits':13,'original_failed':5,'original_blocked':12,'selected_original_nonpasses':[r['module'] for r in nonpasses],'selected_accepted7':[]}
put('context/immutable_predecessor_bindings.json',enc(predecessor))
accepted_context={'accepted328_core_sha256':CORE_SHA,'completion21':{'previous_accepted_count':321,'new_original_passes':7,'new_original_endpoint_audits':13,'original_run':51691953119,'original_job':159792279434,'original_artifact':17811232309,'original_gate_sha256':sha(gate_raw),'whole_original_gate_passed':False},'native_prepare_calls':0,'native_read_intake_calls':0,'all_selected_proof_checks':'PENDING'}
reg={'Completion22':{'modules':[r['module'] for r in targets],'endpoints':[e for r in targets for e in r['endpoints']],'endpoint_modules':{e:r['module'] for r in targets for e in r['endpoints']}}}
need(len(reg['Completion22']['endpoint_modules'])==endpoint_count,'Duplicate endpoint')
put('registry.json',enc(reg))
review_rows=[{'path':n,'sha256':v['sha256'],'utf8_bytes':v['bytes']} for n,v in sorted(reviews.items())]
manifest={'schema':'p196-source-only-completion22-v1','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','accepted_count':328,'accepted328_core_sha256':CORE_SHA,'accepted_context':accepted_context,'new_module_count':module_count,'endpoint_audit_count':endpoint_count,'total_module_count':len(accepted)+module_count,'scope':{'remaining_completion21_targets':len(nonpasses),'repaired_actual_failures':repaired_count,'previously_blocked_targets':blocked_count,'reviewed_new_sources':len(plan['new_targets']),'accepted7_selected':0,'same_original_returning_family':True,'scalar_counterexample_endpoint_is_not_a_return_witness':True,'word_algebra_only_endpoint_is_not_a_return_witness':True,'ten_ten_whole_prefix_follow_on_selected':False},'targets':targets,'accepted_direct_dependencies':[accepted[n] for n in direct],'external_toolchain_imports':external,'independent_reviews':review_rows,'review_files':sorted(reviews),'lineage_files':sorted(n for n in files if n.startswith('lineage/')),'endpoint_statements_path':'endpoint_statements.json'}
put('manifest.json',enc(manifest))

validation={'schema':'p196-completion22-source-transport-validation/v1','status':'PASS_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE','accepted328_core_sha256':CORE_SHA,'source_modules':module_count,'endpoint_audits':endpoint_count,'source_utf8_bytes':sum(r['source_utf8_bytes'] for r in targets),'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'source_hashes_and_sizes_exact':True,'all_imports_parsed_with_approved_lexer':True,'topological_import_closure_exact':True,'all_print_axiom_targets_mapped':True,'all_review_chain_hashes_exact':True,'actual_failure_sources_receipts_logs_preserved':repaired_count,'original21_packet_duplicated':False,'accepted7_sources_selected':0,'all_new_proof_checks':'PENDING','manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'source_mathematics_rederived':False,'p196_decided':False}
put('validation.json',enc(validation))
coverage_rows=[{'module':r['module'],'source_sha256':r['source_sha256'],'reviews':[{'path':n,'sha256':reviews[n]['sha256'],'utf8_bytes':reviews[n]['bytes'],'status':reviews[n]['status'],'role':'ADOPTED_MATHEMATICS_OR_EXACT_SOURCE_DELTA'} for n in coverage[r['module']]]} for r in targets]
aggregate={'schema':'p196-completion22-source-interface-review/v1','status':'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING','reviewer':'left_cap_formalization','source_packet':'completion22-source-20261224','source_commit_binding':'PENDING_IMMUTABLE_PUBLICATION','scope':{'accepted_pairs':328,'new_modules':module_count,'new_endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'external_toolchain_imports':external,'accepted_proofs_selected':0,'source_mathematics_rederived_for_package':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0},'accepted328_core_sha256':CORE_SHA,'accepted_context':accepted_context,'original_completion21_bindings_sha256':sha(bindings_raw),'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'validation_sha256':sha(files['validation.json']),'source_bindings':[{**{k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},'scope':r['provenance']['scope']} for r in targets],'accepted_direct_dependencies':[accepted[n] for n in direct],'adopted_review_bindings':review_rows,'module_review_coverage':coverage_rows,'findings':['Only seventeen original Completion21 nonpasses and eight independently reviewed new sources are selected.','The five actual failure histories and all reviewed successors are retained. The separate unreviewed ten/ten whole-prefix follow-on, superseded988/68f and rejected scalar3864 remain unselected.','The seven original successes are supplied exclusively through exact328, with no accepted source scheduled for a new proof.','All selected imports close over exact328 and the ordered new sources.','The full110-file predecessor source packet remains in the original artifact/intake history. The retained scalar counterexample and the new nineteen-value word algebra endpoint do not assert physical cap or returning-word existence.'],'limitations':'Source transport and existing review adoption only. All selected strict compilations, official same-object replays and imported endpoint audits remain pending. Generic and root-specific endpoints keep their actual original return premises; no full-cap or P196 conclusion is claimed.','p196_decided':False}
put('source_interface_review.json',enc(aggregate))
put('README.md',b'# Completion22 source-only packet\n\n25 selected modules / 57 endpoint audits: five repaired actual failures, twelve unchanged blocked sources and eight independently reviewed new modules. Exact328 supplies accepted dependencies; no accepted proof is selected again.\n\nAll original failures and reviews remain preserved. The scalar counterexample and nineteen-value word algebra witness do not assert a physical cap or return. The actual ten/ten classifier retains its same-row carry pairs, including the high-third alternative. All selected proof checks remain pending. No compiler, checker, numerical query or intake was run.\n')

inventory={'schema':'p196-completion22-source-file-inventory/v1','status':'SOURCE_ONLY_PENDING_IMMUTABLE_TREE_BINDING','self_path':'inventory.json','self_excluded_from_files':True,'file_count_excluding_self':len(files),'packet_file_count_including_self':len(files)+1,'total_utf8_bytes_excluding_self':sum(len(b) for b in files.values()),'accepted328_core_sha256':CORE_SHA,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'source_interface_review_sha256':sha(files['source_interface_review.json']),'files':{n:{'sha256':sha(b),'utf8_bytes':len(b)} for n,b in sorted(files.items())}}
put('inventory.json',enc(inventory))
out=HERE/'frozen';need(not out.exists(),'Fresh packet directory required');out.mkdir(parents=True)
for n,b in sorted(files.items()):
 p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);need(p.read_bytes()==b,'Local exact readback '+n)
prefix='research/checkpoints/ffba-left-tail-verified52/completion22-source-20261224'
entries=[{'path':prefix+'/'+n,'mode':'100644','type':'blob','content':b.decode('utf-8')} for n,b in sorted(files.items())]
(HERE/'tree_elements.json').write_bytes(enc(entries))
handoff={'schema':'p196-completion22-source-handoff/v1','status':aggregate['status'],'directory':str(out),'prefix':prefix,'files':len(files),'utf8_bytes':sum(len(b) for b in files.values()),'selected_modules':module_count,'endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'root_modules':roots,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'aggregate_review_sha256':sha(files['source_interface_review.json']),'inventory_sha256':sha(files['inventory.json']),'validation_sha256':sha(files['validation.json']),'tree_elements_sha256':sha(enc(entries)),'accepted328_core_sha256':CORE_SHA,'compiler_calls':0,'checker_calls':0,'queries':0,'intake_calls':0,'publication':'NOT_STARTED'}
(HERE/'handoff.json').write_bytes(enc(handoff));print(json.dumps(handoff,indent=2))
