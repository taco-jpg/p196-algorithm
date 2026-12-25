"""Completion25 source transport and interface validation only; no proof execution."""
from pathlib import Path
import ast, difflib, hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OLD = HERE / 'inputs/previous'
CTX = HERE / 'inputs/context'
CORE_SHA = 'e852d5452b1002cb92bcddd8e928f8e00d9bc433452635dc7cbbf6965d474937'
BINDINGS_SHA = '44bf5e6f40c12cf5decae8fea2531595481c97fcecc197eb29ff1154067010cb'
LEXER_SHA = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
sha = lambda b: hashlib.sha256(b).hexdigest()
enc = lambda j: (json.dumps(j, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode()
def need(ok, message):
    if not ok:
        raise ValueError(message)
def read(path, expected=None):
    p = Path(path)
    if not p.is_absolute():
        p = HERE / p
    b = p.read_bytes()
    b.decode('utf-8')
    need(expected is None or sha(b) == expected, 'Input pin differs: ' + str(p))
    return b
def js(path, expected=None):
    return json.loads(read(path, expected))

input_pins = js('input_pins_final.json')
for name, pin in input_pins.items():
    b = read(name, pin['sha256'])
    need(len(b) == pin['bytes'], 'Input byte count: ' + name)
read('lean_source.py', LEXER_SHA)
spec = importlib.util.spec_from_file_location('completion25_approved_lexer', HERE/'lean_source.py')
lexer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lexer)
plan = js('selection_plan.json')
need(plan['accepted364_core_sha256'] == CORE_SHA, 'Selection core')
core_raw = read(CTX/'accepted364_core.json', CORE_SHA)
core = json.loads(core_raw)
accepted = {r['module']:r for r in core['pairs']}
need(len(accepted) == 364 and len(core['pairs']) == 364, 'Core364 size')
old_raw = read(OLD/'manifest.json')
old = json.loads(old_raw)
old_rows = {r['module']:r for r in old['targets']}
old_review = js(OLD/'source_interface_review.json')
old_coverage = {r['module']:r['reviews'] for r in old_review['module_review_coverage']}
gate_raw = read(CTX/'original_gate.json', '95b5af53bec0a9e5c9740256abec85649922f9610d514a4e813adc37656e196a')
gate = json.loads(gate_raw)
records = {r['module']:r for r in gate['targets']}
passes = [r for r in gate['targets'] if r['status'] == 'PASSED']
failed = [r for r in gate['targets'] if r['status'] == 'FAILED_NOT_ACCEPTED']
blocked = [r for r in gate['targets'] if r['status'] == 'BLOCKED_MISSING_ACCEPTED_IMPORTS']
need((len(passes),len(failed),len(blocked)) == (12,6,8), 'Original24 partition')
need(gate['new_objects_checked'] == 12 and gate['endpoint_audits_checked'] == 31, 'Original24 success counts')
need({r['module'] for r in plan['previous_targets']} == {r['module'] for r in failed+blocked}, 'All original24 nonpasses selected exactly')
prior = js(OLD/'accepted352_core.json', old['accepted352_core_sha256'])
need(core['pairs'][:352] == prior['pairs'] and len(prior['pairs']) == 352, 'Original352 order/tuples changed')
need(set(accepted)-{r['module'] for r in prior['pairs']} == {r['module'] for r in passes}, 'Original accepted12 union')
for r in passes:
    a, before = accepted[r['module']], old_rows[r['module']]
    need(a['source_sha256'] == r['source_sha256'] == before['source_sha256'], 'Accepted12 source')
    need(a['object_sha256'] == r['object_sha256'] and a['imports'] == before['imports'], 'Accepted12 object/import tuple')
expected = js(CTX/'accepted364_expected_pairs.json', '1ee535aa3135d3b9b6cfd4ad5beee1a0abf42cdf1129f2c5b239f5ca6b77fd18')
need(sorted(expected,key=lambda r:r['module']) == sorted(core['pairs'],key=lambda r:r['module']), 'Independent Root364 tuples')
bindings_raw = read(CTX/'completion24_original_bindings.json', BINDINGS_SHA)
bindings = json.loads(bindings_raw)
need(bindings['accepted364_core_sha256'] == CORE_SHA and bindings['gate_sha256'] == sha(gate_raw), 'Original24 binding')
receipt_rows = js(CTX/'original_full_receipts.json', 'e0903005243e1bf335d3c83202290c033f3e20eb0ecdbc3fd5d67fb051981874')
need(len(receipt_rows) == 23, 'Original24 receipt count')
for r in receipt_rows:
    need(sha(r['raw'].encode()) == r['sha256'] and json.loads(r['raw']) == r['json'], 'Original raw receipt binding')
files, targets, reviews, coverage = {}, [], {}, {}
def put(name, b):
    need(isinstance(b,bytes), 'Output bytes required')
    b.decode('utf-8')
    need(name not in files or files[name] == b, 'Conflicting output: ' + name)
    files[name] = b
    return name
def cp(source, name, expected=None):
    return put(name, read(source, expected))
def adopt_review(path, expected):
    b = read(path, expected)
    j = json.loads(b)
    status = next((str(j[k]) for k in ['status','verdict'] if str(j.get(k,'')).startswith('PASS')), None)
    need(status is not None, 'Review does not report a static PASS: ' + str(path))
    name = put('reviews/review_' + sha(b) + '.json', b)
    reviews[name] = {'sha256':sha(b),'utf8_bytes':len(b),'status':status}
    return name
def audit_names(text, endpoints):
    scopes, result = [], []
    for line in lexer.strip(text).splitlines():
        m = re.match(r'^\s*namespace\s+([A-Za-z0-9_\.]+)\s*$',line)
        if m:
            scopes.append(m.group(1)); continue
        if re.match(r'^\s*section(?:\s+[A-Za-z0-9_\.]+)?\s*$',line):
            scopes.append(None); continue
        if re.match(r'^\s*end(?:\s+[A-Za-z0-9_\.]+)?\s*$',line):
            need(bool(scopes), 'Unbalanced lexical namespace')
            scopes.pop(); continue
        m = re.match(r"^\s*#print\s+axioms\s+([A-Za-z0-9_\.\']+)\s*$",line)
        if m:
            name = m.group(1)
            prefix = '.'.join(x for x in scopes if x)
            result.append(name if name in endpoints else prefix+'.'+name if prefix else name)
    need(not scopes, 'Unclosed lexical namespace')
    return result
def header(text, name):
    pat = r'(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\s+'+re.escape(name)+r'(?=\s|:)'
    matches = list(re.finditer(pat,text))
    need(len(matches) == 1, 'Declaration header not unique: ' + name)
    start, depth = matches[0].start(), 0
    for pos in range(matches[0].end(), len(text)-1):
        ch = text[pos]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        if depth == 0 and text[pos:pos+2] == ':=':
            return text[start:pos+2]
    raise ValueError('Declaration boundary missing: ' + name)
def all_headers(text):
    names = re.findall(r'(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_\.\']+)(?=\s|:)',text)
    return [(n,header(text,n)) for n in names]
def source_options(text):
    return re.findall(r'(?m)^\s*set_option[^\n]*',text)
delta_checks = []
def check_delta(module, before_b, after_b, endpoints, kind):
    before, after = before_b.decode(), after_b.decode()
    need(before_b != after_b, 'Empty source repair: ' + module)
    need(lexer.imports(before) == lexer.imports(after), 'Repair import changed: ' + module)
    need(source_options(before) == source_options(after), 'Repair option changed: ' + module)
    need(all_headers(before) == all_headers(after), 'Repair declaration header changed: ' + module)
    for ep in endpoints:
        n = ep.rsplit('.',1)[1]
        need(header(before,n) == header(after,n), 'Repair public header changed: ' + ep)
    diff = ''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile='source.before.lean',tofile='source.successor.lean'))
    path = put('lineage/generated_exact_source_diffs/'+module.rsplit('.',1)[1]+'.diff',diff.encode())
    delta_checks.append({'module':module,'kind':kind,'old_source_sha256':sha(before_b),'new_source_sha256':sha(after_b),'declaration_headers_unchanged':True,'public_headers_unchanged':True,'imports_options_unchanged':True,'generated_diff_path':path,'generated_diff_sha256':sha(diff.encode())})
def add(entry, provenance, adopted):
    module = entry['module']
    need(module not in accepted and module not in {r['module'] for r in targets}, 'Accepted/duplicate selection: ' + module)
    b = read(entry['source_path'],entry['source_sha256'])
    need(len(b) == entry['source_utf8_bytes'], 'Source byte count: '+module)
    text = b.decode()
    imports = lexer.imports(text)
    need(not list(lexer.banned_matches(lexer.strip(text))), 'Forbidden source escape: '+module)
    printed = audit_names(text,entry['endpoints'])
    need(len(printed) == len(entry['endpoints']) and set(printed) == set(entry['endpoints']), 'Printed audit endpoint mapping: '+module)
    need(adopted and all(n in reviews for n in adopted), 'Missing review: '+module)
    need(any(entry['source_sha256'] in files[n].decode() for n in adopted), 'No exact current-source hash in adopted reviews: '+module)
    rel = module.replace('.','/')+'.lean'
    source_path = put('source_text/'+rel+'.txt',b)
    row = {'module':module,'source_path':source_path,'target_source_path':rel,'source_sha256':sha(b),'source_utf8_bytes':len(b),'imports':imports,'endpoints':entry['endpoints'],'provenance':provenance}
    targets.append(row)
    coverage[module] = list(dict.fromkeys(adopted))

for entry in plan['previous_targets']:
    module = entry['module']
    record, before = records[module], old_rows[module]
    adopted = [adopt_review(OLD/r['path'],r['sha256']) for r in old_coverage[module]]
    repaired = record['status'] == 'FAILED_NOT_ACCEPTED'
    provenance = {'scope':'repaired_actual_failure' if repaired else 'unchanged_original_blocked_target','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','original_completion24_status':record['status'],'original_source_sha256':before['source_sha256'],'original_source_commit':plan['original_completion24_source_commit'],'original_gate_sha256':sha(gate_raw),'original_module_origin':before['provenance'],'selected_origin':entry['origin']}
    if repaired:
        evidence = HERE/'inputs/failures24'/module.rsplit('.',1)[1]
        receipt_b = read(evidence/'receipt.json',record['builder_receipt_sha256'])
        receipt = json.loads(receipt_b)
        need(receipt['passed'] is False and receipt['source_sha256'] == before['source_sha256'], 'Original failure status/source: '+module)
        compile_step = next(s for s in receipt['steps'] if s['name'] == 'compile')
        log = read(evidence/'compile.log',compile_step['log_sha256'])
        source_b = read(evidence/'source.lean',before['source_sha256'])
        need(source_b == read(OLD/before['source_path'],before['source_sha256']), 'Original failed source bytes: '+module)
        dest = 'lineage/actual24_failures/'+module.rsplit('.',1)[1]+'/'
        put(dest+'receipt.json',receipt_b); put(dest+'compile.log',log)
        put(dest+'source.before.lean.txt',source_b); put(dest+'original_target.json',enc(record))
        check_delta(module,source_b,read(entry['source_path'],entry['source_sha256']),entry['endpoints'],'ACTUAL_FAILED_PROOF_ONLY_REPAIR')
        adopted += [adopt_review(r['path'],r['sha256']) for r in entry['reviews']]
        provenance['actual_builder_receipt_sha256'] = sha(receipt_b)
        provenance['actual_compile_log_sha256'] = sha(log)
    else:
        need(entry['source_sha256'] == before['source_sha256'], 'Blocked source changed: '+module)
        provenance['missing_imports_at_original_attempt'] = record['missing_imports']
        put('lineage/unchanged_blocked/'+module.rsplit('.',1)[1]+'.json',enc(record))
    add(entry,provenance,adopted)
for entry in plan['new_targets']:
    adopted = [adopt_review(r['path'],r['sha256']) for r in entry['reviews']]
    provenance = {'scope':entry['scope'],'status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','origin':entry['origin'],'own_proof_execution_claimed':False}
    add(entry,provenance,adopted)
for f in plan['lineage_files']:
    cp(f['path'],'lineage/'+f['archive_path'],f['sha256'])

preventive = [
 ('RootEightPhaseTwelvePrefix','inputs/phase12_original_preventive/RootEightPhaseTwelvePrefix.original.lean.txt'),
 ('RootEightPhaseTwelveHeadPullback','inputs/remote/outside_v0/current_sources/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveHeadPullback.lean'),
 ('RootEightPhaseTwelveLastPullback','inputs/last_preventive/source_before.lean'),
 ('RootEightPhaseFourteenPrefix','inputs/phase14_16_current/history/RootEightPhaseFourteenPrefix.before.lean'),
 ('RootEightPhaseSixteenPhysical','inputs/phase14_16_current/history/RootEightPhaseSixteenPhysical.before.lean')]
for short,path in preventive:
    module = 'P196.UniformCapLeftTailDynamics.'+short
    row = next(r for r in targets if r['module'] == module)
    check_delta(module,read(path),files[row['source_path']],row['endpoints'],'PREVENTIVE_SOURCE_ONLY_DELTA_NO_OWN_FAILURE')
put('lineage/exact_source_delta_validation.json',enc({'schema':'p196-completion25-proof-only-delta-transport/v1','status':'PASS_STATIC_BYTES_HEADERS_IMPORTS_OPTIONS','repairs':delta_checks,'compiler_calls':0,'checker_calls':0,'proofs_evaluated':0}))

available, ordered, remaining = set(accepted), [], list(targets)
while remaining:
    ready = [r for r in remaining if all(not i.startswith('P196.') or i in available for i in r['imports'])]
    need(ready, 'Unclosed selected import graph: '+str([(r['module'],r['imports']) for r in remaining]))
    for r in ready:
        ordered.append(r); available.add(r['module']); remaining.remove(r)
targets = ordered
selected = {r['module'] for r in targets}
direct = sorted({i for r in targets for i in r['imports'] if i.startswith('P196.') and i not in selected})
external = sorted({i for r in targets for i in r['imports'] if not i.startswith('P196.')})
roots = sorted(selected-{i for r in targets for i in r['imports'] if i in selected})
module_count = len(targets)
endpoint_count = sum(len(r['endpoints']) for r in targets)
need(module_count == 32 and endpoint_count == 59, 'Reviewed scope differs from32/59')
need(not(selected & set(accepted)), 'Accepted target selected')
for module in direct:
    r = accepted[module]
    need(all(re.fullmatch('[0-9a-f]{64}',r[k]) for k in ['source_sha256','object_sha256']) and isinstance(r['imports'],list), 'Malformed accepted tuple: '+module)
headers = []
for r in targets:
    text = files[r['source_path']].decode()
    for endpoint in r['endpoints']:
        h = header(text,endpoint.rsplit('.',1)[1])
        headers.append({'module':r['module'],'endpoint':endpoint,'source_sha256':r['source_sha256'],'verbatim_header':h,'header_sha256':sha(h.encode())})
put('endpoint_statements.json',enc({'schema':'p196-completion25-verbatim-endpoint-statements/v1','endpoint_count':len(headers),'scope':'Exact source declarations only; all selected native proof checks remain pending.','endpoints':headers}))
put('accepted364_core.json',core_raw)
put('context/completion24_original_bindings.json',bindings_raw)
put('context/original24_gate.json',gate_raw)
cp(CTX/'original_full_receipts.json','context/original24_full_receipts.json')
cp(CTX/'accepted364_expected_pairs.json','context/root_expected364_pairs.json')
cp(CTX/'root_review.json','context/root_original24_review.json')
cp(CTX/'cap_cloud_publication_binding.json','context/cap_repair_publication_binding.json')
for name in ['manifest.json','registry.json','source_interface_review.json','inventory.json','validation.json']:
    cp(OLD/name,'context/original24_source_'+name)
put('context/selection_plan.json',enc(plan))
put('context/source_input_pins.json',enc(input_pins))
put('context/immutable_predecessor_bindings.json',enc({'schema':'p196-completion25-immutable-predecessor/v1','source24_commit':plan['original_completion24_source_commit'],'source24_manifest_sha256':sha(old_raw),'source24_full_packet_preserved_by_immutable_commit':True,'source24_full_packet_duplicated_here':False,'original_gate_sha256':sha(gate_raw),'original_completion24_bindings_sha256':BINDINGS_SHA,'accepted364_core_sha256':CORE_SHA,'original_status_counts':{'passed':12,'failed':6,'blocked':8,'audits':31},'source_context':plan['source_context']}))
put('source_transport/assemble.py',read(__file__))
cp('lean_source.py','source_transport/approved_lean_source.py',LEXER_SHA)
accepted_context = {'accepted364_core_sha256':CORE_SHA,'completion24':{'previous_accepted_count':352,'new_original_passes':12,'new_original_endpoint_audits':31,'original_run':51707429543,'original_job':159843161435,'original_artifact':17816883640,'original_gate_sha256':sha(gate_raw),'original_bindings_sha256':BINDINGS_SHA,'whole_original_gate_passed':False},'native_prepare_calls':0,'native_read_intake_calls':0,'all_selected_proof_checks':'PENDING'}
registry = {'Completion25':{'modules':[r['module'] for r in targets],'endpoints':[e for r in targets for e in r['endpoints']],'endpoint_modules':{e:r['module'] for r in targets for e in r['endpoints']}}}
need(len(registry['Completion25']['endpoint_modules']) == endpoint_count, 'Duplicate public endpoint')
put('registry.json',enc(registry))
review_rows = [{'path':n,'sha256':r['sha256'],'utf8_bytes':r['utf8_bytes']} for n,r in sorted(reviews.items())]
manifest = {'schema':'p196-source-only-completion25-v1','status':'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING','accepted_count':364,'accepted364_core_sha256':CORE_SHA,'accepted_context':accepted_context,'new_module_count':module_count,'endpoint_audit_count':endpoint_count,'total_module_count':364+module_count,'scope':{'remaining_completion24_targets':14,'repaired_actual_failures':6,'previously_blocked_targets':8,'unchanged_blocked_targets':8,'reviewed_new_sources':18,'reviewed_preventive_source_only_overlays':5,'accepted12_selected':0,'same_original_returning_family':True,'conditional_word_lemmas_do_not_assert_return_existence':True,'unavailable_historical_a954_used_as_review':False},'targets':targets,'accepted_direct_dependencies':[accepted[n] for n in direct],'external_toolchain_imports':external,'independent_reviews':review_rows,'review_files':sorted(reviews),'lineage_files':sorted(n for n in files if n.startswith('lineage/')),'endpoint_statements_path':'endpoint_statements.json'}
put('manifest.json',enc(manifest))
validation = {'schema':'p196-completion25-source-transport-validation/v1','status':'PASS_DATA_ONLY_SOURCE_TRANSPORT_AND_INTERFACE','execution_context':'LOCAL_METADATA_ONLY','accepted364_core_sha256':CORE_SHA,'source_modules':module_count,'endpoint_audits':endpoint_count,'source_utf8_bytes':sum(r['source_utf8_bytes'] for r in targets),'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'input_files_checked':len(input_pins),'source_hashes_sizes_exact':True,'approved_lexer_sha256':LEXER_SHA,'ordered_imports_and_topology_checked':True,'all_print_axiom_targets_mapped':True,'all_current_sources_have_exact_hash_bound_reviews':True,'all_original_failure_sources_receipts_logs_preserved':6,'all_original_blocked_sources_byte_unchanged':8,'preventive_deltas_without_own_failure_claim':5,'prior352_order_and_original12_source_object_import_tuples_exact':True,'independent_root364_tuple_map_exact':True,'original24_receipt_raw_hashes_exact':True,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'accepted_object_reads':0,'mathematical_cases_evaluated':0,'all_new_proof_checks':'PENDING','p196_decided':False}
put('validation.json',enc(validation))
coverage_rows = [{'module':r['module'],'source_sha256':r['source_sha256'],'reviews':[{'path':n,'sha256':reviews[n]['sha256'],'utf8_bytes':reviews[n]['utf8_bytes'],'status':reviews[n]['status'],'role':'ADOPTED_INDEPENDENT_MATHEMATICS_OR_EXACT_SOURCE_DELTA'} for n in coverage[r['module']]]} for r in targets]
aggregate = {'schema':'p196-completion25-source-interface-review/v1','status':'PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING','reviewer':'left_cap_formalization','source_packet':'completion25-source-20261224','source_commit_binding':'PENDING_IMMUTABLE_PUBLICATION','execution_context':'LOCAL_METADATA_ONLY','scope':{'accepted_pairs':364,'new_modules':module_count,'new_endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'external_toolchain_imports':external,'accepted_proofs_selected':0,'source_mathematics_rederived_for_package':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0},'accepted364_core_sha256':CORE_SHA,'accepted_context':accepted_context,'original_completion24_bindings_sha256':BINDINGS_SHA,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'validation_sha256':sha(files['validation.json']),'source_bindings':[{**{k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},'scope':r['provenance']['scope']} for r in targets],'accepted_direct_dependencies':[accepted[n] for n in direct],'adopted_review_bindings':review_rows,'module_review_coverage':coverage_rows,'findings':['The six actual failed sources, complete original diagnostics, receipts and reviewed proof-only successors remain preserved.','The eight originally blocked source files are selected byte-for-byte. All twelve original successes are excluded from new proof targets.','Eighteen reviewed additional modules retain actual whole prefixes, true forward/reverse inlet directions, same-Q guards and original return assumptions.','Five preventive source-only deltas retain their original unexecuted predecessors; no own failure is claimed. The withdrawn wrong-site bf5416 draft remains historical and unselected.','The exact four-module phase14–18 review is current. Unavailable a954 text is neither reconstructed nor counted as review evidence.','All selected imports close over the original accepted364 source/object/import tuples and the ordered new source graph.','Standalone word lemmas retain their own explicit bounds, carries and nonempty premises. They do not assert physical-cap or full-return existence.','All selected strict compilations, official same-object replays and imported endpoint audits remain pending. No accepted proof is selected again.'],'limitations':'Source transport, interface validation and adoption of exact independent reviews only. No new mathematical census, compiler, checker, intake, object read, proof acceptance or P196 conclusion.','p196_decided':False}
put('source_interface_review.json',enc(aggregate))
put('README.md',(f'# Completion25 source-only packet\n\n{module_count} modules / {endpoint_count} endpoints: six reviewed actual failure repairs, eight unchanged blocked sources, and eighteen reviewed additions. The original accepted364 context supplies all accepted dependencies. No accepted proof is selected again.\n\nAll selected native proof checks remain pending. Complete original failures and the preventive source histories are retained. Physical conclusions keep the same original Q and actual prefix/carry assumptions. Conditional word lemmas do not assert full-return existence. The missing historical a954 review is represented by its observed hash only; the fresh four-module review supplies the current phase14–18 evidence.\n\nThis packet was assembled and checked locally as data. No compiler, checker, numerical query, full intake or accepted-object read was performed.\n').encode())
inventory = {'schema':'p196-completion25-source-file-inventory/v1','status':'SOURCE_ONLY_PENDING_IMMUTABLE_TREE_BINDING','self_path':'inventory.json','self_excluded_from_files':True,'file_count_excluding_self':len(files),'packet_file_count_including_self':len(files)+1,'total_utf8_bytes_excluding_self':sum(len(b) for b in files.values()),'accepted364_core_sha256':CORE_SHA,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'source_interface_review_sha256':sha(files['source_interface_review.json']),'files':{n:{'sha256':sha(b),'utf8_bytes':len(b)} for n,b in sorted(files.items())}}
put('inventory.json',enc(inventory))
out = HERE/'frozen'
need(not out.exists(), 'Fresh source output directory required')
out.mkdir()
for name,b in sorted(files.items()):
    p = out/name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(b)
    need(p.read_bytes() == b, 'Local exact readback: '+name)
prefix = 'research/checkpoints/ffba-left-tail-verified52/completion25-source-20261224'
entries = [{'path':prefix+'/'+n,'mode':'100644','type':'blob','content':b.decode()} for n,b in sorted(files.items())]
(HERE/'tree_elements.json').write_bytes(enc(entries))
handoff = {'schema':'p196-completion25-source-handoff/v1','status':aggregate['status'],'directory':str(out),'prefix':prefix,'files':len(files),'utf8_bytes':sum(len(b) for b in files.values()),'selected_modules':module_count,'endpoint_audits':endpoint_count,'accepted_direct_dependencies':len(direct),'new_roots':len(roots),'root_modules':roots,'manifest_sha256':sha(files['manifest.json']),'registry_sha256':sha(files['registry.json']),'aggregate_review_sha256':sha(files['source_interface_review.json']),'inventory_sha256':sha(files['inventory.json']),'validation_sha256':sha(files['validation.json']),'tree_elements_sha256':sha(enc(entries)),'accepted364_core_sha256':CORE_SHA,'compiler_calls':0,'checker_calls':0,'queries':0,'intake_calls':0,'publication':'NOT_STARTED'}
(HERE/'handoff.json').write_bytes(enc(handoff))
print(json.dumps(handoff,indent=2))
