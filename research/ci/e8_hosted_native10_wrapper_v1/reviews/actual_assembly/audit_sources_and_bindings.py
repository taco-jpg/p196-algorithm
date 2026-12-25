from pathlib import Path, PurePosixPath
import hashlib
import json
import re

N = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = N / 'tooling/native10_actual_assembly_review_v1'
GEN = N / 'generated/native10_d2_grouped_assembly_v1'
BUNDLE = N / 'tooling/native10_source_staging_v1/bundle'
PRED = 'NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck'
PROD = 'P196.NeutralNineCap.EightBulkDepthTwoProduction'
SUPPORT = {PROD, 'P196.PackedRankData'}
cache = {}
parsed = {}
observed = {}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def read(p, sha=None, size=None):
    p = Path(p)
    need(p.is_file() and not p.is_symlink(), f'regular file: {p}')
    key = str(p)
    if key not in cache:
        before = p.stat()
        raw = p.read_bytes()
        after = p.stat()
        need((before.st_ino, before.st_size, before.st_mtime_ns) ==
             (after.st_ino, after.st_size, after.st_mtime_ns), f'changed file: {p}')
        cache[key] = raw
        observed[key] = {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
    raw = cache[key]
    need(sha is None or observed[key]['sha256'] == sha, f'hash: {p}')
    need(size is None or len(raw) == size, f'length: {p}')
    return raw

def js(p, sha=None, size=None):
    raw = read(p, sha, size)
    key = str(p)
    if key not in parsed:
        parsed[key] = json.loads(raw)
    return parsed[key]

def pinned(root, rec):
    q = PurePosixPath(rec['path'])
    need(not q.is_absolute() and '..' not in q.parts, 'relative pin')
    return read(root / q, rec['sha256'], rec['bytes'])

def plain(text):
    return re.sub(r'/\-.*?\-/', '', text, flags=re.S)

def flat(text):
    return ' '.join(text.split())

manifest_path = N / 'generated/native10_d2_passed_manifest_v1/input_manifest.json'
inputs = js(manifest_path, 'dc95d8c28a2fda92396860443feda6cff11c417287ecba64a955132d55d26be1', 648675)
assembly = js(GEN / 'assembly_manifest.json', 'a0a5fad3c5f656f9084415ae0d9f3ce31a7c44434ad302ad3ea01b55e15de0bd', 1031262)
module_map = js(N / 'intakes/native516/modules.json', '03e388f1fa5d8c6830b74e3102ed4964116dff6fcc319d6b1f41e7106bdd3bd9')
parent_map = js(N / 'intakes/native316/modules.json', 'ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324')
intake = js(N / 'intakes/native516/intake_receipt.json', '5e65faf6bc2ce0336850aecc3ff13dcc35c936cc0748d50ccf0b49148ae9210a')
need(len(module_map) == intake['pairs'] == 516, 'actual input count')
need(intake['status'] == 'EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION', 'actual intake status')
need(intake['source_plan_sha256'] == inputs['accepted']['source_plan_sha256'] == 'ec849aabd1eeef05340178c89dc7ed0b8e1377136042071fad1f757a9dd47d60', 'actual input plan')
need(intake['modules_sha256'] == inputs['accepted']['modules_sha256'], 'actual input map')
need(inputs['predicate'] == assembly['predicate'] == PRED and inputs['parameter'] is None and assembly['parameter'] is None, 'same predicate')
need(inputs['total'] == assembly['total'] == 219488, 'domain')
need(len(inputs['leaves']) == 277, 'leaf count')

endpoint_values = {}
leaf_results = []
next_start = 0
old_indices = new_indices = old_count = new_count = 0
for ordinal, leaf in enumerate(inputs['leaves']):
    module = leaf['module']
    need(module not in {x['module'] for x in leaf_results}, 'duplicate leaf')
    name = re.fullmatch(r'P196\.NeutralNineCap\.DepthTwoProduction\.Source(\d{6})Count(\d{6})', module)
    need(name is not None, 'leaf module name')
    start, count = map(int, name.groups())
    need(start == next_start == leaf['start'] and count == leaf['count'] and count > 0, 'gap-free leaf range')
    next_start += count
    need(leaf['predicate'] == PRED and leaf['parameter'] is None, 'leaf predicate/parameter')
    pair = module_map[module]
    need(pair['source_sha256'] == leaf['source_sha256'] and pair['object_sha256'] == leaf['object_sha256'], 'leaf exact pair')
    need(pair['endpoints'] == [leaf['endpoint']], 'leaf endpoint map')
    source = read(N / 'intakes/native516/payload' / pair['source'], leaf['source_sha256']).decode()
    pattern = r'theorem\s+valid\s*:\s*ValidRange\s+(?:NeutralNineCap\.)?(?:EightBulkDepthTwoProduction\.)?sourceCheck\s+' + str(start) + r'\s+' + str(count) + r'\s*:='
    need(re.search(pattern, plain(source)) is not None, 'actual accepted public range')
    records = {}
    for key in ('receipt', 'master', 'source_plan', 'native_context'):
        records[key] = js(N/leaf[key]['path'], leaf[key]['sha256'], leaf[key]['bytes'])
    receipt, master, plan, context = (records[k] for k in ('receipt', 'master', 'source_plan', 'native_context'))
    need(receipt['status'] == 'passed' and receipt['stage'] == 'complete', 'original accepted receipt')
    need(master['targets'][module] == receipt and module in master['completed_targets'], 'original master selected receipt')
    need(master['source_plan_sha256'] == leaf['source_plan']['sha256'], 'original source plan pin')
    need(master['native_context_sha256'] == leaf['native_context']['sha256'], 'original context pin')
    item = plan['modules'][module]
    need(item['sha256'] == leaf['source_sha256'] and item['bytes'] == len(source.encode()), 'original source binding')
    need(item['endpoints'] == receipt['endpoints'] == [leaf['endpoint']], 'original endpoint binding')
    need(receipt['module'] == module and receipt['source_sha256'] == leaf['source_sha256'] and receipt['object_sha256'] == leaf['object_sha256'], 'original source/object receipt')
    for flag in ('object_unchanged_after_replay', 'source_unchanged', 'object_unchanged', 'strict_object_and_replayed_object_identical'):
        need(receipt[flag] is True, f'original immutable flag {flag}')
    for stage in ('build', 'replay', 'endpoint_audit'):
        action = receipt[stage]
        need(action['status'] == 'passed' and action['exit_code'] == 0 and action['wall_timeout'] is False, 'original successful stages')
        pinned(N, leaf['logs'][stage])
        need(action['log_sha256'] == leaf['logs'][stage]['sha256'], 'stage log pin')
        need(Path(action['log']).name == Path(leaf['logs'][stage]['path']).name, 'original log basename')
    need('-DwarningAsError=true' in receipt['build']['command'] and '-j1' in receipt['build']['command'], 'strict flags')
    need(receipt['replay']['command'][-1] == module, 'same module replay')
    need(receipt['build_axioms'] == receipt['axioms'] and set(receipt['axioms']) == {leaf['endpoint']}, 'axiom endpoint binding')
    need(set(receipt['axioms'][leaf['endpoint']]) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'allowed original axioms')
    prov = pair['provenance']
    need(prov['target_receipt_sha256'] == leaf['receipt']['sha256'] and prov['master_sha256'] == leaf['master']['sha256'], 'intake receipt provenance')
    need(prov['source_commit'] == master['source_commit'] and prov['source_tree'] == master['source_tree'], 'original commit/tree')
    prod_pair = master['verified_import_bindings'].get(PROD)
    if prod_pair is None:
        prod_pair = master['targets'][PROD]
    need(prod_pair['source_sha256'] == inputs['predicate_source_sha256'] and prod_pair['object_sha256'] == inputs['predicate_object_sha256'], 'same production dependency')
    if module in parent_map:
        need(parent_map[module]['source_sha256'] == leaf['source_sha256'] and parent_map[module]['object_sha256'] == leaf['object_sha256'], 'old leaf exact reuse')
        old_count += 1
        old_indices += count
    else:
        need(master['source_commit'] == 'd55ca0a6bb53d8a209c21dda06c2162e14dba06f', 'new native9 source')
        new_count += 1
        new_indices += count
    endpoint_values[leaf['endpoint']] = (start, count, tuple([ordinal]), 0)
    leaf_results.append({'ordinal': ordinal, 'module': module, 'start': start, 'count': count, 'source_sha256': leaf['source_sha256'], 'object_sha256': leaf['object_sha256'], 'receipt': leaf['receipt'], 'master': leaf['master'], 'actual_source_type_read': True, 'same_dependency_binding': True})
need((next_start, old_count, old_indices, new_count, new_indices) == (219488, 77, 17088, 200, 202400), 'full partition')
for module, pair in assembly['required_pairs'].items():
    need(all(pair[k] == module_map[module][k] for k in ('source_sha256', 'object_sha256')), 'required-pair map binding')

generated = assembly['generated_modules']
order = assembly['target_order']
need(len(order) == len(set(order)) == len(generated) == 21, 'generated target count')
need(set(order) == set(generated) and not set(order).intersection(module_map), 'new generated modules only')
need({str(p.relative_to(GEN)) for p in GEN.rglob('*.lean')} == {x['source']['path'] for x in generated.values()}, 'complete generated source membership')
decl_pattern = re.compile(r'(?ms)^(private )?theorem\s+(\w+)\s*:\s*(.*?)\s*:=\s*(.*?)(?=^(?:private )?theorem\s|^#print axioms|^end\s)')
module_results = []
all_join_records = []
completed = set()
for module in order:
    rec = generated[module]
    text = pinned(GEN, rec['source']).decode()
    code = plain(text)
    namespace = module.removeprefix('P196.')
    need(rec['namespace'] == namespace and f'namespace {namespace}' in code and f'end {namespace}' in code, 'namespace')
    need(not re.search(r'\b(?:sorry|axiom|unsafe|native_decide|decide|run_cmd|run_tac|opaque)\b', code), 'no predicate evaluation or unsafe proof')
    imports = re.findall(r'^import (\S+)$', code, re.M)
    certs = rec['certificate_inputs']
    need(len(certs) <= 16 and len(certs) >= 1, 'bounded certificate imports')
    need(imports == rec['imports'] == sorted(SUPPORT | {x['module'] for x in certs}), 'exact imports')
    need(len(imports) <= 18, 'two fixed support imports')
    options = re.findall(r'^set_option (.+)$', code, re.M)
    need(options == ['autoImplicit false', 'Elab.async false', 'maxRecDepth 1000'], 'assembly options')
    need(rec['status'] == 'SOURCE_READY_NOT_COMPILED', 'pending status')
    decls = list(decl_pattern.finditer(code))
    aliases = {}
    actual_joins = []
    cert_index = 0
    for match in decls:
        private, name, typ, body = match.groups()
        typ, body = flat(typ), flat(body)
        if name.startswith('leaf_'):
            need(private == 'private ', 'private alias')
            cert = certs[cert_index]
            need(name == f'leaf_{cert_index:06d}', 'ordered local alias')
            need(body == cert['endpoint'] and body in endpoint_values, 'known exact imported endpoint')
            val = endpoint_values[body]
            need(typ == f'ValidRange {PRED} {val[0]} {val[1]}', 'typed imported alias')
            need((cert['start'], cert['count'], cert['first_leaf'], cert['last_leaf_exclusive'], cert['join_depth']) == (val[0], val[1], val[2][0], val[2][-1]+1, val[3]), 'certificate interval binding')
            if cert['module'] in module_map:
                need(cert['origin'] == 'ACCEPTED_INPUT_LEAF' and cert['source_sha256'] == module_map[cert['module']]['source_sha256'] and cert['object_sha256'] == module_map[cert['module']]['object_sha256'], 'accepted certificate pair')
            else:
                need(cert['module'] in completed and cert['origin'] == 'GENERATED_PREDECESSOR_PENDING_STRICT_GATE' and cert['requires_prior_full_gate'] is True and cert['object_sha256'] is None, 'pending topological predecessor')
                need(cert['source_sha256'] == generated[cert['module']]['source']['sha256'], 'predecessor source pin')
            aliases[name] = val
            cert_index += 1
        elif name.startswith('join_'):
            need(private == 'private ', 'private join')
            bm = re.fullmatch(r'ValidRange\.join ' + re.escape(PRED) + r' (\d+) (\d+) (\d+) \((\w+)\) \((\w+)\)', body)
            need(bm is not None, 'join expression grammar')
            start, lc, rc = map(int, bm.groups()[:3]); left, right = bm.groups()[3:]
            lv, rv = aliases[left], aliases[right]
            need((lv[0], lv[1], rv[0], rv[1]) == (start, lc, start+lc, rc), 'join exact adjacent intervals')
            need(lv[2][-1]+1 == rv[2][0], 'join exact adjacent leaf ordinal ranges')
            need(typ == f'ValidRange {PRED} {start} {lc+rc}', 'join result type')
            aliases[name] = (start, lc+rc, lv[2]+rv[2], 1+max(lv[3], rv[3]))
            actual_joins.append({'count': lc+rc, 'left': namespace+'.'+left, 'name': namespace+'.'+name, 'right': namespace+'.'+right, 'start': start})
        elif name in ('valid', 'full_range'):
            need(private is None and body in aliases, 'public typed composition')
            val = aliases[body]
            need(typ == f'ValidRange {PRED} {val[0]} {val[1]}', 'public range type')
            need(name == ('full_range' if rec['final'] else 'valid'), 'final endpoint choice')
            need((rec['start'],rec['count'],rec['first_leaf'],rec['last_leaf_exclusive'],rec['join_depth']) == (val[0],val[1],val[2][0],val[2][-1]+1,val[3]), 'generated complete interval')
            need(val[2] == tuple(range(rec['first_leaf'],rec['last_leaf_exclusive'])), 'no duplicate or omitted descendant leaf')
            endpoint_values[namespace+'.'+name] = val
        elif name == 'full_fin':
            need(private is None and rec['final'], 'only final Fin endpoint')
            need(typ == f'∀ i : Fin 219488, {PRED} i.val=true', 'public Fin statement')
            need(body == f'ValidRange.fin {PRED} (full_range)', 'Fin consumer')
        else:
            raise ValueError('unexpected declaration '+name)
    need(cert_index == len(certs) and len(actual_joins) == len(certs)-1, 'exact aliases and joins')
    need(actual_joins == rec['joins'], 'actual typed joins versus manifest')
    actual_prints = [namespace+'.'+x for x in re.findall(r'^#print axioms (\w+)$', code, re.M)]
    need(actual_prints == rec['endpoints'], 'actual printed endpoints')
    residual = decl_pattern.sub('', code)
    residual = re.sub(r'^(?:import |namespace |open |set_option |#print axioms |end ).*$', '', residual, flags=re.M)
    need(not residual.strip(), 'no unparsed Lean commands')
    all_join_records.extend(actual_joins)
    module_results.append({'module':module,'source':rec['source'],'start':rec['start'],'count':rec['count'],'first_leaf':rec['first_leaf'],'last_leaf_exclusive':rec['last_leaf_exclusive'],'certificate_imports':len(certs),'total_imports':len(imports),'join_count':len(actual_joins),'join_depth':rec['join_depth'],'endpoints':rec['endpoints'],'status':'SOURCE_READY_NOT_COMPILED'})
    completed.add(module)
need(all_join_records == assembly['join_tree'] and len(all_join_records) == 276, 'all 276 joins')
need(sum(len(x['endpoints']) for x in module_results) == 22, '22 endpoints')
need(endpoint_values['NeutralNineCap.RangeAssemblies.DepthTwoSource.full_range'][:3] == (0,219488,tuple(range(277))), 'full original leaf cover')

spec_path = BUNDLE / 'specification.json'
spec = js(spec_path, '3486b943bd98bcf4e1d38e2402eebd7e88232012156d46fa8a5f580350ace1a2', 55938)
read(N/'tooling/native10_source_staging_v1/source/stage_native10_sources.py', spec['stager_sha256'])
need(spec['stager_sha256'] == 'ce4460905aa00fb7790b7a4662e98efef07a4caa452e5ccf87ac7f337a5fd0e5', 'reviewed unchanged stager')
need(spec['accepted_input'] == {'intake_receipt_sha256':'5e65faf6bc2ce0336850aecc3ff13dcc35c936cc0748d50ccf0b49148ae9210a','modules_sha256':'03e388f1fa5d8c6830b74e3102ed4964116dff6fcc319d6b1f41e7106bdd3bd9','pairs':516,'source_plan_sha256':'ec849aabd1eeef05340178c89dc7ed0b8e1377136042071fad1f757a9dd47d60'}, 'actual specification input')
file_map = {x['path']:x for x in spec['files']}
need(len(file_map) == len(spec['files']) == 182 and sum(x['bytes'] for x in spec['files']) == 8233318, 'actual bundle count/bytes')
for rec in spec['files']:
    pinned(BUNDLE, rec)
partial = js(BUNDLE/'PARTIAL_BUNDLE_RECEIPT.json', '83654e80d9582a070b5b8cbea91216cd26f4861dd89c4d90a62341af371faf32')
need(len(partial['files']) == 144, 'fixed partial bundle count')
for rec in partial['files']:
    need(all(file_map[rec['path']][k] == rec[k] for k in ('sha256','bytes')), 'unchanged fixed bundle member')
need(len(set(file_map)-{x['path'] for x in partial['files']}) == 38, 'actual 38 additions')
need(read(BUNDLE/spec['assembly']['input_manifest']) == read(manifest_path), 'copied actual input manifest')
need(read(BUNDLE/spec['assembly']['source_manifest']) == read(GEN/'assembly_manifest.json'), 'copied actual assembly manifest')
targets = []
for module in order:
    rec = generated[module]
    src = BUNDLE/spec['assembly']['sources_prefix']/rec['source']['path']
    need(read(src) == read(GEN/rec['source']['path']), 'copied actual generated source')
    targets.append({'module':module,'source':str(src.relative_to(BUNDLE)),'sha256':rec['source']['sha256'],'imports':rec['imports'],'endpoints':rec['endpoints'],'category':'d2_grouped_assembly'})

def source_api(p):
    code = plain(read(p).decode())
    im = re.findall(r'^import (\S+)$',code,re.M)
    namespace = re.findall(r'^namespace (\S+)$',code,re.M)
    need(len(namespace) == 1, 'single source namespace')
    eps = [x if '.' in x else namespace[0]+'.'+x for x in re.findall(r'^#print axioms (\S+)$',code,re.M)]
    return im,eps

coverage = BUNDLE/spec['coverage_source']; ci,ce = source_api(coverage)
read(coverage,'92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826',2095)
need(ce == ['NeutralNineCap.DepthThreeCoverage.periodic_walk_covered'], 'coverage endpoint')
targets.append({'module':'P196.NeutralNineCap.DepthThreeCoverage','source':spec['coverage_source'],'sha256':observed[str(coverage)]['sha256'],'imports':ci,'endpoints':ce,'category':'depth3_coverage'})
d3 = js(BUNDLE/spec['d3']['source_manifest']);need(len(d3['new_blocks']) == 77, 'original D3 count')
for rec in d3['new_blocks']:
    p=BUNDLE/spec['d3']['generation_prefix']/'sources'/rec['path']
    read(p,rec['source_sha256'],rec['bytes']); im,ep=source_api(p)
    need(im==rec['imports'] and ep==[rec['theorem']], 'unchanged D3 API')
    need(rec['parameter']=='NeutralNineCap.EightBulkDepthChainProduction.D2Inverse' and rec['status']=='UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE', 'same D3 parameter/pending status')
    targets.append({'module':rec['module'],'source':str(p.relative_to(BUNDLE)),'sha256':rec['source_sha256'],'imports':im,'endpoints':ep,'category':'d3_source','range':{k:rec[k] for k in ('kind','depth','start','count','parameter')}})
d4=js(BUNDLE/spec['depth4']['scope'])
for j,rec in enumerate(d4['modules']):
    p=BUNDLE/spec['depth4']['sources_prefix']/Path(*rec['module'].split('.')).with_suffix('.lean')
    read(p,rec['sha256'],rec['bytes']); im,ep=source_api(p)
    need(im==rec['imports'] and ep==rec['endpoints'], 'unchanged D4 API')
    need(rec['definition_only'] == (j==0), 'literal-only classification')
    targets.append({'module':rec['module'],'source':str(p.relative_to(BUNDLE)),'sha256':rec['sha256'],'imports':im,'endpoints':ep,'category':('depth4_literal','depth4_tree','depth4_production')[j],'definition_only':rec['definition_only']})
need(len(targets)==spec['expected_target_count']==102 and sum(len(t['endpoints']) for t in targets)==spec['expected_endpoint_count']==107, 'fixed scope')
available=set(module_map)
for target in targets:
    need(target['module'] not in available, 'fresh target')
    need(all(x in available for x in target['imports']), 'topological direct imports')
    available.add(target['module'])
expected_categories=[]
for row in spec['expected_category_order']:
    expected_categories += [row['category']]*row['modules']
need([t['category'] for t in targets] == expected_categories, 'category order')
base=js(N/'repo'/spec['base_plan']['path'],spec['base_plan']['sha256'],spec['base_plan']['bytes'])
need(spec['native9_passed_inputs']==base['target_order'] and len(spec['native9_passed_inputs'])==200, 'all actual native9 inputs')
for module in spec['native9_passed_inputs']:
    need(base['modules'][module]['sha256']==module_map[module]['source_sha256'], 'native9 source accepted as input')
need(spec['controls']['runner_sha256']==base['runner_sha256'] and spec['controls']['intake_sha256']==base['intake_sha256'] and spec['controls']['utility_sha256']==base['utility_sha256'], 'unchanged control pins')
need(spec['controls']['limits']==base['limits'], 'unchanged limits')
need(spec['expected_repo_head']=='d55ca0a6bb53d8a209c21dda06c2162e14dba06f' and spec['expected_repo_tree']=='8bf8ba5de49d21de66a90533af22d440cbd40c33', 'fixed source base')

result={'schema':'e8-native10-actual-assembly-source-and-binding-audit-v1','status':'PASS_SOURCE_METADATA_ONLY_KERNEL_PENDING','input_leaf_count':277,'prior316_leaf_count':77,'prior316_indices':17088,'native9_leaf_count':200,'native9_indices':202400,'complete_domain':[0,219488],'generated_module_count':21,'printed_endpoint_count':22,'join_count':276,'max_certificate_imports':max(x['certificate_imports'] for x in module_results),'max_total_imports':max(x['total_imports'] for x in module_results),'assembly_depth':9,'input_leaves':leaf_results,'generated_modules':module_results,'actual_specification':observed[str(spec_path)],'bundle_files':182,'bundle_bytes':8233318,'unchanged_fixed_members':144,'actual_added_members':38,'pending_target_order':targets,'pending_target_count':102,'pending_endpoint_count':107,'required_pairs_metadata_compared':len(assembly['required_pairs']),'accepted_object_bytes_rescanned':0,'producer_or_intake_or_proof_or_predicate_invocations':0,'observed_files':observed}
out=OUT/'ACTUAL_SOURCE_AND_BINDING_CHECKS.json'
with out.open('x') as f:
    json.dump(result,f,indent=2,ensure_ascii=False);f.write('\n')
print(json.dumps({'status':result['status'],'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'bytes':out.stat().st_size,'leaf_count':277,'generated_modules':21,'printed_endpoints':22,'pending_targets':102,'pending_endpoints':107,'observed_file_count':len(observed)}))
