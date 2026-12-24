#!/usr/bin/env python3
"""Data-only specialization review; no archive/preflight/native execution."""
from pathlib import Path
from collections import Counter
import ast, hashlib, json, re, types

P = Path(__file__).resolve().parent
B, R = P.parent, P.parents[3]
N, A = B / 'sparse-seventeen-next-columns-gate', B / 'sparse-seventeen-ancestry-gate'
checks = []
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(p): return json.loads(p.read_text())
def pin(p): return {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes())}
def check(name, value, detail=None):
    assert value, name
    checks.append({'name': name, 'status': 'PASS', **({'detail': detail} if detail is not None else {})})
def functions(s):
    return {n.name: '\n'.join(s.splitlines()[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n, ast.FunctionDef)}
def compact(s): return re.sub(r'\s+', '', s)
def forbid(*args, **kwargs): raise AssertionError('Loader/materialization/preflight execution forbidden')
def members(s, exclude=()): return {(m['archive_id'], m['member']): m for m in s['members'] if m['archive_id'] not in exclude}

plan, delta, manifest = [read(P / n) for n in ('plan.json', 'transport-delta.json', 'packet-manifest.json')]
held, selected, reuse = [read(P / n) for n in ('HELD.json', 'selected-inputs.json', 'intake-reuse-review.json')]
target = 'P196.Prefix10176.EightEighteenFifthOutput'
endpoint = target + '.physical_eight_eighteen_fifth_output'
closure = ['P196.Foundations.LychrelDigitSums', 'P196.Prefix10171.Branch1279.PhysicalTransport']
closure += ['P196.Prefix10176.' + n for n in ('NineFourth', 'FurtherGrowthBound', 'FourthChain7114', 'FifthChain7114')]
for name, digest in {'plan.json':'725a4a0483febce0952ae7bf295a498c031457b21805d459817af2df45c5d8ed',
    'transport-delta.json':'0ed49e702cc22fd7417a11b94ebeb704134a0f20be4c0310ae2f839868026c81',
    'packet-manifest.json':'387ae0323cea520b7e0c38bc73f6ed6b1887cd248bd86c528ea3288d569b5f99'}.items():
    check('requested_pin_' + name, sha((P / name).read_bytes()) == digest)
initial = {n: pin(P / n) for n in manifest['files']}
check('sixteen_manifest_entries_exact', len(initial) == 16 and initial == manifest['files'])
item = plan['modules'][0]
check('held_one_module_one_endpoint_six_imports', held['status'] == 'HELD' and plan['status'] == 'FROZEN_SOURCE_ONLY'
    and len(plan['modules']) == plan['expected_module_count'] == plan['expected_endpoint_count'] == 1
    and plan['accepted_project_modules'] == closure and plan['original_dependency_proofs'] == 0)
check('exact_target_and_direct_import', item['module'] == target and item['endpoints'] == [endpoint] and item['direct_imports'] == [closure[-1]])
check('nextcolumns_all_baseline_pins', all(sha((N / n).read_bytes()) == h for n, h in delta['baseline'].items()))
old, current, ancestry = [(d / 'preflight_inputs.py').read_text() for d in (N, P, A)]
check('accepted_ancestry_baseline_pin', sha(ancestry.encode()) == reuse['origin_preflight_sha256']
    == 'b2feea42df4e23e942084b5f860337e72d40b4b76e6085ab7bba2d5b4daf4c5b')
expected = old
for before, after in [('P196.Prefix10176.SparseSeventeenNextColumns', target), ('SPARSEFORWARD','FIFTHCHAIN'),
    ('SparseSeventeenForward','FifthChain7114'), ('load_accepted_sparseforward','load_accepted_fifthchain'),
    ('sparseforward_accepted','fifthchain_accepted'), ('physical_sparse_seventeen_fifth','physical_fifth_chain_correlations'),
    ('sparseforward_intake','fifthchain_intake')]: expected = expected.replace(before, after)
for name in ('sparse_path','sparse_blobs','sparse_archive','sparse_acceptance','sparse'):
    expected = re.sub(r'\b' + name + r'\b', name.replace('sparse','fifth'), expected)
check('entire_preflight_only_target_provider_substitutions', current == expected)
of, cf, af = functions(old), functions(current), functions(ancestry)
check('all_legacy62_function_bytes_identical', all(of[n] == cf[n] for n in delta['preflight']['unchanged_legacy62_functions']))
check('accepted_ancestry_generic_helper_and_fifth_wrapper_verbatim', all(cf[n] == af[n] for n in ('load_original_single_target','load_accepted_fifthchain')))
fragment = functions((P / 'fifthchain_loader.fragment.py').read_text())
check('archived_loader_fragment_exact', set(fragment) == {'load_original_single_target','load_accepted_fifthchain'} and all(fragment[n] == cf[n] for n in fragment))
old_control = (N / 'verify_sparse_seventeen_next_columns.py').read_text()
control = (P / 'verify_eight_eighteen_output.py').read_text()
check('entire_controller_only_evidence_directory_literal', control == old_control.replace('r89-sparse-seventeen-next-columns-evidence','r89-eight-eighteen-output-evidence'))
check('all_runtime_stage_run_parser_collection_bytes_identical', all(functions(old_control)[n] == functions(control)[n] for n in functions(old_control) if n != 'main'))
for path in (P / 'preflight_inputs.py', P / 'verify_eight_eighteen_output.py', P / 'fifthchain_loader.fragment.py', Path(__file__)):
    ast.parse(path.read_text(), filename=str(path))
check('python_syntax', True)
for key in ('ninefourth_intake','furthergrowth_intake','fourthchain_intake'):
    spec = plan[key]
    check(key + '_exact_legacy_descriptor', (P / spec['path']).read_bytes() == (N / spec['path']).read_bytes() and sha((P / spec['path']).read_bytes()) == spec['sha256'])
fifth_path = P / plan['fifthchain_intake']['path']; fifth = read(fifth_path)
check('fifth_descriptor_exact_accepted_ancestry_copy', fifth_path.read_bytes() == (A / 'fifthchain-intake.json').read_bytes()
    and sha(fifth_path.read_bytes()) == plan['fifthchain_intake']['sha256'] == 'b16a259f1a38e8b32f64b17322f2993cd185a02548f2f445d0e977859c293abb')
prior_path = R / reuse['prior_data_review']['path']; prior = read(prior_path)
check('previous_fifth_data_review_exact_reference', sha(prior_path.read_bytes()) == reuse['prior_data_review']['sha256']
    == '7521dff9406ab059a09503b5630f49bbb9120f0ed5770971614b1d0ee0738511'
    and prior['new_loader_results']['fifth'] == reuse['fifth_original_context'])
ns, ans = read(N / 'selected-inputs.json'), read(A / 'selected-inputs.json')
check('all_old62_selected_descriptors_identical', members(selected, ('fifthchain_accepted',)) == members(ns, ('sparseforward_accepted',)) and len(members(selected, ('fifthchain_accepted',))) == 62)
new14 = {k:v for k,v in members(selected).items() if k[0] == 'fifthchain_accepted'}
check('all_fifth14_selected_descriptors_identical', new14 == {k:v for k,v in members(ans).items() if k[0] == 'fifthchain_accepted'}
    and new14 == {('fifthchain_accepted',n):{'archive_id':'fifthchain_accepted','member':n,**s} for n,s in fifth['members'].items()} and len(new14) == 14)
counts = {'foundation_existing_tar':4,'transport_portable':16,'ninefourth_accepted':14,'furthergrowth_accepted':14,'fourthchain_accepted':14,'fifthchain_accepted':14}
check('six_archives_all76_logical_bindings', Counter(m['archive_id'] for m in selected['members']) == counts == selected['counts']
    and len(members(selected)) == len(selected['members']) == 76 and selected['accepted_modules'] == closure)
check('all_archive_descriptor_pins_preserved', all(selected['archives'][k] == ns['archives'][k] for k in counts if k != 'fifthchain_accepted')
    and selected['archives']['fifthchain_accepted'] == fifth['archive'] == ans['archives']['fifthchain_accepted'])
pairs = {(selected['archives'][m['archive_id']]['repository_path'],m['member']) for m in selected['members']}
check('all76_physical_pairs_no_alias_overlap', len(pairs) == selected['logical_binding_count'] == selected['unique_archive_member_count']
    == plan['selected_logical_binding_count'] == plan['selected_unique_archive_member_count'] == 76 and selected['shared_producer_context'] == [] and selected['unique_archive_count'] == 6)
intake = read(R / plan['dependency_intake']['path'])
pins = {m['module']:{k+'_sha256':m[k]['sha256'] if m[k] else None for k in ('source','object','trace')} for m in intake['modules']}
for key in ('ninefourth_intake','furthergrowth_intake','fourthchain_intake'):
    spec = read(P / plan[key]['path']); pins[spec['module']] = {k:spec[k] for k in ('source_sha256','object_sha256')}; pins[spec['module']]['trace_sha256'] = None
context = fifth['producer_context']
check('original_fifth_producer_1module_1endpoint_5imports', context['module_count'] == context['endpoint_count'] == 1 and context['accepted_import_count'] == 5
    and context['ordered_targets'] == [closure[-1]] and context['accepted_import_pins'] == pins
    and fifth['provenance']['producing_commit'] == '3df626892e0f192b32504c2b894eb0e2a0189e3e' and fifth['provenance']['run_id'] == 51682554079)
check('accepted_fifth_identity_and_absent_trace', fifth['source_sha256'] == '810f22743d26a5bebdd4c1f666a4f33631a09696c387233663a59f1f3760be89'
    and fifth['object_sha256'] == 'eaf64dc72a464bfaaa1c8f5d58559e579d487fbb83617e1175a4f41d4a413a6e'
    and fifth['audit_sha256'] == '1a9d910668ccb1b0257010b11d739c0e61ed92c813f8bf0cf51fc4edec09b890' and fifth['trace'] is None and fifth['accepted_key'] is None)

module = types.ModuleType('eight_output_review_definitions_only'); module.__file__ = str(P / 'preflight_inputs.py')
exec(compile(current,module.__file__,'exec'),module.__dict__)
for name in cf:
    if name.startswith('load_') or name in ('preflight','materialize_selected'): setattr(module,name,forbid)
helper = read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
check('original_lexical_helper_pin', sha(helper.encode()) == module.RULES_SHA256)
rules = types.ModuleType('pinned_lexical_rules_only'); exec(compile(helper,'<pinned-lexical-helper>','exec'),rules.__dict__)
source, audit = [module.bound(R,item[k]) for k in ('source','audit')]
for kind,path in (('source',source),('audit',audit)):
    raw=path.read_bytes(); check(kind+'_all_frozen_pins', pin(path) == {'bytes':item[kind]['bytes'],'sha256':item[kind]['sha256']}
        and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest() == item[kind]['git_blob'])
sc, ac = module.validate_lean(rules,source,[closure[-1]]), module.validate_lean(rules,audit,[target])
check('new_source_and_audit_lexical_admission', True)
check('single_namespace_endpoint_and_example', re.findall(r'^namespace\s+(\S+)',sc,re.M) == [target]
    and re.findall(r'^theorem\s+(\w+)',sc,re.M) == ['physical_eight_eighteen_fifth_output'] and len(re.findall(r'^\s*example\b',ac,re.M)) == 1)
sh = re.search(r'^theorem\s+physical_eight_eighteen_fifth_output\b([\s\S]*?)\s*:=\s*by\b',sc,re.M).group(1)
ah = re.search(r'^example\b([\s\S]*?)\s*:=\s*by\b',ac,re.M).group(1)
check('complete_public_and_audit_type_identity', compact(sh) == compact(ah) and re.findall(r'^open\s+(.+)$',sc,re.M) == re.findall(r'^open\s+(.+)$',ac,re.M))
binders=['C','D','E','F','Q','W','hW','haC','hCD','hDE','hEF','hFQ','hzC','hzD','hgE','hzF','hCp','hDp','hEp','hFp','hQp','hQ3']
check('all22_named_arguments_exact', re.findall(r'\((\w+)\s*:=\s*(\w+)\)',ac) == [(n,n) for n in binders])
application=r':=\s*(?:@\s*|by\s+exact\s+@?)('+re.escape(target)+r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('original_application_and_axiom_query_rules', re.findall(application,ac) == [endpoint]
    and re.findall(r'^\s*#print axioms\s+(\S+)',sc,re.M) == ['physical_eight_eighteen_fifth_output'] and re.findall(r'^\s*#print axioms\s+(\S+)',ac,re.M) == [endpoint])
srp=source.parent/'EightEighteenFifthOutput.scalar-agent-review.json'; sr=read(srp)
check('independent_source_review_same_frozen_inputs', sha(srp.read_bytes()) == reuse['target_source_static_review_sha256']
    == '979c33829cb4071ef15d0ff535f2d4141d88607294f3745fda2a188f2235c4bc' and sr['source']['sha256'] == item['source']['sha256']
    and sr['audit']['sha256'] == item['audit']['sha256'] and sr['concrete_findings'] == [])
wf=(P/'workflow.yml.txt').read_text(); ewf=(N/'workflow.yml.txt').read_text()
for sub in delta['workflow_delta']['substitutions']:
    assert ewf.count(sub['before']) == sub['occurrences']; ewf=ewf.replace(sub['before'],sub['after'])
check('workflow_exact_declared_substitutions', wf == ewf)
sparse=re.findall(r'^\s+(/\S+)\s*$',wf,re.M)
check('all_six_archive_paths_and_new_target_paths', all('/'+spec['repository_path'] in sparse for spec in selected['archives'].values())
    and not any('accepted-51684400477' in p for p in sparse) and '/'+str(source.parent.relative_to(R))+'/' in sparse and '/'+str(P.relative_to(R))+'/' in sparse)
check('external_input_freeze_bindings_preserved', 'for p in [*archives.values(), identity_path, rules_path, *sources.values(), *audits.values(), intake_path]' in current)
check('held_live_workflow_absent', not (R/held['prospective_live_workflow']).exists() and held['live_workflow_installed'] is False)
check('completed_prea_manifest_unchanged', sha((B/'one-predecessor-gate/packet-manifest.json').read_bytes()) == 'e654572c0546d04024a6eb43bc7f8d92bb7837ee7204567c675ea6324aa9858c')
check('all_existing_packet_files_preserved', {n:pin(P/n) for n in manifest['files']} == initial)
report={'status':'PASS_NARROW_INDEPENDENT_HELD_REVIEW','checks_passed':len(checks),'checks':checks,'findings':[],
    'scope':'Target/provider delta, exact reused descriptors, complete audit binding; no mathematical proof rereview.',
    'plan':pin(P/'plan.json'),'transport_delta':pin(P/'transport-delta.json'),'original_packet_manifest':pin(P/'packet-manifest.json'),
    'target':target,'endpoint':endpoint,'source':item['source'],'audit':item['audit'],'accepted_project_modules':closure,
    'logical_original_bindings':76,'unique_original_archive_member_pairs':76,'legacy62_unchanged':True,'fifth14_exact_ancestry_copy':True,
    'reused_fifth_data_review':reuse['prior_data_review'],'source_static_review':pin(srp),
    'native_invocations':0,'archive_reads':0,'old_loader_calls':0,'full_preflight_calls':0,'materializations':0,
    'source_edits':0,'existing_packet_edits':0,'live_writes':0,'workflow_or_ref_mutations':0,'new_target_acceptance_claim':False,
    'limitations':['Static delta review only; target native acceptance pending.','Original loaders and archive bytes were not rerun or reopened.',
        'Previously completed Fifth data verification reused through exact source/descriptor identities.','Root owns activation after actual NextColumns receipt intake.']}
(P/'independent-narrow-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'findings':[],
    'review_sha256':sha((P/'independent-narrow-review.json').read_bytes()),'old_loader_calls':0,'native_invocations':0}))
