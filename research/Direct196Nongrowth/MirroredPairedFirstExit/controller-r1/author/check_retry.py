#!/usr/bin/env python3
"""Actual Python checks for the isolated Generic3 R1 control/data delta.
The program never calls a native stage, network function, provider endpoint or ref.
"""
import argparse
import ast
from copy import deepcopy
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from retry_common import dump, load_module, pin, require, shape, spans, tree
from preparation_model import make_model

ROOT = Path(__file__).resolve().parent
checks, negatives = [], []


def check(ok, name):
    require(ok, name)
    checks.append({"check": name, "passed": True})


def verify_recipe(recipe, before, after):
    check(pin(before) == recipe["original"] and pin(after) == recipe["current"], "Recipe whole pins")
    if recipe["kind"] == "complete_pinned_body_replacement":
        return
    a, b = before.decode(), after.decode()
    s = a
    for e in reversed(recipe["edits"]):
        i = e["original_offset"]
        check(s[i:i+len(e["before"])] == e["before"], "Exact forward span: " + recipe["path"])
        s = s[:i] + e["after"] + s[i+len(e["before"]):]
    check(s == b, "Whole forward recipe: " + recipe["path"])
    s = b
    for e in reversed(recipe["edits"]):
        i = e["current_offset"]
        check(s[i:i+len(e["after"])] == e["after"], "Exact inverse span: " + recipe["path"])
        s = s[:i] + e["before"] + s[i+len(e["after"]):]
    check(s == a, "Whole inverse recipe: " + recipe["path"])


def run(folder, output):
    proposal_raw = (folder / "CONTROLLER_PROPOSAL.json").read_bytes()
    proposal = json.loads(proposal_raw)
    base_raw = (ROOT / "baseline/CONTROLLER_PROPOSAL.json").read_bytes()
    base = json.loads(base_raw)
    entries = proposal["files"]
    files = {n: d["content"].encode() for n, d in entries.items() if "content" in d}
    old_files = {n: d["content"].encode() for n, d in base["files"].items() if "content" in d}
    check(pin(base_raw) == proposal["baseline"]["original_proposal"], "Exact whole original proposal")
    for n, d in entries.items():
        check(d["mode"] == "100644" and d["type"] == "blob", "Fixed leaf type: " + n)
        if n in files:
            check(pin(files[n]) == shape(d), "Whole current inline body: " + n)
        else:
            check(n in base["files"] and d == base["files"][n], "Unchanged published historical reference: " + n)
    t = tree(entries)
    check(t["sha"] == proposal["payload_tree"] and t["tree_count"] == proposal["payload_tree_count"]
          and t["leaf_count"] == proposal["payload_file_count"] and t["trees"] == proposal["trees"], "Entire strict payload tree")
    manifest = json.loads(files["payload_manifest.json"])
    check(set(manifest["files"]) | {"payload_manifest.json"} == set(entries), "Strict payload membership")
    check(manifest["files"] == {n: shape(d) for n, d in sorted(entries.items()) if n != "payload_manifest.json"},
          "Every exact current manifest pin")
    retained = json.loads(files["r1/BASELINE_RETENTION.json"])
    check(retained["original_count"] == 434 and set(retained["files"]) == set(base["files"]), "Complete434 original body map")
    for n, r in retained["files"].items():
        check(shape(entries[r["retained_path"]]) == shape(base["files"][n]) == r["pin"], "Original body retained exactly: " + n)
    delta = json.loads(files["r1/CONTROLLER_DELTA.json"])
    for recipe in delta["recipes"]:
        verify_recipe(recipe, old_files[recipe["path"]], files[recipe["path"]])
    for n in delta["protected_whole_python_files"]:
        check(files[n] == old_files[n], "Whole protected current Python: " + n)
    changed_python = {n for n in old_files if n.endswith('.py') and not n.startswith(('history/', 'construction/'))
                      and files[n] != old_files[n]}
    check(changed_python == {"paired_terminal_gate.py", "prepare_paired_terminal.py", "source_authority_binding.py"},
          "Only three authorized Python texts differ")
    unchanged = []
    for n in ("paired_terminal_gate.py", "prepare_paired_terminal.py"):
        before, after = spans(old_files[n]), spans(files[n])
        check(set(before) == set(after), "Unchanged definition inventory: " + n)
        for name in before:
            check(before[name] == after[name], "Entire inherited function/class unchanged: " + n + ":" + name)
            unchanged.append({"file": n, "name": name, "pin": pin(after[name])})
    for n in sorted(changed_python):
        ast.parse(files[n], filename=n)
        check(True, "Actual current Python AST: " + n)
    old_tree, current_tree = ast.parse(old_files["paired_terminal_gate.py"]), ast.parse(files["paired_terminal_gate.py"])
    def assignment_diff(a, b):
        def rows(t):
            return {n.targets[0].id: ast.dump(n.value, include_attributes=False) for n in t.body
                    if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
        x, y = rows(a), rows(b);check(set(x) == set(y), "Same top-level assignment membership")
        return {k for k in x if x[k] != y[k]}
    check(assignment_diff(old_tree, current_tree) == {'BRANCH', 'SOURCE_AUTHORITIES', 'BINDING_PINS'},
          "Driver changes are exactly three data literals")
    check(assignment_diff(ast.parse(old_files['prepare_paired_terminal.py']), ast.parse(files['prepare_paired_terminal.py']))
          == {'DIRECTORY', 'BRANCH'}, "Preparer changes are exactly two location literals")
    current_binding = files['source_authority_binding.py'].decode()
    for before, after in [
        ('len(distinct_reviews) == 3', 'len(distinct_reviews) == 4'),
        ('Exact four distinct full endpoints and three review records required', 'Exact four distinct full endpoints and four review records required'),
        ('ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_3_REVIEWS_VALIDATED_NO_NATIVE', 'ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_4_REVIEWS_VALIDATED_NO_NATIVE'),
        ('"independent_review_record_count": 3', '"independent_review_record_count": 4')]:
        check(current_binding.count(after) == 1, "One exact new review-count literal")
        current_binding = current_binding.replace(after, before)
    check(current_binding.encode() == old_files['source_authority_binding.py'], "Exact four source-adapter literal inverse")
    spec = json.loads(files['input.json']); old_spec = json.loads(old_files['input.json'])
    source_spec = json.loads(files['SOURCE_AUTHORITIES.json'])
    accepted_spec = json.loads(files['ACCEPTED_IMPORTS.json'])
    check(spec['scope'] == proposal['scope'] == base['scope'] == {'new_module_count': 3, 'new_endpoint_count': 4,
          'new_native_processes': 9, 'old_module_count': 5, 'old_native_processes': 0, 'project_import_closure_count': 8},
          'Exact unchanged three/full4/nine/old5/zero-old-native/closure8 scope')
    for k in ('dependencies', 'runtime', 'toolchain', 'checker_commit', 'accepted_imports', 'semantic_old_order'):
        check(spec[k] == old_spec[k], 'Current accepted authority unchanged: ' + k)
    for i in (1, 2):
        check(spec['modules'][i] == old_spec['modules'][i], 'Later target complete row unchanged: ' + str(i))
        short = spec['modules'][i]['module'].rsplit('.', 1)[-1]
        for path in ('sources/' + short + '.lean.txt', 'audits/' + short + '.lean.txt'):
            check(files[path] == old_files[path], 'Later target exact full body: ' + path)
    for row in spec['modules']:
        path = row['audit_path'];check(files[path] == old_files[path], 'Exact unchanged full audit: ' + path)
    first = source_spec['modules'][0]
    current_source = files[first['source_file']]
    repaired = old_files[first['source_file']].decode()
    report = json.loads(files[first['reviews'][1]['file']])
    check(report['status'] == 'PASS_SOURCE_API_DELTA_ONLY_NATIVE_PENDING' and report['checks'] == 184
          and report['findings_count'] == 12 and not report['correction_required'], 'Genuine final source delta verdict')
    for edit in report['exact_two_replacements']:
        check(repaired.count(edit['before']) == 1, 'One original source edit location')
        repaired = repaired.replace(edit['before'], edit['after'])
    check(repaired.encode() == current_source and len(current_source) == 12276, 'Exactly two Core API/case-label changes')
    check(first['reviews'][0]['pin'] == report['prior_independent_source_review']
          and first['reviews'][0]['source_pin_pointers'] == [], 'Prior full source review retained with honest old-source scope')
    check(first['reviews'][1]['source_pin_pointers'] == [['source', 'sha256']], 'New delta review binds current repaired bytes')
    old_sources = json.loads((ROOT / 'inputs/OLD_SOURCE_TEXTS.json').read_bytes())
    original_model = make_model(old_files, old_sources)
    current_model = make_model(files, old_sources)
    actual = json.loads((ROOT / 'inputs/ORIGINAL_DECODED.json').read_bytes())
    actual_control = actual['files']['r91-mirrored-paired-terminal-prepare/packet/control.json']['content'].encode()
    check(original_model['control_raw'].encode() == actual_control == old_files['PREPARED_CONTROL.json'],
          'Actual installed original55288-byte control reproduced byte-for-byte')
    check(current_model['control_raw'].encode() == files['PREPARED_CONTROL.json'] and current_model['control_pin'] == proposal['prepared_control'],
          'Whole actual Python R1 Path-ordered control serialization')
    for k in ('accepted_context_validation', 'expected_copy_receipt', 'import_closure'):
        check(current_model[k] == original_model[k], 'Unchanged accepted original projection: ' + k)
    check(current_model['source_validation']['independent_review_record_count'] == 4, 'Original plus current delta yields four distinct exact review records')
    check(len(current_model['prepared_files']) == 95, 'Exact current95 staged file descriptors')
    check(all(v['passed'] for v in report['results']), 'Every actual source delta check passed')
    driver = load_module('paired_terminal_gate.py', files['paired_terminal_gate.py'])
    preparer = load_module('prepare_paired_terminal.py', files['prepare_paired_terminal.py'])
    engine = load_module('successor_gate.py', files['successor_gate.py'])
    policy = load_module('lean_source.py', files['lean_source.py'])
    source = load_module('source_authority_binding.py', files['source_authority_binding.py'])
    accepted = load_module('accepted_generic_contexts.py', files['accepted_generic_contexts.py'])
    check(driver.BRANCH == preparer.BRANCH == spec['expected_branch'] == proposal['branch'], 'Fresh R1 branch binding')
    check(preparer.DIRECTORY == proposal['directory'], 'Fresh R1 payload directory binding')
    check(driver.BINDING_PINS['source_authorities'] == pin(files['SOURCE_AUTHORITIES.json']), 'Hardcoded current source authority guard')
    check(driver.BINDING_PINS['accepted_imports'] == pin(files['ACCEPTED_IMPORTS.json']), 'Hardcoded unchanged old authority guard')
    for name in driver.MODULES:
        check(all(spec['source_origins'][name][k] == v for k, v in driver.SOURCE_AUTHORITIES[name].items()), 'Exact runtime source authority: ' + name)
    for name in accepted_spec['semantic_order']:
        check(pin(old_sources[name].encode()) == shape(accepted_spec['materials'][name]['material']['.lean']), 'Actual old source and original descriptor: ' + name)
    def reject(label, action):
        try:
            action()
        except (ValueError, KeyError, AssertionError, TypeError) as e:
            negatives.append({'case': label, 'rejected': True, 'exception': type(e).__name__, 'message': str(e)})
        else:
            raise AssertionError('Required negative case accepted: ' + label)
    def validate(p=files, s=source_spec, rows=spec['modules'], origins=spec['source_origins']):
        return source.validate_sources(s, p, rows, origins, engine, policy)
    for label, path in [('missing current delta review', first['reviews'][1]['file']),
                        ('missing original full review', first['reviews'][0]['file']),
                        ('missing current full source packet', first['packet_file'])]:
        altered = dict(files);del altered[path];reject(label, lambda a=altered: validate(p=a))
    for label, path in [('changed current source byte', first['source_file']), ('truncated full audit', first['audit_file']),
                        ('changed genuine review byte', first['reviews'][1]['file']), ('changed metadata byte', first['metadata_file'])]:
        altered = dict(files);altered[path] = altered[path][:-1];reject(label, lambda a=altered: validate(p=a))
    rows = deepcopy(spec['modules']);rows[0] = deepcopy(old_spec['modules'][0]);reject('stale original source row', lambda: validate(rows=rows))
    forged = deepcopy(source_spec);forged['endpoint_counts'] = [1,1,1]
    altered = dict(files);altered['SOURCE_AUTHORITIES.json'] = dump(forged)
    reject('weakened full-endpoint inventory', lambda: validate(p=altered, s=forged))
    # Rebind the mutated report's byte pin so the actual verdict guard, rather
    # than merely a checksum, is exercised by this negative data fixture.
    forged = deepcopy(source_spec);bad_review = deepcopy(report);bad_review['status'] = 'FAIL'
    altered = dict(files);altered[first['reviews'][1]['file']] = dump(bad_review)
    forged['modules'][0]['reviews'][1]['pin'] = pin(dump(bad_review));altered['SOURCE_AUTHORITIES.json'] = dump(forged)
    reject('nonpassing delta verdict even with consistent review bytes', lambda: validate(p=altered, s=forged))
    reject('missing actual old binary/source material', lambda: accepted.make_copy_receipt(accepted_spec, current_model['accepted_context_validation'], {}))
    bogus = {n: {suffix:b'not an accepted object' for suffix in accepted_spec['materials'][n]['material']}
             for n in accepted_spec['semantic_order']}
    reject('synthetic incorrect actual old material', lambda: accepted.make_copy_receipt(accepted_spec, current_model['accepted_context_validation'], bogus))
    check(len(negatives) == 12 and all(x['rejected'] for x in negatives), 'Twelve meaningful actual Python rejection cases')
    check(engine.NATIVE_PROCESSES == 0, 'Data validators executed no native stages')
    failure = json.loads(files['r1/ORIGINAL_FAILURE_BINDING.json'])
    root_failure = json.loads(files['history/generic3-original-failure/ROOT_FAILURE_REPORT.json'])
    check(failure['custody_commit'] == proposal['required_primary_parent'] == '4ed1cab7714d45afd5f2557396f05ce4595de724', 'Exact genuine original custody primary')
    check(failure['exact_original_files'] == 32 and len(failure['absent_members']) == 31
          and failure['original_native_processes'] == 1 and failure['original_accepted_modules'] == 0, 'Original32 exact/31 absent/native1/accepted0 retained')
    check(root_failure['result']['accepted_modules'] == [] and root_failure['no_object_no_replay_no_full_audit'], 'No failed original acceptance invented')
    check("unknown constant 'Nat.strong_induction_on'" in root_failure['failed_compile_log'], 'Actual original compiler diagnostic retained')
    custody = json.loads(files['history/generic3-original-failure/CUSTODY_MANIFEST.json'])
    for full, d in custody['files'].items():
        rel = full.removeprefix(failure['prefix'] + '/')
        check(pin(files['history/generic3-original-failure/' + rel]) == d, 'Entire exact failure custody member: ' + rel)
    check(pin(files['history/generic3-original-failure/ORIGINAL_JOB.log']) == root_failure['original_job_log'], 'Whole already-saved original log retained')
    before = old_files['paired_terminal_gate.py'].decode();after = files['paired_terminal_gate.py'].decode()
    start, finish = '            records.append(h.run_stage("compile",', '            axioms = h.parse_axioms'
    native = after[after.index(start):after.index(finish)].encode()
    check(native == before[before.index(start):before.index(finish)].encode() and len(native) == 686, 'Exact entire686-byte compile/replay/audit block')
    stage = spans(files['successor_gate.py'])['run_stage']
    check(stage == spans(old_files['successor_gate.py'])['run_stage'] and len(stage) == 2118, 'Exact entire2118-byte stage limiter')
    workflow = proposal['workflow']['content'].encode()
    check(pin(workflow) == shape(proposal['workflow']), 'Actual rendered workflow pin')
    template = files['workflow.template.yml'].decode()
    check(template.replace('__PAYLOAD_MANIFEST_SHA256__', proposal['manifest']['sha256']).replace('__PREPARED_CONTROL_SHA256__', proposal['prepared_control']['sha256']).encode() == workflow,
          'Exact rendered manifest/control guards')
    workflow_recipe = json.loads((folder/'WORKFLOW_INVERSE_RECIPE.json').read_bytes())
    verify_recipe(dict(path='WORKFLOW.yml',kind='exact_forward_inverse_spans',**workflow_recipe),base['workflow']['content'].encode(),workflow)
    check('actions/artifacts/17786433755/zip' in template and 'timeout-minutes: 210' in template,
          'Unchanged runtime artifact and outer job limit')
    check(files['export_console_evidence.py'] == old_files['export_console_evidence.py']
          and files['save_job_outcomes.py'] == old_files['save_job_outcomes.py'], 'Original log/object/failure-prefix exporter and outcomes unchanged')
    result = {'schema':'p196-generic3-r1-author-data-review-v1','status':'PASS_ACTUAL_PYTHON_SOURCE_CONTEXT_DELTA_AND_CONTROL_MODEL',
        'author':'/root/support_witness_lean','program':pin(Path(__file__).read_bytes()),'proposal':pin(proposal_raw),
        'checks':len(checks),'results':checks,'negative_cases':negatives,'scope':proposal['scope'],
        'original':{'controller':pin(base_raw),'actual_candidate':proposal['baseline']['candidate'],
                    'actual_prepared_control':pin(actual_control),'failure_custody':proposal['required_primary_parent']},
        'current':{'tree':proposal['payload_tree'],'payload_files':len(entries),'prepared_control':proposal['prepared_control'],
                   'prepared_files':len(current_model['prepared_files']),'manifest':proposal['manifest'],'workflow':shape(proposal['workflow'])},
        'unchanged_functions':unchanged,'native_block':pin(native),'run_stage':pin(stage),
        'qualification':current_model['qualification'],
        'execution':{'native':0,'old_binary_or_trace_reads':0,'provider_original_requests':0,'ref_actions':0},
        'findings':[
            'Only the first current source authority changes; the two reviewed induction API/case labels are exact.',
            'The original225+22 full-source report and actual184+12 delta report are separately bound; no historical review is relabeled.',
            'All434 original controller bodies remain exact in current paths or explicit history.',
            'All38 files of the actual failure custody directory are preserved, including32 exact original bodies and31 absence statuses.',
            'The whole original installed prepared control and actual context/copy receipts reproduce exactly.',
            'Current scope remains new3/full4/nine stages, old5/zero old native, literal closure8.',
            'All driver and preparer function bodies remain exact; only authorized top-level literals differ.',
            'Source-adapter changes are exactly four review-count/receipt literals for the added genuine delta report.',
            'All accepted context adapters, native helper, policy, hydrator, exporter and outcome code are unchanged.',
            'The current full4 audits and later two complete source/API rows are byte-identical.',
            'Actual Python Path ordering produces the complete current95-file prepared descriptor map.',
            'Binary fixtures model serialization only. Missing or synthetic actual old material is rejected by unchanged production guards.',
            'The fresh R1 branch and payload path are explicit; candidate/ref/activation/intake remain Root-only.',
            'The original first compile failure and printed sorryAx retain zero acceptance credit.',
            'No runtime artifact, provider-original resource, accepted object or trace body was acquired by this author task.'
        ]}
    result['findings_count']=len(result['findings'])
    output.parent.mkdir(parents=True,exist_ok=True);output.write_bytes(dump(result))
    print(json.dumps({'status':result['status'],'checks':len(checks),'negative_cases':len(negatives),
                      'report':pin(dump(result)),'current':result['current']}))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--frozen',type=Path,default=ROOT/'frozen')
    p.add_argument('--report',type=Path,default=ROOT/'reports/AUTHOR_DATA_REVIEW.json')
    a=p.parse_args();run(a.frozen,a.report)
