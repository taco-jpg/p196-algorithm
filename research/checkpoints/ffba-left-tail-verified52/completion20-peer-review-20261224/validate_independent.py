#!/usr/bin/env python3
"""Independent LOCAL DATA ONLY validation. Never imports the intake/controller."""
import argparse, ast, copy, hashlib, json, pathlib, re, sys, time
from types import SimpleNamespace
import yaml

sys.dont_write_bytecode = True
CLI = argparse.ArgumentParser(description=__doc__)
CLI.add_argument('--checkout', required=True)
CLI.add_argument('--remote-evidence', required=True)
CLI.add_argument('--output', required=True)
ARGS = CLI.parse_args()
ROOT = pathlib.Path(ARGS.checkout).resolve()
OUT = pathlib.Path(ARGS.output).resolve()
REMOTE = pathlib.Path(ARGS.remote_evidence).resolve()
PREFIX = pathlib.Path('research/checkpoints/ffba-left-tail-verified52')
PACKET = ROOT / PREFIX / 'completion20-hosted-20261224'
SOURCE = ROOT / PREFIX / 'completion20-source-20261224'
INTAKE = ROOT / PREFIX / 'accepted311-intake-controls-20261224'
START = time.monotonic()
BLOCKED = []

def audit(event, args):
    if event.startswith(('subprocess.', 'socket.', 'os.exec', 'os.spawn')) or event == 'os.system':
        BLOCKED.append(event)
        raise RuntimeError('External execution/network prohibited: ' + event)
sys.addaudithook(audit)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def require(ok, message):
    if not ok: raise AssertionError(message)
def pinned(path, expected):
    raw = pathlib.Path(path).read_bytes()
    require(sha(raw) == expected, 'Hash mismatch: ' + str(path))
    return raw
def read_json(path): return json.loads(pathlib.Path(path).read_bytes())
def constants(tree):
    values = {}
    def pure(node):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == 'json' and node.func.attr == 'loads':
            require(len(node.args) == 1 and not node.keywords, 'Unexpected constant JSON call')
            return json.loads(ast.literal_eval(node.args[0]))
        return ast.literal_eval(node)
    for n in tree.body:
        if isinstance(n, ast.Assign):
            try: val = pure(n.value)
            except (ValueError, TypeError, SyntaxError): continue
            for target in n.targets:
                if isinstance(target, ast.Name): values[target.id] = val
                elif isinstance(target, ast.Tuple):
                    for key, item in zip(target.elts, val): values[key.id] = item
    return values

def git_tree_hash(entries):
    direct = [e for e in entries if '/' not in e['path']]
    data = bytearray()
    for e in sorted(direct, key=lambda e: (e['path'] + ('/' if e['type'] == 'tree' else '')).encode()):
        mode = '40000' if e['type'] == 'tree' else e['mode']
        data.extend(mode.encode() + b' ' + e['path'].encode() + b'\0' + bytes.fromhex(e['sha']))
    return hashlib.sha1(b'tree ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def main():
    expected = {
        'completion20_runner.py':'64d4492fa0e4b3762856122661c531d9bfe5c19f25a0ab9b29469e9df684d9e4',
        'control_manifest.json':'6c12ea0713680da5e9c3bd1c07587f3d9d37926a0f27086938efecb8b9ad0c5f',
        'validate_static.py':'8186be62158098425904cad83fb0013c89df77a92a04ee6d0a9291821d083e0c',
        'baseline_completion13_runner.py':'f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45',
        'source_tree_binding.json':'63f6c62944a62d131652341000197300742b429f7d2698f54fb6d5ae439881d6',
        'source_interface_review.json':'37f357435a21e41baea683d4a38f900e115ef7cef8b7d0a1d22b2d9ff826b6b9',
        'intake_independent_review.json':'737673fad11d01928db0de810ab5620a97db46e0c27c94bc954e491fe9325cba',
    }
    for path, digest in expected.items(): pinned(PACKET/path, digest)
    control = read_json(PACKET/'control_manifest.json')
    files = control['files']
    require(len(files) == len({r['path'] for r in files}) == 238, '238 unique inputs')
    inventory, python_files = [], []
    for row in files:
        p = pathlib.PurePosixPath(row['path'])
        require(not p.is_absolute() and '..' not in p.parts, 'Unsafe input path')
        raw = pinned(ROOT/p, row['sha256'])
        require(len(raw) == row['bytes'], 'Input bytes')
        inventory.append(dict(row,git_blob_sha=blob(raw)))
        if p.suffix == '.py': ast.parse(raw); python_files.append(str(p))
    require(control['accepted_pairs'] == 311 and control['new_modules'] == 19 and control['new_endpoint_audits'] == 39, 'Scope counts')
    require(all(control[k] == 0 for k in ['accepted_source_compilations','accepted_object_replays','new_queries']), 'No prior proof execution')
    require(control['p196_decided'] is False and control['blocking_hosted_static_validation'] is True, 'Status boundary')

    text = (PACKET/'completion20_runner.py').read_text()
    baseline = (PACKET/'baseline_completion13_runner.py').read_text()
    tree, oldtree = ast.parse(text), ast.parse(baseline)
    funcs = {n.name:n for n in tree.body if isinstance(n, ast.FunctionDef)}
    oldfuncs = {n.name:n for n in oldtree.body if isinstance(n, ast.FunctionDef)}
    require(set(funcs) == set(oldfuncs), 'Unexpected controller function')
    unchanged = {}
    for name in ['gate_targets','read_plan','main']:
        new, old = ast.get_source_segment(text,funcs[name]), ast.get_source_segment(baseline,oldfuncs[name])
        require(new == old, 'Changed established function: '+name)
        unchanged[name] = sha(new.encode())
    vals = constants(tree)
    require((vals['ACCEPTED_COUNT'],vals['NEW_MODULES'],vals['NEW_ENDPOINTS']) == (311,19,39), 'Controller counts')
    adapter_raw = pinned(INTAKE/'intake_reuse311.py',vals['INTAKE_ADAPTER_SHA'])
    adapter_vals = constants(ast.parse(adapter_raw))
    require(adapter_vals['CORE311_SHA'] == '1fa83f479fab340dbf528b8ff229efdae3c6cc8a9a34a3f13ac52429ef53394a', 'Core pin')
    require(adapter_vals['GATE_SHA'] == '61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5', 'Original gate pin')
    require(adapter_vals['ARTIFACT_ID'] == 17806888762 and adapter_vals['ARTIFACT_BYTES'] == 157284560, 'Original single artifact')
    require(adapter_vals['ARTIFACT_SHA'] == 'ec0087f9ef123345b4eaac6a7e3ae1a2cfa961e5b079d3990c88c7353a404ffd', 'Original artifact hash')
    # Only these two pure guard functions are loaded. No controller or intake module import.
    selected = ast.Module(body=[funcs['reviews'],funcs['target_rows']],type_ignores=[])
    safe = dict(vals, HERE=PACKET, pinned=pinned, require=require, json=json, copy=copy,
        intake_adapter=SimpleNamespace(**adapter_vals), PRIOR_GATE_SHA=adapter_vals['GATE_SHA'],
        original=SimpleNamespace(MODULE_RE=re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')))
    exec(compile(selected,'<extracted_pure_review_guards>','exec'),safe)
    source_review,intake_review = safe['reviews']()
    manifest = read_json(SOURCE/'manifest.json'); registry=read_json(SOURCE/'registry.json')
    core = json.loads(pinned(INTAKE/'accepted311_core.json',adapter_vals['CORE311_SHA']))
    rows = safe['target_rows'](manifest,registry,core['pairs'])
    require(len(rows) == 19 and sum(len(r['endpoints']) for r in rows) == 39, 'Target registry counts')
    require(sha((SOURCE/'manifest.json').read_bytes()) == vals['MANIFEST_SHA'] and sha((SOURCE/'registry.json').read_bytes()) == vals['REGISTRY_SHA'], 'Manifest/registry constants')
    byname = {r['module']:r for r in core['pairs']}; seen=set(byname)
    require(len(seen) == 311, 'Duplicate accepted modules')
    target_inputs=[]
    for row in rows:
        raw = pinned(SOURCE/row['source_path'],row['source_sha256'])
        require(len(raw) == row['source_utf8_bytes'], 'Target bytes')
        source = raw.decode('utf-8')
        # Import declarations are inspected at their exact line starts. The unchanged
        # hosted Lean source parser separately rejects banned source constructs.
        imports=[]
        for line in source.splitlines():
            if line.startswith('import '): imports.extend(line[7:].split())
        require(imports == row['imports'], 'Actual ordered imports: '+row['module'])
        prints=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',source,re.M)
        require(len(prints)==len(row['endpoints']), 'Audit print count: '+row['module'])
        require(all(d in seen for d in imports if d.startswith('P196.')), 'Topological dependency')
        require(row['module'] not in seen, 'Accepted object selected as new')
        seen.add(row['module'])
        target_inputs.append({'module':row['module'],'sha256':sha(raw),'bytes':len(raw),'imports':imports,'endpoints':row['endpoints'],'scope':row['provenance']['scope']})
    require(len(seen)==330,'Union count')
    require(len(manifest['accepted_direct_dependencies'])==13,'Direct tuple count')
    for dep in manifest['accepted_direct_dependencies']:
        require(dep==byname[dep['module']], 'Direct accepted full tuple')
    require(core['individual_passes']==13 and core['individual_endpoint_audits']==25 and core['whole_original_gate_passed'] is False,'Original partial gate classification')

    negative=[]
    def reject(label,alter):
        m,r,a=copy.deepcopy(manifest),copy.deepcopy(registry),copy.deepcopy(core['pairs'])
        alter(m,r,a)
        try: safe['target_rows'](m,r,a)
        except (AssertionError,KeyError,ValueError): negative.append(label);return
        raise AssertionError('Failed rejection control: '+label)
    reject('source_hash',lambda m,r,a:m['targets'][0].__setitem__('source_sha256','0'*64))
    reject('source_byte_count',lambda m,r,a:m['targets'][0].__setitem__('source_utf8_bytes',1))
    reject('source_provenance',lambda m,r,a:m['targets'][0]['provenance'].__setitem__('status','ACCEPTED'))
    reject('target_path',lambda m,r,a:m['targets'][0].__setitem__('target_source_path','P196/Wrong.lean'))
    reject('import_order',lambda m,r,a:m['targets'][0]['imports'].reverse())
    reject('unknown_import',lambda m,r,a:m['targets'][0]['imports'].append('P196.Unknown'))
    reject('accepted_object_as_new',lambda m,r,a:m['targets'][0].__setitem__('module',a[0]['module']))
    reject('registry_mapping',lambda m,r,a:r['Completion20']['endpoint_modules'].__setitem__(m['targets'][0]['endpoints'][0],m['targets'][1]['module']))
    reject('direct_object_hash',lambda m,r,a:m['accepted_direct_dependencies'][0].__setitem__('object_sha256','0'*64))
    reject('whole_gate_claim',lambda m,r,a:m['accepted_context']['completion19'].__setitem__('whole_original_gate_passed',True))
    reject('target_order',lambda m,r,a:m['targets'].reverse())

    binding=read_json(PACKET/'source_tree_binding.json')
    bound=binding['actual_tree_file_readbacks']
    require(len(bound)==117 and sum(x['utf8_bytes'] for x in bound)==767146,'117 source tree bytes')
    for row in bound:
        raw=pinned(ROOT/row['path'],row['source_sha256'])
        require(blob(raw)==row['git_blob_sha'] and len(raw)==row['utf8_bytes'] and row['exact'],'Source Git blob')
    source_paths={x['path'] for x in bound}
    intake_paths={x['path'] for x in files if '/accepted311-intake-controls-20261224/' in x['path']}
    require(len(intake_paths)==114,'114 intake paths')
    require(source_paths=={x['path'] for x in files if '/completion20-source-20261224/' in x['path']},'Actual source closure')

    workflow_path=ROOT/'.github/workflows/ffba-completion20.yml'
    workflow=pinned(workflow_path,'0a203335c67377632d6906d9062cbf144b229d2e89d5625e7eca50e1e8068da7').decode()
    wf=yaml.safe_load(workflow)
    require(wf['on']=={'push':{'branches':['research/ffba-completion20-20261224']}},'Single workflow trigger')
    require(wf['permissions']=={'contents':'read','actions':'read'},'Read-only token')
    require(wf['concurrency']=={'group':'ffba-completion20','cancel-in-progress':False},'No cancellation/restart')
    require(set(wf['jobs'])=={'reuse-and-check'},'One job')
    job=wf['jobs']['reuse-and-check'];steps=job['steps']
    require(len(steps)==10 and job['timeout-minutes']==360,'Ten steps/budget')
    require(all(job['env'][n]=='1' for n in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE']),'One thread')
    require(steps[0]['with']['persist-credentials'] is False,'No persisted credentials')
    sparse=steps[0]['with']['sparse-checkout'].splitlines()
    require(all(any(r['path']==p or r['path'].startswith(p+'/') for p in sparse) for r in files),'Sparse checkout closure')
    require(steps[2]['name'].startswith('Validate the exact source') and steps[2]['timeout-minutes']==5,'Blocking static phase')
    require(steps[3]['name'].startswith('Download the original'),'Download after preflight')
    require(steps[5]['timeout-minutes']==20 and steps[7]['timeout-minutes']==330,'Individual/aggregate budgets')
    require(all(s.get('if')=='always()' for s in steps[-2:]),'Always preserve and upload')
    require(not any('continue-on-error' in s for s in steps),'Failure suppression')
    require(steps[-1]['with']['if-no-files-found']=='error' and steps[-1]['with']['retention-days']==90,'Artifact preservation')
    blocks=[]
    for s in steps:
        shell=s.get('run','')
        if "python3 - <<'PY'\n" in shell:
            body=shell.split("python3 - <<'PY'\n",1)[1].rsplit('\nPY',1)[0]
            ast.parse(body);blocks.append(body)
    require(len(blocks)==5,'Five inline Python blocks')
    require(expected['control_manifest.json'] in blocks[0],'Initial manifest pin')
    require('17806888762' in blocks[1] and adapter_vals['ARTIFACT_SHA'] in blocks[1],'Single original download pin')
    require('e11f65c651edd58d68ba260015d2bfde5102cd7f' in steps[5]['run'] and 'ulimit -v 8388608' in steps[5]['run'] and 'ulimit -t 1200' in steps[5]['run'],'Official checker limits')
    require('leanprover/lean4:v4.19.0' in steps[4]['run'],'Original Lean version')
    require('static_review_validation.json' in blocks[-1] and 'FAILED_AND_BLOCKED_NOT_ACCEPTED' in blocks[-1],'Honest full receipt export')
    context=read_json(PACKET/'root_native_execution_context.json')
    require(context['execution_location']=='LOCAL_NATIVE_EXEC_COMMAND' and context['report_sha256']==sha((PACKET/'root_native_data_validation.json').read_bytes()),'Honest local validator provenance')

    # Verify fetched immutable commit/tree, all parent-child tree hashes, and every
    # local file's canonical Git blob, rather than relying on ancestry claims.
    remote=read_json(REMOTE);commit=remote['commit'];trees=remote['trees']
    require(commit['sha']=='42e7798bde0b7852ea0db2155545b9284b3e0d2a','Immutable candidate commit')
    require(commit['tree']['sha']=='a2089e5d80db5230b4514a361e5bd237a8bd2e4f','Actual root tree')
    require([x['sha'] for x in commit['parents']]==['c26bca0f8689161fd524fd13837f29218be0fd1c'],'Sole parent')
    remote_blobs={};tree_count=0
    for base,tree_data in trees.items():
        require(tree_data['truncated'] is False,'Truncated remote tree')
        entries=tree_data['tree']; require(git_tree_hash(entries)==tree_data['sha'],'Remote tree hash: '+base)
        tree_count+=1
        for e in entries:
            if e['type']=='tree':
                children=[dict(c,path=c['path'][len(e['path'])+1:]) for c in entries if c['path'].startswith(e['path']+'/')]
                if children:
                    require(git_tree_hash(children)==e['sha'],'Recursive child tree '+e['path']);tree_count+=1
            elif e['type']=='blob': remote_blobs[(base+'/' if base else '')+e['path']]=e
        if base:
            parent,_,leaf=base.rpartition('/')
            require(parent in trees and any(e['path']==leaf and e['sha']==tree_data['sha'] and e['type']=='tree' for e in trees[parent]['tree']),'Missing actual parent link: '+base)
    actual_paths=set(r['path'] for r in files)
    actual_paths.update(str(p.relative_to(ROOT)) for p in PACKET.iterdir() if p.is_file())
    actual_paths.add('.github/workflows/ffba-completion20.yml')
    for path in sorted(actual_paths):
        raw=(ROOT/path).read_bytes(); entry=remote_blobs[path]
        require(entry['mode']=='100644' and entry['size']==len(raw) and entry['sha']==blob(raw),'Published byte binding: '+path)
    require(len(actual_paths)==243,'238 inputs plus five unpinned supplemental/self/workflow files')
    # Rehash frozen inputs after pure validation to verify no mutation.
    for row in files: pinned(ROOT/row['path'],row['sha256'])
    require(not BLOCKED,'No external execution was attempted')
    return {'schema':'p196-completion20-independent-local-data-validation/v1',
        'status':'PASS_LOCAL_DATA_STATIC_AND_ACTUAL_TREE_BINDINGS','execution_location':'LOCAL_NATIVE_DATA_ONLY',
        'candidate_commit':commit['sha'],'actual_tree':commit['tree']['sha'],'sole_parent':commit['parents'][0]['sha'],
        'required_input_files':238,'source_files':117,'intake_files':114,'other_required_controls':7,
        'actual_published_files_bound':len(actual_paths),'fetched_tree_responses':len(trees),'git_tree_hashes_verified':tree_count,
        'accepted_pairs':311,'new_modules':19,'new_endpoint_audits':39,'accepted_direct_dependencies':13,
        'selected_accepted_modules':0,'unchanged_functions':unchanged,'python_files_ast_parsed':len(python_files),
        'workflow_steps':10,'workflow_python_blocks':5,'yaml_parsed':True,
        'pure_review_guards_executed':['reviews','target_rows'],'rejection_controls':negative,
        'controller_or_intake_module_imported':False,'prepare_calls':0,'read_intake_calls':0,
        'lean_compiler_calls':0,'official_checker_calls':0,'numeric_or_cap_queries':0,
        'artifact_downloads':0,'accepted_objects_copied':0,'network_calls_in_validation':0,
        'external_process_attempts':BLOCKED,'proof_acceptance_claimed':False,'p196_decided':False,
        'remote_evidence_sha256':sha(REMOTE.read_bytes()),'validator_sha256':sha(pathlib.Path(__file__).read_bytes()),
        'input_bindings':inventory,'target_bindings':target_inputs,'frozen_input_bytes_unchanged':True,
        'elapsed_seconds':round(time.monotonic()-START,6)}

try:
    report=main()
except BaseException as exc:
    report={'schema':'p196-completion20-independent-local-data-validation/v1','status':'FAILED_DATA_VALIDATION',
        'execution_location':'LOCAL_NATIVE_DATA_ONLY','error_class':type(exc).__name__,'error':str(exc),
        'external_process_attempts':BLOCKED,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}
    OUT.parent.mkdir(parents=True,exist_ok=True)
    OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    raise
OUT.parent.mkdir(parents=True,exist_ok=True)
OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['input_bindings','target_bindings']},sort_keys=True))
