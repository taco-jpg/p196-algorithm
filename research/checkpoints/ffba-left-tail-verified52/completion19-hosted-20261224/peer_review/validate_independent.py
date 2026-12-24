#!/usr/bin/env python3
"""LOCAL data/interface validation of Completion19; no intake or proof execution."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import textwrap
import time
import yaml

sys.dont_write_bytecode = True
ROOT = Path('/tmp/p196_completion19_checkout')
PREFIX = Path('research/checkpoints/ffba-left-tail-verified52')
PACKET = ROOT / PREFIX / 'completion19-hosted-20261224'
SOURCE = ROOT / PREFIX / 'completion19-source-20261224'
INTAKE = ROOT / PREFIX / 'accepted298-intake-controls-20261224'
OUT = Path(__file__).resolve().parent
PIN_CONTROLLER = 'a5f381b19b3c92f107fe10143570543156a57191c424855bd92af6780ae42cd7'
PIN_CONTROL = 'd1661c99e913330679057705cd97520f7ba581a78ca1858122c33db041cfa2ee'
PIN_WORKFLOW = '59b20231dc0eb7c766c372bd452c004319e90e2cbf274e7ffb0ec20b6117d23b'
PIN_VALIDATOR = '9e54f565ee353661379fe4436204ab7e2f8576fae277ad65c66039e1a430c8ae'
FORBIDDEN = []

def blocked(*args, **kwargs):
    FORBIDDEN.append('blocked subprocess/intake/proof API')
    raise RuntimeError('Independent review prohibits subprocess/intake/proof execution')

for name in ['Popen', 'run', 'call', 'check_call', 'check_output']:
    setattr(subprocess, name, blocked)

def audit(event, args):
    if any(event.startswith(x) for x in ['subprocess.', 'socket.connect', 'socket.getaddrinfo', 'os.exec', 'os.spawn', 'os.posix_spawn', 'os.fork', 'os.system']):
        FORBIDDEN.append(event)
        raise RuntimeError('Independent data review prohibits ' + event)

sys.addaudithook(audit)

def profile(frame, event, arg):
    if event == 'call' and frame.f_code.co_filename.startswith(str(ROOT)):
        if frame.f_code.co_name in {'prepare', 'read_intake', 'read_plan', 'gate_targets', 'build', 'run_process', 'download_artifact'}:
            FORBIDDEN.append(frame.f_code.co_name)
            raise RuntimeError('Forbidden intake/proof function: ' + frame.f_code.co_name)

sys.setprofile(profile)

def check(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(path, expected):
    raw = path.read_bytes()
    check(sha(raw) == expected, 'Byte pin mismatch: ' + str(path))
    return raw

def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def snapshot(paths):
    return {p.relative_to(ROOT).as_posix(): {'bytes':p.stat().st_size, 'sha256':sha(p.read_bytes())} for p in paths}

def safe(name):
    p = PurePosixPath(name)
    check(not p.is_absolute() and '..' not in p.parts and '\\' not in name, 'Unsafe relative input path')

def printed_endpoints(text):
    stack, result = [], []
    for line in text.splitlines():
        namespace = re.fullmatch(r'\s*namespace\s+([A-Za-z0-9_.]+)\s*', line)
        section = re.fullmatch(r'\s*section(?:\s+[A-Za-z0-9_.]+)?\s*', line)
        end = re.fullmatch(r'\s*end(?:\s+[A-Za-z0-9_.]+)?\s*', line)
        printed = re.fullmatch(r'\s*#print axioms ([A-Za-z0-9_.]+)\s*', line)
        if namespace:
            stack.append(namespace.group(1))
        elif section:
            stack.append('')
        elif end:
            check(bool(stack), 'Unbalanced source namespace/section')
            stack.pop()
        elif printed:
            name = printed.group(1)
            prefix = '.'.join(x for x in stack if x)
            result.append(name if not prefix or name.startswith(prefix.split('.')[0]+'.') else prefix+'.'+name)
    return result

class UniqueSafeLoader(yaml.SafeLoader):
    pass

def unique_mapping(loader, node, deep=False):
    result = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        check(key not in result, 'Duplicate YAML key: ' + str(key))
        result[key] = loader.construct_object(value_node, deep=deep)
    return result

UniqueSafeLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, unique_mapping)

def main():
    start = time.time()
    check(ROOT not in OUT.parents, 'Review output overlaps checkout')
    check(not any(p.is_symlink() for p in ROOT.rglob('*')), 'Checkout symlink found')
    raw_control = pin(PACKET/'control_manifest.json', PIN_CONTROL)
    control = json.loads(raw_control)
    files = control['files']
    check(len(files) == len({x['path'] for x in files}) == 359, 'Required359 input set differs')
    paths = []
    for item in files:
        safe(item['path']); path = ROOT/item['path']; paths.append(path)
        raw = pin(path, item['sha256'])
        check(len(raw) == item['bytes'], 'Input size differs')
        if path.suffix == '.py': ast.parse(raw)
    workflow_path = ROOT/'.github/workflows/ffba-completion19.yml'
    extra_paths = [PACKET/'control_manifest.json', PACKET/'static_validation.json', workflow_path]
    before = snapshot(paths+extra_paths)
    controller = pin(PACKET/'completion19_runner.py', PIN_CONTROLLER)
    validator = pin(PACKET/'validate_static.py', PIN_VALIDATOR)
    workflow = pin(workflow_path, PIN_WORKFLOW)
    baseline = pin(PACKET/'baseline_completion13_runner.py', 'f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45')
    current_ast, prior_ast = ast.parse(controller), ast.parse(baseline)
    cf = {n.name:n for n in current_ast.body if isinstance(n,ast.FunctionDef)}
    pf = {n.name:n for n in prior_ast.body if isinstance(n,ast.FunctionDef)}
    check(set(cf) == set(pf), 'Controller function set differs')
    function_pins = {}
    for name in ['gate_targets','read_plan','main']:
        new = ast.get_source_segment(controller.decode(),cf[name])
        old = ast.get_source_segment(baseline.decode(),pf[name])
        check(new == old, 'Inherited exact function changed: ' + name)
        function_pins[name] = sha(new.encode())
    check(control['accepted_pairs'] == 298 and control['new_modules'] == 19 and control['new_endpoint_audits'] == 37, 'Controller scope differs')
    check(control['accepted_source_compilations'] == control['accepted_object_replays'] == control['new_queries'] == 0 and control['p196_decided'] is False, 'Control credit scope differs')
    core = json.loads(pin(INTAKE/'accepted298_core.json', 'ff6b2ba9fd6853d74550e3ce24d2c35e6552df701eb9613367d94ccce2887bd3'))
    check(len(core['pairs']) == 298 and core['whole_original_gate_passed'] is False, 'Accepted298 core semantics differ')
    intake_validation = json.loads(pin(INTAKE/'independent_validation.json','91238f955bf8157804e59f3bad1fc4df2ee3d97d415cff5092228c6064755e57'))
    intake_review = json.loads(pin(INTAKE/'independent_review.json','5403aa9844efb488039ae19bd91a6b8c06acfde49e57230747f9f09e3fcae058'))
    for n,p in intake_validation['frozen_file_pins'].items():
        raw = pin(INTAKE/n,p['sha256']);check(len(raw)==p['bytes'],'Original frozen89 changed')
    intake_files = {p.relative_to(INTAKE).as_posix() for p in INTAKE.rglob('*') if p.is_file()}
    check(intake_files == set(intake_validation['frozen_file_pins']) | {'accepted298_root_expected.json','independent_review.json','independent_validation.json','validate_independent.py'}, 'Current93 additive intake scope differs')
    check(len(intake_files)==93 and intake_review['issues']==[], 'Independent intake review differs')
    # Import only definition/constant initialization; profile and audit hooks already block all execution routes.
    spec = importlib.util.spec_from_file_location('completion19_independent_data_review', PACKET/'completion19_runner.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.prepare = module.read_plan = module.gate_targets = blocked
    module.intake_adapter.prepare = module.intake_adapter.read_intake = blocked
    review_s,review_i = module.reviews()
    manifest = json.loads(pin(SOURCE/'manifest.json',module.MANIFEST_SHA))
    registry = json.loads(pin(SOURCE/'registry.json',module.REGISTRY_SHA))
    targets = module.target_rows(manifest,registry,core['pairs'])
    check(len(targets)==19 and sum(len(x['endpoints']) for x in targets)==37,'Target19/37 mismatch')
    check(targets == module.REVIEWED_TARGET_ROWS, 'Full reviewed target rows differ')
    projection = [dict({k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},scope=r['provenance']['scope']) for r in targets]
    check(projection == review_s['source_bindings'], 'Aggregate reviewed projection differs')
    accepted = {r['module']:r for r in core['pairs']}
    names = {r['module'] for r in targets}
    check(len(accepted)==298 and len(names)==19 and names.isdisjoint(accepted),'Accepted/new overlap')
    check(manifest['scope']['accepted9_selected']==0 and manifest['scope']['new_k0_k1_research_selected']==0,'Frozen target expansion differs')
    direct = {d for r in targets for d in r['imports'] if d in accepted}
    check(len(direct)==17 and direct=={r['module'] for r in manifest['accepted_direct_dependencies']},'Direct accepted boundary differs')
    for r in manifest['accepted_direct_dependencies']:
        check(r=={k:accepted[r['module']][k] for k in ['module','source_sha256','object_sha256','imports']},'Direct accepted tuple differs')
    parser = module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,'completion19_independent_source_parser')
    available = set(accepted)
    for row in targets:
        raw = pin(SOURCE/row['source_path'],row['source_sha256'])
        check(len(raw)==row['source_utf8_bytes'],'Selected source size differs')
        check(row['module'] not in available and all(not d.startswith('P196.') or d in available for d in row['imports']),'Selected target topology differs')
        module.validate_imports(parser,raw,row['imports'],new=True)
        printed = printed_endpoints(raw.decode())
        check(len(printed)==len(row['endpoints']) and set(printed)==set(row['endpoints']),'Selected source endpoint prints differ: '+row['module'])
        available.add(row['module'])
    roots = names-{d for r in targets for d in r['imports'] if d in names}
    check(roots==set(registry['Completion19']['roots']) and len(roots)==7,'Minimal registry roots differ')
    check([x['path'] for x in manifest['independent_reviews']]==manifest['review_files'],'Review inventory differs')
    for r in manifest['independent_reviews']:
        raw=pin(SOURCE/r['path'],r['sha256']);check(len(raw)==r['utf8_bytes'],'Adopted review byte count differs')
    check(all((SOURCE/n).is_file() for n in manifest['lineage_files']),'Historical lineage input missing')
    binding=json.loads(pin(PACKET/'source_tree_binding.json',module.SOURCE_TREE_BINDING_SHA))
    check(binding['source_commit']=='432eafcde234d2d123a4999a777f04ae31ede37e' and binding['actual_tree']=='8483d6c7e5175af951be394a0fef687ac3caba24','Source commit/tree mismatch')
    source_bound=set()
    for r in binding['actual_tree_file_readbacks']:
        safe(r['path']);raw=pin(ROOT/r['path'],r['source_sha256'])
        check(len(raw)==r['utf8_bytes'] and git_blob(raw)==r['git_blob_sha'] and r['exact'] is True,'Source259 Git binding differs')
        source_bound.add(r['path'])
    check(len(source_bound)==259 and sum(r['utf8_bytes'] for r in binding['actual_tree_file_readbacks'])==2182655,'Source259 size/completeness differs')
    check(source_bound=={p.relative_to(ROOT).as_posix() for p in SOURCE.rglob('*') if p.is_file()},'Actual source directory has missing/extra files')
    # Independently fetched current Git tree, including inherited input directories.
    remote=json.loads((OUT/'actual_tree_readbacks.json').read_bytes())
    check(remote['commit']['sha']=='4bbd797a427a0ac2dc40394cbb58904aeeec908e' and remote['commit']['tree']['sha']=='52b6116861bbbf3bf08572aa0635b1786a551bf1','Current candidate identity differs')
    check([p['sha'] for p in remote['commit']['parents']]==['650f835aa2a60389bba9ff80204c0468e7fd3c55'],'Current candidate parent differs')
    chain=[('root_tree','research','research_tree'),('research_tree','checkpoints','checkpoints_tree'),('checkpoints_tree','ffba-left-tail-verified52','checkpoint_tree')]
    check(remote['root_tree']['sha']==remote['commit']['tree']['sha'],'Candidate root tree differs')
    for parent,child,target in chain:
        item=next(r for r in remote[parent]['tree'] if r['path']==child)
        check(item['type']=='tree' and item['sha']==remote[target]['sha'],'Candidate ancestor tree differs')
    remote_files={}
    for directory,tree in remote['subtrees'].items():
        child=next(r for r in remote['checkpoint_tree']['tree'] if r['path']==directory)
        check(child['sha']==tree['sha'] and tree['truncated'] is False,'Candidate subtree incomplete')
        for row in tree['tree']:
            if row['type']=='blob':remote_files[str(PREFIX/directory/row['path'])]=row
    github_entry=next(r for r in remote['root_tree']['tree'] if r['path']=='.github')
    check(github_entry['sha']==remote['github_tree']['sha'] and remote['github_tree']['truncated'] is False,'Candidate workflow tree differs')
    for row in remote['github_tree']['tree']:
        if row['type']=='blob':remote_files['.github/'+row['path']]=row
    for path in paths+extra_paths:
        relative=path.relative_to(ROOT).as_posix();r=remote_files[relative];raw=path.read_bytes()
        check(r['mode']=='100644' and r['size']==len(raw) and r['sha']==git_blob(raw),'Actual candidate blob mismatch: '+relative)
    for name,rawtext in remote['supplemental_contents'].items():
        row=remote_files[str(PREFIX/'completion19-hosted-20261224'/name)];raw=rawtext.encode()
        check(row['size']==len(raw) and row['sha']==git_blob(raw),'Supplemental local-context blob mismatch')
    context=json.loads(remote['supplemental_contents']['root_native_execution_context.json'])
    check(context['execution_location']=='NATIVE_LOCAL_CONTAINER_NOT_GITHUB_ACTIONS' and context['status']=='PASS_LOCAL_DATA_ONLY_VALIDATION','Original validation execution context differs')
    check(context['raw_result_sha256']==sha(remote['supplemental_contents']['root_native_data_validation.json'].encode()),'Original local result/context binding differs')
    # Parse the full YAML, rejecting duplicate mappings; no workflow action is run.
    document=yaml.load(workflow.decode(),Loader=UniqueSafeLoader)
    check(document['on']=={'push':{'branches':['research/ffba-completion19-20261224']}},'Workflow activation scope differs')
    check(document['permissions']=={'contents':'read','actions':'read'},'Workflow permissions differ')
    check(document['concurrency']=={'group':'ffba-completion19','cancel-in-progress':False},'Workflow concurrency differs')
    check(set(document['jobs'])=={'reuse-and-check'},'Unexpected workflow job')
    job=document['jobs']['reuse-and-check'];steps=job['steps']
    check(job['timeout-minutes']==360 and job['runs-on']=='ubuntu-latest','Workflow aggregate budget differs')
    check(all(job['env'][k]=='1' for k in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE']),'Workflow parallelism differs')
    check(job['env']['P196_PACKET']==str(PREFIX/'completion19-hosted-20261224') and job['env']['P196_SOURCE']==str(PREFIX/'completion19-source-20261224') and job['env']['P196_INTAKE']==str(PREFIX/'accepted298-intake-controls-20261224'),'Workflow packet paths differ')
    check(steps[0]['uses']=='actions/checkout@v4' and steps[0]['with']['persist-credentials'] is False,'Checkout configuration differs')
    sparse=steps[0]['with']['sparse-checkout'].splitlines()
    check(all(any(p['path']==s or p['path'].startswith(s+'/') for s in sparse) for p in files),'Sparse checkout misses required inputs')
    check(len(steps)==10 and all('continue-on-error' not in step for step in steps),'Workflow step/failure policy differs')
    check('all actual checkout inputs' in steps[1]['name'] and 'interfaces before intake' in steps[2]['name'] and 'Download' in steps[3]['name'],'Blocking preflight order differs')
    check(steps[2]['timeout-minutes']==5 and 'set -euo pipefail' in steps[2]['run'] and 'validate_static.py' in steps[2]['run'],'Blocking validator wiring differs')
    check('17803468634' in steps[3]['run'] and '144396058' in steps[3]['run'] and 'f5266eae256406593fdaf107b5b76bb9788ac30ecb001cc2166d43eddf63b84c' in steps[3]['run'],'Single original artifact pin differs')
    check('904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb' in steps[3]['run'],'Pinned downloader differs')
    check('leanprover/lean4:v4.19.0' in steps[4]['run'],'Toolchain version differs')
    check(steps[5]['timeout-minutes']==20 and 'e11f65c651edd58d68ba260015d2bfde5102cd7f' in steps[5]['run'] and 'ulimit -v 8388608' in steps[5]['run'] and 'ulimit -t 1200' in steps[5]['run'],'Checker provisioning scope/limits differ')
    check('lake build Lean4Checker lean4checker' in steps[5]['run'] and sum('lake build' in s.get('run','') for s in steps)==1,'Unexpected workflow build command')
    check('"prepare"' in steps[6]['run'] and '"targets"' in steps[7]['run'] and steps[7]['timeout-minutes']==330,'Preparation/target wiring differs')
    check([i for i,s in enumerate(steps) if s.get('if')=='always()']==[8,9],'Always evidence preservation differs')
    check('BEGIN_FULL_RECEIPT ' in steps[8]['run'] and 'FAILED_AND_BLOCKED_NOT_ACCEPTED' in steps[8]['run'] and 'static_review_validation.json' in steps[8]['run'],'Full original/new receipt preservation differs')
    check(steps[9]['uses']=='actions/upload-artifact@v4' and steps[9]['with']['if-no-files-found']=='error' and steps[9]['with']['retention-days']==90,'Artifact preservation differs')
    blocks=[]
    for step in steps:
        text=step.get('run','')
        for m in re.finditer(r"(?m)^([ ]*)python3 - <<'PY'\n",text):
            end=text.find('\n'+m.group(1)+'PY',m.end());check(end>=0,'Unclosed workflow Python heredoc')
            body=textwrap.dedent(text[m.end():end]);ast.parse(body);blocks.append(body)
    check(len(blocks)==5 and PIN_CONTROL in blocks[0],'Workflow Python/control pins differ')
    check(module.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200},'Per-process proof limits differ')
    plan=module.plan_binding(Path('/tmp/independent-plan-data-not-created'))
    check(plan['accepted_source_compilations']==plan['accepted_object_replays']==0 and plan['accepted_to_restore']==[],'Planned accepted proof execution differs')
    check(plan['new_modules']==19 and plan['new_endpoints']==37 and plan['core298_sha256']==module.intake_adapter.CORE298_SHA,'Plan scope differs')
    after=snapshot(paths+extra_paths);check(after==before,'Checkout inputs changed during independent review')
    check(not FORBIDDEN,'Forbidden action attempted')
    check(not any(ROOT.rglob('*.olean')),'Review created proof objects')
    result={
      'schema':'p196-completion19-independent-local-data-validation/v1',
      'status':'PASS_LOCAL_DATA_AST_YAML_INTERFACE_AND_ACTUAL_TREE_BINDINGS',
      'execution_location':'NATIVE_LOCAL_CONTAINER_NOT_GITHUB_ACTIONS',
      'reviewer':'left_cap_formalization','candidate_commit':remote['commit']['sha'],'candidate_tree':remote['commit']['tree']['sha'],
      'controller_sha256':PIN_CONTROLLER,'control_manifest_sha256':PIN_CONTROL,'workflow_sha256':PIN_WORKFLOW,'hosted_validator_sha256':PIN_VALIDATOR,
      'validator_sha256':sha(Path(__file__).read_bytes()),'actual_tree_readbacks_sha256':sha((OUT/'actual_tree_readbacks.json').read_bytes()),
      'required_inputs':359,'required_input_bytes':sum(x['bytes'] for x in files),'actual_candidate_required_blob_bindings':359,
      'source_files':259,'source_utf8_bytes':2182655,'intake_files':93,'original89_intake_files_unchanged':True,
      'accepted_pairs':298,'new_modules':19,'new_endpoint_audits':37,'accepted_direct_dependencies':17,'registry_roots':7,
      'new_source_bytes':sum(r['source_utf8_bytes'] for r in targets),'adopted_review_files':len(manifest['independent_reviews']),'retained_lineage_files':len(manifest['lineage_files']),
      'full_reviewed_target_rows_match':True,'reviewed_projection_matches':True,'actual_source_imports_match':True,
      'exact_inherited_function_text_sha256':function_pins,'yaml_parser':'PyYAML '+yaml.__version__,'yaml_duplicate_keys_rejected':True,'workflow_python_asts':len(blocks),
      'blocking_hosted_preflight_before_download_and_intake':True,'root_prior_validation_context_checked_as_local':True,
      'proof_limits':module.LIMITS,'workflow_job_minutes':360,'workflow_target_step_minutes':330,
      'subprocess_calls':0,'prepare_calls':0,'read_intake_calls':0,'read_plan_calls':0,'gate_targets_calls':0,'compiler_calls':0,'checker_calls':0,'queries':0,'artifact_downloads':0,
      'new_objects':0,'forbidden_attempts':FORBIDDEN,'new_mathematical_credit':False,'p196_decided':False,'inputs_unchanged':True,
      'hosted_validation':'STILL_REQUIRED_BEFORE_INTAKE','elapsed_seconds':round(time.time()-start,6),
      'input_pins':before,
      'target_bindings':[{k:r[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']} for r in targets]
    }
    sys.setprofile(None)
    (OUT/'validation.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','required_inputs','source_files','intake_files','new_modules','new_endpoint_audits','elapsed_seconds']}))

if __name__=='__main__':
    main()
