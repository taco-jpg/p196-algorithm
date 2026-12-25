"""Run the exact reviewed blocking metadata validator once, without proof inputs."""
from pathlib import Path
import ast, hashlib, json, shutil, subprocess, sys
from datetime import datetime, timezone

BASE = Path('/workspace/scratch/ffba608bf883')
HERE = Path(__file__).resolve().parent
FINAL = BASE/'provenance/completion36_assembly/controller/final'
CHECKOUT = HERE/'review_only_checkout'
PREFIX = Path('research/checkpoints/ffba-left-tail-verified52')
PACKET = PREFIX/'completion36-hosted-20261224'
SOURCE = PREFIX/'completion36-source-20261224'
INTAKE = PREFIX/'accepted501-intake-controls-20261224'
DOWNLOADER = PREFIX/'accepted222-artifact-inventory-preparation-20261224/inventory.py'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write(name, value):
    (HERE/name).write_text(json.dumps(value, indent=2, sort_keys=True)+'\n')

assert not CHECKOUT.exists()
assert not (HERE/'local_static_execution.json').exists()
manifest = (FINAL/'control_manifest.json').read_bytes()
workflow = (FINAL/'workflow.yml.txt').read_bytes()
assert sha(manifest) == '0a8e2c4b75700adfe5f1568051393e47d1d9f847908099ae0951d655e6c965ef'
assert sha(workflow) == '52ddc32faaec93905047b16ba0f209d536fa6e08be9307028313ea9fb2802b9e'
rows = json.loads(manifest)['files']
assert len(rows) == len({r['path'] for r in rows}) == 1966

class EraseConstants(ast.NodeTransformer):
    def visit_Constant(self, node):
        return ast.copy_location(ast.Constant(value=None), node)

changes = {}
for name in ('completion36_runner.py', 'validate_static.py'):
    old = (FINAL.parent/name).read_text()
    new = (FINAL/name).read_text()
    changes[name] = {
        'old_sha256': sha(old.encode()), 'new_sha256': sha(new.encode()),
        'whole_module_structure_equal_after_constant_erasure':
            ast.dump(EraseConstants().visit(ast.parse(old)), include_attributes=False) ==
            ast.dump(EraseConstants().visit(ast.parse(new)), include_attributes=False),
    }
    assert changes[name]['whole_module_structure_equal_after_constant_erasure']
write('whole_module_structure.json', changes)
write('local_static_intent.json', {
    'schema':'p196-completion36-root-local-static-intent/v1',
    'execution_context':'LOCAL_PYTHON_SOURCE_CONTROL_STATIC_ONLY',
    'unchanged_validator_sha256':sha((FINAL/'validate_static.py').read_bytes()),
    'controller_commit':'3508b1fc44a709c2e4de2b4eb13e05906c4260e2',
    'source_commit':'7c61adde354870df2fa8e51a4b95f0d8fb5fc748',
    'intake_commit':'cabcae1a481ac31387b957c66f718aa6b26928e5',
    'control_manifest_sha256':sha(manifest),'workflow_sha256':sha(workflow),
    'validator_processes_authorized':1,
    'subprocesses_inside_validator':'BLOCKED_BY_UNCHANGED_VALIDATOR',
    'archive_inputs':[],'accepted_object_inputs':[],
    'prepare_calls_authorized':0,'read_intake_calls_authorized':0,'proof_calls_authorized':0,
    'note':'The unmodified validator has a hardcoded HOSTED execution label. Its first local report is preserved unchanged; this outer record supplies the actual local execution context.'
})

CHECKOUT.mkdir()
partition = {'source':0,'intake':0,'controls':0,'downloader':0}
for row in rows:
    rel = Path(row['path'])
    assert not rel.is_absolute() and '..' not in rel.parts
    if rel.is_relative_to(SOURCE):
        origin = BASE/'provenance/completion36_assembly/frozen'/rel.relative_to(SOURCE)
        partition['source'] += 1
    elif rel.is_relative_to(INTAKE):
        origin = BASE/'p196-runtime/accepted501-preparation/frozen'/rel.relative_to(INTAKE)
        partition['intake'] += 1
    elif rel.is_relative_to(PACKET):
        origin = FINAL/rel.relative_to(PACKET)
        partition['controls'] += 1
    else:
        assert rel == DOWNLOADER
        origin = BASE/'p196-runtime/root35/controller35_static_checkout'/rel
        partition['downloader'] += 1
    raw = origin.read_bytes()
    assert sha(raw) == row['sha256'] and len(raw) == row['bytes'], str(rel)
    target = CHECKOUT/rel
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(origin, target)
assert partition == {'source':952,'intake':1004,'controls':9,'downloader':1}
(CHECKOUT/PACKET/'control_manifest.json').write_bytes(manifest)
workflow_target = CHECKOUT/'.github/workflows/ffba-completion36.yml'
workflow_target.parent.mkdir(parents=True, exist_ok=True)
workflow_target.write_bytes(workflow)
write('local_static_input_materialization.json', {'partition':partition,'total_pinned_inputs':1966,
    'additional_exact_files':['control_manifest.json','.github/workflows/ffba-completion36.yml'],
    'all_native_bytes_exact':True,'archive_and_object_files':0})

output = HERE/'local_static_report.json'
log = HERE/'local_static_stdout.log'
started = datetime.now(timezone.utc).isoformat()
with log.open('wb') as handle:
    completed = subprocess.run([sys.executable,str(CHECKOUT/PACKET/'validate_static.py'),
        '--checkout',str(CHECKOUT),'--output',str(output)],
        cwd=CHECKOUT,stdout=handle,stderr=subprocess.STDOUT,timeout=300)
report = json.loads(output.read_bytes()) if output.exists() else None
receipt = {'schema':'p196-completion36-root-local-static-execution/v1',
    'execution_context':'LOCAL_PYTHON_SOURCE_CONTROL_STATIC_ONLY',
    'started_utc':started,'completed_utc':datetime.now(timezone.utc).isoformat(),
    'validator_processes':1,'return_code':completed.returncode,
    'report_sha256':sha(output.read_bytes()) if output.exists() else None,
    'log_sha256':sha(log.read_bytes()),'reported_status':report.get('status') if report else None,
    'program_execution_label_preserved':report.get('execution_kind') if report else None,
    'source_control_imports_executed':True,
    'full_intake_calls':0,'prepare_calls':0,'read_intake_calls':0,
    'archive_reads':0,'accepted_object_reads':0,'compiler_calls':0,'checker_calls':0,
    'accepted_proof_replays':0,'ref_actions':0}
write('local_static_execution.json',receipt)
print(json.dumps(receipt,indent=2))
if completed.returncode:
    print(log.read_text()[-6000:])
sys.exit(completed.returncode)
