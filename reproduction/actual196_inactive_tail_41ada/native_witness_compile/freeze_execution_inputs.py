#!/usr/bin/env python3
"""Read exact accepted inputs and freeze one new-module execution inventory."""
from pathlib import Path
import hashlib, json, re
ROOT = Path('/workspace/scratch/41adaf5a294f')
HERE = ROOT / 'inactive_tail_canonicalization/native_witness'
BASE = ROOT / 'anchored_successor_normalization/native/lean'
TARGET = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailNativeWitness'
PRIOR = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTail'
SOURCE_SHA = '81f02daeb67a60b0b6ebfd91dc27a136b2d0cce4cf8c6751574a54e2db996db4'
REPORT_SHA = 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'
def digest(data): return hashlib.sha256(data).hexdigest()
def checked(path, expected):
    data = path.read_bytes()
    if digest(data) != expected: raise RuntimeError('identity mismatch: ' + str(path))
    return data
def enc(obj): return (json.dumps(obj, indent=2) + '\n').encode()
def write_fresh(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data: raise RuntimeError('refuse overwrite: ' + str(path))
    else: path.write_bytes(data)
def main():
    accepted_raw = checked(ROOT/'inactive_tail_canonicalization/verification.json', REPORT_SHA)
    accepted = json.loads(accepted_raw)
    expected = {'status':'PASS','module_count':1,'fresh_kernel_replays':1,'fresh_endpoint_audits':14,'incomplete_modules':0,'accepted_dependency_compiles':0,'accepted_dependency_replays':0,'source_recompiles_during_official_gate':0}
    for key, value in expected.items():
        if type(accepted.get(key)) is not type(value) or accepted[key] != value: raise RuntimeError('actual prior acceptance scope: ' + key)
    if len(accepted['modules']) != 1: raise RuntimeError('prior module count')
    prior = accepted['modules'][0]
    expected = {'module':PRIOR,'source_sha256':'d28fa13e51b0ff56b4cf61d80738b2127c4ac2ac69636e8b6c0eec98357d3eb8','object_sha256':'0ada9f4b283c06bd0e7a469463487b87177139985141590ee27931af49281e21','object_bytes':364584,'compile_receipt_sha256':'c1dfdf8ceac400f35a6997131e76463b677de4ed535d1ab5dae6c023a5bd6cae','official_receipt_sha256':'63b22b8d70c5f5263fadb6a676d9f35206c534ec936d943925125c6511f4d6de','invocation_receipt_sha256':'3f13f5c3733e21366e58aad391d7b7da552f6716c7b29687c7ba98200ecaaa83'}
    for key, value in expected.items():
        if prior.get(key) != value: raise RuntimeError('prior accepted identity: ' + key)
    if len(prior['endpoints']) != 14 or len(set(prior['endpoints'])) != 14: raise RuntimeError('prior endpoint scope')
    restoration_raw = checked(HERE/'import_recovery/accepted_imports_restoration.json', '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b')
    restoration = json.loads(restoration_raw)
    if restoration['status'] != 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' or restoration['module_count'] != 15 or not restoration['prior_protected_inputs_unchanged']: raise RuntimeError('restoration scope')
    prospective = json.loads(checked(HERE/'prospective_import_inventory.json', '7261ca9a91d40b381f2fb8bd7e5402ae91681603d94bcab023e76e7b20763fad'))
    source_raw = checked(HERE/'lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTailNativeWitness.lean', SOURCE_SHA)
    review_raw = checked(HERE/'independent_source_review.json', '633511dc1872c8f53c7e427cd8ddbe3eb86227642ba0fa351327e690ab8144e8')
    imports = {row['module']: row for row in prospective['modules']}
    protected, inventory = {}, []
    for module, row in imports.items():
        stem = BASE.joinpath(*module.split('.')); src, obj = stem.with_suffix('.lean'), stem.with_suffix('.olean')
        raw_src, raw_obj = checked(src, row['source_sha256']), checked(obj, row['object_sha256'])
        if len(raw_obj) != row['object_bytes'] or raw_obj[:5] != b'olean': raise RuntimeError('accepted object format: ' + module)
        actual_imports = re.findall(r'^import\s+(\S+)', raw_src.decode(), re.M)
        if [m for m in actual_imports if m.startswith('P196.')] != [m for m in row['imports'] if m.startswith('P196.')]: raise RuntimeError('import source graph: ' + module)
        if any(not (m == 'Init' or m.startswith(('P196.', 'Init.', 'Std', 'Lean'))) for m in actual_imports): raise RuntimeError('unexpected non-SDK import: ' + module)
        protected[str(src)] = row['source_sha256']; protected[str(obj)] = row['object_sha256']
        inventory.append({'module':module,'imports':actual_imports,'source_path':str(src),'source_sha256':row['source_sha256'],'source_bytes':len(raw_src),'object_path':str(obj),'object_sha256':row['object_sha256'],'object_bytes':len(raw_obj),'provenance':row['provenance']})
    if len(inventory) != 66: raise RuntimeError('exact dependency count')
    done = set()
    def visit(module):
        if not module.startswith('P196.') or module in done: return
        if module not in imports: raise RuntimeError('missing logical import: ' + module)
        done.add(module)
        for dep in imports[module]['imports']: visit(dep)
    for dep in re.findall(r'^import\s+(\S+)', source_raw.decode(), re.M): visit(dep)
    if done != set(imports): raise RuntimeError('closure includes a missing or unrelated module')
    for module, pins in accepted['accepted_module_pins'].items():
        if module not in imports or imports[module]['source_sha256'] != pins['source'] or imports[module]['object_sha256'] != pins['object']: raise RuntimeError('accepted prior import pin: ' + module)
    prior_gate = ROOT/'inactive_tail_canonicalization/official_gate'
    official = checked(prior_gate/'transport_kernel_verification/InactiveTail/attempt_0001/receipt.json', prior['official_receipt_sha256'])
    invocation = checked(prior_gate/'invocations/InactiveTail.json', prior['invocation_receipt_sha256'])
    evidence = {'accepted_inactive_tail_verification.json':accepted_raw,'accepted_inactive_tail_official_receipt.json':official,'accepted_inactive_tail_invocation.json':invocation,'import_restoration.json':restoration_raw,'independent_source_review.json':review_raw}
    for name, data in evidence.items():
        p=HERE/'harness/evidence'/name; write_fresh(p,data); protected[str(p)]=digest(data)
    inputs = {'schema':'p196-inactive-native-first-compile-inputs-v1','status':'FROZEN_ACCEPTED_IMPORTS_ONLY','module':TARGET,'source_sha256':SOURCE_SHA,'dependency_count':66,'complete_closure_count':67,'accepted_inactive_tail_report_sha256':REPORT_SHA,'restoration_sha256':digest(restoration_raw),'protected_files':[{'path':p,'sha256':h} for p,h in sorted(protected.items())],'old_import_compiles':0,'old_import_replays':0}
    inv = {'schema':'p196-inactive-native-frozen-import-inventory-v1','status':'EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS','new_module':TARGET,'dependency_count':66,'complete_closure_count':67,'modules':inventory,'accepted_inactive_tail_report_sha256':REPORT_SHA,'restoration_sha256':digest(restoration_raw),'old_compiles':0,'old_replays':0}
    write_fresh(HERE/'harness/execution_inputs.json',enc(inputs)); write_fresh(HERE/'harness/import_inventory.json',enc(inv))
    print(json.dumps({'status':'FROZEN_ACCEPTED_INPUTS','inputs_sha256':digest(enc(inputs)),'inventory_sha256':digest(enc(inv)),'protected_input_rows':len(protected),'new_compile_calls':0}))
if __name__ == '__main__': main()
