from pathlib import Path
import hashlib, json, re, shutil, zipfile

work = Path('/workspace/scratch/28b42a0e9b1e/work')
root = work / 'lean'
pkg = work / 'nine_run_checkpoint'
pkg.mkdir(exist_ok=True)
modules = ['NineBoundary', 'NineFlankScalar', 'NineRuns', 'NineRunProfile']

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def put(p, rel):
    dst = pkg / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(p, dst)

records = []
compile_paths = {
    'NineBoundary': work / 'nine_boundary/compile01.json',
    'NineFlankScalar': work / 'nine_flank_scalar/compile02.json',
    'NineRuns': work / 'verification/NineRuns/compile01.json',
    'NineRunProfile': work / 'verification/NineRunProfile/compile01.json',
}
for m in modules:
    src = root / 'P196/Direct196History100' / (m + '.lean')
    obj = src.with_suffix('.olean')
    put(src, Path('sources/P196/Direct196History100') / (m + '.lean.txt'))
    cr = compile_paths[m]
    rr = work / 'verification' / m / 'replay01.json'
    c, r = json.loads(cr.read_text()), json.loads(rr.read_text())
    assert c.get('exit_code', c.get('returncode')) == 0, m
    assert r['exit_code'] == 0, m
    assert r['source_sha256_after'] == sha(src), m
    assert r['object_sha256_before'] == r['object_sha256_after'] == sha(obj), m
    assert c['source_sha256'] == sha(src), m
    assert c.get('object_sha256_after', c.get('object_sha256')) == sha(obj), m
    records.append({
        'module': 'P196.Direct196History100.' + m,
        'status': 'compile_and_official_same_object_replay_passed_imported_audit_pending',
        'source': 'sources/P196/Direct196History100/' + m + '.lean.txt',
        'source_sha256': sha(src),
        'object_member': 'P196/Direct196History100/' + m + '.olean',
        'object_sha256': sha(obj),
        'compile_receipt': 'evidence/' + str(cr.relative_to(work)),
        'replay_receipt': 'evidence/' + str(rr.relative_to(work)),
        'endpoints': ['Direct196History100.' + n for n in re.findall(r'^#print axioms (\w+)', src.read_text(), re.M)],
    })
    for p in (work / 'verification' / m).rglob('*'):
        if p.is_file():
            put(p, Path('evidence') / p.relative_to(work))

for name in ['nine_boundary', 'nine_flank_scalar', 'nine_run_review']:
    for p in (work / name).rglob('*'):
        if p.is_file():
            put(p, Path('evidence') / p.relative_to(work))

for name in ['nine_runs_dependency_reuse.json', 'runtime_recovery.json', 'run_gate_recovered.py',
             'nine_run_endpoints.json', 'nine_run_audit_runner.py', 'package_nine_run_checkpoint.py']:
    put(work / name, name)
put(root / 'NineRunAudit.lean', 'pending/NineRunAudit.lean.txt')
put(root / 'P196/Direct196History100/NineRunExact.lean',
    'pending/P196/Direct196History100/NineRunExact.lean.txt')
put(work / 'verification/NineRunExact/source_review01.json', 'pending/NineRunExact_source_review01.json')
put(root / 'P196/Foundations/IncomingCarry.lean', 'dependencies/IncomingCarry.lean.txt')
put(root / 'P196/Foundations/IncomingCarry.trace', 'dependencies/IncomingCarry.trace')

with zipfile.ZipFile(pkg / 'exact_objects.zip', 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for m in modules:
        z.write(root / 'P196/Direct196History100' / (m + '.olean'), 'P196/Direct196History100/' + m + '.olean')
    z.write(root / 'P196/Foundations/IncomingCarry.olean', 'P196/Foundations/IncomingCarry.olean')

readme = '''# Original100: coherent nine runs

P196 remains unresolved. Four new Lean4.19.0 modules,21 endpoints, have successful actual compilation 和 official replay of the SAME objects. The final imported endpoint/type/axiom audit is pending in the shared native queue. Do not promote this checkpoint to full acceptance or canonical active registration before that audit. Exact commands, flags, source/object identities 和 raw logs are preserved. No blanket warningAsError claim is made; each receipt states its actual flags.

## Mathematical scope

For the SAME symmetric bounded original coefficient word q, consider an internal maximal run q[a,b)=9 with nonnine flanks u=q(a-1),v=q(b). The actual original carries through the run equal u/10 from the left 和 v/10 from the right. No independently selected inlet witnesses occur.

For a complete canonical100 history whose third output is palindromic, the boundary guards force the following111 ordered nonnine flank pairs:

* u,v are both in0..5; or
* one flank is in0..4 和 the other in10..14; or
* both are in{10,11,12,13,18}.

A run of length at least2 cannot use the first low-low alternative. The exact remaining scalar set has75 ordered pairs. These counts describe the proved scalar projections; they do not assert that every pair is realizable in a full canonical100 word or occurs on the196 orbit.

`NineRuns.canonical_hundred_nine_run_obstruction` is represented by namespace endpoint `Direct196History100.canonical_hundred_nine_run_obstruction`: a run of at least two original nines with both flanks at most8 rules out the third palindrome under the SAME canonical100 clock. `canonical_hundred_nine_run_flanks` 和 `actual196_hundred_nine_run_flanks` retain all original carry/width hypotheses.

## Continuing mathematical work

The full source proof attempt `pending/P196/Direct196History100/NineRunExact.lean.txt` strengthens this to an iff for the local first-successor interval[a,b] lying in LowSource. It has four proof bodies and no placeholders, but has NOT yet been compiled or replayed. Its source review record is pending/NineRunExact_source_review01.json. The local iff does not assert a complete100 history or palindrome sufficiency.

## Dependencies 和 recovery

The accepted seven-module original100 checkpoint is the ancestor72c881ce6e319ea9cdf8c485c433d4411eca1584 under research/checkpoints/serotine33-original100. Its mathematical source/object/log bytes remain unchanged. The accepted IncomingCarry dependency is reused by exact source/object hashes and the historical full acceptance report at92af573a93dc23479019fd189ca711318fb086a1. Its recovered container was only an unselected cache; that container is NOT the acceptance evidence. See nine_runs_dependency_reuse.json.

The host reconnect removed the temporary compiler location before two new invocations could start Lean. runtime_recovery.json records those infrastructure preflight failures. The existing workspace compiler92c3d35b and checker4265f596 were reused; no extraction, accepted dependency rebuild, or accepted dependency replay occurred. Old gate receipts retain their genuine original paths. exact_objects.zip contains the four new objects plus the exact accepted IncomingCarry object.

This immutable checkpoint changes no main ref, creates no branch, 和 activates no source registry. Repository-wide maintenance/verification remains separate. No196 all-time exclusion, First228 witness, or P196 verdict is claimed.
'''
(pkg / 'README.md').write_text(readme)
assert sum(len(r['endpoints']) for r in records) == 21
manifest = {
    'schema': 'p196-serotine33-nine-run-local-checkpoint-v1',
    'status': 'four_new_modules_compile_replay_passed_imported_audit_pending',
    'p196': 'unresolved',
    'parent_checkpoint': '72c881ce6e319ea9cdf8c485c433d4411eca1584',
    'toolchain': 'leanprover/lean4:v4.19.0',
    'module_count': 4,
    'endpoint_count': 21,
    'canonical_active_integration': 'pending',
    'modules': records,
    'pending_modules': [{'module': 'P196.Direct196History100.NineRunExact', 'status': 'uncompiled_source',
                         'source': 'pending/P196/Direct196History100/NineRunExact.lean.txt',
                         'source_sha256': sha(root / 'P196/Direct196History100/NineRunExact.lean')}],
    'files': {str(p.relative_to(pkg)): {'sha256': sha(p), 'bytes': p.stat().st_size}
              for p in sorted(pkg.rglob('*')) if p.is_file() and p.name != 'manifest.json'},
}
(pkg / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'files': len(manifest['files']) + 1,
                  'bytes': sum(p.stat().st_size for p in pkg.rglob('*') if p.is_file()),
                  'object_archive_bytes': (pkg / 'exact_objects.zip').stat().st_size,
                  'object_archive_sha256': sha(pkg / 'exact_objects.zip')}, indent=2))
