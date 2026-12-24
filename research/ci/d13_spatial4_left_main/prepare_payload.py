#!/usr/bin/env python3
"""Package existing verified imports and two new exact sources; never invoke Lean."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
S = ROOT.parent
PACKAGE = ROOT/'package/research/ci/d13_spatial4_left_main'
TARGETS = {
    'P196.SpatialFourRigidity.LeftMain': {
        'path': S/'rigidity_left_only/left_main_gate/lean/P196/SpatialFourRigidity/LeftMain.lean',
        'sha256': '86f9f900abeff38628c8cdc37efe1f9db446ebec370270d6dbb8a4f043887398',
        'endpoints': ['SpatialFourRigidity.LeftOnly.no_left_cap']},
    'P196.SpatialFourRigidity.PeriodFree.Fields': {
        'path': S/'rigidity_period_free/fields01/lean/P196/SpatialFourRigidity/PeriodFree/Fields.lean',
        'sha256': '6fb60195c69948e456badd9bfccea137f2ed391caa892888e7471d5a4612c3f2',
        'endpoints': ['SpatialFourRigidity.PeriodFree.Fields.column',
                      'SpatialFourRigidity.PeriodFree.Fields.Laws',
                      'SpatialFourRigidity.PeriodFree.Fields.Laws.transition']}}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path, digest):
    assert sha(path) == digest, ('Input mismatch', str(path))
    return json.loads(Path(path).read_text())

def imports(path):
    return re.findall(r'^import\s+([A-Za-z0-9_.]+)', Path(path).read_text(), re.M)

def main():
    PACKAGE.mkdir(parents=True, exist_ok=True)
    payload = PACKAGE/'payload.zip'
    assert not payload.exists(), 'Do not replace an already frozen payload implicitly'
    files, origins, modules, evidence = {}, {}, {}, []
    def add(member, path, expected=None):
        path = Path(path)
        digest = sha(path)
        if expected is not None:
            assert digest == expected, ('Input changed', str(path))
        binding = {'sha256': digest, 'bytes': path.stat().st_size}
        if member in files:
            assert files[member] == binding, ('Conflicting payload member', member)
        else:
            files[member] = binding
            origins[member] = str(path)
        return member
    def evidence_file(path, expected=None):
        digest = sha(path)
        member = add('evidence/'+digest+'_'+Path(path).name, path, expected)
        row = {'member': member, 'sha256': digest}
        if row not in evidence:
            evidence.append(row)
        return member
    dp = S/'rigidity_physical_core_gate/VERIFIED_DEPENDENCIES.json'
    d = read(dp, 'ddff48b797ba3371053adc40633e1a395824a99a131ba82237956993d50938cc')
    assert d['status'] == 'ALL_111_SOURCE_OBJECT_DEPENDENCIES_VERIFIED'
    assert len(d['modules']) == 111
    evidence_file(dp)
    for name, b in d['modules'].items():
        rel = Path(*name.split('.'))
        parsed = imports(b['source']['path'])
        assert parsed == b['imports'], ('Import declaration mismatch', name, parsed, b['imports'])
        modules[name] = {
            'source': add('sources/'+rel.with_suffix('.lean').as_posix(), b['source']['path'], b['source']['sha256']),
            'source_sha256': b['source']['sha256'],
            'object': add('lib/'+rel.with_suffix('.olean').as_posix(), b['staged_object']['path'], b['object']['sha256']),
            'object_sha256': b['object']['sha256'], 'imports': parsed,
            'status': 'EXISTING_VERIFIED_EXACT_PAIR_REUSED', 'new_compilation': False,
            'provenance_manifest': files['evidence/'+sha(dp)+'_'+dp.name]['sha256']}
    leaves = [
        ('rigidity_physical_core_gate/attempt01/VERIFIED.json',
         'b1d6eca7ef85483e4ce5ae3a320c9ac94db3e9aa0581a94f634b707006247530'),
        ('rigidity_geometry_assist/repair03/VERIFIED.json',
         '7a6cc6b4de5baf108395640ff3516a00ca391825e5ea8a64d2e89e28b04a2dae'),
        ('rigidity_cone_core/repair02/VERIFIED.json',
         '5999f3b91e5255c521b259293fb7eb20500b71c122b6b74917498818aba21819'),
        ('rigidity_left_only/left_prefix_repair02/VERIFIED.json',
         '8dd8d07298a021ffd29df4d5a30095c77da85f75cc068d570b884d6a6a8d2085'),
        ('rigidity_left_only/left_stream_repair02/VERIFIED.json',
         '9fa11e7dd779573a1007e5f272577a7c179c640141f2f47b6d66194961a1848a')]
    for path, digest in leaves:
        p = S/path
        v = read(p, digest)
        assert v['status'] == 'STRICT_BUILD_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS'
        name = v['module']
        assert name not in modules
        receipt = read(v['receipt'], v['receipt_sha256'])
        assert len(receipt) == 2
        assert [row['action'] for row in receipt] == ['build', 'replay']
        for row in receipt:
            assert row['exit_code'] == 0 and row['module'] == name
            assert row['source_unchanged'] and row['source_sha256'] == v['source_sha256']
            assert row['olean_sha256'] == v['object_sha256']
        assert '-DwarningAsError=true' in receipt[0]['args']
        assert all(set(x) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in v['axioms'].values())
        rel = Path(*name.split('.'))
        object_path = v.get('durable_object', v['object'])
        modules[name] = {
            'source': add('sources/'+rel.with_suffix('.lean').as_posix(), v['source'], v['source_sha256']),
            'source_sha256': v['source_sha256'],
            'object': add('lib/'+rel.with_suffix('.olean').as_posix(), object_path, v['object_sha256']),
            'object_sha256': v['object_sha256'], 'imports': imports(v['source']),
            'status': 'EXISTING_VERIFIED_EXACT_PAIR_REUSED', 'new_compilation': False,
            'verified_record': evidence_file(p, digest),
            'paired_receipt': evidence_file(v['receipt'], v['receipt_sha256'])}
        rp = Path(v['receipt'])
        label = rp.stem.removeprefix('verification_')
        for action in ['build', 'replay']:
            evidence_file(rp.parent/(action+'_'+label+'.json'))
            evidence_file(rp.parent/(action+'_'+label+'.log'), v.get(action+'_log_sha256'))
    assert len(modules) == 116
    # Check every selected consumer context against the one complete namespace.
    contexts = [
        ('rigidity_geometry_assist/repair03/MANIFEST.json',
         '997010b8b3181cf2df3d13e1b57ee9af216435a8682099ad0a502069e615b46c', 'dependencies'),
        ('rigidity_left_only/left_stream_repair02/MANIFEST.json',
         'd109b81679ae9e8bc157feb7b08b4179be7360ed18712a42156349b274203f2d', 'modules'),
        ('rigidity_period_free/fields01/MANIFEST.json',
         'd746de27cb6562b636c3d875c52f81a6df356801d0eebe5743864a259472a065', 'modules')]
    for path, digest, key in contexts:
        p = S/path
        c = read(p, digest)
        evidence_file(p, digest)
        for name, b in c[key].items():
            assert b['source']['sha256'] == modules[name]['source_sha256']
            assert b['object']['sha256'] == modules[name]['object_sha256']
    p = S/'rigidity_left_only/left_prefix_repair02/MANIFEST.json'
    c = read(p, '46b5bf9e33a234ce16bef68bc39d81cb1781a72811cffc186e3e4c3e4a4b9234')
    evidence_file(p)
    for b in c['dependency_pairs']:
        assert b['source']['sha256'] == modules[b['module']]['source_sha256']
        assert b['object_sha256'] == modules[b['module']]['object_sha256']
    p = S/'rigidity_cone_core/repair02/IMPORT_ROOT_REPAIR.json'
    c = read(p, 'e6fde8ad565f68c32a2a5157367d4b3e05eb830dd32eeceb53044cde176d10b6')
    evidence_file(p)
    for b in c['records']:
        assert b['sha256'] == modules[b['module']]['object_sha256']
    # Preserve all existing foundation receipts; historical statuses stay intact.
    foundation_path = S/'rigidity_left_gate/manifest.json'
    foundation = read(foundation_path, '097484239b834fae2c27aa4d895accd7898bbd38dd3bc4296c98084198ca31ef')
    evidence_file(foundation_path)
    for b in foundation['evidence_files']:
        evidence_file(b['path'], b['sha256'])
    for p in sorted((S/'rigidity_physical_core_gate/evidence').iterdir()):
        if p.is_file():
            evidence_file(p)
    # The exact full successful Local artifact retains its old-context snapshots,
    # original failed replay, and actual C0/C1/C3 integration discharge.
    evidence_file(S/'remote_local_replay_ci/attempts/run1/evidence.zip',
                  '6b7a8c26e3b5dc1746910f31b9de2ce7d957d5dd8123fb4501a741a619a8c65c')
    evidence_file(S/'remote_local_replay_ci/INTAKE.json',
                  '69c7cdbb714ad68431091a75866e135eac43b594c7d159ebbeaf4c3554bbe94d')
    evidence_file(S/'rigidity_left_only/PHYSICALCORE_LEFTMAIN_INDEPENDENT_REVIEW.json',
                  '28c037a34b9999d7b2823ab68d966f46850a8f538bd9a7467d91529c33251f74')
    fields_review = S/'period_free_scope/FIELDS_SOURCE_REVIEW.json'
    assert sha(fields_review).startswith('92550f18')
    evidence_file(fields_review)
    for name, b in modules.items():
        assert all(i in modules for i in b['imports'] if i.startswith('P196.')), name
    targets = {}
    for name, b in TARGETS.items():
        rel = Path(*name.split('.'))
        source = add('sources/'+rel.with_suffix('.lean').as_posix(), b['path'], b['sha256'])
        parsed = imports(b['path'])
        assert all(i in modules for i in parsed if i.startswith('P196.'))
        assert name not in modules
        assert 'lib/'+rel.with_suffix('.olean').as_posix() not in files
        targets[name] = {'source': source, 'source_sha256': b['sha256'],
            'object': 'lib/'+rel.with_suffix('.olean').as_posix(),
            'imports': parsed, 'endpoints': b['endpoints'], 'new_compilation': True}
    with zipfile.ZipFile(payload, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as archive:
        for member, binding in sorted(files.items()):
            p = Path(origins[member])
            assert sha(p) == binding['sha256'], ('Input changed while packing', member)
            info = zipfile.ZipInfo(member, date_time=(1980, 1, 1, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            archive.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=6)
    manifest = {
        'schema': 1, 'status': 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT',
        'branch': 'research/d13-spatial4-left-main-ci',
        'base_commit': '6266297a47ac908998533a0c0f3ab554a4d0980d',
        'target_order': list(TARGETS), 'targets': targets, 'modules': modules,
        'verified_dependency_count': len(modules), 'files': files, 'evidence': evidence,
        'payload_path': 'research/ci/d13_spatial4_left_main/payload.zip',
        'payload_sha256': sha(payload), 'payload_bytes': payload.stat().st_size,
        'expected_compiler_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
        'expected_checker_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
        'checker_source_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
        'dependency_compilation_permitted': False, 'dependency_replay_repeated': False,
        'main_mutation_permitted': False,
        'scope': 'New exact LeftMain no_left_cap assembly and independent PeriodFree.Fields definitions only. '
                 'No P196 verdict and no new finite enumeration.'}
    (ROOT/'payload_manifest.draft.json').write_text(json.dumps(manifest, indent=2)+'\n')
    (ROOT/'PAYLOAD_ORIGINS.json').write_text(json.dumps(origins, indent=2)+'\n')
    print(json.dumps({'status': 'PAYLOAD_PREPARED_NOT_DISPATCHED', 'targets': list(TARGETS),
        'dependency_count': len(modules), 'file_count': len(files),
        'payload_sha256': sha(payload), 'payload_bytes': payload.stat().st_size,
        'compiler_invoked': False, 'checker_invoked': False}))

if __name__ == '__main__':
    main()
