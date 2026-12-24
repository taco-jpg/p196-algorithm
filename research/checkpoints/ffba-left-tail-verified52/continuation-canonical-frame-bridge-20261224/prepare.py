"""Freeze exact accepted objects for a reviewed, replay-only frame migration.
This preparation program never invokes Lean or a checker.
"""
from pathlib import Path
import hashlib, importlib.util, json, os, re, shutil, zipfile

HERE = Path(__file__).resolve().parent
AUTHOR = Path('/workspace/scratch/ffba608bf883')
WORK = AUTHOR / 'lean_work'
BASE = Path('/tmp/p196_ffba_phase6_gate_een4_5mj')
INTAKE = HERE.parent / 'accepted_ci_intake'
PINFILE = Path('/tmp/p196_ffba_root9_support_pins.json')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
FRAME = 'P196.N76WidthFourExclusion.WidthFourFrames'
HELPER = INTAKE / 'reviewed_importer_4c5b.py'
assert hashlib.sha256(HELPER.read_bytes()).hexdigest() == '4c5bbaaccbb05bf9cd2f68641aa1b53b0182e91bd2ce1c16a47c14cac3bac1d7'
sp = importlib.util.spec_from_file_location('checked_archive_helper', HELPER)
helper = importlib.util.module_from_spec(sp); sp.loader.exec_module(helper)
sha = helper.digest
imports = helper.source_imports
immutable = helper.immutable_bytes
encoded = helper.encoded
records = {}
base_records = {}
fifth_records = {}
canonical_sets = {}

def rel(m, ext):
    return helper.module_path(m, ext)

def evidence(label, path, expected=None):
    path = Path(path); data = path.read_bytes()
    if expected is not None:
        assert sha(data) == expected, (label, 'evidence hash')
    dest = HERE / 'evidence' / label
    immutable(dest, data)
    return {'path': str(dest), 'sha256': sha(data), 'origin': str(path)}

def audit(a):
    assert a and all(set(x) <= STD for x in a.values()), 'axiom audit'
    return a

def local_pass(m, source_sha, object_sha):
    folder = WORK / 'verification' / m.replace('.', '_')
    matches = []
    for p in folder.glob('*/receipt.json'):
        raw = p.read_bytes()
        if not raw.strip():
            continue
        j = json.loads(raw)
        if not (j.get('passed') is True and j.get('source_sha256') == source_sha
                and j.get('olean_sha256') == object_sha):
            continue
        assert j['source_unchanged'] is True and j['axiom_audit_passed'] is True
        steps = {s['name']: s for s in j['steps']}
        assert set(steps) == {'compile', 'official_kernel_replay'}
        assert all(s['exit_code'] == 0 for s in steps.values())
        assert sha(Path(j['source_snapshot']).read_bytes()) == source_sha
        assert j['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
        assert j['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
        logs = [evidence(m.replace('.', '_')+'/'+s['name']+'.log', s['log'], s['log_sha256']) for s in steps.values()]
        matches.append({'kind': 'AUTHOR_LOCAL_COMPILE_AND_OFFICIAL_REPLAY_PASS',
            'receipt': evidence(m.replace('.', '_')+'/receipt.json',p),
            'logs': logs, 'axioms': audit(j['axioms'])})
    assert len(matches) == 1, (m, 'exact local receipt count',len(matches))
    return matches[0]

def canonical_receipt(path, expected, module, source_sha):
    b = Path(path).read_bytes(); assert sha(b) == expected
    j = json.loads(b)
    assert j['schema'] == 1 and j['status'] == 'passed' and j['errors'] == []
    assert j['toolchain'] == 'leanprover/lean4:v4.19.0'
    assert j['verification_script_sha256'] == '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
    assert j['source_modules_sha256'][module] == source_sha
    phases = j['phases']
    assert all(phases[k]['status'] == 'passed' for k in ['rules','build','kernel_replay','axioms'])
    assert phases['build']['returncode'] == 0
    replay = phases['kernel_replay']
    assert replay['incomplete_count'] == 0 and replay['errors'] == []
    assert replay['accepted_unchanged_count'] == 0
    assert module in replay['accepted_module_keys']
    observed = {}
    for a in j['endpoint_audits'].values():
        observed.update(a['observed_axioms'])
    return {'kind': 'CANONICAL_CI_COMPILE_REPLAY_PASS', 'source_commit':j['source_commit'],
        'receipt': evidence(module.replace('.','_')+'/ci_receipt.json',path,expected),
        'all_original_endpoint_axioms': audit(observed)}

for p in sorted(BASE.glob('P196/**/*.lean')):
    m='.'.join(p.relative_to(BASE).with_suffix('').parts)
    b=p.read_bytes(); o=p.with_suffix('.olean').read_bytes()
    rec={'module':m,'source_sha256':sha(b),'object_sha256':sha(o),
        'imports':imports(b),'origin':'CANONICAL_BASE_ALREADY_ACCEPTED',
        'source_origin':str(p),'object_origin':str(p.with_suffix('.olean'))}
    immutable(HERE/'lean'/rel(m,'.lean'),b);immutable(HERE/'lean'/rel(m,'.olean'),o)
    records[m]=rec;base_records[m]=dict(rec)
assert len(base_records)==147
assert records[FRAME]['source_sha256']=='7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'
for name in ['dependency_manifest.json','preflight.json','phase4_repair_preflight.json','phase5_preflight.json']:
    evidence('canonical_base/'+name,BASE/name)

fifth_zip=AUTHOR/'provenance/opening_fifth_ci_1c4c7232/artifact.zip'
assert helper.file_digest(fifth_zip)=='9e182f1a16f9ec5cdc72fe28f9cfd3c3f12ec8bbadf8868496d6b9d612668881'
with zipfile.ZipFile(fifth_zip) as z:
    helper.safe_archive(z);assert z.testzip() is None
    raw=z.read('_temp/ffba-opening-fifth-verification.json')
    immutable(HERE/'evidence/fifth_ci_receipt.json',raw)
    manifest_raw=z.read('_temp/ffba-opening-fifth-closure/manifest.json')
    immutable(HERE/'evidence/fifth_closure_manifest.json',manifest_raw)
    manifest=json.loads(manifest_raw)
    assert manifest['receipt_sha256']==sha(raw)=='14ed47d1c07bc84629ba910e568a917e6fbbf666c184ed85d08094595a1bf764'
    for row in manifest['records']:
        m=row['module'];blobs={}
        for part in ['source','olean']:
            info=row[part];data=z.read('_temp/ffba-opening-fifth-closure/'+info['path'])
            assert sha(data)==info['sha256'] and len(data)==info['bytes']
            blobs[part]=data
        assert imports(blobs['source'])==row['imports']
        fifth_records[m]={'row':row,'source':blobs['source'],'object':blobs['olean']}
    assert len(fifth_records)==106
    immutable(HERE/'evidence/fifth_ci.log',z.read('_temp/ffba-opening-fifth-verification.log'))
canonical_sets['P196.UniformCapLeftTailDynamics.OpeningFifth']={m:{'source_sha256':v['row']['source']['sha256'],'object_sha256':v['row']['olean']['sha256']} for m,v in fifth_records.items()}

special_ci={
 'P196.UniformCapLeftTailDynamics.OpeningThirdCollapse':'opening_scalar_ci_0faa425d',
 'P196.UniformCapLeftTailDynamics.RootThirdArithmetic':'root_third_arithmetic_ci_4fce486a',
 'P196.UniformCapLeftTailDynamics.OpeningSixthLateArithmetic':'sixth_arithmetic_ci_c1ed3d63'}

def add_module(m, expected_source=None):
    if m in records:
        if expected_source is not None: assert records[m]['source_sha256']==expected_source
        return
    if m=='P196.UniformCapLeftTailDynamics.OpeningFifth':
        data=fifth_records[m];b=data['source'];o=data['object']
        origin='CANONICAL_FIFTH_ARTIFACT';sp='artifact17765285580';op=sp
    elif m in ['P196.UniformCapLeftTailDynamics.OpeningNinePrefix','P196.UniformCapLeftTailDynamics.OpeningNineCarry']:
        p=INTAKE/'canonical_frame_targets_pending_compatibility'/rel(m,'.lean')
        b=p.read_bytes();o=p.with_suffix('.olean').read_bytes()
        origin='CANONICAL_DIRECT3_ARTIFACT';sp=str(p);op=str(p.with_suffix('.olean'))
    else:
        p=WORK/rel(m,'.lean');b=p.read_bytes();o=p.with_suffix('.olean').read_bytes()
        origin='AUTHOR_ACCEPTED_OBJECT';sp=str(p);op=str(p.with_suffix('.olean'))
    hs,ho=sha(b),sha(o)
    if expected_source is not None: assert hs==expected_source,(m,'source pin',hs,expected_source)
    rec={'module':m,'source_sha256':hs,'object_sha256':ho,'imports':imports(b),
         'origin':origin,'source_origin':sp,'object_origin':op}
    if m in special_ci:
        p=AUTHOR/'provenance'/special_ci[m]/'import_manifest.json';j=json.loads(p.read_text())
        item=j.get('modules',{}).get(m,j)
        assert item['source_sha256']==hs and item['object_sha256']==ho
        assert rec['imports']==['Init']
        rec['acceptance']=canonical_receipt(j['complete_receipt_path'],j['complete_receipt_sha256'],m,hs)
        rec['acceptance']['import_manifest']=evidence(m.replace('.','_')+'/import_manifest.json',p)
    elif m.startswith('P196.N228ReturningRootPairs.') or m=='P196.N152CarrySeparation.ShortRenewalGate':
        folder=AUTHOR/'provenance/opening_heads_dependency_reuse'/m.replace('.','_')
        ps=list(folder.glob('*.json'));assert len(ps)==1
        j=json.loads(ps[0].read_text())
        assert j['source_sha256']==hs and j['object_sha256']==ho
        assert j['state']=='STRICT_COMPILE_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS'
        assert j['compile_exit']==0 and j['replay_exit']==0
        logs=[]
        for step in ['compile','replay']:
            lp=folder/Path(j[step+'_log']).name
            logs.append(evidence(m.replace('.','_')+'/'+step+'.log',lp,j[step+'_log_sha256']))
        rec['acceptance']={'kind':'EXTERNAL_STRICT_SOURCE_OBJECT_RECEIPT','receipt':evidence(m.replace('.','_')+'/receipt.json',ps[0]),'logs':logs,'axioms':audit(j['endpoint_axioms'])}
    elif origin=='CANONICAL_FIFTH_ARTIFACT':
        rec['acceptance']=canonical_receipt(HERE/'evidence/fifth_ci_receipt.json','14ed47d1c07bc84629ba910e568a917e6fbbf666c184ed85d08094595a1bf764',m,hs)
        rec['acceptance']['whole_job_status']='failed_after_proof_at_preexisting_metadata_audit'
    elif origin=='CANONICAL_DIRECT3_ARTIFACT':
        p=INTAKE/'evidence/direct3/verification.json'
        rec['acceptance']=canonical_receipt(p,'ef3357369e60c4824c6323831adac40624ad72b3e9a603587cc03e82fc35febc',m,hs)
        cm=json.loads((INTAKE/'evidence/direct3/closure_manifest.json').read_text())
        canonical_sets[m]={v['module']:{'source_sha256':v['source']['sha256'],'object_sha256':v['olean']['sha256']} for v in cm['records']}
    else:
        rec['acceptance']=local_pass(m,hs,ho)
    immutable(HERE/'lean'/rel(m,'.lean'),b);immutable(HERE/'lean'/rel(m,'.olean'),o)
    records[m]=rec
    for dep in rec['imports']:
        if dep.startswith('P196.'):add_module(dep)

pins=json.loads(PINFILE.read_text())
assert helper.file_digest(PINFILE)=='e72242e7cd40c858fad2d6bf91d104720da0062fcd8a913315877fda82195839'
for m,hs in pins.items():add_module(m,hs)
for m in ['P196.UniformCapLeftTailDynamics.OpeningNinePrefix','P196.UniformCapLeftTailDynamics.OpeningNineCarry']:add_module(m)

def closure(m):
    result=set();busy=set()
    def walk(n):
        assert n not in busy,('cyclic import',n)
        if n in result:return
        busy.add(n)
        for dep in records[n]['imports']:
            if dep.startswith('P196.'):
                assert dep in records,(n,'missing import',dep)
                walk(dep)
            else:assert dep in ['Init','Std','Lean','Lean.PrivateName'],(n,'unexpected runtime import',dep)
        busy.remove(n);result.add(n)
    walk(m);return result

order=[];seen=set()
def topo(m):
    if m in seen:return
    seen.add(m)
    for d in records[m]['imports']:
        if d.startswith('P196.'):topo(d)
    if m not in base_records:order.append(m)
for m in sorted(records):topo(m)
replay=[];exact_reuse=[]
for m in order:
    sub=closure(m)
    if m in canonical_sets:
        expected=canonical_sets[m]
        for d in sub:
            assert d in expected,(m,'canonical closure missing',d)
            assert all(records[d][k]==expected[d][k] for k in ['source_sha256','object_sha256']),(m,'canonical closure mismatch',d)
        records[m]['bridge_classification']='EXACT_ACCEPTED_CANONICAL_CLOSURE_REUSE';exact_reuse.append(m)
    elif FRAME not in sub:
        records[m]['bridge_classification']='EXACT_ACCEPTED_NO_CHANGED_FRAME_DEPENDENCY';exact_reuse.append(m)
    else:
        differences=[]
        for d in sub:
            if d==m:continue
            source=WORK/rel(d,'.lean');obj=WORK/rel(d,'.olean')
            assert source.is_file() and obj.is_file(),(m,'author dependency absent',d)
            old={'source_sha256':sha(source.read_bytes()),'object_sha256':sha(obj.read_bytes())}
            if any(old[k]!=records[d][k] for k in old):differences.append({'module':d,'author':old,'canonical':{k:records[d][k] for k in old}})
        assert [x['module'] for x in differences]==[FRAME],(m,'migration differs beyond frame',differences)
        records[m]['bridge_classification']='PENDING_OFFICIAL_REPLAY_ONLY_CHANGED_FRAME_COMPATIBILITY'
        records[m]['changed_dependencies']=differences;replay.append(m)
    records[m]['transitive_modules']=sorted(sub)

for m,rec in records.items():
    assert sha((HERE/'lean'/rel(m,'.lean')).read_bytes())==rec['source_sha256']
    assert sha((HERE/'lean'/rel(m,'.olean')).read_bytes())==rec['object_sha256']
for m,rec in base_records.items():
    assert sha((BASE/rel(m,'.lean')).read_bytes())==rec['source_sha256']
    assert sha((BASE/rel(m,'.olean')).read_bytes())==rec['object_sha256']
migration=evidence('frame_migration_review.json',AUTHOR/'provenance/offline_cloud_reviews_20261224T1125/reviews/width_four_current_main_migration_review.json','4bf0f088d90571afdbcfa453ba89103dc7ba22e42b6eddc575c60def1d46bcc7')
manifest={'schema':'p196-canonical-frame-compatibility-bridge/v1','status':'PREPARED_NOT_REPLAYED','base_root':str(BASE),'frozen_root':str(HERE/'lean'),'base_module_count':len(base_records),'modules':records,'topological_added_modules':order,'replay_modules':replay,'exact_reuse_modules':exact_reuse,'frame_migration_review':migration,'source_pins':evidence('requested_source_pins.json',PINFILE),'local_compilation_performed':False,'base_module_replays_requested':False,'p196_decided':False}
immutable(HERE/'manifest.json',encoded(manifest))
print(json.dumps({'manifest':str(HERE/'manifest.json'),'sha256':sha(encoded(manifest)),'base_modules':len(base_records),'added':len(order),'replay_only':len(replay),'exact_reuse':len(exact_reuse),'replay_order':replay,'reuse':exact_reuse}))
