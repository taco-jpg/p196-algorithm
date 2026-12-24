#!/usr/bin/env python3
"""Strict first execution of disjoint width-eight certificates; preserve every outcome."""
import argparse,hashlib,importlib.util,json,os,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parent
MANIFEST_SHA='f586c3dd0a99a00fe308ca525dac49b757c4ebd8d2ae51724dfba2bc49a2e298'
BASE_SHA='f2a628135df09649756aae6dca000d999f6c0e6e42ba2e2a2d490617ae82640d'
BUILD_SHA='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
ORIGINAL_SHA='09f1e888ebbe9944a0f15f5961e22e12b5bcad1da23cf5fd097fd32d100e5221'
HELPER_SHA='e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4'
PARSER_SHA='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
LEAN_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def load(p,want,name):
    assert sha(p)==want,str(p)
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec)
    old=sys.argv
    try:sys.argv=[str(p)];spec.loader.exec_module(m)
    finally:sys.argv=old
    return m
ap=argparse.ArgumentParser();ap.add_argument('--lean',required=True);ap.add_argument('--checker',required=True)
a=ap.parse_args();lean=pathlib.Path(a.lean).resolve();checker=pathlib.Path(a.checker).resolve()
assert sha(lean)==LEAN_SHA and sha(checker)==CHECKER_SHA
original=load(ROOT/'original_runner.py',ORIGINAL_SHA,'width8_original')
builder=load(ROOT/'build.py',BUILD_SHA,'width8_builder')
helpers=load(ROOT.parent/'new25_control_review/reuse235_runner.py',HELPER_SHA,'width8_helpers')
parser=load(ROOT.parent/'new25_control_review/lean_source.py',PARSER_SHA,'width8_parser')
builder.ROOT=ROOT/'lean';builder.LEAN=lean;builder.CHECKER=checker
builder.ENV=dict(os.environ,LEAN_PATH=str(builder.ROOT),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1')
assert sha(ROOT/'accepted235.json')==BASE_SHA
base=json.loads((ROOT/'accepted235.json').read_text());assert len(base)==235
objects={r['module']:r['object_sha256'] for r in base}
sources={r['module']:r['source_sha256'] for r in base}
assert sha(ROOT/'candidate_proof/receipt.json')=='13c14835e093a8e519796b7267365fd50f3874d9ec6d75cfa28cbdec68dad662'
candidate=json.loads((ROOT/'candidate_proof/receipt.json').read_text());assert candidate['status']=='PASSED'
objects[candidate['module']]=candidate['object_sha256'];sources[candidate['module']]=candidate['source_sha256']
def check_accepted():
    for m,s in objects.items():
        p=builder.ROOT/(m.replace('.','/')+'.lean')
        assert sha(p)==sources[m] and sha(p.with_suffix('.olean'))==s,m
check_accepted()
directory=ROOT/'width8_blocks_v2_sources';assert sha(directory/'manifest.json')==MANIFEST_SHA
manifest=json.loads((directory/'manifest.json').read_text());rows=manifest['targets']
assert len(rows)==21 and sum(len(r['endpoints']) for r in rows)==24
names=set(objects);all_endpoints=[]
for row in rows:
    m=row['module'];assert original.MODULE_RE.fullmatch(m) and m not in names
    assert all(not d.startswith('P196.') or d in names for d in row['imports'])
    p=directory/row['source_path'];assert sha(p)==row['source_sha256']
    helpers.validate_imports(parser,p.read_bytes(),row['imports'],new=True)
    names.add(m);all_endpoints+=row['endpoints']
assert len(all_endpoints)==len(set(all_endpoints))
gate=ROOT/'width8_blocks_v2_gate';gate.mkdir(exist_ok=False)
work=ROOT/'width8_blocks_v2_work';work.mkdir(exist_ok=False)
old_root=builder.ROOT;builder.ROOT=work/'lean';builder.ROOT.mkdir()
builder.ENV=dict(os.environ,LEAN_PATH=str(builder.ROOT),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1')
for m,wanted in objects.items():
    rel=pathlib.Path(m.replace('.','/')+'.lean')
    for ext,expected in [('.lean',sources[m]),('.olean',wanted)]:
        src=old_root/rel.with_suffix(ext);dst=builder.ROOT/rel.with_suffix(ext)
        assert src.is_file() and not src.is_symlink() and sha(src)==expected
        src.chmod(0o444);dst.parent.mkdir(parents=True,exist_ok=True)
        os.link(src,dst);assert sha(dst)==expected and dst.stat().st_ino==src.stat().st_ino
check_accepted()
receipt={'schema':'p196-native-width8-disjoint-gate/v2','status':'INCOMPLETE','manifest_sha256':MANIFEST_SHA,
 'controller_sha256':sha(__file__),'accepted_base_pairs':235,'accepted_new_coverage':1,'accepted_dependency_compilations':0,
 'accepted_dependency_replays':0,'new_modules_requested':21,'new_endpoint_audits_requested':24,'original_query_count':1,
 'additional_queries':0,'lean_sha256':LEAN_SHA,'checker_sha256':CHECKER_SHA,'targets':[],'p196_decided':False}
original.atomic_json(gate/'receipt.json',receipt)
for row in rows:
    m=row['module'];source=builder.ROOT/(m.replace('.','/')+'.lean');target=source.with_suffix('.olean')
    assert not target.exists(),m
    assert not source.exists(),m
    source.parent.mkdir(parents=True,exist_ok=True);source.write_bytes((directory/row['source_path']).read_bytes());source.chmod(0o444)
try:
    for row in rows:
        m=row['module'];source=builder.ROOT/(m.replace('.','/')+'.lean');target=source.with_suffix('.olean')
        record={'module':m,'source_sha256':row['source_sha256'],'endpoints':row['endpoints'],'status':'INCOMPLETE'}
        receipt['targets'].append(record);original.atomic_json(gate/'receipt.json',receipt)
        missing=[d for d in row['imports'] if d.startswith('P196.') and d not in objects]
        if missing:
            record.update(status='BLOCKED_MISSING_ACCEPTED_IMPORTS',missing_imports=missing)
            original.atomic_json(gate/'receipt.json',receipt);print(json.dumps(record),flush=True);continue
        check_accepted();assert sha(source)==row['source_sha256'] and not target.exists()
        try:
            builder.build(m)
            built=helpers.retain_builder_record(builder,row,record)
            assert built and built['passed'] and built['source_unchanged'] and built['source_sha256']==row['source_sha256']
            assert built['module']==m and built['olean_sha256']==sha(target)
            assert [s['name'] for s in built['steps']]==['compile','official_kernel_replay']
            assert all(s['exit_code']==0 for s in built['steps'])
            assert set(built['axioms'])==set(row['endpoints']) and all(set(v)<=original.ALLOWED_AXIOMS for v in built['axioms'].values())
            audit=gate/(m.rsplit('.',1)[1]+'_audit.lean');audit.write_text('import '+m+'\n'+''.join('#print axioms '+e+'\n' for e in row['endpoints']))
            log=audit.with_suffix('.log');step=original.run_process(builder,[str(lean),'-j1',str(audit)],log)
            axioms=original.parse_axioms(log.read_text());record.update(imported_endpoint_audit=step,imported_endpoint_axioms=axioms)
            assert step['exit_code']==0 and step['error_class'] is None
            assert set(axioms)==set(row['endpoints']) and all(set(v)<=original.ALLOWED_AXIOMS for v in axioms.values())
            assert sha(source)==row['source_sha256'] and sha(target)==built['olean_sha256'];check_accepted()
            objects[m]=sha(target);sources[m]=row['source_sha256'];target.chmod(0o444)
            record.update(status='PASSED',object_sha256=objects[m])
        except (Exception,SystemExit) as exc:
            record.update(status='FAILED_NOT_ACCEPTED',error_class=type(exc).__name__,error=str(exc))
            helpers.retain_builder_record(builder,row,record)
            helpers.quarantine_target(target,gate,m,record);check_accepted()
        original.atomic_json(gate/'receipt.json',receipt);print(json.dumps(record),flush=True)
    check_accepted()
    passed=[r for r in receipt['targets'] if r['status']=='PASSED']
    failed=[r['module'] for r in receipt['targets'] if r['status']=='FAILED_NOT_ACCEPTED']
    blocked=[r['module'] for r in receipt['targets'] if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS']
    audits=sum(len(r['imported_endpoint_axioms']) for r in passed)
    receipt.update(status='PASSED' if len(passed)==21 and audits==24 else 'FAILED_INDIVIDUAL_RESULTS_PRESERVED',
       new_modules_passed=len(passed),endpoint_audits=audits,failed_modules=failed,blocked_modules=blocked)
    original.atomic_json(gate/'receipt.json',receipt);print(json.dumps(receipt),flush=True)
except BaseException as exc:
    receipt.update(status='ABORTED_NOT_ACCEPTED_AS_WHOLE',error_class=type(exc).__name__,error=str(exc))
    original.atomic_json(gate/'receipt.json',receipt);raise
if receipt['status']!='PASSED':raise SystemExit(1)
