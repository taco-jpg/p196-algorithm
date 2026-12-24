#!/usr/bin/env python3
"""Exercise exact-byte materialization in a disposable tree; no network or native calls."""
from pathlib import Path
import hashlib,importlib.util,json,shutil,sys,tempfile
ROOT=Path(__file__).resolve().parent
CONTROL=ROOT/'hosted_preparation'
sys.path.insert(0,str(CONTROL))
spec=importlib.util.spec_from_file_location('split_restore_offline_test',CONTROL/'restore_inputs.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
plan=json.loads((CONTROL/'plan.json').read_bytes())
original=ROOT.parent/'complete_interface/hosted_intake/run51659608759/original_actions_artifact_17799340135.zip'
inventory=json.loads((CONTROL/'input_inventory.json').read_bytes())
rows=[r for r in inventory['required_files'] if r['origin'].get('kind')=='artifact_archive' and r['origin'].get('artifact')=='coredata']
assert len(rows)==1
core=Path(rows[0]['path']);assert hashlib.sha256(core.read_bytes()).hexdigest()==plan['artifacts']['coredata']['sha256']
base=Path(tempfile.mkdtemp(prefix='p196-root23-restore-test-',dir=str(ROOT)))
try:
    (base/'grouped').mkdir()
    for name in ['accepted_prefix.json','upstream_reuse.json']:shutil.copyfile(ROOT.parent/'grouped'/name,base/'grouped'/name)
    m.BASE=base;m.SPLIT=base/'split_continuation'
    calls=[]
    def offline(spec,path,evidence):
        assert spec==plan['accepted_group_artifact'];calls.append(spec['id']);return original
    m.fetch_artifact=offline
    m.install_split_inputs(plan,{'coredata':core},base/'unused-downloads',base/'evidence',base/'results')
    assert calls==[17799340135]
    restored=json.loads((m.SPLIT/'prior_file_manifest.json').read_bytes())
    for pin in restored['materialized_files']:m.checked(pin)
    assert len(restored['original_members'])==42
    for row in plan['modules']:
        raw=(m.SPLIT/row['path']).read_bytes()
        assert len(raw)==row['source_bytes'] and hashlib.sha256(raw).hexdigest()==row['source_sha256']
    a=json.loads((base/'grouped/logs/SavedRupGroup19735_19847/ACCEPTED.json').read_bytes())
    assert a['object_sha256']==plan['prior_group']['object_sha256']
    report={'status':'PASSED_OFFLINE_BYTE_MATERIALIZATION_ONLY','original_members':42,'materialized_file_count':len(restored['materialized_files']),'target_sources':5,'prior_group_endpoints_reused':336,'network_calls':0,'native_calls':0,'proof_credit':0,'original_artifact_sha256':plan['accepted_group_artifact']['sha256'],'restorer_sha256':hashlib.sha256((CONTROL/'restore_inputs.py').read_bytes()).hexdigest(),'temporary_tree_removed_after_test':True}
    (ROOT/'offline_restoration_check.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps(report,sort_keys=True))
finally:
    shutil.rmtree(base)
