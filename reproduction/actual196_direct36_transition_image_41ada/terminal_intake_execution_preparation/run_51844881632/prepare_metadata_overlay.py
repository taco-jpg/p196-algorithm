from pathlib import Path
import os, json, hashlib, datetime
OLD = Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
OLD_STAGE = OLD / 'input_stage'
ROOT = Path('/tmp/p196_transition_image_terminal_staging_51844881632_0001')
REL = Path('reproduction/actual196_direct36_transition_image_41ada')
READER_ROOT = Path('/tmp/p196_transition_image_terminal_reader_51844881632_0001')
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x', encoding='utf-8') as out:
        out.write(json.dumps(obj, sort_keys=True, indent=2) + '\n')
assert not ROOT.exists()
staging_path = OLD / 'staging_readback.json'
assert sha(staging_path) == '7c4ec265a229ad1eb0efad1f343db442d3fcf25169e9edff54ccdecdf83181c6'
staging = json.loads(staging_path.read_bytes())
assert staging['status'] == 'PASS_EXACT_ORIGINAL_INTAKE_STAGING'
rows = staging['files']
assert len(rows) == 1137 and len({row['path'] for row in rows}) == 1137
def stat_rows():
    result = {}
    for row in rows:
        path = OLD_STAGE / row['path']
        assert path.is_file() and path.stat().st_size == row['bytes']
        st = path.stat()
        result[row['path']] = {'dev': st.st_dev, 'ino': st.st_ino, 'bytes': st.st_size, 'mtime_ns': st.st_mtime_ns}
    return result
before = stat_rows()
own = [row for row in rows if row['path'].startswith(REL.as_posix() + '/')]
assert len(own) == 481
extra = [
    ('dispatch.json', READER_ROOT / 'observation/dispatch.json', '12dacc50e25f6e84da5df330bf518a6a3bbdad03bbb05a82d28ce8f2fa76d56b', 1839),
    ('preparation_pass.json', OLD / 'intake_result/preparation_pass.json', 'bf40d3a377caad4c9487f22a8c93ffc321654f91ffa7bfa2782bb8c19144ca34', 124822),
    ('preparation_artifact_readback.json', OLD / 'intake_result/artifact_readback.json', 'e547e3f681248b6c19faace3b5ddc7bb40a797a763b88492cfb8e0e2c7960f9d', 125477),
]
for name, original, digest, size in extra:
    assert not (OLD_STAGE / REL / name).exists()
    assert original.is_file() and original.stat().st_size == size and sha(original) == digest
ROOT.mkdir()
write(ROOT / 'overlay_started.json', {'status':'METADATA_OVERLAY_STARTED','original_staging_sha256':sha(staging_path),'original_source_files':1137,'source_body_copies':0,'subject_calls':0})
for row in own:
    old = OLD_STAGE / row['path']
    new = ROOT / row['path']
    new.parent.mkdir(parents=True, exist_ok=True)
    os.link(old, new)
    assert os.path.samefile(old, new)
aliases = []
for name in ['actual196_direct36_strengthened_profile_41ada', 'actual196_direct36_reverse_profile_41ada']:
    original = OLD_STAGE / 'reproduction' / name
    alias = ROOT / 'reproduction' / name
    assert original.is_dir() and not alias.exists()
    os.symlink(original, alias, target_is_directory=True)
    assert alias.resolve() == original.resolve()
    aliases.append({'path':str(alias),'original':str(original),'type':'directory_alias'})
added = []
for name, original, digest, size in extra:
    new = ROOT / REL / name
    os.link(original, new)
    assert os.path.samefile(original, new)
    added.append({'path':(REL / name).as_posix(),'original_path':str(original),'sha256':digest,'bytes':size,'same_inode':True})
after = stat_rows()
assert before == after
receipt = {
    'schema':'p196-transition-image-terminal-intake-metadata-overlay-v1',
    'status':'PASS_METADATA_ONLY_OVERLAY_FROM_EXISTING_STAGING',
    'run_id':51844881632,'source_commit':'7d2f58296db48045c3cb6f9f1ebaadc78e0914f6',
    'original_stage':str(OLD_STAGE),'overlay_stage':str(ROOT),'package':str(ROOT/REL),
    'original_staging_sha256':sha(staging_path),'original_file_count':1137,
    'existing_package_hardlink_count':481,'existing_package_sources_not_copied':True,
    'original_file_stat_identities_unchanged':before==after,'original_input_identities':rows,
    'metadata_additions':added,'sibling_directory_aliases':aliases,
    'overlay_package_files':484,'source_body_copies':0,'source_writes':0,
    'source_staging_repeated':False,'old_source_restore_calls':0,'subject_imports':0,'reader_calls':0,
    'archive_acquisitions':0,'archive_scans':0,'query_scans':0,'proof_calls':0,'solver_calls':0,
    'original_before_stat':before,'original_after_stat':after,
    'finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()
}
write(ROOT / 'metadata_overlay_readback.json', receipt)
print(json.dumps({'status':receipt['status'],'original_files':1137,'own_hardlinks':481,'metadata_additions':3,'sibling_aliases':2,'package_files':484,'source_copies':0,'receipt':str(ROOT/'metadata_overlay_readback.json'),'receipt_sha256':sha(ROOT/'metadata_overlay_readback.json')}))
