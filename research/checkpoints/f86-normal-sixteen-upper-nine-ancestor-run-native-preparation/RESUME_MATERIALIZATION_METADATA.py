from pathlib import Path
import ast,hashlib,json,os,stat
root=Path(__file__).resolve().parent
cfg=json.loads((root/'PREPARATION_CONFIG.json').read_text())
baseline=Path(cfg['baseline']);parent=cfg['parent_checked']
text=(root/'MATERIALIZE_CURRENT_CONTROLS.py').read_text();tree=ast.parse(text)
namespace=globals()
for node in tree.body:
    if isinstance(node,ast.FunctionDef) and node.name in {'pin','write','save','raw_binding'}:
        exec(compile(ast.Module(body=[node],type_ignores=[]),'bounded_saved_data_helpers','exec'),namespace)
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
old=json.loads((baseline/'INPUT_BINDINGS.json').read_text())
records=inputs['objects'];standard=inputs['runtime_and_standard'];imports=inputs['explicit_imports']
assert len(records)==66 and standard==old['runtime_and_standard']
assert [{**r,'path':old['objects'][i]['path']} for i,r in enumerate(records[:65])]==old['objects']
new_record=records[-1]
assert new_record['module']==parent['module'] and new_record['binding']==parent['object']
physical=[]
for i,row in enumerate(records):
    old_path=Path(old['objects'][i]['path']) if i<65 else baseline/'objects'/(parent['module']+'.olean')
    current=Path(row['path'])
    assert current.stat().st_dev==old_path.stat().st_dev and current.stat().st_ino==old_path.stat().st_ino
    assert current.stat().st_mode&0o777==row['permissions']
    physical.append(dict(module=row['module'],old_path=str(old_path),path=str(current),binding=row['binding'],
        permissions=row['permissions'],method='same_device_hardlink',actual_inode_equal=True))
source_publication=json.loads((root/'reference/SOURCE_FINAL_HANDOFF.json').read_text())
start=text.index("assert source_publication['source']['file']")
tail=text[start:]
tail=tail.replace("wall_ns=time.time_ns()-start_ns","wall_ns=None, time_measurement_qualification='First complete streaming preflight preceded the retained metadata assertion; total elapsed time is unavailable'")
assert tail.count('time.time_ns()')==0
exec(compile(tail,'bounded_materialization_metadata_resume','exec'),namespace)
save(root/'MATERIALIZATION_RESUME.json',dict(schema=1,status='PASS_BOUNDED_METADATA_SELECTOR_CORRECTION',
    corrected_descriptor_file_keys=True,corrected_full_fingerprint_fields=True,
    all65_prior_rows_exact_except_path=True,sole_new_checked_object_exact=True,
    actual66_hardlink_inodes_and_permissions_verified=True,
    initial_streaming_hash_preflight_reused_without_rerun=True,native_processes_started=0,
    first_failure='history/MATERIALIZATION_SELECTOR_FAILURE.json'))
