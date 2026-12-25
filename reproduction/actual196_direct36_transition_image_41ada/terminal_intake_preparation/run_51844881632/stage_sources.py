from pathlib import Path
import hashlib,json,os,shutil
root=Path("/tmp/p196_transition_image_terminal_reader_51844881632_0001")
plan_path=root/'source_staging_plan.json'
raw=plan_path.read_bytes()
plan=json.loads(raw)
h=lambda b:hashlib.sha256(b).hexdigest()
transport=[]
for name,pin in plan['original_written'].items():
    p=Path(name)
    b=p.read_bytes()
    if h(b)!=pin['sha256']:
        if b.endswith(b'\n') and h(b[:-1])==pin['sha256'] and len(b)-1==pin['bytes']:
            p.write_bytes(b[:-1])
            transport.append({'path':str(p.relative_to(root)),'authoring_transport_extra_final_newline_removed':True,'exact_original_sha256':pin['sha256']})
        else:
            raise ValueError('Exact written source differs: '+name)
    assert h(p.read_bytes())==pin['sha256'] and p.stat().st_size==pin['bytes']
records=[]
for row in plan['rows']:
    source=Path(row['source'])
    assert source.is_file() and not source.is_symlink(), str(source)
    b=source.read_bytes()
    assert h(b)==row['sha256'], str(source)
    if 'bytes' in row: assert len(b)==row['bytes'],str(source)
    target=root/row['path']
    assert not target.exists(),str(target)
    target.parent.mkdir(parents=True,exist_ok=True)
    try:
        os.link(source,target)
        method='hardlink'
    except OSError:
        with target.open('xb') as stream:stream.write(b)
        method='byte_copy'
    assert h(target.read_bytes())==row['sha256']
    records.append({'path':row['path'],'source':str(source),'bytes':len(b),'sha256':h(b),'method':method})
out={'schema':'p196-transition-image-terminal-reader-source-staging-v1','status':'PASS_SOURCE_BYTES_ONLY','source_files':records,'original_writer_files':plan['original_written'],'authoring_transport':transport,'module_count':17,'unchanged_parent_modules':13,'reader_calls':0,'module_imports':0,'query_scans':0,'archive_scans':0,'proof_calls':0}
with (root/'source_staging_readback.json').open('x') as stream:json.dump(out,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'status':out['status'],'staged':len(records),'authoring_transport_adjustments':len(transport),'reader_calls':0,'module_imports':0,'archive_scans':0,'proof_calls':0},sort_keys=True))

