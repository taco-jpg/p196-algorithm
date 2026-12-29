from pathlib import Path
import hashlib,json,os

root=Path('/workspace/scratch/02f47ca1bccf/p196-root95-ci')
out=Path(__file__).resolve().parent
m=json.loads((root/'recovery134/1889-native-inputs/MANIFEST.json').read_text())
specs={(p['module'],role):p[role] for p in m['providers'] for role in ['source','object']}
contexts=[root/run/'p196-root95-durable/context' for run in ['local-four-run-1','local-two-run-1','five-continuation-run-1']]
rows=[]
def hashes(b):
    return hashlib.sha256(b).hexdigest(),hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for context in contexts:
    for p in context.rglob('*'):
        if p.suffix not in ['.lean','.olean'] or not p.is_file() or p.is_symlink(): continue
        role='source' if p.suffix=='.lean' else 'object'
        module='.'.join(p.relative_to(context).with_suffix('').parts)
        spec=specs.get((module,role))
        if not spec: continue
        keeper=Path(spec['path']).resolve(strict=True)
        if keeper==p.resolve() or keeper.is_relative_to(context): continue
        b=p.read_bytes(); sha,git=hashes(b)
        if len(b)!=spec['bytes'] or sha!=spec['sha256'] or git!=spec['git_blob']: continue
        assert keeper.read_bytes()==b,(p,keeper)
        st=p.stat(); ks=keeper.stat()
        if (st.st_dev,st.st_ino)==(ks.st_dev,ks.st_ino): continue
        rows.append({'path':str(p),'keeper':str(keeper),'bytes':len(b),'sha256':sha,
            'git_blob':git,'nlink':st.st_nlink,'allocated_bytes':st.st_blocks*512})
rows.sort(key=lambda x:x['path'])
plan={'status':'EXACT_DUPLICATE_IMPORT_REPLACEMENT_PLAN',
 'scope':'Three completed old Root95 contexts, provider import copies only; retain exact bytes via symlinks to current pinned accepted suppliers. No target source, target object, original native record, current input, or external workspace file is removed.',
 'provider_authority':'ed4893b45786f3145c239b1fd783cbfba7bfec24/actual196-one-eight-eight-nine-native-inputs/MANIFEST.json',
 'rows':rows,'count':len(rows),'logical_bytes':sum(x['bytes'] for x in rows),
 'allocated_bytes_single_link':sum(x['allocated_bytes'] for x in rows if x['nlink']==1)}
body=(json.dumps(plan,indent=2)+'\n').encode()
assert hashes(body)[1]=='5d6fe64c489fa3a05ded4cd94f729110ee0062ae','Candidate plan changed; no mutation authorized by this exact plan.'
(out/'EXACT_IMPORT_DEDUP_PLAN.json').write_bytes(body)
def space():
    s=os.statvfs('/workspace')
    return {'free_bytes':s.f_bfree*s.f_frsize,'available_bytes':s.f_bavail*s.f_frsize}
before=space(); completed=[]
with (out/'REPLACEMENTS.jsonl').open('x') as log:
    for row in sorted(rows,key=lambda x:-x['bytes']):
        p=Path(row['path']); keeper=Path(row['keeper'])
        assert any(p.is_relative_to(c) for c in contexts)
        assert not any(keeper.is_relative_to(c) for c in contexts)
        assert p.is_file() and not p.is_symlink() and keeper.is_file()
        b=p.read_bytes(); sha,git=hashes(b)
        assert len(b)==row['bytes'] and sha==row['sha256'] and git==row['git_blob']
        assert keeper.read_bytes()==b
        log.write(json.dumps({'event':'prepared','path':str(p),'keeper':str(keeper),'git_blob':git})+'\n')
        log.flush(); os.fsync(log.fileno())
        p.unlink()
        try:
            p.symlink_to(keeper)
        except BaseException:
            p.write_bytes(b)
            raise
        assert p.is_symlink() and p.read_bytes()==b
        completed.append(row)
        log.write(json.dumps({'event':'replaced_exact','path':str(p),'git_blob':git})+'\n')
        log.flush()
    os.fsync(log.fileno())
result={'status':'EXACT_IMPORT_COPIES_REPLACED_WITH_IDENTICAL_SUPPLIER_LINKS',
    'plan_commit':'d76804e14a66e94ba9303e27114d8d221297436b',
    'plan_git_blob':'5d6fe64c489fa3a05ded4cd94f729110ee0062ae',
    'count':len(completed),'before':before,'after':space(),
    'all_resulting_bytes_unchanged':True,'target_files_removed':0,
    'original_evidence_files_removed':0,'current_input_files_removed':0,
    'restoration':'Each former regular import can be recreated by copying its pinned keeper bytes to that path after unlinking only the generated symlink.'}
(out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
