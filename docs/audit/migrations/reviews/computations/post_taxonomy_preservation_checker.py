#!/usr/bin/env python3
"""Bind the restored physical slice to exact reversible original bytes."""
from pathlib import Path, PurePosixPath
import argparse
import atexit
from collections import Counter
import difflib
import hashlib
import json
import os
import re
import stat
import subprocess

WORK = Path('/workspace/scratch/1384172684a8')
ROOT = WORK / 'p196-algorithm'
BASE = '4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1'
FRAGMENT = ROOT / 'docs/audit/migrations/computations.json'
PARENT = '0c23630be21fa7bfb63065fd4dc43f5388ff3d00'
MODEL_PATHS = {
 'calculation/boundaries/p12-m9/moving-exterior-port-contract/port_contract.py':'calculation/boundaries/p8-m20/full-band-port-contract/port_contract.py',
 'calculation/boundaries/p12-m9/moving-exterior-port-contract/moving_q_endpoint.cpp':'calculation/boundaries/p12-m9/moving-q-endpoint-obstructions/moving_q_endpoint.cpp',
 'calculation/boundaries/p12-m9/moving-exterior-port-contract/moving_q_symbolic.py':'calculation/boundaries/p12-m9/moving-q-endpoint-obstructions/moving_q_symbolic.py',
 'calculation/boundaries/p12-m9/first-contact-perturbations/verify_interface.py':'calculation/boundaries/p8-m20/first-contact-perturbations/verify_interface.py',
}
RUNTIME_PATHS = {
 'calculation/periodic/decimal-exteriors/census/P22Reproduce.sh':('$(dirname "$0")/../../..','$(dirname "$0")/../../../..'),
 'calculation/periodic/decimal-exteriors/periods33-48/studio/run_stage_b.sh':('../../exterior_census/py','../census/py'),
 'calculation/bands/neutral/structure/studio_run.sh':('MIRROR=/path/to/p196-algorithm/calculation)','MIRROR=/path/to/p196-algorithm/calculation/bands/neutral)'),
 'calculation/bands/neutral/structure/pipeline.py':('/home/claude/p196-algorithm/calculation (edit MIRROR','/home/claude/p196-algorithm/calculation/bands/neutral (edit MIRROR'),
}
URL = re.compile(r'\b[a-zA-Z][a-zA-Z0-9+.-]*:(?://|/)[^\s<>"\x27`]+')
CAT = subprocess.Popen(['git','cat-file','--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
atexit.register(CAT.terminate)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def original(path):
    CAT.stdin.write((BASE+':'+path+'\n').encode()); CAT.stdin.flush()
    h=CAT.stdout.readline().split()
    assert len(h)==3 and h[1]==b'blob',(path,h)
    b=CAT.stdout.read(int(h[2])); assert CAT.stdout.read(1)==b'\n'
    return b

def read_git(commit,path):
    CAT.stdin.write((commit+':'+path+'\n').encode()); CAT.stdin.flush()
    h=CAT.stdout.readline().split(); assert len(h)==3 and h[1]==b'blob',(commit,path,h)
    b=CAT.stdout.read(int(h[2])); assert CAT.stdout.read(1)==b'\n'; return b

def corrected_path(path):
    prefix='calculation/boundaries/period8-lattice-centres/'
    if path.startswith(prefix):
        return 'calculation/boundaries/periodic-lattice-centres/'+path[len(prefix):]
    return MODEL_PATHS.get(path,path)

def taxonomy_bytes(before):
    text=before.decode(); protected=[(m.start(),m.end()) for m in URL.finditer(text)]
    edits=[]
    for old,new in [('period8-lattice-centres','periodic-lattice-centres'),*MODEL_PATHS.items()]:
        start=0
        while True:
            i=text.find(old,start)
            if i<0: break
            j=i+len(old); start=j
            if not any(i<b and j>a for a,b in protected): edits.append((i,j,new))
    edits.sort()
    assert all(a[1]<=b[0] for a,b in zip(edits,edits[1:]))
    out=text
    for i,j,new in reversed(edits): out=out[:i]+new+out[j:]
    assert [m.group() for m in URL.finditer(out)]==[m.group() for m in URL.finditer(text)]
    return out.encode()

def registry_text(text, rules):
    spans=[(m.start(),m.end()) for m in URL.finditer(text)]
    edits=[]
    for old,new in sorted(rules,key=lambda x:len(x[0]),reverse=True):
        start=0
        while True:
            i=text.find(old,start)
            if i<0: break
            j=i+len(old); start=j
            if any(i<b and j>a for a,b in spans) or any(i<b and j>a for a,b,_ in edits): continue
            edits.append((i,j,new))
    out=text
    for i,j,new in sorted(edits,reverse=True): out=out[:i]+new+out[j:]
    return out

def validate_reviewed_descendant(document):
    parent_tree=tree(PARENT)
    parent_manifest=json.loads(read_git(PARENT,'docs/audit/migrations/computations.json'))
    old_rows={r['old_path']:r for r in parent_manifest['moves']}
    assert set(old_rows)=={r['old_path'] for r in document['moves']}
    frozen=lambda rows:{(r['old_path'],r['old_blob'],r['old_mode']) for r in rows if r.get('reference_policy')=='historical'}
    assert frozen(document['moves'])==frozen(parent_manifest['moves']) and len(frozen(document['moves']))==49
    for row in document['moves']:
        assert row['new_path']==corrected_path(old_rows[row['old_path']]['new_path']),row['old_path']
    expected={corrected_path(p):dict(value) for p,value in parent_tree.items()}
    assert len(expected)==len(parent_tree)
    receipt=json.loads((WORK/'computational_taxonomy_refinement.json').read_text())
    assert len(receipt['moves'])==769 and len(receipt['edits'])==167
    for edit in receipt['edits']:
        path=edit['path']; previous=edit['previous_path']
        assert corrected_path(previous)==path
        before=read_git(PARENT,previous); after=taxonomy_bytes(before)
        assert git_blob(before)==edit['old_blob']==expected[path]['blob'],path
        assert git_blob(after)==edit['new_blob'] and sha256(after)==edit['new_sha256'],path
        expected[path]['blob']=git_blob(after)
    # Registry consumers are separately reviewed literal substitutions. Their
    # exact before/after bindings form the next source step; no arbitrary body
    # edit may be admitted merely because a reversible diff can be constructed.
    registry_path=WORK/'registry_filename_consumer_repairs.json'
    if registry_path.exists():
        registry=json.loads(registry_path.read_text())
        assert registry.get('applied') is True
        registry_map=json.loads((WORK/'final_registry_filename_overlay.json').read_text())
        assert registry_map['object_validation']['status']=='PASS' and len(registry_map['moves'])==67
        counts=Counter(PurePosixPath(r['old_path']).name for r in registry_map['moves'])
        rules=[]
        for row in registry_map['moves']:
            a,b=row['old_path'],row['new_path']
            assert a.endswith('.json') and b.endswith('.json') and row['old_blob']==row['new_blob']
            rules.extend([(a,b),(a.removeprefix('lean/'),b.removeprefix('lean/'))])
            if counts[PurePosixPath(a).name]==1: rules.append((PurePosixPath(a).name,PurePosixPath(b).name))
        for edit in registry['edits']:
            path=edit['path']; assert expected[path]['blob']==edit['old_blob'],path
            after,_=read_current(path)
            assert git_blob(after)==edit['new_blob'],path
            before=restore_edits(after,edit['content_edits'])
            assert git_blob(before)==edit['old_blob'],path
            for h in edit['content_edits']:
                assert registry_text(h['old'],rules)==h['new'],'Non-registry substitution in '+path
            assert [m.group() for m in URL.finditer(before.decode())]==[m.group() for m in URL.finditer(after.decode())],path
            assert edit['reference_policy']=='live'
            expected[path]['blob']=edit['new_blob']
    # The only non-source edits/additions admitted are explicitly declared
    # local review artifacts, each bound to exact bytes and a narrow leaf.
    runtime=json.loads((WORK/'post_taxonomy_runtime_repairs.json').read_text())
    assert runtime['applied'] and {r['path'] for r in runtime['edits']}==set(RUNTIME_PATHS)
    for repair in runtime['edits']:
        path=repair['path']; before=read_git(PARENT,path)
        assert git_blob(before)==repair['old_blob']==expected[path]['blob']
        old,new=(s.encode() for s in RUNTIME_PATHS[path])
        assert before.count(old)==1
        after=before.replace(old,new)
        assert git_blob(after)==repair['new_blob']
        expected[path]['blob']=git_blob(after)
    declaration=WORK/'approved_evidence_changes.json'
    evidence=json.loads(declaration.read_text())['files'] if declaration.exists() else []
    names=[r['path'] for r in evidence]; assert len(names)==len(set(names))
    for row in evidence:
        path=row['path']; safe_path(path)
        assert path.startswith('docs/audit/migrations/reviews/computations/'),path
        if path in expected: assert path.endswith('/README.md'),path
        expected[path]={'blob':row['blob'],'mode':row['mode']}
    actual=set()
    for directory,dirs,files in os.walk(ROOT):
        if Path(directory)==ROOT: dirs[:]=[d for d in dirs if d!='.git']
        for name in list(dirs):
            p=Path(directory)/name
            if p.is_symlink(): actual.add(p.relative_to(ROOT).as_posix()); dirs.remove(name)
        for name in files: actual.add((Path(directory)/name).relative_to(ROOT).as_posix())
    assert actual==set(expected), {'undeclared_current_files':sorted(actual-set(expected)),'missing_current_files':sorted(set(expected)-actual)}
    self_path='docs/audit/migrations/computations.json'
    for path,value in expected.items():
        data,mode=read_current(path); assert mode==value['mode'],path
        if path!=self_path: assert git_blob(data)==value['blob'],'Unreviewed descendant change: '+path
    return {'exact_parent_files':len(parent_tree),'current_files':len(actual),'declared_review_files':len(evidence),'source_binding':'0c236 plus exact five taxonomy rules, reviewed registry substitutions, and four exact reproduction-path corrections','self_exemption':self_path}

def tree(commit):
    out={}
    for raw in subprocess.check_output(['git','ls-tree','-rz',commit],cwd=ROOT).split(b'\0'):
        if not raw: continue
        meta,path=raw.split(b'\t',1); mode,kind,blob=meta.decode().split()
        assert kind=='blob',(path,kind)
        out[path.decode()]={'blob':blob,'mode':mode}
    return out

def read_current(path):
    p=ROOT/path
    assert p.exists() or p.is_symlink(), 'Missing current path: '+path
    if p.is_symlink(): return os.readlink(p).encode(),'120000'
    assert p.is_file(),path
    return p.read_bytes(),'100755' if p.stat().st_mode & stat.S_IXUSR else '100644'

def restore_edits(after,hunks):
    chunks=[]; new_cursor=0; old_cursor=0
    for h in hunks:
        pos=h['offset']; old=h['old'].encode(); new=h['new'].encode()
        assert isinstance(pos,int) and pos>=old_cursor,(pos,old_cursor)
        unchanged=pos-old_cursor
        assert new_cursor+unchanged+len(new)<=len(after)
        chunks.append(after[new_cursor:new_cursor+unchanged]); new_cursor+=unchanged
        assert after[new_cursor:new_cursor+len(new)]==new,'Edit new bytes differ at '+str(pos)
        chunks.append(old); new_cursor+=len(new); old_cursor=pos+len(old)
    chunks.append(after[new_cursor:])
    return b''.join(chunks)

def byte_hunks(before,after):
    old=before.decode().splitlines(keepends=True); new=after.decode().splitlines(keepends=True)
    offsets=[0]
    for line in old: offsets.append(offsets[-1]+len(line.encode()))
    lead=0
    while lead<min(len(old),len(new)) and old[lead]==new[lead]: lead+=1
    aend,bend=len(old),len(new)
    while aend>lead and bend>lead and old[aend-1]==new[bend-1]: aend-=1; bend-=1
    hunks=[]
    for kind,a,b,c,d in difflib.SequenceMatcher(None,old[lead:aend],new[lead:bend],autojunk=False).get_opcodes():
        if kind=='equal': continue
        a+=lead; b+=lead; c+=lead; d+=lead
        hunks.append({'offset':offsets[a],'old':''.join(old[a:b]),'new':''.join(new[c:d])})
    assert restore_edits(after,hunks)==before
    return hunks

def safe_path(path):
    p=PurePosixPath(path)
    assert not p.is_absolute() and '..' not in p.parts and str(p)==path,path

def validate_whole(document,baseline):
    moves={r['old_path']:r for r in document['moves']}
    assert len(moves)==len(document['moves'])==6139
    targets=[r['new_path'] for r in document['moves']]
    assert len(set(targets))==len(targets)
    assert not (set(targets)&(set(baseline)-set(moves))), 'Move overwrites a retained baseline path'
    edits={r['path']:r for r in document['edits']}
    assert len(edits)==len(document['edits'])
    accounted=set(); applied=set(); inverse=0
    for old,entry in baseline.items():
        row=moves.get(old)
        current=row['new_path'] if row else old
        safe_path(current); after,mode=read_current(current)
        digest=git_blob(after)
        if row:
            assert row['old_blob']==entry['blob'] and row['old_mode']==entry['mode'],old
            assert row['new_blob']==digest and row['new_mode']==mode,current
            if row.get('reference_policy')=='historical': assert digest==entry['blob'],old
            if old!=current and old not in targets: assert not (ROOT/old).exists(),old
        edit=edits.get(current)
        if edit:
            assert edit['old_blob']==entry['blob'] and edit['new_blob']==digest,current
            before=restore_edits(after,edit['content_edits'])
            assert git_blob(before)==entry['blob'],old
            assert sha256(before)==edit['old_sha256'] and sha256(after)==edit['new_sha256'],old
            applied.add(current); inverse+=1
        else:
            assert digest==entry['blob'],'Unaccounted byte change: '+old
        assert mode==entry['mode'],'File mode changed: '+old
        accounted.add(current)
    assert applied==set(edits), 'Unaccounted edit records'
    assert set(moves)<=set(baseline)
    for addition in document['additions']:
        safe_path(addition['path']); data,mode=read_current(addition['path'])
        assert git_blob(data)==addition['blob'] and mode==addition['mode']
        assert sha256(data)==addition['sha256']
    addition_paths=[r['path'] for r in document['additions']]
    assert len(addition_paths)==len(set(addition_paths))
    assert not (set(addition_paths)&accounted)
    assert len(baseline)==17563
    return {'baseline_files_checked':len(baseline),'mapped_files':len(moves),
            'current_baseline_paths':len(accounted),'exact_inverse_edit_files':inverse,
            'unaccounted_baseline_changes':0,'path_collisions':0,'missing_baseline_files':0}

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--check-whole-tree',action='store_true'); args=ap.parse_args()
    document=json.loads((WORK/'computational_migration.json').read_text())
    assert document['base_commit']==BASE and len(document['moves'])==6139
    baseline=tree(BASE)
    descendant=validate_reviewed_descendant(document)
    prior=json.loads(FRAGMENT.read_text())
    cache={e.get('original_path',e['path']):e for e in prior['edits']}
    edits=[]; historical=[]
    for row in document['moves']:
        old=row['old_path']; new=row['new_path']; safe_path(old); safe_path(new)
        before=original(old); after,mode=read_current(new)
        assert git_blob(before)==row['old_blob']==baseline[old]['blob'],old
        assert row['old_mode']==baseline[old]['mode']==mode,old
        row.update(new_blob=git_blob(after),new_mode=mode,old_sha256=sha256(before),new_sha256=sha256(after),old_bytes=len(before),new_bytes=len(after))
        if row.get('reference_policy')=='historical':
            assert before==after, 'Explicit frozen input changed: '+old
            historical.append(new)
        if before==after: continue
        cached=cache.get(old)
        h=cached['content_edits'] if cached and cached['old_blob']==git_blob(before) and cached['new_blob']==git_blob(after) else byte_hunks(before,after)
        assert restore_edits(after,h)==before,old
        edits.append({'path':new,'original_path':old,'old_blob':git_blob(before),'new_blob':git_blob(after),
                      'old_sha256':sha256(before),'new_sha256':sha256(after),'content_edits':h,'reference_policy':'live',
                      'reason':'Update maintained references and executable path discovery to exact mapped original targets; preserve mathematical operations, public declarations, recorded results, and statuses.'})
    for name in document['retained']:
        before=original(name); after,mode=read_current(name); assert mode==baseline[name]['mode']
        if before==after: continue
        cached=cache.get(name)
        h=cached['content_edits'] if cached and cached['new_blob']==git_blob(after) and cached['old_blob']==git_blob(before) else byte_hunks(before,after)
        assert restore_edits(after,h)==before,name
        edits.append({'path':name,'old_blob':git_blob(before),'new_blob':git_blob(after),
                      'old_sha256':sha256(before),'new_sha256':sha256(after),'content_edits':h,'reference_policy':'live',
                      'reason':'Replace obsolete directory guidance with subject navigation, retaining original computation descriptions and explicit evidence limitations.'})
    document['edits']=sorted(edits,key=lambda e:e['path'])
    document['moves'].sort(key=lambda e:e['old_path'])
    document['historical_inputs']=sorted(historical)
    assert len(historical)==49
    for row in document['additions']:
        data,mode=read_current(row['path']); assert git_blob(data)==row['blob'] and mode==row['mode']
    validation=validate_whole(document,baseline) if args.check_whole_tree else None
    data=(json.dumps(document,indent=2,ensure_ascii=False)+'\n').encode()
    FRAGMENT.write_bytes(data); (WORK/'computational_migration_final.json').write_bytes(data)
    report={'base_commit':BASE,'parent_candidate':'0c23630be21fa7bfb63065fd4dc43f5388ff3d00',
            'manifest_path':str(FRAGMENT.relative_to(ROOT)),'manifest_sha256':sha256(data),'manifest_blob':git_blob(data),
            'moves':len(document['moves']),'changed_moved_files':sum(r['old_blob']!=r['new_blob'] for r in document['moves']),
            'unchanged_moved_files':sum(r['old_blob']==r['new_blob'] for r in document['moves']),
            'reversible_content_edits':len(edits),'retained_guide_edits':2,'pinned_historical_inputs':len(historical),
            'whole_baseline_tree_preservation_checked':bool(validation),'whole_baseline_tree_files':len(baseline),
            'validation':validation,'reviewed_descendant':descendant,'fresh_lean_or_replay_acceptance':False,
            'runtime_recovery':'Original source recovered from bc35 immutable bundle transport; exact inverse accounting rerun on actual replacement-runtime files.'}
    (WORK/'computational_final_preservation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
