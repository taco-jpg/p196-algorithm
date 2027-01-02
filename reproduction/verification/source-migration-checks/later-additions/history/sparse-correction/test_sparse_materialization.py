#!/usr/bin/env python3
"""Real local Git fixture; no Lean, remote transport, original endpoint or project ref."""
from pathlib import Path
import copy,hashlib,importlib.util,json,os,subprocess,tempfile,zlib
ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'fresh21-proposal'
SPEC=importlib.util.spec_from_file_location('sparse_build',ROOT/'build_retry.py')
B=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(B)
pin=B.pin;need=B.need
Araw=(ROOT/'author-inputs.json').read_bytes();need(pin(Araw)==B.INPUT_PIN,'Whole fixture input')
A=json.loads(Araw);I=json.loads((ROOT/'render-interface.json').read_bytes())
S=json.loads((OLD/'controls/selection.json').read_bytes())
for path,identity in I['static_files'].items():
    need(pin((OLD/'controls'/path[len(B.PREFIX):]).read_bytes())==identity,'Literal runtime source '+path)
SPEC=importlib.util.spec_from_file_location('exact_current_contract',OLD/'controls/canonical_delta_contract.py')
D=importlib.util.module_from_spec(SPEC);SPEC.loader.exec_module(D)
cases=[];streams={};conditions=0
def check(value,label):
    global conditions
    conditions+=1;need(value,label)
def refusal(name,fn):
    try:fn()
    except (ValueError,TypeError,KeyError) as e:
        cases.append({'name':name,'status':'PASS','result':'REFUSED','message':str(e)});return
    raise ValueError('Expected refusal '+name)
def success(name,fn):
    value=fn();cases.append({'name':name,'status':'PASS','result':value});return value
def objpath(db,sha):return db/'objects'/sha[:2]/sha[2:]
def write_object(db,kind,raw):
    wire=kind.encode()+b' '+str(len(raw)).encode()+b'\0'+raw
    sha=hashlib.sha1(wire).hexdigest();path=objpath(db,sha);path.parent.mkdir(exist_ok=True)
    if path.exists():check(zlib.decompress(path.read_bytes())==wire,'Exact existing fixture object')
    else:path.write_bytes(zlib.compress(wire))
    return sha
def tree(db,rows):
    nested={}
    for path,row in rows.items():
        cursor=nested
        for part in path.split('/')[:-1]:cursor=cursor.setdefault(part,{})
        check(path.split('/')[-1] not in cursor,'Unique fixture native leaf')
        cursor[path.split('/')[-1]]=row
    def build(node):
        parts=[]
        for name,value in node.items():
            if 'git_blob' in value:parts.append((name.encode(),value['mode'],value['git_blob']))
            else:parts.append(((name+'/').encode(),'40000',build(value)))
        raw=b''
        for name,mode,sha in sorted(parts):
            raw+=mode.encode()+b' '+name.rstrip(b'/')+b'\0'+bytes.fromhex(sha)
        return write_object(db,'tree',raw)
    return build(nested)

with tempfile.TemporaryDirectory(prefix='fresh21-sparse-fixture-',dir=ROOT) as temp:
    repo=Path(temp);db=repo/'.git';(db/'objects').mkdir(parents=True);(db/'refs').mkdir();(db/'info').mkdir()
    (db/'HEAD').write_text('ref: refs/heads/UNBORN_LOCAL_FIXTURE\n')
    (db/'config').write_text('[core]\n\trepositoryformatversion = 0\n\tbare = false\n\tsparseCheckout = true\n\tsparseCheckoutCone = false\n')
    rows={r['path']:r['after'] for r in S['physical_operations']};missing=I['added_sparse_paths']
    for path,body in A['source_bodies'].items():
        data=body.encode();check(pin(data)['git_blob']==rows[path]['git_blob'] and len(data)==rows[path]['bytes'],'Exact fixture physical bytes '+path)
        if path not in missing:check(write_object(db,'blob',data)==rows[path]['git_blob'],'Twelve initially materialized blobs')
    root=tree(db,rows)
    def git(*args):
        p=subprocess.run(['git','--no-replace-objects','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false','-C',str(repo),*args],
            env={'PATH':os.environ.get('PATH','/usr/bin:/bin'),'HOME':str(repo),'GIT_CONFIG_NOSYSTEM':'1','GIT_OPTIONAL_LOCKS':'0'},
            stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=20)
        check(p.returncode==0 and len(p.stdout)<=1048576 and len(p.stderr)<=65536,'Bounded isolated Git '+args[0])
        return p.stdout
    def inventory():return git('ls-tree','-r','-l','-z','--full-tree',root,'--',*rows)
    failed=inventory();streams['missing_eight']=pin(failed)
    check(failed==A['failures']['failure_stdout_raw'].encode(),'Real local missing-object output equals entire actual failed stream')
    refusal('actual_failed_eight_missing_blobs',lambda:D.tree_rows(failed))
    for path in missing:check(write_object(db,'blob',A['source_bodies'][path].encode())==rows[path]['git_blob'],'Exact added materialization')
    complete=inventory();streams['complete_twenty']=pin(complete)
    actual=D.tree_rows(complete);check(actual==rows,'Whole native typed tuple equality')
    success('all_twenty_exact_blobs_are_admitted',lambda:D.check_physical_transition({},actual,S))
    for index,path in enumerate(missing,1):
        blob=objpath(db,rows[path]['git_blob']);saved=blob.read_bytes();blob.unlink()
        try:refusal('missing_selected_support_%02d'%index,lambda:D.tree_rows(inventory()))
        finally:blob.write_bytes(saved)
    for title,patterns,expected in [('old_sparse_selects_twelve',I['source_sparse_before'],set(rows)-set(missing)),
                                    ('corrected_sparse_selects_twenty',I['source_sparse_after'],set(rows))]:
        (db/'info/sparse-checkout').write_text('\n'.join(patterns)+'\n')
        git('read-tree','-mu',root)
        files={p.relative_to(repo).as_posix() for p in repo.rglob('*') if p.is_file() and not p.is_relative_to(db)}
        check(files==expected,'Exact actual Git sparse path selection '+title)
        for path in files:check((repo/path).read_bytes()==A['source_bodies'][path].encode(),'Complete sparse checkout original bytes '+path)
        cases.append({'name':title,'status':'PASS','result':{'paths':len(files)}})
    before={'unselected/path':next(iter(rows.values()))}
    refusal('nonempty_physical_beforeimage',lambda:D.check_physical_transition(before,actual,S))
    changed=copy.deepcopy(actual);changed.pop(missing[0]);refusal('missing_typed_path',lambda:D.check_physical_transition({},changed,S))
    changed=copy.deepcopy(actual);changed[missing[0]]['bytes']+=1;refusal('wrong_selected_byte_count',lambda:D.check_physical_transition({},changed,S))
    changed=copy.deepcopy(actual);changed[missing[0]]['git_blob']='0'*40;refusal('wrong_selected_blob',lambda:D.check_physical_transition({},changed,S))
    changed=copy.deepcopy(actual);changed[missing[0]]['mode']='120000';refusal('selected_symlink_mode',lambda:D.check_physical_transition({},changed,S))
    changed=copy.deepcopy(actual);changed['unselected/path']=changed[missing[0]];refusal('unselected_extra_path',lambda:D.check_physical_transition({},changed,S))
    check(list((db/'refs').rglob('*'))==[],'No local branch or commit ref was created')
    check(D.tree_rows(inventory())==actual,'Final exact twenty unchanged')
result={'schema':'p196.fresh21.run2.local-sparse-fixture.v1','status':'PASSED','conditions':conditions,'cases':cases,
        'expected':18,'ran':len(cases),'failures':0,'errors':0,'skipped':0,'streams':streams,
        'fixture_tree':root,'input':pin(Araw),'interface':pin((ROOT/'render-interface.json').read_bytes()),
        'test_source':pin(Path(__file__).read_bytes()),'selection':I['selection'],
        'runtime_contract':I['static_files'][B.PREFIX+'canonical_delta_contract.py'],
        'qualification':'Real isolated Git objects and sparse read-tree, all twenty actual source bodies; unchanged production tree_rows and check_physical_transition. No actual Actions checkout, Lean execution, Root grant, original endpoint or project ref writes.'}
check(len(cases)==18,'Exact separate fixture case count')
result['conditions']=conditions
(ROOT/'SPARSE_FIXTURE.json').write_text(B.encoded(result))
print(B.encoded(result))
