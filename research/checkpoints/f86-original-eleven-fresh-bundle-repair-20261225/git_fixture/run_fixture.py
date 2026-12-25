import hashlib,json,os,pathlib,subprocess,time
ROOT=pathlib.Path(__file__).resolve().parent
steps=[]
def call(name,args,cwd=None):
    t=time.monotonic();p=subprocess.run(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    a=ROOT/(name+'.stdout');b=ROOT/(name+'.stderr');a.write_bytes(p.stdout);b.write_bytes(p.stderr)
    r={'name':name,'args':args,'cwd':str(cwd) if cwd else None,'returncode':p.returncode,'elapsed_seconds':time.monotonic()-t,'stdout':{'path':a.name,'bytes':len(p.stdout),'sha256':hashlib.sha256(p.stdout).hexdigest()},'stderr':{'path':b.name,'bytes':len(p.stderr),'sha256':hashlib.sha256(p.stderr).hexdigest()}}
    steps.append(r);(ROOT/'steps.json').write_text(json.dumps(steps,indent=2)+'\n');return p

def ok(name,args,cwd=None):
    p=call(name,args,cwd);assert p.returncode==0,(name,p.returncode,p.stderr.decode());return p.stdout.decode().strip()

def git(name,repo,*args):return ok(name,['git','-C',str(repo),*args])
seed=ROOT/'seed';seed.mkdir()
git('01_init',seed,'init','--initial-branch=fixture')
(seed/'source.txt').write_text('Fixture original source\n')
git('02_add',seed,'add','source.txt')
git('03_commit',seed,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','Fixture initial')
(seed/'source.txt').write_text('Fixture original source\nSecond original line\n')
git('04_add',seed,'add','source.txt')
git('05_commit',seed,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','Fixture historical base')
base=git('06_base',seed,'rev-parse','HEAD')
repo=ROOT/'shallow_detached';ok('07_clone',['git','clone','--depth','1','--no-local',seed.as_uri(),str(repo)])
git('08_detach',repo,'checkout','--detach',base)
assert git('09_shallow',repo,'rev-parse','--is-shallow-repository')=='true'
p=call('10_symbolic_ref',['git','-C',str(repo),'symbolic-ref','-q','HEAD']);assert p.returncode==1
(repo/'temporary_selector.json').write_text('{"fixture_only":true}\n')
git('11_add_selector',repo,'add','temporary_selector.json')
git('12_commit_selector',repo,'-c','user.name=Fixture','-c','user.email=fixture@example.invalid','commit','-m','Fixture temporary selector')
head=git('13_head',repo,'rev-parse','HEAD');assert head!=base
assert git('14_parent',repo,'rev-list','--parents','-n','1',head)==head+' '+base
before=git('15_tree_before',repo,'rev-parse','HEAD^{tree}')
old=call('16_raw_oid_range',['git','-C',str(repo),'bundle','create',str(ROOT/'raw_oid.bundle'),base+'..'+head]);assert old.returncode==128 and b'Refusing to create empty bundle' in old.stderr
new=call('17_named_head_range',['git','-C',str(repo),'bundle','create',str(ROOT/'named_head.bundle'),base+'..HEAD']);assert new.returncode==0,new.stderr
listing=git('18_list_heads',repo,'bundle','list-heads',str(ROOT/'named_head.bundle'));assert listing==head+' HEAD'
git('19_verify',repo,'bundle','verify',str(ROOT/'named_head.bundle'))
assert git('20_head_after',repo,'rev-parse','HEAD')==head
assert git('21_tree_after',repo,'rev-parse','HEAD^{tree}')==before
assert git('22_status_after',repo,'status','--porcelain=v1','--untracked-files=all')==''
consumer=ROOT/'consumer';ok('23_consumer_clone',['git','clone','--depth','1','--no-local',seed.as_uri(),str(consumer)])
git('24_consumer_verify',consumer,'bundle','verify',str(ROOT/'named_head.bundle'))
git('25_consumer_fetch',consumer,'fetch',str(ROOT/'named_head.bundle'),'HEAD')
assert git('26_consumer_commit',consumer,'rev-parse','FETCH_HEAD')==head
assert git('27_consumer_tree',consumer,'rev-parse','FETCH_HEAD^{tree}')==before
assert git('28_consumer_selector',consumer,'show','FETCH_HEAD:temporary_selector.json')=='{"fixture_only":true}'
report={'schema':'f86-isolated-git-bundle-fixture/v1','status':'PASS_RAW_OID_FAILURE_NAMED_HEAD_RETENTION','scope':'Tiny isolated Git metadata fixture only; no project, Lean, verifier, theorem, cache or numerical execution.','base':base,'prepared_commit':head,'prepared_tree':before,'shallow_detached_start':True,'raw_oid_exit':old.returncode,'named_head_exit':new.returncode,'named_head_bundle_sha256':hashlib.sha256((ROOT/'named_head.bundle').read_bytes()).hexdigest(),'bundle_list_heads':listing,'bundle_verified_and_imported_against_original_base':True,'source_head_tree_clean_unchanged':True,'steps':steps}
(ROOT/'FIXTURE_RECEIPT.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='steps'},indent=2))
