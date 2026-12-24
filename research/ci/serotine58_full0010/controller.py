"""Exact accepted-object intake; new targets use the unchanged d13 proof gate."""
from pathlib import Path, PurePosixPath
import argparse, base64, gzip, hashlib, importlib.util, json, os, re, shutil, signal, subprocess, time, traceback

BRANCH='research/serotine58-full0010-verify-20261224'
UTILITY_SHA='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
LIMITS={'cpu_affinity_count':1,'threads':1,'address_space_bytes':8*1024**3,
        'proof_action_cpu_seconds':1200,'proof_action_wall_seconds':1210,'workflow_attempt_must_equal':1}
CHECKPOINT_WALL_SECONDS=180
FINALIZATION_RESERVE_SECONDS=CHECKPOINT_WALL_SECONDS+60
MODULE_RESERVE_SECONDS=4*1210+5*CHECKPOINT_WALL_SECONDS+FINALIZATION_RESERVE_SECONDS
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p): return json.loads(Path(p).read_text())
def at(root,name):
    p=PurePosixPath(name);assert not p.is_absolute() and '..' not in p.parts
    return root.joinpath(*p.parts)
def atomic(p,value):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True);q=p.with_name(p.name+'.tmp')
    q.write_text(json.dumps(value,indent=2)+'\n');q.replace(p)
def imports(p): return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',Path(p).read_text(),re.M)

def validate(repo,plan):
    assert plan['branch']==BRANCH and plan['limits']==LIMITS
    assert sha(Path(__file__))==plan['controller_sha256']
    assert sha(at(repo,plan['utility_path']))==plan['utility_sha256']==UTILITY_SHA
    for name,b in plan['input_files'].items():
        p=at(repo,name);assert p.is_file() and not p.is_symlink(),name
        raw=p.read_bytes()
        assert len(raw)==b['bytes'] and hashlib.sha256(raw).hexdigest()==b['sha256'] and blob(raw)==b['git_blob'],name
    ready=set(plan['accepted_modules']);order=plan['target_order']
    assert len(ready)==plan['scope']['accepted_inputs'] and ready
    assert len(order)==len(set(order))==len(plan['targets'])==plan['scope']['pending_new_targets']
    assert set(order)==set(plan['targets']) and not ready.intersection(order)
    assert ready=={'P196.Foundations.LychrelDigitSums'}
    assert order==['P196.Direct196Nongrowth.Full000010NeutralControl']
    assert plan['scope']['pending_new_targets']==1 and plan['scope']['endpoints']==3
    for name,b in plan['accepted_modules'].items():
        p=at(repo,b['source_file'])
        assert sha(p)==b['source_sha256'] and blob(p.read_bytes())==b['source_git_blob']
        assert imports(p)==b['imports'] and all(d in ready for d in b['imports'] if d.startswith('P196.'))
    for name in order:
        b=plan['targets'][name];p=at(repo,b['source_file'])
        assert re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+',name)
        assert sha(p)==b['source_sha256'] and blob(p.read_bytes())==b['source_git_blob']
        assert imports(p)==b['imports'] and all(d in ready for d in b['imports'] if d.startswith('P196.')),(name,'future import')
        assert b['endpoints']==[
            'Direct196Nongrowth.Full000010NeutralControl.trace_first_hit',
            'Direct196Nongrowth.Full000010NeutralControl.canonical_width_carry_columns',
            'Direct196Nongrowth.Full000010NeutralControl.mod99_phase_control']
        assert re.findall(r'^\s*#print\s+axioms\s+(\S+)\s*$',p.read_text(),re.M)==b['endpoints']
        audit_file=b['intended_type_audit_file']
        assert audit_file in plan['input_files']
        audit=at(repo,audit_file)
        assert imports(audit)==[name]
        assert re.findall(r'^\s*#print\s+axioms\s+(\S+)\s*$',audit.read_text(),re.M)==b['endpoints']
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',audit.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',p.read_text())
        assert b['kind'] in ('proof','literal-definitions-only','data-and-core-bound-zero-cover')
        assert b['new_mathematical_credit'] is (b['kind']!='literal-definitions-only')
        ready.add(name)

def prepare(repo,plan,pins,out):
    assert not out.exists(),'Never overwrite an earlier intake or gate'
    validate(repo,plan);out.mkdir(parents=True);payload=out/'payload'
    (payload/'lib').mkdir(parents=True);(payload/'sources').mkdir()
    for name,b in plan['accepted_modules'].items():
        src=at(payload,b['source']);src.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(at(repo,b['source_file']),src);src.chmod(0o444)
        enc=at(repo,b['object_transport']).read_bytes()
        assert hashlib.sha256(enc).hexdigest()==b['object_transport_sha256'] and blob(enc)==b['object_transport_git_blob']
        assert b['object_encoding']=='gzip-base64'
        raw=gzip.decompress(base64.b64decode(b''.join(enc.split()),validate=True))
        assert len(raw)==b['object_bytes'] and hashlib.sha256(raw).hexdigest()==b['object_sha256']
        obj=at(payload,b['object']);obj.parent.mkdir(parents=True,exist_ok=True);obj.write_bytes(raw);obj.chmod(0o444)
    for name in plan['target_order']:
        b=plan['targets'][name];src=at(payload,b['source']);src.parent.mkdir(parents=True,exist_ok=True)
        assert not src.exists() and not at(payload,b['object']).exists()
        shutil.copyfile(at(repo,b['source_file']),src);src.chmod(0o444)
    for source,name in [(pins,'source_pins.json'),(Path(__file__),'controller.py'),
      (at(repo,plan['utility_path']),'gate_utility.py'),
      (at(repo,plan['control_path']+'/inputs/prior-evidence.json'),'prior-evidence.json')]:
        shutil.copyfile(source,out/name)
    atomic(out/'intake.json',{'status':'passed','source_pins_sha256':sha(pins),
      'accepted_modules':plan['accepted_modules'],'accepted_pairs':len(plan['accepted_modules']),'pending_targets':plan['target_order'],
      'compilers_invoked':0,'checkers_invoked':0,'graph_queries_invoked':0,
      'scope':'Exact copy-only accepted source/object intake. All new targets remain uncompiled.'})

def publish_checkpoint(repo,plan,out,node,payload,module,record,phase,sequence,published_count):
    """Bound the entire publication, including snapshot preparation and Git operations."""
    old_handler=signal.getsignal(signal.SIGALRM)
    assert signal.getitimer(signal.ITIMER_REAL)==(0.0,0.0),'Unexpected active wall timer'
    def expired(signum,frame):raise TimeoutError('Checkpoint exceeded its total wall deadline')
    signal.signal(signal.SIGALRM,expired);signal.setitimer(signal.ITIMER_REAL,CHECKPOINT_WALL_SECONDS)
    deadline=time.monotonic()+CHECKPOINT_WALL_SECONDS
    try:
        return _publish_checkpoint(repo,plan,out,node,payload,module,record,phase,sequence,published_count,deadline)
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL,0)
        atomic(out/'checkpoint-publication-failure.json',{'status':'publication_failed_no_retry',
          'phase':phase,'sequence':sequence,'module':module,'error':repr(error),
          'checkpoint_wall_limit_seconds':CHECKPOINT_WALL_SECONDS})
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,old_handler)

def _publish_checkpoint(repo,plan,out,node,payload,module,record,phase,sequence,published_count,deadline):
    """Publish all new exact evidence using a temporary index and nonforce push."""
    run_id=os.environ['GITHUB_RUN_ID'];attempt=os.environ['GITHUB_RUN_ATTEMPT']
    assert run_id.isdigit() and attempt=='1'
    prefix='reports/research/Serotine58Full000010/'+run_id+'_'+attempt
    names=record['completed_targets'][published_count:]
    if module is not None and module not in names:names=names+[module]
    snapshots={};objects={}
    for name in names:
        b=plan['targets'][name];base=prefix+'/modules/'+name.replace('.','/')
        evidence=node if name==module else (out/record['targets'][name]['receipt']).parent
        for p in evidence.rglob('*'):
            if p.is_file():
                relative_name=p.relative_to(evidence).as_posix()
                if p.suffix=='.lean':relative_name+='.txt'
                snapshots[base+'/evidence/'+relative_name]=p.read_bytes()
        source=at(payload,b['source']).read_bytes()
        assert hashlib.sha256(source).hexdigest()==b['source_sha256'],(name,'snapshot source changed')
        assert blob(source)==b['source_git_blob'],(name,'snapshot source blob changed')
        snapshots[base+'/source.lean.txt']=source
        obj=at(payload,b['object'])
        if obj.is_file():
            raw=obj.read_bytes();encoded=base64.b64encode(gzip.compress(raw,mtime=0))+b'\n'
            fully_accepted=record['targets'].get(name,{}).get('status')=='passed'
            if fully_accepted:
                accepted=record['targets'][name]
                assert hashlib.sha256(raw).hexdigest()==accepted['object_sha256'],(name,'accepted snapshot object changed')
                assert len(raw)==accepted['object_bytes'],(name,'accepted snapshot object size changed')
            snapshots[base+'/object.olean.gz.b64']=encoded
            objects[name]={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),
              'transport_sha256':hashlib.sha256(encoded).hexdigest(),
              'fully_accepted':fully_accepted}
        else:assert record['targets'].get(name,{}).get('status')!='passed',(name,'accepted snapshot object missing')
    for name in ('execution.json','accepted_modules.json','source_pins.json','intake.json'):
        p=out/name
        if p.is_file():snapshots[prefix+'/state/'+name]=p.read_bytes()
    checkpoint={'source_commit':record['source_commit'],'module':module,'phase':phase,
      'completed_targets':record['completed_targets'],'new_objects':objects,
      'files':{p:{'sha256':hashlib.sha256(b).hexdigest(),'git_blob':blob(b),'bytes':len(b)} for p,b in snapshots.items()},
      'scope':'Only fully_accepted modules passed all three proof actions; partial objects remain unaccepted.'}
    snapshots[prefix+'/checkpoints/'+str(sequence).zfill(6)+'.json']=(json.dumps(checkpoint,indent=2)+'\n').encode()
    assert all(p.startswith(prefix+'/') for p in snapshots)
    token=os.environ['GITHUB_TOKEN'];assert token,'Checkpoint token unavailable'
    git_env={key:value for key,value in os.environ.items() if not key.startswith(('GIT_','ACTIONS_'))
             and key not in ('GITHUB_TOKEN','GH_TOKEN')}
    git_env.update(GIT_INDEX_FILE=str(out/'checkpoint.index'),GIT_TERMINAL_PROMPT='0',
      GIT_AUTHOR_NAME='github-actions[bot]',GIT_AUTHOR_EMAIL='41898282+github-actions[bot]@users.noreply.github.com',
      GIT_COMMITTER_NAME='github-actions[bot]',GIT_COMMITTER_EMAIL='41898282+github-actions[bot]@users.noreply.github.com',
      GIT_CONFIG_NOSYSTEM='1',GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_COUNT='1',
      GIT_CONFIG_KEY_0='http.https://github.com/.extraheader',
      GIT_CONFIG_VALUE_0='AUTHORIZATION: basic '+base64.b64encode(('x-access-token:'+token).encode()).decode())
    def git(args,data=None):
        remaining=deadline-time.monotonic()
        if remaining<=0:raise TimeoutError('Checkpoint wall deadline exhausted')
        process=subprocess.Popen(['git']+args,cwd=repo,env=git_env,stdin=subprocess.PIPE,
          stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
        try:
            output,error=process.communicate(data,timeout=remaining)
        except BaseException:
            if process.poll() is None:os.killpg(process.pid,signal.SIGKILL)
            process.wait();raise
        if process.returncode!=0:raise subprocess.CalledProcessError(process.returncode,['git']+args,output,error)
        return output.decode().strip()
    git(['fetch','--no-tags','--depth=1','origin','refs/heads/'+BRANCH])
    parent=git(['rev-parse','FETCH_HEAD'])
    expected=record.get('last_remote_checkpoint_commit',record['source_commit'])
    if parent!=expected:
        changed=git(['diff-tree','--no-commit-id','--name-only','-r',expected,parent]).splitlines()
        atomic(out/'checkpoint-ref-conflict.json',{'status':'conflict_inspected_no_push','expected':expected,
          'observed':parent,'changed_paths':changed,'action':'Preserve artifact; root must reconcile before continuation.'})
        raise RuntimeError('Unseen remote branch tip inspected; no checkpoint ref update attempted')
    git(['read-tree',parent]);entries=[]
    for name,data in snapshots.items():
        identity=git(['hash-object','-w','--stdin'],data);assert identity==blob(data)
        entries.append(('100644 '+identity+'\t'+name+'\0').encode())
    git(['update-index','-z','--index-info'],b''.join(entries));tree=git(['write-tree'])
    changed=git(['diff-tree','--no-commit-id','--name-only','-r',parent,tree]).splitlines()
    assert all(p.startswith(prefix+'/') for p in changed),'Checkpoint attempted to change nonreport content'
    commit=git(['commit-tree',tree,'-p',parent],('Checkpoint full000010 '+phase+'\n').encode())
    try:git(['push','origin',commit+':refs/heads/'+BRANCH])
    except BaseException as error:
        atomic(out/'checkpoint-push-failure.json',{'status':'nonforce_push_failed','expected_parent':parent,
          'prepared_commit':commit,'exit_code':getattr(error,'returncode',None),'retried':False})
        raise RuntimeError('Nonforce checkpoint push failed; no blind retry; preserve artifact') from error
    atomic(out/('remote-checkpoint-'+str(sequence).zfill(6)+'.json'),{'status':'passed','commit':commit,
      'parent':parent,'phase':phase,'new_modules':names,'nonforce_push':True,'report_prefix':prefix})
    print(json.dumps({'remote_checkpoint_commit':commit,'phase':phase,'new_modules':len(names)}),flush=True)
    return commit

def run(repo,plan,pins,out,compiler,checker):
    assert os.environ.get('GITHUB_ACTIONS')=='true','Proof mode requires isolated GitHub Actions'
    assert os.environ['GITHUB_REF_NAME']==BRANCH and os.environ['GITHUB_RUN_ATTEMPT']=='1'
    assert os.environ['PINS_SHA256']==sha(pins)==sha(out/'source_pins.json')
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==os.environ['GITHUB_SHA']
    commit_text=subprocess.check_output(['git','cat-file','-p','HEAD'],cwd=repo,text=True)
    assert re.findall(r'^parent ([0-9a-f]{40})$',commit_text,re.M)==[plan['base_commit']]
    assert sha(compiler)==plan['runtime']['compiler_sha256'] and sha(checker)==plan['runtime']['checker_sha256']
    checker_root=checker.parent.parent.parent.parent
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=checker_root,text=True).strip()==plan['runtime']['checker_commit']
    assert subprocess.check_output(['git','remote','get-url','origin'],cwd=checker_root,text=True).strip().removesuffix('.git')=='https://github.com/leanprover/lean4checker'
    subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=checker_root,check=True)
    credentials=subprocess.run(['git','config','--local','--get-regexp','^http\\..*\\.extraheader$'],
      cwd=repo,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    assert credentials.returncode==1,'Checkout persisted an authentication header'
    assert read(out/'intake.json')['status']=='passed'
    utility_path=at(repo,plan['utility_path']);assert sha(utility_path)==UTILITY_SHA
    spec=importlib.util.spec_from_file_location('unchanged_d13_gate',utility_path)
    util=importlib.util.module_from_spec(spec);spec.loader.exec_module(util)
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    env=dict(os.environ)
    for key in ('GH_TOKEN','GITHUB_TOKEN','ACTIONS_RUNTIME_TOKEN','ACTIONS_ID_TOKEN_REQUEST_TOKEN',
                'PYTHONPATH','PYTHONHOME','LEAN_PATH','LEAN_SYSROOT'): env.pop(key,None)
    for key in list(env):
        if key.startswith('GIT_'):env.pop(key)
    payload=out/'payload'
    env.update(LEAN_NUM_THREADS='1',LEAN_PATH=str(payload/'lib'),LEAN_SYSROOT=str(compiler.parent.parent),
      PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',ELAN_TOOLCHAIN='leanprover/lean4:v4.19.0')
    env['PATH']=str(compiler.parent)+':'+env.get('PATH','')
    record={'schema':1,'status':'running','source_commit':os.environ['GITHUB_SHA'],
      'workflow_run':os.environ['GITHUB_RUN_ID'],'workflow_attempt':1,'source_pins_sha256':sha(pins),
      'accepted_input_pairs':len(plan['accepted_modules']),'existing_pairs_compilation':False,'existing_pairs_replay':False,
      'graph_generation':False,'canonical_main_acceptance':False,'p196_status':'UNDECIDED',
      'checkpoint_wall_limit_seconds':CHECKPOINT_WALL_SECONDS,'module_admission_reserve_seconds':MODULE_RESERVE_SECONDS,
      'finalization_reserve_seconds':FINALIZATION_RESERVE_SECONDS,
      'completed_targets':[],'targets':{},'queued_targets':plan['target_order'][:]}
    master=out/'execution.json';atomic(master,record)
    completed={};ready=dict(plan['accepted_modules']);started=time.monotonic()
    last_checkpoint=started;checkpoint_sequence=0;published_count=0
    active_module=None;active_node=None
    major={'StationaryTripleCheckedGraphFactory','StationaryTripleRankData',
           'StationaryTripleRankBoundsComplete','StationaryTripleRankEdgesAll'}
    def checkpoint(phase):
        nonlocal last_checkpoint,checkpoint_sequence,published_count
        checkpoint_sequence+=1;atomic(master,record);atomic(out/'accepted_modules.json',ready)
        record['last_remote_checkpoint_commit']=publish_checkpoint(repo,plan,out,active_node,payload,active_module,
          record,phase,checkpoint_sequence,published_count)
        last_checkpoint=time.monotonic();published_count=len(record['completed_targets']);atomic(master,record)
    def check(current):
        validate(repo,plan)
        assert sha(pins)==os.environ['PINS_SHA256']==sha(out/'source_pins.json')
        assert sha(compiler)==plan['runtime']['compiler_sha256'] and sha(checker)==plan['runtime']['checker_sha256']
        expected={b['object']:b['object_sha256'] for b in plan['accepted_modules'].values()}
        for name,value in dict(completed,**current).items(): expected[plan['targets'][name]['object']]=value
        for name,b in dict(plan['accepted_modules'],**plan['targets']).items(): assert sha(at(payload,b['source']))==b['source_sha256']
        actual={p.relative_to(payload).as_posix():sha(p) for p in (payload/'lib').rglob('*.olean')}
        assert actual==expected,'Unexpected, missing, or modified object in the import root'
    try:
        for index,name in enumerate(plan['target_order']):
            if time.monotonic()-started+MODULE_RESERVE_SECONDS>plan['gate_wall_budget_seconds']:
                record.update(status='paused_at_module_boundary',pause_reason='Reserve unchanged proof actions, bounded checkpoints, and finalization.')
                break
            b=plan['targets'][name];assert all(d in ready for d in b['imports'] if d.startswith('P196.'))
            node=out/'targets'/(str(index).zfill(3)+'_'+name.replace('.','_'));node.mkdir(parents=True,exist_ok=False)
            active_module=name;active_node=node
            local={'status':'running','targets':{},'actions':[],'completed_targets':[],
              'source_commit':os.environ['GITHUB_SHA'],'global_index':index,'classification':b['kind']}
            generated={};receipt=node/'execution.json';atomic(receipt,local)
            typed_action=None
            def execute(action_name,argv,action_out,action_env,cwd,wall=1210):
                nonlocal typed_action
                action=util.run(action_name,argv,action_out,action_env,cwd,wall)
                # Complete the explicit imported-type audit before the unchanged
                # utility can assign its first accepted status to this target.
                if action_name=='audit-imported-endpoints-0' and action['status']=='passed' and action['exit_code']==0:
                    target=local['targets'][name]
                    target['endpoint_audit']=action
                    try:
                        observed=util.audit_axioms(Path(action['log']).read_text(),b['endpoints'])
                        assert observed==target['build_axioms']
                        assert sha(Path(argv[-1]))==target['audit_source_sha256']
                        check(generated)
                        audit_source=at(repo,b['intended_type_audit_file'])
                        audit_binding=plan['input_files'][b['intended_type_audit_file']]
                        audit=node/'ImportedIntendedTypes.lean'
                        assert not audit.exists()
                        shutil.copyfile(audit_source,audit)
                        assert sha(audit)==audit_binding['sha256'] and blob(audit.read_bytes())==audit_binding['git_blob']
                        command=[str(compiler),'-j1','-DwarningAsError=true',str(audit)]
                        target.update(status='three_stages_pass_intended_type_audit_pending',stage='imported_intended_type_audit')
                        target['intended_type_audit']={'status':'pending','source_file':b['intended_type_audit_file'],
                            'source_sha256':sha(audit),'source_git_blob':blob(audit.read_bytes()),
                            'command':command,'endpoints':b['endpoints'],
                            'object_sha256_before':sha(at(payload,b['object']))}
                        atomic(node/'target-0.json',target);atomic(receipt,local)
                        typed_action=util.run('audit-imported-intended-types-0',command,node,env,payload/'sources',1210)
                        typed=target['intended_type_audit'];typed['action']=typed_action
                        typed['object_sha256_after']=sha(at(payload,b['object']))
                        typed['status']='action_finished_binding_pending'
                        atomic(node/'target-0.json',target);atomic(receipt,local)
                        assert typed_action['status']=='passed' and typed_action['exit_code']==0,('Intended-type audit failed',name)
                        typed['axioms']=util.audit_axioms(Path(typed_action['log']).read_text(),b['endpoints'])
                        assert typed['axioms']==observed
                        assert typed['object_sha256_before']==typed['object_sha256_after']==generated[name]
                        assert sha(audit)==audit_binding['sha256'] and blob(audit.read_bytes())==audit_binding['git_blob']
                        check(generated)
                        typed.update(status='passed',source_unchanged=True,object_unchanged=True)
                        atomic(node/'target-0.json',target);atomic(receipt,local)
                    except BaseException as error:
                        local['actions'].append(action)
                        if typed_action is not None:local['actions'].append(typed_action)
                        target.setdefault('intended_type_audit',{}).update(status='failed',error=repr(error))
                        atomic(node/'target-0.json',target);atomic(receipt,local)
                        raise
                if time.monotonic()-last_checkpoint>=900:checkpoint('partial-after-'+action_name)
                return action
            try:
                config={'modules':ready,'targets':{name:b},'target_order':[name]}
                util.run_targets(config,node,payload,compiler,checker,env,receipt,local,generated,
                                 lambda:check(generated),execute=execute)
                assert local['completed_targets']==[name] and local['targets'][name]['status']=='passed'
                assert typed_action is not None and local['targets'][name]['intended_type_audit']['status']=='passed'
                local['actions'].append(typed_action)
                assert len(local['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 for a in local['actions'])
                local['status']='passed';atomic(receipt,local);completed.update(generated)
                ready[name]=dict(b,object_sha256=generated[name]);record['completed_targets'].append(name)
                record['targets'][name]={'status':'passed','source_sha256':b['source_sha256'],
                  'object_sha256':generated[name],'object_bytes':at(payload,b['object']).stat().st_size,
                  'receipt':receipt.relative_to(out).as_posix(),'receipt_sha256':sha(receipt),
                  'kind':b['kind'],'new_mathematical_credit':b['new_mathematical_credit']}
                record['queued_targets']=plan['target_order'][len(record['completed_targets']):]
                if name.rsplit('.',1)[-1] in major or time.monotonic()-last_checkpoint>=900:
                    checkpoint('major-group' if name.rsplit('.',1)[-1] in major else 'periodic')
            except BaseException as error:
                record.update(status='failed',error=repr(error))
                if name in completed:
                    local['publication_error']=repr(error);atomic(receipt,local)
                    record['targets'][name]['receipt_sha256']=sha(receipt)
                    record['targets'][name]['publication_error']=repr(error)
                else:
                    local.update(status='failed',error=repr(error));atomic(receipt,local)
                    record['targets'][name]={'status':'failed','receipt':receipt.relative_to(out).as_posix(),
                                            'receipt_sha256':sha(receipt),'error':repr(error)}
                if not (out/'checkpoint-publication-failure.json').exists():
                    try:checkpoint('failure')
                    except BaseException as checkpoint_error:record['checkpoint_error']=repr(checkpoint_error)
                raise
            finally:
                record['queued_targets']=plan['target_order'][len(record['completed_targets']):]
                atomic(master,record);atomic(out/'accepted_modules.json',ready)
        else: record['status']='passed'
        check({})
        checkpoint('final-completion' if record['status']=='passed' else 'module-boundary-pause')
    except BaseException as error:
        record.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
    finally:
        record['elapsed_seconds']=time.monotonic()-started;atomic(master,record)
        atomic(out/'artifact_files.json',{p.relative_to(out).as_posix():{'bytes':p.stat().st_size,'sha256':sha(p)}
          for p in out.rglob('*') if p.is_file() and p.name!='artifact_files.json'})
    print(json.dumps({'status':record['status'],'completed':len(record['completed_targets']),
      'queued':len(record['queued_targets']),'p196_status':'UNDECIDED'}),flush=True)
    if record['status']!='passed':raise SystemExit(2)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--pins',required=True);ap.add_argument('--out',required=True)
    ap.add_argument('--repo',default='.');ap.add_argument('--prepare-only',action='store_true')
    ap.add_argument('--compiler');ap.add_argument('--checker');a=ap.parse_args()
    if not __debug__: raise RuntimeError('Python optimization is forbidden')
    repo=Path(a.repo).resolve();pins=Path(a.pins).resolve();out=Path(a.out).resolve();plan=read(pins)
    if a.prepare_only:
        prepare(repo,plan,pins,out)
        print(json.dumps({'status':'COPY_ONLY_PREFLIGHT_PASS','accepted':len(plan['accepted_modules']),'new_targets':len(plan['target_order']),
                          'compiler_invocations':0,'checker_invocations':0}))
    else:
        assert a.compiler and a.checker
        run(repo,plan,pins,out,Path(a.compiler).resolve(),Path(a.checker).resolve())
if __name__=='__main__': main()
