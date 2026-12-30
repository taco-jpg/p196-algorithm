"""One authorized standalone original; no retries, downloads or P196 donors."""
from pathlib import Path
import ast
import contextlib
import datetime
import hashlib
import importlib.util
import json
import os
import re
import resource
import shutil
import stat
import sys

sys.dont_write_bytecode=True
WORK=Path('/tmp/p196-ffba-b537-scalar-native05')
PACKET=Path('/tmp/p196-ffba-native737-2rpccpm5/packet')
SOURCE=Path('/tmp/p196-ffba-b537-continuation/repairs/scalar-source03/P196/UniformCapLeftTailDynamics/RootEightB537Q11ZeroHeadScalar.lean')
MODULE='P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar'
SOURCE_SHA='18b75bdb7d390daa72327c7698e5e475a58e697dcef1150ce61a9e549c77326d'
SOURCE_GIT='3e986d6971b003ff9ea01a9603997828869ce7de'
SOURCE_COMMIT='85bd53e3c3440f423673b4b5bfd44b3418835a55'
BUILDER_SHA='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
RUNTIME=Path('/workspace/shared/p196-d13-recovery644/runtime')
RUNTIME_MANIFEST=RUNTIME.parent/'files_manifest.json'
RESTORE=RUNTIME.parent/'RUNTIME_RESTORE_RECEIPT.json'
RESTORE_SHA='55ed19dd496aa538e4f1db9093159ab7275c8946f7d0f61224f972980cb55c5c'
LEAN_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
AUDITS=['_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_low_aligned_linear', '_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_last_head_le_eight', '_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_source_head_le_eight', '_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_positive_image_linear_transition', '_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_last_head_linear_cases', '_private.P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroHeadScalar.0.UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.zero_two_step_head_cases', 'UniformCapLeftTailDynamics.B537Q11ZeroHeadScalar.b537_zero_three_map_heads_scalar']

def require(ok,message):
    if not ok:raise ValueError(message)
def digest(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
    return h.hexdigest()
def read(path):return json.loads(path.read_bytes())
def write(path,value,exclusive=False):
    data=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    flags=os.O_WRONLY|os.O_CREAT|os.O_NOFOLLOW|(os.O_EXCL if exclusive else os.O_TRUNC)
    with os.fdopen(os.open(path,flags,0o600),'wb') as f:
        f.write(data);f.flush();os.fsync(f.fileno())
    fd=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
    try:os.fsync(fd)
    finally:os.close(fd)
def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);saved=sys.argv
    try:
        sys.argv=[str(path)];spec.loader.exec_module(mod)
    finally:sys.argv=saved
    return mod

def run():
    require(sys.argv[1:]==['--execute-once'],'Explicit authorized once invocation required')
    require(not os.path.lexists(WORK),'Original work already exists; no retry')
    require(digest(SOURCE)==SOURCE_SHA and SOURCE.stat().st_size==6901,'Published source differs')
    source_bytes=SOURCE.read_bytes()
    require(hashlib.sha1(b'blob '+str(len(source_bytes)).encode()+b'\0'+source_bytes).hexdigest()==SOURCE_GIT,'Published source Git identity differs')
    require(digest(PACKET/'trusted_build.py')==BUILDER_SHA,'Trusted builder differs')
    manifest=read(PACKET/'MANIFEST.json')
    for name in ['run_new.py','trusted_build.py','install_runtime36.py']:
        row=next(r for r in manifest['files'] if r['path']==name)
        require(digest(PACKET/name)==row['sha256'] and (PACKET/name).stat().st_size==row['bytes'],'Pinned control differs')
    require(digest(PACKET/'MANIFEST.json')=='59072d9808018c552198664772acde5eec2873765369cb87d37aaa4c7dd39006','Frozen manifest differs')
    text=source_bytes.decode()
    require(re.findall(r'^import ([A-Za-z0-9_.]+)$',text,re.M)==['Std','Lean.Elab.Tactic.Omega'],'Only Std/Omega imports permitted')
    require(len(re.findall(r'^theorem ',text,re.M))==1 and
            re.findall(r'^private theorem ([A-Za-z0-9_]+)',text,re.M)==[name.rsplit('.',1)[1] for name in AUDITS[:-1]] and
            re.findall(r'^#print axioms (.+)$',text,re.M)==[name.rsplit('.',1)[1] for name in AUDITS] and
            not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',text) and
            'set_option maxHeartbeats 4000000' in text and 'set_option autoImplicit false' in text,'Exact seven-body audit scope differs')
    WORK.mkdir(mode=0o700);root=WORK/'lean';evidence=WORK/'evidence';root.mkdir();evidence.mkdir()
    (evidence/'controller.py').write_bytes(Path(__file__).read_bytes())
    (evidence/'trusted_build.py').write_bytes((PACKET/'trusted_build.py').read_bytes())
    report={'schema':'p196-b537-scalar-local-original/v1','status':'PREPARING','module':MODULE,
       'source_git_blob':SOURCE_GIT,'source_sha256':SOURCE_SHA,'source_commit':SOURCE_COMMIT,
       'source_publication_path':'research/checkpoints/ffba-left-tail-verified52/root322-scalar-small-contexts-20261223/source/P196/UniformCapLeftTailDynamics/RootEightB537Q11ZeroHeadScalar.lean',
       'context':'LOCAL_STANDALONE_NOT_GITHUB_RUN','builder_calls':0,'accepted_P196_compile_calls':0,
       'accepted_P196_replay_calls':0,'native737_calls':0,'automatic_retry':False,'root_intake_pending':True,
       'prior_preflight_result_sha256':'9c4d66925da21eb26bf9d79fc9c8d9c3e293ec07dc22b00fb34fac9df7c4b0bf',
       'prior_compile_result_sha256':'77f971137bbebc301b998dd2a59b15e929588d849b85559e646d0ba7ebd73ab4',
       'prior_compile_log_sha256':'40cc40b2f1913aa9f1a8785f9eecbe36157de794eac9f4168ab811f82a69e9bb',
       'prior_compile_source_git_blob':'58bc68aae60f231646b06aac4dcec25adb5a4269',
       'resource_scope':'SCALAR_ONLY_STRICTER_ADDRESS_SPACE_NOT_NATIVE737',
       'effective_address_space_bytes':2147483648,'pre_build_available_bytes':2415919104,
       'receipt_journal':[],'controller_sha256':digest(Path(__file__)),'trusted_builder_sha256':BUILDER_SHA}
    write(evidence/'result.json',report)
    code=1;runtime_before=None;verifier=None;rows=None;directories=None;staged=None
    try:
        require(digest(RESTORE)==RESTORE_SHA,'Original runtime restoration receipt differs')
        restore=read(RESTORE)
        require(restore['status']=='ALL5116_ORIGINAL_ENTRIES_VERIFIED' and restore['proof_compiles']==restore['proof_replays']==0 and
                restore['root']==str(RUNTIME) and restore['old_invocation_repeated'] is False,'Runtime restoration scope differs')
        verifier=load(PACKET/'install_runtime36.py','scalar_runtime_readonly_verifier')
        _,rows,directories=verifier.validate_manifest(RUNTIME_MANIFEST.read_bytes())
        runtime_before=verifier.inspect_tree(RUNTIME,rows,directories)
        write(evidence/'runtime_before.json',runtime_before)
        controls=load(PACKET/'run_new.py','scalar_exact_original_gate_helpers')
        require(controls.memory_available()>=2415919104,'Insufficient scalar-only pre-build memory')
        runtime={'root':str(RUNTIME),'lean':str(RUNTIME/'lean4/bin/lean'),'checker':str(RUNTIME/'checker/.lake/build/bin/lean4checker'),
                 'lean_sha256':LEAN_SHA,'checker_sha256':CHECKER_SHA}
        controls.inspect_tools({'runtime':runtime})
        staged=root/(MODULE.replace('.','/')+'.lean');staged.parent.mkdir(parents=True)
        with staged.open('xb') as f:f.write(source_bytes)
        staged.chmod(0o444)
        require(digest(staged)==SOURCE_SHA and stat.S_IMODE(staged.stat().st_mode)==0o444 and not staged.with_suffix('.olean').exists(),'Fresh readonly target differs')
        builder=load(PACKET/'trusted_build.py','scalar_exact_trusted_builder')
        builder.ROOT=root;builder.RUNTIME=RUNTIME
        builder.LEAN=Path(runtime['lean']);builder.CHECKER=Path(runtime['checker'])
        env=dict(os.environ,LEAN_PATH=str(root),LEAN_SYSROOT=str(RUNTIME/'lean4'),LEAN_NUM_THREADS='1')
        env.pop('P196_GITHUB_TOKEN',None);env.pop('GITHUB_TOKEN',None)
        builder.ENV=env
        original_limits=builder.limits
        def scalar_limits():
            original_limits()
            resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
        builder.limits=scalar_limits
        original_atomic=builder.atomic_json
        def journal_atomic(path,value):
            original_atomic(path,value)
            if path.name=='receipt.json':
                snapshot=read(path)
                record=evidence/('receipt_event_'+str(len(report['receipt_journal'])+1).zfill(3)+'.json')
                write(record,snapshot,exclusive=True)
                report['receipt_journal'].append({'path':str(record),'sha256':digest(record),'steps':len(snapshot['steps']),
                    'object_sha256':snapshot.get('olean_sha256'),'passed':snapshot['passed']})
        builder.atomic_json=journal_atomic
        intent={'schema':'p196-b537-scalar-local-once-intent/v1','module':MODULE,'source_commit':SOURCE_COMMIT,
                'source_git_blob':SOURCE_GIT,'source_sha256':SOURCE_SHA,'controller_sha256':report['controller_sha256'],
                'builder_sha256':BUILDER_SHA,'runtime':runtime,'runtime_restore_sha256':RESTORE_SHA,
                'expected_audits':AUDITS,'work':str(WORK),'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
                'resources':{'address_space_bytes':2147483648,'pre_build_available_bytes':2415919104,'cpu_seconds':1200,'wall_seconds':1200,'heartbeats':4000000,'lean_flag':'-j1','cpu_affinity_slots':1},
                'resource_wrapper':'Original trusted limits execute first; RLIMIT_AS soft and hard are then tightened to 2 GiB for each compile/replay child. Trusted builder file is unchanged; Native737 is unchanged.',
                'receipt_observer':'Original atomic_json runs first unchanged; each original receipt write is copied durably for stage object-hash comparison.',
                'automatic_retry':False,'accepted_P196_calls':0,'native737_calls':0}
        write(WORK/'EXECUTION_INTENT.json',intent,exclusive=True)
        report['intent_sha256']=digest(WORK/'EXECUTION_INTENT.json');report['status']='ONE_BUILD_CALL_RESERVED';report['builder_calls']=1
        write(evidence/'result.json',report)
        with (evidence/'builder_stdout.log').open('x') as log:
            with contextlib.redirect_stdout(log),contextlib.redirect_stderr(log):
                builder.build(MODULE)
        target={'module':MODULE,'source_sha256':SOURCE_SHA,'expected_audits':AUDITS}
        verified=controls.verify_builder(root,target,{'runtime':runtime})
        journal=report['receipt_journal']
        require(len(journal)==3 and [x['steps'] for x in journal]==[1,2,2],'Exact original stage receipt journal differs')
        object_sha=verified['object']['sha256']
        require(all(x['object_sha256']==object_sha for x in journal),'Compile/replay object bytes changed')
        require(digest(staged)==SOURCE_SHA and stat.S_IMODE(staged.stat().st_mode)==0o444,'New source changed')
        require(sorted(str(x.relative_to(root)) for x in root.rglob('*.olean'))==[MODULE.replace('.','/')+'.olean'],'Unexpected P196 object')
        staged.with_suffix('.olean').chmod(0o444)
        report.update(status='PASS_ONE_NEW_SCALAR_COMPILE_SAME_OBJECT_REPLAY_EXACT_AUDIT',verified=verified,same_object_all_stages=True)
        code=0
    except BaseException as error:
        report.update(status='FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED',error={'type':type(error).__name__,'detail':str(error)})
    finally:
        report['original_receipts']=[{'path':str(q),'sha256':digest(q),'receipt':read(q)} for q in root.glob('verification/*/20*/receipt.json')]
        try:
            require(digest(Path(__file__))==report['controller_sha256'] and digest(PACKET/'trusted_build.py')==BUILDER_SHA,'Controller/builder changed')
            if staged is not None:require(digest(staged)==SOURCE_SHA,'Source changed')
            if runtime_before is not None:
                after=verifier.inspect_tree(RUNTIME,rows,directories)
                write(evidence/'runtime_after.json',after)
                require(after==runtime_before,'Shared runtime changed')
                report['runtime_unchanged']=True
            if (WORK/'EXECUTION_INTENT.json').exists():require(digest(WORK/'EXECUTION_INTENT.json')==report['intent_sha256'],'Intent changed')
            report['post_bindings_passed']=True
        except BaseException as error:
            report.update(status='FAILED_POST_BINDING_EVIDENCE_RETAINED',post_error={'type':type(error).__name__,'detail':str(error)},post_bindings_passed=False)
            code=2
        report['exit_code']=code
        write(evidence/'result.json',report)
        print(json.dumps({'status':report['status'],'exit_code':code,'result':str(evidence/'result.json'),
                          'result_sha256':digest(evidence/'result.json'),'builder_calls':report['builder_calls'],
                          'original_receipts':[{'path':r['path'],'sha256':r['sha256']} for r in report['original_receipts']]},sort_keys=True),flush=True)
    return code

if __name__=='__main__':raise SystemExit(run())
