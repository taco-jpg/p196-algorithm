"""Offline metadata-only preflight. Never starts Lean, a checker, a runtime or a network request."""
from pathlib import Path
import ast,hashlib,importlib,json,re,sys,tempfile

ROOT=Path(__file__).resolve().parent
PACKET=ROOT/'packet'
WORKSPACE=ROOT.parent
ARCHIVE=WORKSPACE/'manager88-k1-window-retention/loaded11_run_51680732175/original_artifact.zip'
BASE=WORKSPACE/'manager88_k1_loaded11_hosted_gate/repair-v2/packet'
CHECKS=[]
BLOCKED=[]
def h(raw):return hashlib.sha256(raw).hexdigest()
def meta(p):b=p.read_bytes();return {'bytes':len(b),'sha256':h(b)}
def record(name,ok,detail=None):
    if not ok:raise AssertionError(name)
    CHECKS.append({'check':name,'passed':True,**({'detail':detail} if detail is not None else {})})
def deny(event,args):
    if event.startswith(('subprocess.','socket.','os.exec','os.spawn')) or event in ['os.system','os.posix_spawn','pty.spawn']:
        BLOCKED.append(event);raise RuntimeError('Metadata-only guard forbids '+event)

def main():
    sys.dont_write_bytecode=True
    sys.addaudithook(deny)
    sys.path.insert(0,str(PACKET))
    c=json.loads((PACKET/'manifest.json').read_text())
    for group in ['controls','input_files']:
        for name,want in c[group].items():record(group+':'+name,h((PACKET/name).read_bytes())==want)
    active={p.name for p in PACKET.glob('*.py')}
    record('only five active Python modules',active=={'gate.py','length_dependencies.py','base_gate.py','prior_reuse.py','runtime_inputs.py'})
    for name in sorted(active):
        tree=ast.parse((PACKET/name).read_text(),filename=name)
        record('Python AST:'+name,True)
        for node in ast.walk(tree):
            if isinstance(node,ast.ImportFrom) and node.module and (BASE/(node.module+'.py')).exists():
                record('existing helper import closure:'+name+':'+node.module,node.module+'.py' in active)
    for name in ['base_gate.py','prior_reuse.py','runtime_inputs.py']:
        record('unchanged accepted helper:'+name,(PACKET/name).read_bytes()==(BASE/name).read_bytes())
    correction=json.loads((PACKET/'provenance/HELD77_INTAKE_CORRECTION.json').read_text())
    record('held77 corrected file inventory',correction['status']=='PASS' and correction['affected_file_count']==25)
    for row in correction['rows']:
        p=PACKET/'provenance/held77'/row['path'];raw=p.read_bytes()
        blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        record('immutable held77 bytes:'+row['path'],meta(p)=={k:row['after'][k] for k in ['bytes','sha256']}
          and blob==row['after']['git_blob'])
    record('held77 original source reused',(PACKET/'LengthTransport.lean.txt').read_bytes()==
      (PACKET/'provenance/held77/source/LengthTransport.lean.txt').read_bytes())
    record('held77 original audit reused',(PACKET/'LengthTransportImportedAudit.lean.txt').read_bytes()==
      (PACKET/'provenance/held77/source/LengthTransportImportedAudit.lean.txt').read_bytes())
    record('held77 original four-contract ledger reused',(PACKET/'contracts.json').read_bytes()==
      (PACKET/'provenance/held77/source/contracts.json').read_bytes())
    gate=importlib.import_module('gate');deps=importlib.import_module('length_dependencies')
    def forbidden(*args,**kwargs):raise RuntimeError('Preflight forbids native/runtime/provider entry point')
    gate.restore=forbidden;gate.Inputs=forbidden;gate.Gate.stage=forbidden
    gate.validate_packet(c,PACKET)
    record('actual new validate_packet called under process/network guards',True)
    tree=ast.parse((PACKET/'gate.py').read_text());cls=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=='Gate')
    run=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='run_length4')
    stages=[n for n in ast.walk(run) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute)
            and isinstance(n.func.value,ast.Name) and n.func.value.id=='self' and n.func.attr=='stage']
    record('exactly three direct stage call sites',[n.args[0].value for n in stages]==['01-compile','02-replay','03-imported-audit'])
    record('compile replay audit kinds',[n.args[2].value for n in stages]==['compile','replay','audit'])
    mainfn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
    forbidden_methods={'run','prepare','restore_accepted','module_audit'}
    record('no broad inherited pipeline called',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute)
      and n.func.attr in forbidden_methods for n in ast.walk(mainfn)))
    record('no target object input',not any(p.suffix=='.olean' for p in PACKET.rglob('*')))
    calls=[]
    class ExistingArchive:
        def archive(self,name):
            if name!='loaded11':raise RuntimeError('Metadata preflight cannot load another archive')
            calls.append(name);return ARCHIVE
    with tempfile.TemporaryDirectory(prefix='metadata-only-',dir=ROOT) as temporary:
        temp=Path(temporary);work=temp/'work';out=temp/'evidence';work.mkdir();out.mkdir()
        report=deps.load_seven(ExistingArchive(),c,work,out)
        record('exact accepted Loaded archive requested once',calls==['loaded11'])
        record('actual seven-pair selector passed',report['status']=='SEVEN_ORIGINAL_ACCEPTED_IMPORTS_VALIDATED_NO_NATIVE')
        record('original70 members retained',len(report['original_archive_inventory'])==70)
        record('original archive retained byte-for-byte',meta(out/'accepted-loaded11/original_artifact.zip')==meta(ARCHIVE))
        record('exact7 installed old objects',len(list(work.rglob('*.olean')))==7)
        record('exact7 installed old sources',len(list(work.rglob('*.lean')))==7)
        gate.stage_target(c,PACKET,work,out)
        record('target staging adds no object',len(list(work.rglob('*.olean')))==7
          and not (work/(gate.MODULE.replace('.','/')+'.olean')).exists())
        record('eight project sources plus executed audit',len(list(work.rglob('*.lean')))==9)
        for x in c['expected_dependency_bindings']:
            stem=x['module'].replace('.','/')
            record('hydrated unchanged source:'+x['module'],meta(work/(stem+'.lean'))==
              {'bytes':x['source_bytes'],'sha256':x['source_sha256']})
            record('hydrated unchanged object:'+x['module'],meta(work/(stem+'.olean'))==
              {'bytes':x['object_bytes'],'sha256':x['object_sha256']})
        record('staged original target',meta(work/(gate.MODULE.replace('.','/')+'.lean'))==meta(PACKET/'LengthTransport.lean.txt'))
        record('staged exact appended audit',meta(work/'ImportedAudit.lean')==meta(PACKET/'ImportedAudit.lean.txt'))
        (ROOT/'METADATA_DEPENDENCY_PREFLIGHT.json').write_bytes((json.dumps(report,indent=2,sort_keys=True)+'\n').encode())
    w=(ROOT/'workflow.yml.txt').read_text();mh=meta(PACKET/'manifest.json')['sha256']
    for name,condition in [
      ('same existing75 push branch','branches: [research/serotine75-k1-pairsum-verify-20261224]' in w),
      ('only attempt1','if: github.run_attempt == 1' in w),
      ('immutable checkout','ref: ${{ github.sha }}' in w and 'persist-credentials: false' in w),
      ('manifest pinned twice',w.count(mh)==2),
      ('exact single gate command',w.count('python3 -B "$P196_R88_PACKET/gate.py" --execute')==1),
      ('existing concurrency group','group: p196-r75-pairsum-isolated' in w and 'cancel-in-progress: false' in w),
      ('workflow bounded25minutes','timeout-minutes: 25' in w),
      ('retention always90days',w.count('if: always()')==2 and 'retention-days: 90' in w and 'if-no-files-found: error' in w),
      ('Length4-only workflow',all(x not in w for x in ['loaded11-gate','p196-r88-loaded11-','WordDFS','Word40'])),
      ('no runtime materialization during preflight',not any(p.name=='tools' for p in ROOT.iterdir())),
      ('zero attempted process/network calls',not BLOCKED)]:record(name,condition)
    result={'schema':'p196-length4-recovery-metadata-preflight-v1','status':'PASS','checks_passed':len(CHECKS),
      'checks':CHECKS,'source':meta(PACKET/'LengthTransport.lean.txt'),
      'original_audit':meta(PACKET/'LengthTransportImportedAudit.lean.txt'),'executed_audit':meta(PACKET/'ImportedAudit.lean.txt'),
      'controller':meta(PACKET/'gate.py'),'dependency_adapter':meta(PACKET/'length_dependencies.py'),
      'manifest':meta(PACKET/'manifest.json'),'workflow':meta(ROOT/'workflow.yml.txt'),
      'publication_parent':c['publication_parent'],'verification_owner':88,'verification_fence':2,'owner_assignment_event':5045,
      'metadata_dependency_report':meta(ROOT/'METADATA_DEPENDENCY_PREFLIGHT.json'),
      'native_processes_started':0,'runtime_hydrations':0,'network_calls':0,'remote_mutations':0,
      'mathematical_proofs_repeated':False,'new_mathematical_acceptance':False,
      'planned_new_native_stages':3,'old_compilations':0,'old_replays':0,
      'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    target=ROOT/'PREFLIGHT.json';target.write_bytes((json.dumps(result,indent=2,sort_keys=True)+'\n').encode())
    print(json.dumps({'status':'PASS','checks_passed':len(CHECKS),'receipt':str(target),**meta(target)},indent=2))

if __name__=='__main__':main()
