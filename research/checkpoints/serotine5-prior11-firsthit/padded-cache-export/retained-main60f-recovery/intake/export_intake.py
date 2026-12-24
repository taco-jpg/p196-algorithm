#!/usr/bin/env python3
"""Data-only intake of one original Padded cache export; never runs proof tools.

ZIP extraction/index checks follow the existing prior11 artifact intake. The
producer is a copy-only exporter, so this reader preserves historical acceptance
and never assigns new proof credit or executes files from the artifact.
"""
from pathlib import Path, PurePosixPath
import argparse, gzip, hashlib, io, json, os, re, shutil, stat, tarfile, zipfile

SOURCE = '92af573a93dc23479019fd189ca711318fb086a1'
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
INPUTS_SHA = '2f27ab894fd59445b5704df240fc5fc5c5d8362f20f4b6d8a01261dd7e2508aa'
EXPORTER_SHA = 'c2f25ad5c19de87ddf57a67462c929fc0fbaa6ffdfbb8ac1e7954743433bed48'
WORKFLOW_SHA = '1ce2e1a0af022d15372d89bdbc69c392904db61bd3aab7165e2b49f950464b9f'
WORKFLOW_BLOB = '33da176b65e88c266634be6435ce32a2db347aaf'
REPORT_SHA = '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
VERIFIER_SHA = '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
POLICY_SHA = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
ORIGINAL_CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-92af573a93dc23479019fd189ca711318fb086a1-51571338698-1'
CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-60f846f71b8d872c2ae59fbd8968ee9ae3860442-51680675507-1'
TRANSPORT_SOURCE = '60f846f71b8d872c2ae59fbd8968ee9ae3860442'
BRANCH = 'research/serotine5-rank-certificate'
WORKFLOW_PATH = '.github/workflows/research-serotine5-rank-certificate.yml'
ROOT_MODULE = 'P196.PaperX07Rigidity.Padded'
MAX_FILE, MAX_TOTAL, MAX_MEMBERS = 128 << 20, 512 << 20, 4096
SUCCESS_STEPS = (
    'Validate frozen controls before cache access',
    'Restore only the exact retained main cache',
    'Copy and authenticate the original eleven-module closure',
    'Preserve actual outcomes and partial-copy evidence',
    'Preserve original bytes and failed-copy diagnostics',
)

class IncompleteExport(Exception): pass
def need(ok, message):
    if not ok: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def git_blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def save(path, value):
    path = Path(path); tmp = path.with_name(path.name+'.tmp')
    need(not tmp.exists() and not tmp.is_symlink(), 'Unexpected output temporary file')
    tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n'); tmp.replace(path)
def pin(path):
    raw=Path(path).read_bytes(); return {'bytes':len(raw),'sha256':sha(raw)}
def canonical(name):
    need(isinstance(name,str) and bool(name) and '\\' not in name, 'Unsafe relative path')
    p=PurePosixPath(name)
    need(bool(p.parts) and not p.is_absolute() and all(x not in ('','.','..') for x in p.parts) and p.as_posix()==name, 'Noncanonical relative path')
    return p
def existing_file(path):
    p=Path(path)
    need(p.is_file() and not p.is_symlink() and stat.S_ISREG(p.stat().st_mode), 'Missing/nonregular input')
    return p

def validate_binding(meta):
    need(meta['schema']=='p196-original-cache-export-intake-binding-v1', 'Wrong binding schema')
    need(meta['status']=='ACTUAL_TERMINAL_RUN_BOUND', 'Actual run/artifact inputs remain pending')
    source=meta['source_commit']; run_id=meta['workflow_run']; attempt=meta['workflow_attempt']; job_id=meta['workflow_job']
    need(isinstance(source,str) and re.fullmatch('[0-9a-f]{40}',source), 'Missing actual source commit')
    need(all(type(x) is int and x>0 for x in (run_id,attempt,job_id)), 'Missing actual run/attempt/job')
    activation=meta['activation']
    need(activation['source_commit']==source and activation['workflow_sha256']==WORKFLOW_SHA and activation['workflow_git_blob']==WORKFLOW_BLOB, 'Actual source/workflow binding')
    need(activation['inputs_sha256']==INPUTS_SHA and activation['exporter_sha256']==EXPORTER_SHA, 'Actual control binding')
    run,job,artifact=meta['run_metadata'],meta['job_metadata'],meta['artifact']
    need(run['id']==run_id and run['run_attempt']==attempt and run['head_sha']==source and run['head_branch']==BRANCH and run['path']==WORKFLOW_PATH, 'Original run identity')
    need(run['status']=='completed' and job['status']=='completed', 'Original run/job is not terminal')
    need(job['id']==job_id and job['run_id']==run_id and job['run_attempt']==attempt and job['head_sha']==source, 'Original job identity')
    need(artifact['workflow_run']['id']==run_id and artifact['workflow_run']['head_sha']==source, 'Original artifact source/run')
    need(artifact['name']=='serotine5-padded-cache-export-'+str(run_id)+'-'+str(attempt), 'Original artifact attempt/name')
    need(type(artifact['id']) is int and artifact['id']>0 and type(artifact['size_in_bytes']) is int and 0<artifact['size_in_bytes']<=MAX_TOTAL, 'Artifact identity/size')
    need(isinstance(artifact['digest'],str) and re.fullmatch('sha256:[0-9a-f]{64}',artifact['digest']), 'Original artifact digest absent')
    return source,run_id,attempt,job_id

def require_complete(meta, result, outcome):
    if not (meta['run_metadata']['conclusion']=='success' and meta['job_metadata']['conclusion']=='success'):
        raise IncompleteExport('Original workflow/job did not complete successfully')
    steps={x['name']:x for x in meta['job_metadata']['steps']}
    if not all(n in steps and steps[n]['status']=='completed' and steps[n]['conclusion']=='success' for n in SUCCESS_STEPS):
        raise IncompleteExport('Original copy/upload stages did not all pass')
    if not (result.get('status')=='ORIGINAL_ACCEPTED_CLOSURE_COPIED' and result.get('accepted_transport') is True and result.get('errors')==[] and outcome.get('accepted_transport') is True):
        raise IncompleteExport('Original export is incomplete or explicitly unaccepted')
    need(outcome['step_outcomes']=={'PREPARE_OUTCOME':'success','RESTORE_OUTCOME':'success','EXPORT_OUTCOME':'success'}, 'Original step outcome mismatch')
    need(len(result.get('accepted_modules',{}))==11 and result['accepted_modules']==result['observed_module_bindings'], 'Incomplete original accepted-module set')

def copy_zip(source, destination, artifact):
    source=existing_file(source)
    need(source.stat().st_size==artifact['size_in_bytes'], 'Original ZIP size')
    h=hashlib.sha256();count=0
    with source.open('rb') as src,destination.open('xb') as dst:
        for block in iter(lambda:src.read(1<<20),b''):
            count+=len(block);need(count<=MAX_TOTAL,'ZIP grew beyond bound');h.update(block);dst.write(block)
    need(count==artifact['size_in_bytes'] and 'sha256:'+h.hexdigest()==artifact['digest'], 'Original ZIP digest')
    return {'path':destination.name,'bytes':count,'sha256':h.hexdigest()}

def extract_original(archive_path, out):
    members={};out.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        infos=archive.infolist()
        need(len(infos)<=MAX_MEMBERS and sum(x.file_size for x in infos)<=MAX_TOTAL, 'Original ZIP extraction bounds')
        need(sum(x.file_size for x in infos)<shutil.disk_usage(out).free, 'Insufficient extraction space')
        names=set();files=set()
        for item in infos:
            name=item.filename;normalized=name[:-1] if item.is_dir() and name.endswith('/') else name
            path=canonical(normalized)
            need(normalized not in names, 'Duplicate or aliased ZIP destination');names.add(normalized)
            need(not any('/'.join(path.parts[:i]) in files for i in range(1,len(path.parts))), 'ZIP file shadows directory')
            mode=stat.S_IFMT(item.external_attr>>16)
            need(mode in (0,stat.S_IFREG,stat.S_IFDIR) and not item.flag_bits&1, 'Special or encrypted ZIP entry')
            need(0<=item.file_size<=MAX_FILE, 'ZIP member exceeds bound')
            if item.is_dir(): continue
            need(mode!=stat.S_IFDIR, 'ZIP member type mismatch')
            files.add(normalized);body=archive.read(item)
            need(len(body)==item.file_size, 'ZIP member size mismatch')
            dest=out.joinpath(*path.parts);dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb') as stream:stream.write(body)
            members[normalized]={'bytes':len(body),'sha256':sha(body)}
    index=json.loads((out/'artifact_files.json').read_text())
    need(index['schema']==1 and set(index['files'])==set(members)-{'artifact_files.json'}, 'Exact artifact index member set')
    need(all(index['files'][n]==members[n] for n in index['files']), 'Original member hash mismatch')
    return members

def replay_key(toolchain_raw, object_path, trace_path):
    h=hashlib.sha256(toolchain_raw.decode().strip().encode())
    with object_path.open('rb') as stream:
        for block in iter(lambda:stream.read(1<<20),b''):h.update(block)
    h.update(trace_path.read_bytes())
    return h.hexdigest()

def validate_payload(original, members, meta):
    def raw(name):canonical(name);return (original/name).read_bytes()
    def js(name):return json.loads(raw(name))
    def expect(name, expected):
        need(name in members and members[name]==expected,'Exact payload identity: '+name)
    source,run_id,attempt,job_id=validate_binding(meta)
    result=js('result.json');outcome=js('workflow_outcome.json')
    require_complete(meta,result,outcome)
    need(result['schema']=='p196-original-cache-export-result-v1' and outcome['schema']==1,'Producer schema')
    need(result['workflow_commit']==outcome['source_commit']==source,'Producer source binding')
    need(str(result['workflow_run'])==str(outcome['run'])==str(run_id) and str(result['workflow_attempt'])==str(outcome['attempt'])==str(attempt),'Producer run/attempt binding')
    need(result['original_source_commit']==SOURCE and result['inputs_sha256']==INPUTS_SHA and result['expected_cache_key']==CACHE_KEY,'Historical scope/control binding')
    for key in ('proof_invocations','compiler_invocations','checker_invocations'):
        need(type(result[key]) is int and result[key]==0,'Unexpected native action')
    need(outcome['proof_invocations']==0 and outcome['new_mathematical_credit'] is False and result['new_mathematical_credit'] is False and result['cache_records_fabricated'] is False,'No new proof or fabricated cache')
    need(result['cache_restore']=={'restore_outcome':'success','cache_hit':'true','primary_key':CACHE_KEY,'matched_key':CACHE_KEY},'Exact original cache hit')
    need(result['cache_ledger_unchanged'] is True,'Original ledger stability')
    inputs_raw=raw('controls/inputs.json');need(sha(inputs_raw)==INPUTS_SHA,'Exact frozen input manifest')
    plan=json.loads(inputs_raw)
    need(plan['schema']=='p196-original-cache-export-v1' and plan['source_commit']==SOURCE and plan['root_module']==ROOT_MODULE and plan['expected_module_count']==11,'Frozen historical closure')
    need(plan['toolchain']==TOOLCHAIN and plan['cache_key']==CACHE_KEY and plan['cache_path']=='lean/.lake' and plan['external_imports']==['Std'],'Frozen toolchain/cache/import policy')
    for name,p in plan['control_files'].items():expect('controls/'+name,{'bytes':p['bytes'],'sha256':p['sha256']})
    need(set(plan['control_files'])=={'export_cache.py','lean_source.py'} and members['controls/export_cache.py']['sha256']==EXPORTER_SHA and members['controls/lean_source.py']['sha256']==POLICY_SHA,'Exact retained controls')
    for slot in ('report','original_verifier','toolchain_file'):
        p=plan[slot];expect(p['path'],{'bytes':p['bytes'],'sha256':p['sha256']})
    for p in plan['original_cache_origin'].values():
        if isinstance(p,dict) and 'path' in p:expect(p['path'],{'bytes':p['bytes'],'sha256':p['sha256']})
    report_raw=raw(plan['report']['path']);need(sha(report_raw)==REPORT_SHA and git_blob(report_raw)=='fe957dc781a172e73ced728f21e2f10a62d5a337','Exact historical report')
    report=json.loads(report_raw)
    need(report['status']=='passed' and report['source_commit']==SOURCE and report['errors']==[] and report['toolchain']==TOOLCHAIN,'Historical report acceptance')
    need(report['verification_script_sha256']==VERIFIER_SHA and report['verification_support_sha256']['lean_source.py']==POLICY_SHA and members[plan['original_verifier']['path']]['sha256']==VERIFIER_SHA,'Original verifier identity')
    need(all(report['phases'][p]['status']=='passed' for p in ('rules','build','kernel_replay','axioms')) and report['phases']['kernel_replay']['incomplete_count']==0,'Historical complete gate')
    need(set(report['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'},'Historical axiom policy')
    tc=raw(plan['toolchain_file']['path']);need(tc.decode().strip()==TOOLCHAIN,'Original stripped toolchain text')
    origin=js(plan['original_cache_origin']['run_metadata']['path'])
    need(origin['id']==51571338698 and origin['run_attempt']==1 and origin['head_branch']=='main' and origin['head_sha']==SOURCE,'Original default-branch cache scope')
    need(('Cache saved with key: '+ORIGINAL_CACHE_KEY) in raw(plan['original_cache_origin']['verify_job_log']['path']).decode(),'Original cache-save provenance')
    need(plan['proof_acceptance_origin']=={'source_commit': '92af573a93dc23479019fd189ca711318fb086a1', 'canonical_run': 51571338698, 'canonical_attempt': 1, 'report_sha256': '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d', 'report_git_blob': 'fe957dc781a172e73ced728f21e2f10a62d5a337'} and result['proof_acceptance_origin']==plan['proof_acceptance_origin'],'Original proof origin unchanged')
    transport=plan['transport_cache_origin']
    need(result['transport_cache_origin']==transport,'Later transport provenance binding')
    expected_transport={'source_commit':TRANSPORT_SOURCE,'workflow_run':51680675507,'workflow_attempt':1,'verify_job':159755072149,'head_branch':'main','event':'push','cache_key':CACHE_KEY,'run_conclusion':'failure'}
    need(all(transport[k]==v for k,v in expected_transport.items()),'Expected later transport identity')
    for p in transport.values():
        if isinstance(p,dict) and 'path' in p:expect(p['path'],{'bytes':p['bytes'],'sha256':p['sha256']})
    later=js(transport['run_metadata']['path'])
    need(later['id']==51680675507 and later['run_attempt']==1 and later['head_branch']=='main' and later['head_sha']==TRANSPORT_SOURCE and later['event']=='push' and later['status']=='completed' and later['conclusion']==expected_transport['run_conclusion'],'Later main cache origin')
    need(('Cache saved with key: '+CACHE_KEY) in raw(transport['verify_job_log']['path']).decode(),'Later cache-save provenance')
    ledger_name='evidence/original-cache-kernel-replay-ok.json'
    ledger_pin=result['original_ledger'];need(ledger_pin['path']==ledger_name,'Original ledger path')
    expect(ledger_name,{'bytes':ledger_pin['bytes'],'sha256':ledger_pin['sha256']});ledger=js(ledger_name)
    modules,order=plan['modules'],plan['import_order']
    need(len(modules)==11 and set(result['accepted_modules'])==set(modules) and len(order)==11 and len(set(order))==11 and set(order)==set(modules),'Exact eleven-module scope')
    seen=set();accepted={}
    for module in order:
        p=modules[module];stem=module.replace('.','/')
        need(set(x for x in p['imports'] if x.startswith('P196.'))<=seen,'Closed topological dependency order');seen.add(module)
        source_name='sources/'+stem+'.lean';object_name='objects/'+stem+'.olean';trace_name='objects/'+stem+'.trace'
        expect(source_name,{'bytes':p['source_bytes'],'sha256':p['source_sha256']})
        need(p['source_sha256']==report['source_modules_sha256'][module],'Exact historical source bytes')
        key=p['accepted_key']
        need(key==report['phases']['kernel_replay']['accepted_module_keys'][module]==ledger[module],'Original report/ledger key binding')
        need(object_name in members and trace_name in members,'Missing original object/trace')
        actual_key=replay_key(tc,original/object_name,original/trace_name)
        need(actual_key==key,'Copied bytes do not reproduce historical accepted key')
        observed={'source':{'path':source_name,**members[source_name]},'object':{'path':object_name,**members[object_name]},'trace':{'path':trace_name,**members[trace_name]},'accepted_key':key,'imports':p['imports'],'original_report_sha256':REPORT_SHA,'original_source_commit':SOURCE}
        need(result['accepted_modules'][module]==observed,'Original export module binding')
        accepted[module]=observed
    for prefix,suffix in [('sources/','.lean'),('objects/','.olean'),('objects/','.trace')]:
        expected={prefix+m.replace('.','/')+suffix for m in modules}
        actual={n for n in members if n.endswith(suffix)}
        need(actual==expected,'Unbound or missing source/object/trace members')
    f=accepted['P196.Foundations.LychrelDigitSums']
    foundation={'source_sha256':f['source']['sha256'],'object_sha256':f['object']['sha256'],'object_bytes':f['object']['bytes'],'trace_sha256':f['trace']['sha256'],'trace_bytes':f['trace']['bytes'],'accepted_key':f['accepted_key']}
    need(foundation==plan['foundation_context'],'Known original Foundation context')
    return plan,accepted

def create_carrier(out, original, members, plan, accepted, meta):
    carrier={'schema':'p196-original-accepted-dependency-carrier-v1','status':'HISTORICAL_ACCEPTED_BYTES_VALIDATED',
             'original_source_commit':SOURCE,'original_report_sha256':REPORT_SHA,'new_mathematical_credit':False,
             'proof_acceptance_origin':plan['proof_acceptance_origin'],'transport_cache_origin':plan['transport_cache_origin'],
             'proof_invocations':0,'compiler_invocations':0,'checker_invocations':0,
             'modules':accepted,'import_order':plan['import_order'],
             'member_root':'payload','payload_members':members,
             'original_receipt':'payload/result.json','workflow_outcome':'payload/workflow_outcome.json',
             'original_report':'payload/'+plan['report']['path'],
             'original_cache_ledger':'payload/evidence/original-cache-kernel-replay-ok.json',
             'original_zip':pin(out/'original.zip'),'binding':pin(out/'binding.json')}
    save(out/'carrier_manifest.json',carrier)
    destination=out/'padded-original-accepted-dependencies.tar.gz';temporary=out/(destination.name+'.tmp')
    sources=[('carrier_manifest.json',out/'carrier_manifest.json'),('evidence/binding.json',out/'binding.json')]
    sources.extend(('payload/'+name,original/name) for name in sorted(members))
    with temporary.open('xb') as stream,gzip.GzipFile(filename='',mode='wb',fileobj=stream,mtime=0,compresslevel=6) as zipped,tarfile.open(mode='w|',fileobj=zipped) as archive:
        for name,path in sources:
            info=tarfile.TarInfo(name);info.size=path.stat().st_size;info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname=''
            with path.open('rb') as data:archive.addfile(info,data)
    temporary.replace(destination)
    return {'path':destination.name,**pin(destination),'members':len(sources)}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--binding',type=Path,required=True);ap.add_argument('--zip',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    meta_raw=existing_file(args.binding).read_bytes();meta=json.loads(meta_raw)
    validate_binding(meta)
    out=args.output.absolute();need(not out.exists() and not out.is_symlink(),'Intake output already exists; do not repeat')
    out.mkdir(parents=True);(out/'binding.json').write_bytes(meta_raw)
    receipt={'schema':'p196-original-cache-export-intake-v1','status':'RUNNING','historical_transport_validated':False,'accepted_modules':{},'new_mathematical_credit':False,'compiler_invocations':0,'checker_invocations':0,'gate_invocations':0,'errors':[],
             'reader_sha256':sha(Path(__file__).read_bytes()),'source_commit':meta['source_commit'],'workflow_run':meta['workflow_run'],'workflow_attempt':meta['workflow_attempt'],'workflow_job':meta['workflow_job'],'artifact_id':meta['artifact']['id']}
    save(out/'intake_receipt.json',receipt)
    try:
        receipt['original_zip']=copy_zip(args.zip,out/'original.zip',meta['artifact'])
        members=extract_original(out/'original.zip',out/'original');save(out/'observed_members.json',members)
        receipt['original_member_count']=len(members)
        for name in ('result.json','workflow_outcome.json'):
            if name in members:receipt['observed_'+name.replace('.','_')]=json.loads((out/'original'/name).read_text())
        plan,accepted=validate_payload(out/'original',members,meta)
        carrier=create_carrier(out,out/'original',members,plan,accepted,meta)
        receipt.update(status='ORIGINAL_ACCEPTED_DEPENDENCY_TRANSPORT_VALIDATED',historical_transport_validated=True,
                       accepted_modules=accepted,carrier=carrier,old_dependency_builds=0,old_dependency_replays=0,
                       original_source_commit=SOURCE,original_report_sha256=REPORT_SHA,module_count=11)
    except IncompleteExport as exc:
        receipt.update(status='ORIGINAL_EXPORT_RETAINED_UNACCEPTED',historical_transport_validated=False,accepted_modules={})
        receipt['errors'].append({'type':type(exc).__name__,'message':str(exc)})
    except Exception as exc:
        receipt.update(status='REJECTED',historical_transport_validated=False,accepted_modules={})
        receipt['errors'].append({'type':type(exc).__name__,'message':str(exc)})
    save(out/'intake_receipt.json',receipt)
    print(json.dumps({'status':receipt['status'],'historical_transport_validated':receipt['historical_transport_validated'],'module_count':len(receipt['accepted_modules']),'errors':receipt['errors']}))
    return 0 if receipt['historical_transport_validated'] else 2

if __name__=='__main__':raise SystemExit(main())
