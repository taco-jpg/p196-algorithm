#!/usr/bin/env python3
"""Assemble ONLY a fresh inactive NEW Uniform2/6 packet. No native/runtime/network action."""
import argparse,base64,copy,hashlib,importlib.util,json,os,re,stat,sys
from pathlib import Path
from types import SimpleNamespace
sys.dont_write_bytecode=True
ORIGINAL87_SHA='3f43f0bfdc397a3c3bfe9b5f33e270dc5c04d18f2c867f8d0ceedcc0fadbfdaa'
TEMPLATE_SHA='0ad17e493279d1c7debe557b96638d38da4b1ba11648ad15e21a9fce770bc331'
GATE_SHA='01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971'
ADAPTER_SHA='f32584e4fd947115ed6856d34df57e133651de03de8ba9a2ac961e58e657cba3'
AUTHORITY_SHA='4462e59603a29c119d5ffea482076d337dd9ad6f364a38a12f8fd7c4fd0ad1cf'
CONTRACT_SHA='af6bbedf1c1e039e896db563132df8762a35fbf4c70e43b8cf22a9f06ff64d52'
ROWS95_SHA='7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4'
MAX_JSON=32*1024*1024
MAX_FILE=16*1024*1024
MAX_COMPANION_TOTAL=64*1024*1024
CHUNK=1024*1024
def need(value,message):
    if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def canonical(value):return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def relative(name):
    need(isinstance(name,str) and name and not name.startswith('/') and '\\' not in name,
         'Unsafe relative packet member')
    need(all(p not in ('','.','..') for p in name.split('/')) and Path(name).as_posix()==name,
         'Noncanonical or traversing member path')
    return Path(name)
def absolute(path):
    value=Path(os.path.abspath(path))
    for p in [value]+list(value.parents):
        need(not p.is_symlink(),'Symlink component forbidden: '+str(p))
    return value
def regular(path,limit=MAX_FILE):
    path=absolute(path);fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC|os.O_NONBLOCK)
    try:
        st=os.fstat(fd);need(stat.S_ISREG(st.st_mode) and 0<=st.st_size<=limit,'Unbounded or nonregular file')
        chunks=[];count=0
        with os.fdopen(fd,'rb',closefd=False) as stream:
            while True:
                b=stream.read(CHUNK)
                if not b:break
                count+=len(b);need(count<=limit,'File exceeded bound');chunks.append(b)
        need(count==st.st_size,'File size changed while reading')
        return b''.join(chunks)
    finally:os.close(fd)
def inventory(root):
    names=set()
    for parent,dirs,files in os.walk(root,followlinks=False):
        for name in dirs:need(not (Path(parent)/name).is_symlink(),'Symlink directory forbidden')
        for name in files:
            path=Path(parent)/name
            need(not path.is_symlink() and stat.S_ISREG(path.stat().st_mode),'Nonregular inventory member')
            names.add(path.relative_to(root).as_posix())
    return names
def write_new(path,raw):
    path=absolute(path);path.parent.mkdir(parents=True,exist_ok=True)
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
    try:
        view=memoryview(raw)
        while view:
            count=os.write(fd,view);need(count>0,'Short write stopped');view=view[count:]
        os.fsync(fd)
    finally:os.close(fd)
def member_identity(path,raw):return {'path':path,'bytes':len(raw),'sha256':sha(raw)}
def load_record(root,record):
    raw=regular(root/relative(record['path']))
    need(len(raw)==record['bytes'] and sha(raw)==record['sha256'],'Evidence record identity mismatch')
    return json.loads(raw)
io=SimpleNamespace(ALLOWED={'propext','Classical.choice','Quot.sound'})
def audit(text, names):
    pattern = r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    matches = list(re.finditer(pattern, text))
    need([m.group(1) for m in matches] == names, "Imported axiom endpoint/order mismatch")
    observed = {}
    for match in matches:
        axioms = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        need(set(axioms) <= io.ALLOWED, "Unapproved axiom")
        observed[match.group(1)] = axioms
    return observed

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('original-packet','source-bundle','destination','receipt'):
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--expected-source-bundle',required=True)
    p.add_argument('--companion-bundle',type=Path)
    p.add_argument('--expected-companion-bundle')
    a=p.parse_args()
    for key,value in vars(a).items():
        if isinstance(value,Path):setattr(a,key,absolute(value))
    need(bool(a.companion_bundle)==bool(a.expected_companion_bundle),
         'Optional genuine companion carrier and its exact expected hash must be supplied together')
    need(re.fullmatch(r'[0-9a-f]{64}',a.expected_source_bundle),'Invalid assembly bundle hash')
    if a.expected_companion_bundle:
        need(re.fullmatch(r'[0-9a-f]{64}',a.expected_companion_bundle),'Invalid actual companion bundle hash')
    need(a.original_packet.is_dir() and not a.original_packet.is_symlink(),'Missing authentic original87 packet')
    need(not os.path.lexists(a.destination) and not os.path.lexists(a.receipt)
         and a.destination!=a.receipt and a.destination not in a.receipt.parents
         and a.receipt not in a.destination.parents
         and a.original_packet not in a.destination.parents
         and a.original_packet not in a.receipt.parents
         and a.destination not in a.original_packet.parents,
         'Fresh isolated packet/receipt outside original input paths required')
    result={'schema':'manager85-new-uniform-inactive-assembly-result-v1','status':'PREPARING',
        'activation_enabled':False,'is_reconstruction_of_missing_original':False,
        'uniform_native_task':None,'uniform_grant':None,'native_invocations':0,
        'runtime_scan':0,'old_dependency_builds':0,'old_dependency_replays':0,
        'network_calls':0,'new_uniform_acceptance':False,'files':[]}
    try:
        raw_bundle=regular(a.source_bundle,MAX_JSON)
        need(sha(raw_bundle)==a.expected_source_bundle,'Wrong frozen assembly source bundle')
        bundle=json.loads(raw_bundle)
        need(bundle['schema']=='manager85-new-uniform-successor-assembly-bundle-v1'
             and bundle['activation_enabled'] is False,'Wrong inactive assembly bundle')
        posts={}
        for row in bundle['packet_postimages']:
            name=row['path'];relative(name);need(name not in posts,'Duplicate supplied postimage')
            body=row['utf8'].encode()
            need(len(body)==row['bytes'] and sha(body)==row['sha256'],'Postimage body identity mismatch')
            posts[name]=body
        template_raw=posts['input-manifest.json']
        need(sha(template_raw)==TEMPLATE_SHA and sha(posts['gate.py'])==GATE_SHA
             and sha(posts['g1_intake_adapter.py'])==ADAPTER_SHA
             and sha(posts['native_authority_adapter.py'])==AUTHORITY_SHA
             and sha(posts['evidence/input-contract.json'])==CONTRACT_SHA,
             'Exact new controller/contract/manifest preparation changed')
        c=json.loads(template_raw);contract=json.loads(posts['evidence/input-contract.json'])
        need(c['activation_enabled'] is False and c['future_G1_admission'] is None
             and c['native_claim'] is None and c['final_grant'] is None and c['actual_run'] is None
             and c['native_allocation_receipt'] is None
             and all(v is None for v in c['execution_authority'].values())
             and c['accepted_input_count']==96 and c['pending_G1_input_count']==1
             and c['expected_total_input_count']==97
             and c['new_module_count']==2 and c['endpoint_count']==6
             and len(c['accepted_imports'])==95 and sha(canonical(c['accepted_imports']))==ROWS95_SHA,
             'Source assembly must begin inactive with exact95 + accepted prefix + unbound companion')
        original_raw=regular(a.original_packet/'input-manifest.json')
        need(sha(original_raw)==ORIGINAL87_SHA,'Authentic original87 manifest is required')
        original=json.loads(original_raw)
        base_rows={r['path']:r for r in original['files']}
        need(len(base_rows)==len(original['files'])==86
             and inventory(a.original_packet)==set(base_rows)|{'input-manifest.json'},
             'Original87 closed inventory changed')
        for name,row in base_rows.items():
            body=regular(a.original_packet/relative(name))
            need(len(body)==row['bytes'] and sha(body)==row['sha256'],'Original87 member changed: '+name)
        need(original['accepted_imports']==c['accepted_imports'],
             'Original95 rows cannot be substituted during new Uniform assembly')
        rows={r['path']:r for r in c['files']}
        need(len(rows)==len(c['files'])==98
             and {n for n in base_rows if rows.get(n)!=base_rows[n]}==
                 {'gate.py','sources/P196Research82.BWideCFourCorrelatedHistory.lean.txt'}
             and set(base_rows)<=set(rows),'Unexpected original packet mutation')
        future={}
        if a.companion_bundle:
            actual_raw=regular(a.companion_bundle,MAX_JSON)
            need(sha(actual_raw)==a.expected_companion_bundle,'Wrong genuine companion acceptance carrier')
            actual=json.loads(actual_raw)
            need(actual['schema']=='manager85-uniform-v2-companion-acceptance-carrier-v1'
                 and actual['status']=='COMPLETE_ACTUAL_ACCEPTED_COMPANION_ORIGINAL_EVIDENCE'
                 and actual['new_native_invocations']==0,
                 'Companion carrier is not a passive export of original acceptance evidence')
            total=0
            for row in actual['files']:
                name=row['path'];relative(name);need(name not in future,'Duplicate companion evidence path')
                if row['encoding']=='utf-8':raw=row['body'].encode()
                elif row['encoding']=='base64':raw=base64.b64decode(row['body'],validate=True)
                else:raise ValueError('Unsupported actual evidence encoding')
                total+=len(raw)
                need(len(raw)<=MAX_FILE and total<=MAX_COMPANION_TOTAL
                     and len(raw)==row['bytes'] and sha(raw)==row['sha256'],
                     'Actual companion evidence identity or size bound changed')
                future[name]=raw
            for key in ('handoff','independent_review'):
                record=actual[key];relative(record['path'])
                raw=future[record['path']]
                need(len(raw)==record['bytes'] and sha(raw)==record['sha256'],'Missing exact actual admission record')
            handoff=json.loads(future[actual['handoff']['path']])
            review=json.loads(future[actual['independent_review']['path']])
            need(handoff['status']=='PASS_SCOPED_COMPANION_ONE_MODULE_ONE_ENDPOINT'
                 and handoff['independent_review']==actual['independent_review']
                 and review['status']=='PASS_SCOPED_COMPANION_ONE_MODULE_ONE_ENDPOINT'
                 and review['failed_checks']==0 and review['blockers']==[],
                 'Source-only companion or unsuccessful review cannot bind input97')
            c['future_G1_admission']={
                'schema':'manager85-uniform-v2-separate-companion-admission-v1',
                'directory':'admitted_G1/companion','handoff':actual['handoff'],
                'independent_review':actual['independent_review'],
                'carrier_sha256':a.expected_companion_bundle}
            component=handoff['component'];selection=c['future_G1_inputs'][1]
            selection.update(status='GENUINELY_ACCEPTED_COMPANION',
                future_object=component['object'],acceptance_receipt=actual['handoff'],
                actual_compile=component['stages'][0],actual_replay=component['stages'][1],
                actual_imported_audit=component['stages'][2],
                independent_acceptance_review=actual['independent_review'],canonical_key=None)
            c.update(accepted_input_count=97,pending_G1_input_count=0,
                     status='INACTIVE_NEW_ASSEMBLY_G1_INPUT97_BOUND_UNIFORM_AUTHORITY_UNBOUND')
            for name,raw in future.items():
                dest='admitted_G1/companion/'+name
                need(dest not in rows and dest not in posts,'Companion evidence overlaps fixed packet')
                posts[dest]=raw;rows[dest]=member_identity(dest,raw)
        c['files']=[rows[name] for name in sorted(rows)]
        c['native_scope_sha256']=sha(canonical({k:c[k] for k in
            ('targets','accepted_imports','future_G1_inputs','same_witness_contract')}))
        a.destination.mkdir(mode=0o700)
        for name,row in sorted(rows.items()):
            raw=posts.get(name)
            if raw is None:raw=regular(a.original_packet/relative(name))
            need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Selected inactive packet member mismatch')
            target=a.destination/relative(name);write_new(target,raw)
            need(regular(target)==raw,'Fresh packet member readback mismatch')
            result['files'].append(member_identity(name,raw))
        adapter_path=a.destination/'g1_intake_adapter.py'
        need(sha(regular(adapter_path))==ADAPTER_SHA,'Data adapter identity changed before import')
        spec=importlib.util.spec_from_file_location('uniform_split_admission_data_only',adapter_path)
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        admitted=module.validate(SimpleNamespace(packet=a.destination),c,audit,require_bound=False)
        need(len(admitted['accepted_rows'])==(1 if c['future_G1_admission'] is None else 2),
             'Actual split-G1 admission did not match the assembly state')
        need(c['activation_enabled'] is False and c['native_allocation_receipt'] is None
             and c['native_claim'] is None and c['final_grant'] is None
             and all(v is None for v in c['execution_authority'].values()),
             'Evidence assembly cannot acquire Uniform runtime authority')
        manifest_raw=canonical(c)
        write_new(a.destination/'input-manifest.json',manifest_raw)
        need(regular(a.destination/'input-manifest.json')==manifest_raw
             and inventory(a.destination)==set(rows)|{'input-manifest.json'},
             'Final inactive packet manifest or closed inventory mismatch')
        result['files'].append(member_identity('input-manifest.json',manifest_raw))
        result.update(status=('INACTIVE_COMPLETE_CONTROL_PACKET_COMPANION_ACCEPTANCE97_UNBOUND'
            if c['future_G1_admission'] is None else 'INACTIVE_COMPLETE_CONTROL_PACKET_G1_ACCEPTANCE97_BOUND'),
            assembled_control_set_complete=True,native_ready=False,
            accepted_input_count=c['accepted_input_count'],pending_G1_input_count=c['pending_G1_input_count'],
            expected_total_input_count=97,new_module_count=2,endpoint_count=6,
            file_count=len(result['files']),manifest_sha256=sha(manifest_raw),
            controller_sha256=GATE_SHA,source_bundle_sha256=a.expected_source_bundle,
            actual_companion_bundle_sha256=a.expected_companion_bundle,
            actual_python_data_admission_completed=True,
            missing_original_freeze_reconstructed=False)
    except BaseException as error:
        result.update(status='FAILED_PARTIAL_NOT_ACTIVATABLE',assembled_control_set_complete=False,
            native_ready=False,error={'type':type(error).__name__,'message':str(error)})
        write_new(a.receipt,canonical(result))
        raise
    write_new(a.receipt,canonical(result))
    print(json.dumps({k:result[k] for k in ('status','file_count','native_ready','native_invocations')},
                     sort_keys=True))
    return 0
if __name__=='__main__':
    raise SystemExit(main())
