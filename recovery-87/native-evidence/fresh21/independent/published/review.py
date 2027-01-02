"""Independent passive review of the already closed fresh21 run2 products."""
import ast
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import struct
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'fresh21_run2_products'
OUT=HERE/'actual'
PREFIX='.github/public-p196-later-eight-delta/'
EP='p196-later-eight-delta-evidence/'
checks=0

def need(value,label):
    global checks
    checks+=1
    if not value: raise ValueError(label)

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def strict(raw):
    def pairs(values):
        d={}
        for key,value in values:
            if key in d: raise ValueError('DUPLICATE_JSON_KEY')
            d[key]=value
        return d
    return json.loads(raw,object_pairs_hook=pairs,
       parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def encoded(value):
    return (json.dumps(value,sort_keys=True,indent=2,ensure_ascii=True,allow_nan=False)+'\n').encode()

def archive(path,row):
    st=path.lstat();need(stat.S_ISREG(st.st_mode) and not path.is_symlink()
       and st.st_size==row['bytes'],'EXACT_REGULAR_ORIGINAL_ZIP')
    raw=path.read_bytes();identity=pin(raw)
    need('sha256:'+identity['sha256']==row['digest'] and identity['bytes']==row['bytes'],
         'COMPLETE_SELECTED_ORIGINAL_BYTES')
    offset=raw.rfind(b'PK\x05\x06');need(offset>=0 and offset+22<=len(raw),'COMPLETE_EOCD')
    disk,central_disk,n_disk,n,size,start,comment=struct.unpack_from('<4H2LH',raw,offset+4)
    need(disk==central_disk==0 and n==n_disk and start+size==offset
         and offset+22+comment==len(raw),'SINGLE_DISK_EXACT_ZIP_EOF')
    members={};rows=[]
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        infos=z.infolist();need(len(infos)==n,'COMPLETE_CENTRAL_COUNT')
        need(sum(i.file_size for i in infos)<=1073741824
             and all(i.file_size<=100663296 for i in infos),'ACTUAL_SELECTED_PREINFLATE_BOUND')
        for i in infos:
            parts=i.filename.split('/')
            need(i.filename not in members and not i.filename.startswith('/')
                 and '\\' not in i.filename and '\0' not in i.filename
                 and all(p not in ('','.','..') for p in parts)
                 and not i.flag_bits&1 and not i.is_dir()
                 and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG),
                 'UNIQUE_REGULAR_SELECTED_MEMBER')
            body=z.read(i);need(len(body)==i.file_size,'COMPLETE_CRC_MEMBER')
            members[i.filename]=body
            rows.append({'path':i.filename,'pin':pin(body),'compressed_bytes':i.compress_size,
                         'crc32':'%08x'%i.CRC,'mode':i.external_attr>>16,'directory':i.is_dir()})
    need(path.read_bytes()==raw,'UNCHANGED_RETAINED_ORIGINAL_ZIP')
    return identity,members,rows

def refused(label,call):
    try:call()
    except (ValueError,RuntimeError,AssertionError,KeyError):return label
    raise ValueError('ACCEPTED_INVALID_MODEL:'+label)

def main():
    OUT.mkdir(mode=0o700)
    tracked={p.relative_to(ROOT).as_posix():pin(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file()}
    reader=(ROOT/'review_closed_products.py').read_bytes()
    need(pin(reader)=={'bytes':19339,'sha256':'b1f0e85bc27be5f1e1e8bf464e2a13678b3d659f26c0b0d6f96d96a60a55cb7f',
         'git_blob':'6286cb9d064735f5bac7727f393efc91f323a21a'},'EXACT_ROOT_PASSIVE_READER')
    root_result=(ROOT/'PASSIVE_REVIEW.json').read_bytes()
    need(pin(root_result)['git_blob']=='f332d0d0f5450fc5b739cc7e7e9ad39ccb005d83','EXACT_ROOT_DECISION')
    review_raw=(ROOT/'root-controls/review-input.json').read_bytes();review=strict(review_raw)
    need(pin(review_raw)['git_blob']=='43cb034d095526b516ca7f92f1932382938abf20','EXACT_REVIEW_SELECTION')
    root_raw=(ROOT/'root-controls/selected-root.json').read_bytes()
    need(pin(root_raw)==review['root_pin'],'EXACT_CURRENT_RUNTIME_ROOT')
    original=review['original_selection']
    need(original['run_id']==53335954157 and original['run_number']==2 and original['attempt']==1
         and original['commit']=='e234f517ea3b8b9393c84a6d54158b63e184a6b9'
         and original['job_id']==165177117889 and original['retries']==0,'EXACT_CLOSED_RUN')
    evidence={}
    integrity=strict((ROOT/'INTEGRITY.json').read_bytes())
    for row in original['artifacts']:
        path=ROOT/('p196-fresh21-run2-%d.zip'%row['id'])
        identity,members,rows=archive(path,row)
        old=[x for x in integrity['archives'] if x['artifact']==row['id']]
        need(len(old)==1 and old[0]['identity']==identity and old[0]['members']==rows
             and old[0]['all_crc_checked'] is True,'COMPLETE_ROOT_ARCHIVE_CORRESPONDENCE')
        evidence[row['id']]={'identity':identity,'members':members,'rows':rows}
    ev=evidence[18481256899]['members'];ob=evidence[18481765945]['members']
    need(len(ev)==392 and len(ob)==148,'COMPLETE_540_MEMBER_DOMAIN')
    all_controls={}
    for name in ['canonical_delta_contract.py','public_common.py','selection.json']:
        raw=(ROOT/'root-controls'/name).read_bytes()
        need(pin(raw)==review['control_pins'][PREFIX+name],'LITERAL_AUTHENTICATED_CONTROL')
        all_controls[name]=pin(raw)
    for name in ['canonical_delta_verify.py','test_canonical_delta.py',
                 'antecedent-latest-thirteen/test_canonical_delta.py']:
        raw=(HERE/'selected-controls'/name).read_bytes()
        need(pin(raw)==review['control_pins'][PREFIX+name],'WHOLE_REUSED_SELECTED_SOURCE')
        all_controls[name]=pin(raw)
    manifest_raw=(ROOT/'root-controls/control_manifest.json').read_bytes()
    need(pin(manifest_raw)['git_blob']=='3a749a6397a9c9b13987c29b21a40e268cdb9e1b'
         and len(manifest_raw)==4040,'EXACT_ACTUAL_E234_MANIFEST')
    spec=importlib.util.spec_from_file_location('independent_fresh21_contract',ROOT/'root-controls/canonical_delta_contract.py')
    D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D);C=D.C
    S=strict((ROOT/'root-controls/selection.json').read_bytes());B=strict(root_raw)
    D.validate_selection(S);D.validate_binding(B,S)
    E=strict(ev[EP+'execution.json']);M=strict(ob['manifest.json']);selected=D.sources(S)
    need(len(selected)==21 and len(D.new_modules(S))==8,'EXACT_8_PLUS_13_SCOPE')
    need(E['Root_acceptance'] is None and E['Serotine_ownership_granted'] is False
         and E['final_repository_acceptance'] is False and E['full_current_native_acceptance'] is False
         and E['inherited_native_or_replay_credit']==0 and E['private_restore'] is False
         and E['protected_cache_selected'] is False and E['remote_ref_writes'] is False,
         'NO_BROADER_OR_INHERITED_AUTHORITY')
    for name,source_name,count in [('antecedent-owned-cases.json','antecedent-latest-thirteen/test_canonical_delta.py',40),
                                   ('owned-cases.json','test_canonical_delta.py',44)]:
        source=(HERE/'selected-controls'/source_name).read_bytes();tree=ast.parse(source)
        methods=sorted(n.name for top in tree.body if isinstance(top,ast.ClassDef)
                       for n in top.body if isinstance(n,ast.FunctionDef) and n.name.startswith('test'))
        report=strict(ev[EP+name])
        need(len(methods)==count and report['methods']==methods
             and report['cases']==[{'name':n,'status':'PASS'} for n in methods]
             and report['ran']==report['expected']==count
             and report['errors']==report['failures']==report['skipped']==0,
             'ALL_LITERAL_CASE_METHODS_EXECUTED')
    calls_index=strict(ev[EP+'native-call-index.json'])
    calls=[strict(ev[EP+r['path']]) for r in calls_index['calls']]
    need(len(calls)==65,'COMPLETE_NATIVE_CALL_COUNT')
    for row,call in zip(calls_index['calls'],calls):
        need(pin(ev[EP+row['path']])==row['identity'],'WHOLE_NATIVE_RECEIPT')
        C.successful(call)
        need((call['cpu_seconds'],call['wall_seconds'],call['address_space_bytes'],
              call['metadata']['per_module_wall_seconds'],call['metadata']['per_module_address_space'])
             ==(1200,1205,8589934592,1200,8589934592),'ALL_ORIGINAL_NATIVE_RESOURCE_LIMITS')
        for stream in ('stdout','stderr'):
            meta=call['streams'][stream]
            raw=ev[EP+str(PurePosixPath(row['path']).parent/meta['path'])]
            need(pin(raw)=={k:meta[k] for k in ('bytes','sha256','git_blob')}
                 and len(raw)<=16777216,'EXACT_BOUNDED_NATIVE_STREAM')
    runtime=strict(ev[EP+'runtime-preparation.json'])
    objects={}
    for module in selected:
        prefix='payload/lib/lean/'+module.replace('.','/')
        ole,trace=ob[prefix+'.olean'],ob[prefix+'.trace']
        objects[module]={'module':module,'olean':pin(ole),'trace':pin(trace),
                         'replay_key':hashlib.sha256(S['toolchain'].encode()+ole+trace).hexdigest()}
        need(objects[module]==M['objects'][module]==E['objects'][module],'EXACT_SAME_BYTE_REPLAY_KEY')
    compiled=[c for c in calls if c['metadata']['compilation_module'] is not None]
    replays={m:[c for c in calls if c['metadata']['kind']=='checker'
                and c['metadata']['original_arguments']==[m]] for m in selected}
    rk={**runtime['runtime_key'],'checker_native':runtime['checker_native']}
    need(D.accept_calls(compiled,replays,objects,S,rk)==E['native_calls'],'LITERAL_FULL21_ACCEPT_CALLS')
    queries=strict(ev[EP+'public-types-and-axioms.json'])
    phases={p['receipt']:strict(ev[EP+p['receipt']]) for p in E['phases']}
    for row in queries['records']:
        query=D.type_audit(selected[row['module']]);need(query==row['query_complete_utf8'].encode(),'COMPLETE_QUERY_TEXT')
        outer=[(p,c) for p,c in phases.items() if c==row['phase']];need(len(outer)==1,'UNIQUE_QUERY_PHASE')
        inner=[(r,c) for r,c in zip(calls_index['calls'],calls) if c['metadata']['kind']=='lean'
               and c['metadata']['original_arguments']==[row['phase']['argv'][-1]]]
        need(len(inner)==1,'UNIQUE_QUERY_NATIVE_CALL')
        for stream in ('stdout','stderr'):
            a=ev[EP+str(PurePosixPath(outer[0][0]).parent/outer[0][1]['streams'][stream]['path'])]
            b=ev[EP+str(PurePosixPath(inner[0][0]['path']).parent/inner[0][1]['streams'][stream]['path'])]
            need(a==b,'SAME_COMPLETE_PUBLIC_QUERY_STREAM')
    refusals=[]
    for field,value in [('returncode',1),('complete_streams',False),('overflow',True),
                        ('cleanup',{'killed':[],'remaining':{'x':1}})]:
        bad=copy.deepcopy(calls[0]);bad[field]=value
        refusals.append(refused('successful/'+field,lambda bad=bad:C.successful(bad)))
    refusals.append(refused('missing-current-compile',lambda:D.accept_calls(compiled[:-1],replays,objects,S,rk)))
    bad=copy.deepcopy(compiled);bad[-1]=bad[0]
    refusals.append(refused('duplicate-current-compile',lambda:D.accept_calls(bad,replays,objects,S,rk)))
    wrong=copy.deepcopy(replays);m=next(iter(wrong));wrong[m].append(wrong[m][0])
    refusals.append(refused('duplicate-official-replay',lambda:D.accept_calls(compiled,wrong,objects,S,rk)))
    wrong=copy.deepcopy(replays);wrong[m][0]['metadata']['object_after']['replay_key']='0'*64
    refusals.append(refused('changed-replayed-object',lambda:D.accept_calls(compiled,wrong,objects,S,rk)))
    replay=OUT/'replay';replay.mkdir()
    shutil.copytree(ROOT/'root-controls',replay/'root-controls')
    for row in original['artifacts']:
        name='p196-fresh21-run2-%d.zip'%row['id'];shutil.copyfile(ROOT/name,replay/name)
        need(pin((replay/name).read_bytes())==evidence[row['id']]['identity'],'EXACT_REPLAY_ORIGINAL_COPY')
    (replay/'review_closed_products.py').write_bytes(reader)
    proc=subprocess.run([sys.executable,'-I','-B',str(replay/'review_closed_products.py')],
          stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
          timeout=1800,check=False,env={'PATH':os.environ.get('PATH','/usr/bin:/bin'),
          'LANG':'C.UTF-8','PYTHONDONTWRITEBYTECODE':'1','PYTHONNOUSERSITE':'1'})
    (OUT/'replay.stdout').write_bytes(proc.stdout);(OUT/'replay.stderr').write_bytes(proc.stderr)
    need(proc.returncode==0 and len(proc.stdout)<=1048576 and len(proc.stderr)<=1048576,
         'ACTUAL_UNCHANGED_ROOT_READER_REEXECUTION')
    actual=(replay/'PASSIVE_REVIEW.json').read_bytes()
    need(actual==root_result,'BYTE_IDENTICAL_COMPLETE_ROOT_RESULT')
    now={p.relative_to(ROOT).as_posix():pin(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file()}
    need(now==tracked,'EVERY_ORIGINAL_LOCAL_BODY_UNCHANGED')
    result={'schema':'p196.fresh21.run2.independent-passive-review.v1','status':'PASS_BOUNDED_ACTUAL_21_NATIVE_EVIDENCE',
      'reviewer':'/root/union_lean_inputs','checks':checks,'qualified_refusals':refusals,
      'Root_reader':pin(reader),'Root_decision':pin(root_result),'review_input':pin(review_raw),
      'current_Root':pin(root_raw),'actual_CI_manifest':pin(manifest_raw),'reused_controls':all_controls,
      'original_archives':{str(k):v['identity'] for k,v in evidence.items()},
      'members':{'evidence':392,'objects':148},'fresh_compilations':21,'fresh_official_same_object_replays':21,
      'new_modules':8,'existing_suppliers':13,'public_queries':330,'native_calls':65,'phases':59,'cases':84,
      'originals_before':tracked,'originals_after':now,'Root_replay':{'exit_code':proc.returncode,
      'stdout':pin(proc.stdout),'stderr':pin(proc.stderr),'complete_result':pin(actual)},
      'original_endpoint_requests':0,'native_processes_executed_by_reviewer':0,'ref_updates':0,
      'workflow_status':'FAILED_FINAL_DISPLAY_TIMEOUT_RETAINED','full_repository_native_acceptance':False,
      'source_qualification':'Exact selected f26 source and 21-module closure only; existing strict producer/inventory provides global source/registry observations, without a new whole mathematical source reread.',
      'observer_corrections':'Original three rejected Root readers retained. One reviewer preview was oversized and truncated; no verification claim was taken from that preview.',
      'findings':[]}
    raw=encoded(result);(OUT/'RESULT.json').write_bytes(raw)
    print(json.dumps({'result':pin(raw),'checks':checks,'refusals':len(refusals),'status':result['status']}))

if __name__=='__main__':main()
