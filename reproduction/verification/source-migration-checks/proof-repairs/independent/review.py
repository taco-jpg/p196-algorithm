"""Independent passive review of both already closed fresh54 originals."""
import ast
import base64
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'fresh54_products'
OUT=HERE/'actual-corrected'
EP='p196-common06-evidence/'
checks=0

def need(value,label):
    global checks
    checks+=1
    if not value:raise ValueError(label)

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def strict(raw):
    def pairs(items):
        d={}
        for k,v in items:
            if k in d:raise ValueError('DUPLICATE_JSON_KEY')
            d[k]=v
        return d
    return json.loads(raw,object_pairs_hook=pairs,
      parse_constant=lambda value:(_ for _ in ()).throw(ValueError(value)))

def encoded(value):
    return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()

def refused(label,call):
    try:call()
    except (ValueError,RuntimeError,AssertionError,KeyError):return label
    raise ValueError('ACCEPTED_INVALID_MODEL:'+label)

def main():
    OUT.mkdir(mode=0o700)
    helper=HERE.parent/'fresh21-passive-review/review.py'
    need(pin(helper.read_bytes())['git_blob']=='7dfa1495cdf98a5dc82a5f04cbed6be98cb53850',
      'WHOLE_REUSED_PASSIVE_BYTESIO_ARCHIVE_READER')
    spec=importlib.util.spec_from_file_location('retained_passive_zip_reader',helper)
    A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    tracked={p.relative_to(ROOT).as_posix():pin(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file()}
    inv=encoded(tracked);(OUT/'INPUT_INVENTORY.json').write_bytes(inv)
    raw=(ROOT/'review_closed_products.py').read_bytes()
    need(pin(raw)['git_blob']=='86300bfc881c83255bc603445736fee819bab5de' and len(raw)==17327,
      'EXACT_ROOT_PASSIVE_READER')
    original_decision=(ROOT/'PASSIVE_REVIEW.json').read_bytes()
    need(pin(original_decision)['git_blob']=='3159f5c0b72bf73af03867838b5b5f28237c037d',
      'EXACT_ROOT_PASSIVE_DECISION')
    input_raw=(ROOT/'root-controls/review-input.json').read_bytes();I=strict(input_raw)
    need(pin(input_raw)['git_blob']=='893e1b5de64cbaf2efbc601a8fd2ecb80d41dd2b','EXACT_ROOT_INPUT')
    selected=I['original_selection'];run=selected['run']
    need(run=={'id':53339131101,'number':1,'attempt':1,
         'head_sha':'df93ea90179d89b8543608a52afb8fb9afff1790','conclusion':'success'}
         and selected['job']==165187261358,'EXACT_ACTUAL_GREEN_RUN_SCOPE')
    integrity=strict((ROOT/'INTEGRITY.json').read_bytes());products={}
    for row in selected['artifacts']:
        name='p196-fresh54-%d.zip'%row['id']
        identity,members,census=A.archive(ROOT/name,{'bytes':row['bytes'],'digest':'sha256:'+row['sha256']})
        old=[r for r in integrity['archives'] if r['artifact_id']==row['id']]
        rebuilt={r['path']:{'identity':r['pin'],'crc32':r['crc32'],'mode':r['mode'],
                             'compressed_bytes':r['compressed_bytes']} for r in census}
        need(len(old)==1 and old[0]['original_archive']==identity and old[0]['members']==rebuilt
             and old[0]['expanded_bytes']==sum(len(v) for v in members.values()),'COMPLETE_ROOT_MEMBER_CENSUS')
        products[row['id']]={'identity':identity,'members':members,'census':census}
    ev=products[18482796450]['members'];ob=products[18483190240]['members']
    need(len(ev)==630 and len(ob)==379,'COMPLETE_1009_MEMBER_DOMAIN')
    for name,identity in I['controls'].items():
        need(pin((ROOT/'root-controls'/name).read_bytes())==identity,'WHOLE_LITERAL_SELECTED_CONTROL')
    root_raw=(ROOT/'root-controls/selected-root.json').read_bytes();R=strict(root_raw)
    manifest_raw=(ROOT/'root-controls/control_manifest.json').read_bytes()
    need(pin(root_raw)==I['root'] and pin(manifest_raw)==I['control_manifest'],'EXACT_ACTUAL_ROOT_AND_MANIFEST')
    spec=importlib.util.spec_from_file_location('independent_common06_contract',ROOT/'root-controls/common06_contract.py')
    D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D);C=D.C
    S=strict((ROOT/'root-controls/common06_selection.json').read_bytes())
    D.validate_selection(S);D.validate_binding(R,S);sources=D.sources(S)
    E=strict(ev[EP+'execution.json']);runtime=strict(ev[EP+'runtime-preparation.json'])
    need(E['Root_acceptance'] is None and E['whole_repository_native_acceptance'] is False
         and E['failed_common06_product_reuse'] is False
         and type(E['historical_object_reuse']) is int and E['historical_object_reuse']==0
         and E['historical_endpoint_requests']==E['inherited_replay_credit']==0
         and E['private_restore'] is False and E['remote_ref_writes'] is False,
         'NO_FULL_OR_HISTORICAL_AUTHORITY')
    for name,source,count in [('antecedent-cases.json','antecedent-width-one/test_canonical_delta.py',36),
         ('width-one-cases.json','antecedent-width-one/test_width_one.py',28),
         ('owned-cases.json','test_common06.py',32)]:
        tree=ast.parse((ROOT/'root-controls'/source).read_bytes())
        methods=sorted(n.name for top in tree.body if isinstance(top,ast.ClassDef)
          for n in top.body if isinstance(n,ast.FunctionDef) and n.name.startswith('test'))
        report=strict(ev[EP+name]);need(len(methods)==count and report['methods']==methods
          and report['cases']==[{'name':m,'status':'PASS'} for m in methods]
          and report['ran']==report['expected']==count
          and report['errors']==report['failures']==report['skipped']==0,'EVERY_LITERAL_CASE_METHOD_EXECUTED')
    bundle_raw=ev[EP+'official-replay-phases.json'];bundle=strict(bundle_raw)
    need(bundle['file_count']==len(bundle['files'])==162 and len(bundle_raw)<=4194304,
      'FULL_162_FILE_BUNDLE_WITH_ORIGINAL_CAP')
    total=0
    for path,row in bundle['files'].items():
        decoded=base64.b64decode(row['base64'],validate=True)
        need(base64.b64encode(decoded).decode()==row['base64'] and pin(decoded)==row['identity']
             and decoded==ev[EP+path],'EXACT_CANONICAL_BASE64_AND_FULL_BYTE_INVERSE')
        total+=len(decoded)
    need(total==bundle['whole_original_bytes'] and total<=4194304,'COMPLETE_REPLAY_BUNDLE_BYTES')
    call_index=strict(ev[EP+'native-call-index.json']);calls=[strict(ev[EP+r['path']]) for r in call_index['calls']]
    need(len(calls)==116,'ALL_116_NATIVE_CALLS')
    for row,c in zip(call_index['calls'],calls):
        need(pin(ev[EP+row['path']])==row['identity'],'WHOLE_NATIVE_RECEIPT')
        C.successful(c)
        need((c['cpu_seconds'],c['wall_seconds'],c['address_space_bytes'],
              c['metadata']['per_module_wall_seconds'],c['metadata']['per_module_address_space'])
             ==(1200,1205,8589934592,1200,8589934592),'ALL_ORIGINAL_NATIVE_PROCESS_LIMITS')
        for name in ('stdout','stderr'):
            r=c['streams'][name];body=ev[EP+str(PurePosixPath(row['path']).parent/r['path'])]
            need(pin(body)=={k:r[k] for k in ('bytes','sha256','git_blob')}
                 and len(body)<=16777216,'COMPLETE_BOUNDED_NATIVE_STREAM')
    M=strict(ob['manifest.json']);objects={}
    for module in sources:
        prefix='payload/lib/lean/'+module.replace('.','/')
        ole,trace=ob[prefix+'.olean'],ob[prefix+'.trace']
        objects[module]={'module':module,'olean':pin(ole),'trace':pin(trace),
           'replay_key':hashlib.sha256(S['toolchain'].encode()+ole+trace).hexdigest()}
        need(objects[module]==M['objects'][module]==E['objects'][module],'ALL_SAME_BYTE_OBJECT_TRACE_KEYS')
    compiled=[c for c in calls if c['metadata']['compilation_module'] is not None]
    replays={m:[c for c in calls if c['metadata']['kind']=='checker'
      and c['metadata']['original_arguments']==[m]] for m in sources}
    rk={'compiler_native':runtime['runtime_key']['compiler_native'],'checker_native':runtime['checker_native']}
    need(D.accept_calls(compiled,replays,objects,S,rk)==E['native_calls'],'LITERAL_54_ACCEPT_CALLS')
    for row in strict(ev[EP+'public-types-and-axioms.json'])['records']:
        matches=[r for r in E['phases'] if strict(ev[EP+r['receipt']])==row['phase']]
        inner=[(r,c) for r,c in zip(call_index['calls'],calls) if c['metadata']['kind']=='lean'
          and c['metadata']['original_arguments']==[row['phase']['argv'][-1]]]
        need(len(matches)==len(inner)==1,'EXACT_PUBLIC_QUERY_OWNER_CALL')
        for kind in ('stdout','stderr'):
            a=ev[EP+str(PurePosixPath(matches[0]['receipt']).parent/row['phase']['streams'][kind]['path'])]
            b=ev[EP+str(PurePosixPath(inner[0][0]['path']).parent/inner[0][1]['streams'][kind]['path'])]
            need(a==b,'SAME_FULL_QUERY_PHASE_AND_NATIVE_STREAM')
    replay=OUT/'replay';replay.mkdir()
    shutil.copytree(ROOT/'root-controls',replay/'root-controls')
    shutil.copytree(ROOT/'selected-source',replay/'selected-source')
    for row in selected['artifacts']:
        name='p196-fresh54-%d.zip'%row['id'];shutil.copyfile(ROOT/name,replay/name)
        need(pin((replay/name).read_bytes())==products[row['id']]['identity'],'EXACT_ORIGINAL_REPLAY_COPY')
    (replay/'review_closed_products.py').write_bytes(raw)
    p=subprocess.run([sys.executable,'-I','-B',str(replay/'review_closed_products.py')],
      stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1800,
      env={'PATH':os.environ.get('PATH','/usr/bin:/bin'),'LANG':'C.UTF-8',
           'PYTHONDONTWRITEBYTECODE':'1','PYTHONNOUSERSITE':'1'})
    (OUT/'replay.stdout').write_bytes(p.stdout);(OUT/'replay.stderr').write_bytes(p.stderr)
    need(p.returncode==0 and len(p.stdout)<=1048576 and len(p.stderr)<=1048576,'ACTUAL_UNCHANGED_ROOT_REEXECUTION')
    need((replay/'PASSIVE_REVIEW.json').read_bytes()==original_decision,'BYTE_IDENTICAL_ROOT_DECISION')
    need(C.encoded(D.replay_phase_bundle(replay/'validated-evidence',E['phases'],S))==bundle_raw,
      'UNCHANGED_LOSSLESS_REPLAY_BUNDLE_PREDICATE')
    failures=[]
    failures.append(refused('missing-compile',lambda:D.accept_calls(compiled[:-1],replays,objects,S,rk)))
    bad=copy.deepcopy(replays);m=next(iter(bad));bad[m].append(bad[m][0])
    failures.append(refused('duplicate-replay',lambda:D.accept_calls(compiled,bad,objects,S,rk)))
    bad=copy.deepcopy(replays);bad[m][0]['metadata']['object_after']['trace']['sha256']='0'*64
    failures.append(refused('changed-trace',lambda:D.accept_calls(compiled,bad,objects,S,rk)))
    phases=[r for r in E['phases'] if not r['name'].startswith('fresh-replay-00')]
    failures.append(refused('missing-replay-bundle-phase',lambda:D.replay_phase_bundle(replay/'validated-evidence',phases,S)))
    phases=copy.deepcopy(E['phases']);badphase=next(r for r in phases if r['name'].startswith('fresh-replay-'))
    badphase['identity']['sha256']='0'*64
    failures.append(refused('changed-replay-bundle-receipt',lambda:D.replay_phase_bundle(replay/'validated-evidence',phases,S)))
    for field,value in [('overflow',True),('complete_streams',False),('returncode',1)]:
        bad=copy.deepcopy(calls[0]);bad[field]=value
        failures.append(refused('successful/'+field,lambda bad=bad:C.successful(bad)))
    after={p.relative_to(ROOT).as_posix():pin(p.read_bytes()) for p in ROOT.rglob('*') if p.is_file()}
    need(after==tracked,'ALL_ORIGINAL_LOCAL_INPUTS_UNCHANGED')
    result={'schema':'p196.fresh54.independent-passive-review.v1','status':'PASS_BOUNDED_ACTUAL_FRESH54_EVIDENCE',
      'reviewer':'/root/union_lean_inputs','own_conditions':checks,'reused_archive_conditions':A.checks,
      'total_conditions':checks+A.checks,'actual_qualified_refusals':failures,'run':run,
      'Root_reader':pin(raw),'Root_decision':pin(original_decision),'Root_input':pin(input_raw),
      'Root_binding':pin(root_raw),'actual_CI_manifest':pin(manifest_raw),
      'input_inventory_before_and_after':pin(inv),'original_archives':{str(k):v['identity'] for k,v in products.items()},
      'complete_evidence_members':630,'complete_object_members':379,'fresh_compiles':54,
      'fresh_same_byte_official_replays':54,'public_queries':23,'phases':88,'native_calls':116,
      'case_methods':96,'replay_phase_files':162,'replay_phase_bundle':pin(bundle_raw),
      'Root_reexecution':{'exit_code':p.returncode,'stdout':pin(p.stdout),'stderr':pin(p.stderr),
                           'complete_result':pin(original_decision)},
      'source':'Exact isolated c590 two-repair/54-module closure only; current-canonical reuse remains a separate exact source join.',
      'scope':'This is passive authentication of preserved native execution, not a new native run or full7768 acceptance.',
      'whole_repository_native_acceptance':False,'new_Lean_processes':0,'original_endpoint_requests':0,
      'ref_updates':0,'source_edits':0,'findings':[]}
    result_raw=encoded(result);(OUT/'RESULT.json').write_bytes(result_raw)
    print(json.dumps({'result':pin(result_raw),'conditions':result['total_conditions'],
      'refusals':len(failures),'status':result['status']}))

if __name__=='__main__':main()
