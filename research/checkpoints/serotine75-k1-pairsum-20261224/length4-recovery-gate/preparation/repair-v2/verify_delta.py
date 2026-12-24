"""Check only the actual Length4 proof-body delta and its immutable input bindings."""
from pathlib import Path
import difflib,hashlib,json,re,zipfile

ROOT=Path(__file__).resolve().parent
GATE=ROOT.parent
WORKSPACE=GATE.parent
ACTUAL=WORKSPACE/'manager88-k1-window-retention/length4_run_51688138269'
SOURCE=ROOT/'source'
OLD_SHA='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa'
NEW_SHA='4bb2d9bf614aa64927f0e7be98e56c9ddf9182d89902fe272acfc50794b232e8'
ALLOWED={'oneStep_eq_of_parity','same_clock_initialMask'}
checks=[]
def h(b):return hashlib.sha256(b).hexdigest()
def meta(p):b=p.read_bytes();return {'bytes':len(b),'sha256':h(b)}
def require(name,ok):
    if not ok:raise AssertionError(name)
    checks.append({'check':name,'passed':True})
def declarations(raw):
    found=list(re.finditer(rb'(?m)^(private theorem|theorem|def) ([A-Za-z_][A-Za-z0-9_]*)',raw))
    out=[]
    for i,m in enumerate(found):
        stop=found[i+1].start() if i+1<len(found) else len(raw)
        marker=raw.index(b':=',m.end(),stop)
        out.append({'kind':m.group(1).decode(),'name':m.group(2).decode(),
          'start':m.start(),'body_start':marker+2,'stop':stop,
          'header':raw[m.start():marker+2],'body':raw[marker+2:stop]})
    return out

def main():
    oldpath=ACTUAL/'extracted/sources/P196/K1WindowRetention/LengthTransport.lean.txt'
    old=oldpath.read_bytes();new=(SOURCE/'LengthTransport.lean.txt').read_bytes()
    require('actual original source identity',len(old)==11855 and h(old)==OLD_SHA)
    require('original frozen candidate unchanged',(GATE/'packet/LengthTransport.lean.txt').read_bytes()==old)
    require('repaired source identity',len(new)==12101 and h(new)==NEW_SHA)
    plan=json.loads((ROOT/'INVERSE_DELTA.json').read_text())
    reconstructed=old
    for i,e in enumerate(plan['edits'],1):
        a=e['original'].encode();b=e['replacement'].encode()
        require('unique forward edit '+str(i),reconstructed.count(a)==1)
        reconstructed=reconstructed.replace(a,b,1)
        pos=old.index(a)
        owner=next(d for d in declarations(old) if d['body_start']<=pos and pos+len(a)<=d['stop'])
        require('edit only in authorized private proof '+str(i),owner['kind']=='private theorem' and owner['name'] in ALLOWED)
    require('exact four-edit forward reconstruction',reconstructed==new)
    restored=new
    for i,e in enumerate(reversed(plan['edits']),1):
        a=e['original'].encode();b=e['replacement'].encode()
        require('unique inverse edit '+str(i),restored.count(b)==1)
        restored=restored.replace(b,a,1)
    require('inverse recovers original byte-for-byte',restored==old and h(restored)==OLD_SHA)
    a=declarations(old);b=declarations(new)
    require('declaration inventory unchanged',[(d['kind'],d['name']) for d in a]==[(d['kind'],d['name']) for d in b])
    public=[];changed=[]
    for before,after in zip(a,b):
        require('complete header unchanged: '+before['name'],before['header']==after['header'])
        if before['body']!=after['body']:changed.append(before['name'])
        if before['kind']=='theorem':
            require('public proof unchanged: '+before['name'],before['body']==after['body'])
            public.append({'name':before['name'],'complete_header':before['header'].decode(),
              'header_sha256':h(before['header']),'public_proof_body_unchanged':True})
        if before['kind']=='def':require('definition body unchanged: '+before['name'],before['body']==after['body'])
    require('only two private proof bodies changed',set(changed)==ALLOWED and len(changed)==2)
    require('all four public theorems retained',len(public)==4)
    first=a[0]['start'];require('imports namespace options comments unchanged',old[:first]==new[:first])
    require('no prohibited producer token',not re.search(rb'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',new))
    expected_patch=''.join(difflib.unified_diff(old.decode().splitlines(keepends=True),new.decode().splitlines(keepends=True),
      fromfile='original-eaa69/LengthTransport.lean',tofile='repair-v2/LengthTransport.lean')).encode()
    require('exact unified delta',(ROOT/'LengthTransport.proof-body.patch').read_bytes()==expected_patch)
    audits=[]
    for name,archive_name,size,digest in [
      ('LengthTransportImportedAudit.lean.txt','packet-source/LengthTransportImportedAudit.lean.txt',2540,
       '3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2'),
      ('ImportedAudit.lean.txt','ImportedAudit.lean.txt',2845,
       '4e395c0a63cf7376210a2451d2cce16356c7e2edf3e5b752ebd7fe6a4d21de31')]:
        raw=(SOURCE/name).read_bytes()
        require('audit unchanged: '+name,raw==(ACTUAL/'extracted'/archive_name).read_bytes()
          and raw==(GATE/'packet'/name).read_bytes() and len(raw)==size and h(raw)==digest)
        audits.append({'path':'source/'+name,**meta(SOURCE/name),'unchanged':True})
    log=ACTUAL/'extracted/logs/01-compile.log';stagepath=ACTUAL/'extracted/01-compile.json';resultpath=ACTUAL/'extracted/result.json'
    stage=json.loads(stagepath.read_text());result=json.loads(resultpath.read_text())
    require('actual failure log bound',h(log.read_bytes())==stage['log_sha256']=='cfdc34e3d2fccea14f8dc60f4af9d0e161c2ebf62f00edb15fe84da53b7235ab')
    require('exact three actual error locations',re.findall(r'LengthTransport\.lean:(\d+):\d+: error:',log.read_text())==['152','207','195'])
    require('one failed strict compile only',stage['status']=='FAILED_OR_INCOMPLETE' and stage['exit_code']==1
      and not stage['timed_out'] and stage['error_class'] is None and result['native_processes_started']==result['stages']==1
      and result['target_object_sha256'] is None)
    require('no actual replay or imported audit',(ACTUAL/'extracted/02-replay.json').exists() is False
      and (ACTUAL/'extracted/03-imported-audit.json').exists() is False)
    require('actual carrier and allocation',result['carrier_commit']=='ba6b9eaffefaf09db30f087f1bfc8e9321a3922d'
      and result['allocation']=='github-actions:51688138269:1')
    archive=ACTUAL/'original_artifact.zip'
    require('original failure archive identity',meta(archive)=={'bytes':18823554,
      'sha256':'38f4cdf4a36b94c9f062a437fb963111f6a713ebfbbee078bb168251b71bfb1a'})
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        require('original115-member archive retained',len(names)==len(set(names))==115)
        require('no failed target object','objects/P196/K1WindowRetention/LengthTransport.olean' not in names)
    receipt={'schema':'p196-length4-proof-only-repair-v2','status':'SOURCE_DELTA_VERIFIED_NATIVE_ACCEPTANCE_PENDING',
      'checks_passed':len(checks),'checks':checks,'original_source':meta(oldpath),
      'repaired_source':meta(SOURCE/'LengthTransport.lean.txt'),'added_bytes':len(new)-len(old),
      'patch':meta(ROOT/'LengthTransport.proof-body.patch'),'inverse_delta':meta(ROOT/'INVERSE_DELTA.json'),
      'inverse_restored_source':{'bytes':len(restored),'sha256':h(restored),'byte_equal':restored==old},
      'all_declaration_headers_unchanged':len(a),'complete_public_headers':public,
      'changed_private_proof_bodies':changed,'definitions_changed':False,'new_assumptions':False,
      'new_axioms':False,'linter_suppression_added':False,'audits':audits,
      'actual_failure':{'run_id':51688138269,'job_id':159779689120,'artifact_id':17810360874,
        'source_commit':result['carrier_commit'],'archive':meta(archive),'member_count':115,
        'stage':meta(stagepath),'log':meta(log),'result':meta(resultpath),'exit_code':1,
        'compile_seconds':stage['seconds'],'native_processes':1,'replay_processes':0,'audit_processes':0,
        'accepted_target_object':False,'sorryAx_scope':'Failed elaboration diagnostic output only; no source placeholder or acceptance.'},
      'repair_native_processes':0,'repair_remote_mutations':0,'repaired_compilation':'NOT_RUN',
      'verification_owner':88,'verification_fence':2,'canonical_integration':False,
      'original_decimal_196_status':'UNDECIDED'}
    target=ROOT/'REPAIR_RECEIPT.json';target.write_bytes((json.dumps(receipt,indent=2,ensure_ascii=False)+'\n').encode())
    print(json.dumps({'status':receipt['status'],'checks_passed':len(checks),'receipt':str(target),**meta(target),
      'repaired_source':receipt['repaired_source'],'changed_private_proofs':changed,'complete_headers':len(a)},indent=2))

if __name__=='__main__':main()
