from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(raw):
 b=raw.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,o):(P/n).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n')
meta=json.loads(read('ENDPOINTS.json'));author=json.loads(read('AUTHOR_CHECKS.json'))
excluded={'SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt','PUBLICATION_RECEIPTS.json'}
names=[str(f.relative_to(P)) for f in sorted(P.iterdir()) if f.is_file() and f.name not in excluded]
names += [str(f.relative_to(P)) for f in sorted((P/'context').iterdir()) if f.is_file()]
names += [str(f.relative_to(P)) for f in sorted((P/'history').iterdir()) if f.is_file()]
target=P/'reproduction_workspace';target.mkdir(exist_ok=True)
for n in names:
 f=target/n;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(read(n))
r=subprocess.run([sys.executable,str(target/'check_source.py')],cwd=target,text=True,capture_output=True)
assert r.returncode==0,r.stderr
outputs=['OneLowTwoBackSevenNineTenReturn.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','AUTHOR_CHECKS.json']
for n in outputs:assert(target/n).read_text()==read(n),n
(P/'REPRODUCTION_STDOUT.txt').write_text(r.stdout);(P/'REPRODUCTION_STDERR.txt').write_text(r.stderr)
save('REPRODUCTION.json',{'schema':'p196-source-data-reproduction-v1','command':['python','check_source.py'],'exit_code':r.returncode,'complete_report_byte_equal':True,'inputs':{n:pin(read(n)) for n in names},'exact_outputs':{n:pin(read(n)) for n in outputs},'stdout':pin(r.stdout),'stderr':pin(r.stderr),'executed':'Source generation and data checks only. No Lean/native/provider/ref operation.'})
names+=['REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt']
files={n:{'content':read(n),**pin(read(n))} for n in names}
packet={'schema':'p196-complete-source-packet-v1','task':'SAME U7 return with existing U9 and strict-U10 profiles, unchanged32 caller','module':meta['module'],'status':'Complete source-only candidate; author data checks passed; independent review and native verification pending.','source_path':'OneLowTwoBackSevenNineTenReturn.lean.txt','audit_path':'ImportedAudit.lean.txt','full_endpoint_count':4,'endpoint_argument_counts':[7,15,23,32],'file_count':len(files),'source':pin(read('OneLowTwoBackSevenNineTenReturn.lean.txt')),'audit':pin(read('ImportedAudit.lean.txt')),'author_check':{'checks':author['checks_passed'],'findings':author['findings_count'],'path':'AUTHOR_CHECKS.json',**pin(read('AUTHOR_CHECKS.json'))},'native_status':'NOT_RUN','acceptance_status':'NOT_CLAIMED','prefreeze_source_history':json.loads(read('AUTHORING_HISTORY.json')),'files':files}
save('SOURCE_PACKET.json',packet);save('SOURCE_PACKET_PIN.json',{**pin(read('SOURCE_PACKET.json')),'created_git_blob':False,'full_remote_readback':False})
print(json.dumps({'packet':pin(read('SOURCE_PACKET.json')),'file_count':len(files),'source':packet['source'],'audit':packet['audit'],'checks':author['checks_passed'],'findings':author['findings_count']}))
