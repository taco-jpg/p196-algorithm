from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,o):(P/n).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n')
excluded={'SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt','PUBLICATION_RECEIPTS.json','TRANSFER_MANIFEST.json'}
names=[str(f.relative_to(P)) for f in sorted(P.rglob('*')) if f.is_file() and f.relative_to(P).parts[0] not in ('reproduction_workspace','transfer','__pycache__') and f.name not in excluded]
target=P/'reproduction_workspace';target.mkdir(exist_ok=True)
for n in names:
 f=target/n;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(read(n))
r=subprocess.run([sys.executable,str(target/'check_source.py')],cwd=target,text=True,capture_output=True)
assert r.returncode==0,r.stderr
outputs=['OneLowTwoBackSevenAdvance.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','POINT_ADAPTERS.json','AUTHOR_CHECKS.json']
for n in outputs:assert(target/n).read_text()==read(n),n
(P/'REPRODUCTION_STDOUT.txt').write_text(r.stdout);(P/'REPRODUCTION_STDERR.txt').write_text(r.stderr)
save('REPRODUCTION.json',{'schema':'p196-source-data-reproduction-v1','command':['python','check_source.py'],'exit_code':r.returncode,'complete_report_byte_equal':True,'inputs':{n:pin(read(n)) for n in names},'exact_outputs':{n:pin(read(n)) for n in outputs},'stdout':pin(r.stdout),'stderr':pin(r.stderr),'executed':'Source generation and data checks only. No Lean/native/provider/ref operation.'})
names+=['REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt']
files={n:{'content':read(n),**pin(read(n))} for n in names}
m=json.loads(read('ENDPOINTS.json'));a=json.loads(read('AUTHOR_CHECKS.json'))
packet={'schema':'p196-complete-source-repair-packet-v1','task':'SevenAdvance R1 isolated Nat arithmetic after actual original heartbeat failure','module':m['module'],'status':'Source-only R1; exact source/audit/delta/data reproduction preserved. Independent repair review and fresh original native pending.','source_path':'OneLowTwoBackSevenAdvance.lean.txt','audit_path':'ImportedAudit.lean.txt','full_endpoint_count':4,'endpoint_argument_counts':[15,14,26,32],'file_count':len(files),'source':pin(read('OneLowTwoBackSevenAdvance.lean.txt')),'audit':pin(read('ImportedAudit.lean.txt')),'author_check':{'checks':a['checks_passed'],'findings':a['findings_count'],'path':'AUTHOR_CHECKS.json',**pin(read('AUTHOR_CHECKS.json'))},'original_failure':{'native_processes':1,'compile_exit':1,'accepted':0,'source_commit':'b6b78a22faf3e3c865b0e8d03ccf0c3d170914a1','log':pin(read('history/attempt1_compile.log')),'receipt':pin(read('history/attempt1_compile.json'))},'native_repair_status':'NOT_RUN','acceptance_status':'NOT_CLAIMED','files':files}
save('SOURCE_PACKET.json',packet);save('SOURCE_PACKET_PIN.json',{**pin(read('SOURCE_PACKET.json')),'created_git_blob':False,'full_remote_readback':False})
print(json.dumps({'packet':pin(read('SOURCE_PACKET.json')),'file_count':len(files),'source':packet['source'],'audit':packet['audit'],'checks':a['checks_passed'],'findings':a['findings_count']}))
