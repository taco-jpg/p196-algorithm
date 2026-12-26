from pathlib import Path
import hashlib,json,shutil,subprocess,sys
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(raw):
 b=raw.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,o):(P/n).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n')
meta=json.loads(read('ENDPOINTS.json'));author=json.loads(read('AUTHOR_CHECKS.json'))
save('PROVENANCE.json',{
 'schema':'p196-controlled-u4-source-provenance-v1','module':meta['module'],
 'parent':{'packet_git_blob':'ab6a15244875f78cff770735dc30e305a4bcf085','packet_bytes':802363,'packet_sha256':'2565492a9c97724081fe185eb267ac25ee4b8798bbb460f57bdbb69a534f6e09','source':pin(read('context/ParentSource.lean.txt')),'status':'Parent V2 has author307+24 and exact original-failure history; repaired native verification is not asserted by this packet.'},
 'adapter_template':{'source_git_blob':'a807c9a9a3a98a78ab2a65cb772f3b5a66dcf40c','source':pin(read('context/RepeatZero.lean.txt')),'public_endpoint':'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following','status':'Existing accepted source, retrieved once as an immutable saved source. It is not directly applied under the changed R-back/upper hypotheses. The exact reversible adapter remains a new uncompiled proof.'},
 'literal_imports':['P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance'],
 'helper_reuse':{'count':6,'origin':'Complete ParentSource.lean.txt','room_helper_origin':'The exact copied parent room body retains the OddDeparture ce9 source-review provenance in ParentProvenance.json; no Odd native acceptance is inferred.'},
 'draft_history':{'git_blob':'649f232eabea8e84e4c09ee95dc408738a527da0','bytes':456221,'sha256':'6d6e36be23b85bd1ef3914a62795af0370229f622ae67584dc373a60a7e38256','created_and_full_readback':True,'status':'Preserved before priority FirstDeparture independent review; source/audit remain identical, author checker and reproduction were added afterward.'},
 'scope':{'full_endpoints':3,'arguments':[15,22,32],'whole_parent':True,'same_selected':True,'new_Q_cover_premise':False,'new_room_premise':False,'incoming_E':'1/10, matched low/back','outgoing_E':'8/17, matched low/back','outgoing_ports':'001/110','unconditional_recurrence':False,'new_actual196_conclusion':False},
 'native_by_author':False,'provider_original_acquisition':False,'ref_or_main_mutation':False,
 'file_git_pins':'Computed identities unless accompanied by a genuine returned creation/readback record.'
})
names=[str(f.relative_to(P)) for f in sorted(P.iterdir()) if f.is_file() and f.name not in ['SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt','PUBLICATION_RECEIPT.json'] and not f.name.startswith('DRAFT_')]
names += [str(f.relative_to(P)) for f in sorted((P/'context').iterdir()) if f.is_file()]
names += [str(f.relative_to(P)) for f in sorted((P/'history').iterdir()) if f.is_file()]
target=P/'reproduction_workspace';target.mkdir(exist_ok=True)
for n in names:
 f=target/n;f.parent.mkdir(parents=True,exist_ok=True);f.write_text(read(n))
r=subprocess.run([sys.executable,str(target/'check_source.py')],cwd=target,text=True,capture_output=True)
assert r.returncode==0,r.stderr
outputs=['OneLowTwoBackThreeFourNine.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','AUTHOR_CHECKS.json']
for n in outputs:assert (target/n).read_text()==read(n),n
(P/'REPRODUCTION_STDOUT.txt').write_text(r.stdout);(P/'REPRODUCTION_STDERR.txt').write_text(r.stderr)
save('REPRODUCTION.json',{'schema':'p196-source-data-reproduction-v1','command':['python','check_source.py'],'exit_code':r.returncode,'complete_report_byte_equal':True,'inputs':{n:pin(read(n)) for n in names},'exact_outputs':{n:pin(read(n)) for n in outputs},'stdout':pin(r.stdout),'stderr':pin(r.stderr),'executed':'Source generation and data checks only. No Lean/native/provider/ref operation.'})
names+=['REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt']
files={n:{'content':read(n),**pin(read(n))} for n in names}
packet={'schema':'p196-complete-source-packet-v1','task':'Controlled strict-U4 all9 successor from SAME U3 result','module':meta['module'],'status':'Complete source-only candidate; author data checks passed; independent review and native verification pending.','source_path':'OneLowTwoBackThreeFourNine.lean.txt','audit_path':'ImportedAudit.lean.txt','full_endpoint_count':3,'endpoint_argument_counts':[15,22,32],'file_count':len(files),'source':pin(read('OneLowTwoBackThreeFourNine.lean.txt')),'audit':pin(read('ImportedAudit.lean.txt')),'author_check':{'checks':author['checks_passed'],'findings':author['findings_count'],'path':'AUTHOR_CHECKS.json',**pin(read('AUTHOR_CHECKS.json'))},'native_status':'NOT_RUN','acceptance_status':'NOT_CLAIMED','files':files}
packet['revision']='R1_PREVENTIVE_ALIAS_NORMALIZATION'
packet['repair']=json.loads(read('REPAIR.json'))
save('SOURCE_PACKET.json',packet);save('SOURCE_PACKET_PIN.json',{**pin(read('SOURCE_PACKET.json')),'created_git_blob':False,'full_remote_readback':False})
print(json.dumps({'packet':pin(read('SOURCE_PACKET.json')),'file_count':len(files),'source':packet['source'],'audit':packet['audit'],'checks':author['checks_passed'],'findings':author['findings_count']}))
