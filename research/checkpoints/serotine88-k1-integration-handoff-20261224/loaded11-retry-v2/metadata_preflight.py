"""One metadata-only validate_packet call; no dependency rerun or native stage."""
from pathlib import Path
import copy,hashlib,json,sys
def deny(e,a):
    if e in {'subprocess.Popen','os.system','os.posix_spawn','os.fork','os.forkpty','os.exec','socket.connect','socket.getaddrinfo','http.client.connect'}:raise RuntimeError('METADATA_ONLY_FORBIDS '+e)
sys.addaudithook(deny);sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;P=R/'packet';B=R.parent
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def j(p):return json.loads(Path(p).read_text())
checks=[]
def ck(n,x):
    if not x:raise RuntimeError(n)
    checks.append(n)
old=j(B/'packet/manifest.json');c=j(P/'manifest.json');pub=j(R/'PUBLICATION_MAP.json');ledger=j(R/'CONTROL_DELTA.json')
oldsource='01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb'
newsource='39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d'
ck('exact repaired source',sha(P/'LoadedTables.lean.txt')==newsource and (P/'LoadedTables.lean.txt').stat().st_size==10528)
ck('only controller source pin replaced',(P/'gate.py').read_bytes()==(B/'packet/gate.py').read_bytes().replace(oldsource.encode(),newsource.encode(),1))
ck('only two workflow manifest pins replaced',(B/'workflow.yml.txt').read_text().count(sha(B/'packet/manifest.json'))==2 and (R/'workflow.yml.txt').read_bytes()==(B/'workflow.yml.txt').read_bytes().replace(sha(B/'packet/manifest.json').encode(),sha(P/'manifest.json').encode()))
reverted=copy.deepcopy(c);reverted.pop('repair_context')
reverted['target']['sha256']=oldsource;reverted['target']['bytes']=10518
reverted['controls']['gate.py']=old['controls']['gate.py'];reverted['input_files']['LoadedTables.lean.txt']=oldsource
for n in c['repair_context']['repair_evidence']:reverted['input_files'].pop(n)
reverted['publication_parent']=old['publication_parent']
ck('manifest has only authorized pin context changes',reverted==old)
ck('exact actual parent',c['publication_parent']==pub['expected_parent']=='89a9fe0a4afdc9456c23fd0f815fda957db192e6')
ck('failed attempt explicitly retained',c['repair_context']['original_failed_run_id']==51679592695 and c['repair_context']['original_source_sha256']==oldsource and c['repair_context']['selected_repaired_source_sha256']==newsource and c['repair_context']['failed_attempt_target_acceptance'] is False)
ck('exactly seven changed or added publication files',len(pub['files'])==pub['file_count']==7 and len({f['destination'] for f in pub['files']})==7)
ck('publication bytes exact',all((R/f['local']).stat().st_size==f['bytes'] and sha(R/f['local'])==f['sha256'] for f in pub['files']))
ck('historical source binding and argument unchanged',all((P/n).read_bytes()==(B/'packet'/n).read_bytes() for n in ['SOURCE_BINDING.json','ARGUMENT.md']))
ck('all unchanged packet files remain exact',all((P/n).read_bytes()==(B/'packet'/n).read_bytes() for n in ledger['unchanged_packet_files']))
sys.path.insert(0,str(P))
import gate
gate.validate_packet(c,P)
ck('one actual validate_packet call completed without native or network',True)
ck('original packet remains unchanged',all((B/n).stat().st_size==v['bytes'] and sha(B/n)==v['sha256'] for n,v in ledger['original_packet_before_and_after'].items()))
receipt={'status':'PASS_RETRY_DELTA_METADATA_ONLY','checks':checks,'check_count':len(checks),'controller_sha256':sha(P/'gate.py'),'manifest_sha256':sha(P/'manifest.json'),'workflow_sha256':sha(R/'workflow.yml.txt'),'publication_map_sha256':sha(R/'PUBLICATION_MAP.json'),'control_delta_sha256':sha(R/'CONTROL_DELTA.json'),'preflight_script_sha256':sha(Path(__file__)),'source_sha256':newsource,'original_source_sha256':oldsource,'publication_parent':c['publication_parent'],'publication_file_count':7,'validate_packet_calls':1,'broad_dependency_review_reruns':0,'native_processes_started':0,'network_calls':0,'remote_mutations':0,'process_network_guards_active':True,'mathematical_acceptance':False}
(R/'PREFLIGHT.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(receipt,indent=2))

