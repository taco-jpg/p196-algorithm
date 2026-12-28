from pathlib import Path
import hashlib,json,os,shutil
R=Path('/workspace/scratch/audit-six-fifteen-restored-runtime-recovery-0001')
B=Path('/workspace/scratch/audit-return40-six-port-first-native-0001')
O=Path('/workspace/scratch/audit-six-fifteen-future-return-overlay-0001')
F=Path('/workspace/scratch/audit-six-fifteen-saved-object-recovery-0001')
L=json.loads((R/'SAVED_INPUT_LOOKUP.json').read_text())
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def bare(x):return {k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
def save(n,x):
 p=R/n;assert not p.exists(),str(p);p.write_text(json.dumps(x,indent=2)+'\n')
assert all(not (R/n).exists() for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json'])
S=R/'source';J=R/'objects';S.mkdir();J.mkdir();(R/'reference').mkdir()
sources={}
for k,n in [('source','SixFifteenFutureReturn.lean'),('audit','SixFifteenFutureReturnAudit.lean')]:
 assert pin(O/n)==bare(L[k]);shutil.copyfile(O/n,S/n);(S/n).chmod(0o444)
 assert pin(S/n)==bare(L[k]);sources[k]=dict(path=str(S/n),relative_path=n,binding=pin(S/n),permissions=292)
p=Path(L['foundation']['path']);assert pin(p)==bare(L['foundation']) and p.stat().st_mode&511==292
d=J/'P196/Foundations/LychrelDigitSums.olean';d.parent.mkdir(parents=True);os.link(p,d)
q=J/'SixFifteenFutureReturn.olean';assert pin(O/q.name)==bare(L['object'])==pin(F/q.name)
shutil.copyfile(O/q.name,q);q.chmod(0o444)
assert pin(O/'LEAN_VERIFICATION.json')==L['reused_compile']['receipt_binding']
assert pin(F/'LEAN_VERIFICATION.json')==L['closed_failed_replay_180']['receipt_binding']
assert L['reused_compile']['stage']['returncode']==0 and not L['reused_compile']['stage']['timed_out']
assert L['reused_compile']['stage']['object']==pin(q)
assert pin(O/'compile.log')==bare(L['reused_compile']['compile_log'])
assert pin(O/'compile.resource.json')==L['reused_compile']['stage']['resource_evidence_binding']
I=json.loads((B/'INPUT_BINDINGS.json').read_text());V=json.loads((B/'LEAN_VERIFICATION.json').read_text())
assert V['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and V['all_column50_seconds']=='546.8372374849926'
assert len(I['runtime_and_standard'])==1476
for x in I['runtime_and_standard']:
 if x['path'].endswith(('/bin/lean','/bin/lean4checker','/Lean/Elab/Tactic/Omega.olean')):assert pin(x['path'])==bare(x)
objects=[dict(module=n,path=str(p),binding=pin(p),permissions=292) for n,p in [('P196.Foundations.LychrelDigitSums',d),('SixFifteenFutureReturn',q)]]
T=Path(I['runtime_root'])
X=dict(schema=1,status='PREPARED_DISABLED_PENDING_ROOT_REVIEW',module='SixFifteenFutureReturn',source_commit='846c55ed5319ac770ba9af1511fedeb3539d58fa',source_readback='39be75de0c46421efa0eb4e9d158004f58d135ba',source_commit_scope='Partial result with successful compile and failed replay; no previous three-stage acceptance.',runtime_root=str(T),sources=sources,objects=objects,saved_object=pin(q),runtime_and_standard=I['runtime_and_standard'],runtime_map_reused_from=dict(path=str(B/'INPUT_BINDINGS.json'),binding=pin(B/'INPUT_BINDINGS.json'),checked_commit='79951d356ff1873a7c47c6eb0424b791177fdcb4',checked_readback='0b88442e6a58616e89b9c6b60025290d7d751333',whole_map_equal=True),explicit_imports=['P196.Foundations.LychrelDigitSums'],explicit_project_imports=['P196.Foundations.LychrelDigitSums'],search_path=dict(LEAN_PATH=str(J)+':'+str(T/'lean4/lib/lean'),LD_LIBRARY_PATH=str(T/'lean4/lib/lean'),PATH=str(T/'lean4/bin')+':/usr/bin:/bin'),other_environment='Inherited except pinned search-path overrides; complete prior inherited environment equality is not claimed.',native_processes_started=0,compile_processes_allowed=0,global_pool_change=0,P196='UNDECIDED')
save('INPUT_BINDINGS.json',X)
save('PRIOR_ATTEMPT_HISTORY.json',dict(schema=1,prior_consumed_seconds='546.8372374849926',cost_reset=False,prior_before_SixPort='522.2489548869926',SixPort_charge='24.588282598',SixPort_receipt=pin(B/'LEAN_VERIFICATION.json'),SixPort_commit='79951d356ff1873a7c47c6eb0424b791177fdcb4',SixPort_readback='0b88442e6a58616e89b9c6b60025290d7d751333',complete_prior_history=json.loads((B/'PRIOR_ATTEMPT_HISTORY.json').read_text()),reused_compile=L['reused_compile'],closed_replay_180=L['closed_failed_replay_180'],cause_of_old_timeouts='UNESTABLISHED',new_compile_allowed=False,current_native_processes=0,P196='UNDECIDED'))
for p,n in [(O/'LEAN_VERIFICATION.json','ORIGINAL_COMPILE_AND_REPLAY_RECEIPT.json'),(O/'compile.log','ORIGINAL_COMPILE.log'),(O/'compile.resource.json','ORIGINAL_COMPILE.resource.json'),(O/'official_replay.log','ORIGINAL_REPLAY_60.log'),(O/'official_replay.resource.json','ORIGINAL_REPLAY_60.resource.json'),(F/'LEAN_VERIFICATION.json','CLOSED_REPLAY_180_RECEIPT.json'),(F/'official_replay.log','CLOSED_REPLAY_180.log'),(F/'official_replay.resource.json','CLOSED_REPLAY_180.resource.json'),(B/'LEAN_VERIFICATION.json','CURRENT_SIXPORT_RECEIPT.json'),(B/'CHECKED_PUBLICATION_COMPLETE.json','CURRENT_SIXPORT_PUBLICATION.json')]:shutil.copyfile(p,R/'reference'/n)
print(json.dumps(dict(status='INPUTS_PREPARED_DISABLED',objects=2,runtime_standard=1476,source=sources,prior='546.8372374849926',native=0)))
