import pathlib,json,zipfile,hashlib,stat,time,datetime
R=pathlib.Path(__file__).resolve().parent;O=R/'audit';O.mkdir(exist_ok=True)
I=json.loads((R/'AUDIT_INPUTS.json').read_text());P=R/'P196_Row129_Predicate_Conversion_51726897000_Original_Artifact.zip'
def H(b):return hashlib.sha256(b).hexdigest()
def F(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
assert P.stat().st_size==I['zip_bytes'] and F(P)==I['zip_sha256']
Z=zipfile.ZipFile(P);names=Z.namelist();assert len(names)==len(set(names))
inv=[]
for v in Z.infolist():
 pp=pathlib.PurePosixPath(v.filename);assert not pp.is_absolute() and '..' not in pp.parts and not v.is_dir()
 h=hashlib.sha256();n=0
 with Z.open(v) as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);n+=len(b)
 assert n==v.file_size
 inv.append(dict(path=v.filename,bytes=n,sha256=h.hexdigest(),crc32=format(v.CRC,'08x'),compressed_bytes=v.compress_size,archive_mode=stat.S_IMODE(v.external_attr>>16),external_attr=v.external_attr))
(O/'ZIP_MEMBER_INVENTORY.json').write_text(json.dumps(inv,indent=2,sort_keys=True)+'\n')
ix={r['path']:r for r in inv}
def J(p):return json.loads(Z.read(p))
A=J('acceptance_receipt.json');V=J('round_0001/verification.json');S=J('round_0001/source_receipt.json');T=J('round_0001/verification_exit.json');C=J('COMPLETE.json')
assert A==I['log_reported_acceptance']
assert ix['round_0001/verification.json']['sha256']==I['report_sha256'] and ix['round_0001/verification.json']['bytes']==I['report_bytes']
for d in [A,S]:assert d['commit']==I['prepared_commit'] and d['tree']==I['prepared_tree'] and d['base']==I['base'] and d['bootstrap']==I['bootstrap']
assert V['source_commit']==I['prepared_commit'] and V['base']==I['base'] and V['source_tree_sha256']==A['source_tree_sha256']
assert V['status']=='passed' and V['mode']=='changed' and V['errors']==[]
assert V['verification_script_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert V['verification_support_sha256']['lean_source.py']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
own={r['module']:r for r in I['selected_sources']};ph=V['phases'];kr=ph['kernel_replay']
assert set(ph)=={'rules','build','kernel_replay','axioms'} and all(v['status']=='passed' for v in ph.values())
assert ph['build']['returncode']==0 and ph['build']['selected_module_count']==7 and set(V['requested_build_modules'])==set(own)
assert kr['module_count']==7 and kr['requested_replay_count']==7 and kr['accepted_unchanged_count']==0 and kr['incomplete_count']==0 and kr['errors']==[] and set(kr['accepted_module_keys'])==set(own)
ep='PeriodicCapReturn.Full684QuadCertificate.Cut2.row129_checked';aud=V['endpoint_audits']['Full684QuadCut2Pilot129']
assert ph['axioms']['endpoint_entries_checked']==1 and ph['axioms']['errors']==[] and aud['requested']==[ep]
assert set(aud['observed_axioms'][ep])==set(V['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert A['own_source_modules']=={m:r['sha256'] for m,r in own.items()}
assert A['official_verify_invocations']==1 and not A['separate_full_build_performed']
assert not any(A[k] for k in ['main_read_merged_or_written','publication_attempted','P196_resolved','cap_witness'])
assert T['exit_code']==0 and not T['timed_out'] and T['termination_reason'] is None and T['error'] is None
assert T['command']==['python3','tools/verify.py','--changed',I['base'],'--report-json','/home/runner/work/_temp/f86-sparse-incremental/round_0001/verification.json']
assert T['lean_limits']=={'rss_bytes':8589934592,'wall_seconds':1200}
assert Z.read('round_0001/verification_exit.json')==Z.read('processes/official_verify/exit_receipt.json')
assert ix['processes/official_verify/output.log']['sha256']==T['log_sha256'] and ix['processes/official_verify/output.log']['bytes']==T['log_bytes']
assert J('RUN_INTENT.json')['configuration_sha256']==I['config_sha256']
assert C['acceptance_sha256']==ix['acceptance_receipt.json']['sha256'] and C['accepted_export_receipt_sha256']==ix['accepted_objects_receipt.json']['sha256']
assert C['new_source_modules']==7 and C['new_endpoints']==1
keep=[p for p in names if not p.startswith('original/') and not p.startswith('accepted_objects/')]
keep+=['accepted_objects/FILE_MANIFEST.json','accepted_objects/lean/.lake/kernel-replay-ok.json','original/accepted_objects/FILE_MANIFEST.json','original/accepted_objects/lean/.lake/kernel-replay-ok.json']
keep+=['accepted_objects/'+r['path'] for r in own.values()]
for n in sorted(set(keep)):
 p=R/'exact_members'/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(Z.read(n))
d=dict(status='PASS_ARCHIVE_CRC_HASHES_AND_OFFICIAL_ACCEPTANCE',completed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),members=len(inv),uncompressed_bytes=sum(x['bytes'] for x in inv),zip_sha256=I['zip_sha256'],official_argv=T['command'],official_elapsed_seconds=T['elapsed_seconds'],observed_group_peak_rss_bytes=T['observed_group_peak_rss_bytes'],full_internal_Lake_output_available=T['full_internal_Lake_output_available'],stack_limit_attested=False,retained_code_executed=False,selected_builds=7,fresh_replays=7,endpoint_audits=1)
(O/'AUDIT_A.json').write_text(json.dumps(d,indent=2,sort_keys=True)+'\n');print(json.dumps(d),flush=True)
