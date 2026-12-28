from pathlib import Path
import hashlib,json,os,shutil
R=Path('/workspace/scratch/audit-six-high100-same-history-first-native-0001')
C=Path('/workspace/scratch/audit-six-fifteen-restored-runtime-recovery-0001')
P=Path('/workspace/scratch/audit-return40-six-port-first-native-0001')
T=Path('/workspace/scratch/root468-return40-twelve-rows50-replacement-native-0001')
G=Path('/workspace/scratch/root468-original-u26-one-sevenrows49-full151')
W=Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-integration-0001/packet/reference')
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def save(n,x):
 p=R/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(json.dumps(x,indent=2)+'\n')
def copy(p,n):
 d=R/n;d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,d);assert pin(d)==pin(p)
assert all(not (R/n).exists() for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json'])
S=R/'source';J=R/'objects';S.mkdir();J.mkdir()
target='SixHigh100SamePredecessorExclusion';sources={}
for k,n,sha in [('source',target+'.lean','07d58a43643806b957e80cb7d36f910e1c67ac59b5f304457414f698d6e97cff'),('audit',target+'Audit.lean','44d76f1a568912f5fe88c05810dc00fc7c2e0d54113bf4732a0470cc1884af03')]:
 assert pin(W/n)['sha256']==sha;copy(W/n,'source/'+n);(S/n).chmod(0o444);sources[k]=dict(path=str(S/n),relative_path=n,binding=pin(S/n),permissions=292)
base=json.loads((C/'INPUT_BINDINGS.json').read_text());cv=json.loads((C/'LEAN_VERIFICATION.json').read_text());pv=json.loads((P/'LEAN_VERIFICATION.json').read_text());tv=json.loads((T/'LEAN_VERIFICATION.json').read_text());reg=json.loads((G/'EXTRA_CHECKED_OBJECTS.json').read_text())
assert cv['status']=='PASS_REUSED_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and cv['all_column50_seconds']=='558.6059059059926'
assert pv['status']==tv['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
th=G/'supplier_evidence/ThreeTwelveFutureFrame';hv=json.loads((th/'LEAN_VERIFICATION.json').read_text());assert hv['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
objectspec=[('P196.Foundations.LychrelDigitSums',Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean'),'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'),('SixFifteenFutureReturn',C/'objects/SixFifteenFutureReturn.olean','3fff771ce312ba8e7c5a111103144a4bef21e43b072aaee4fc87e06e87fcda0c'),('ThreeTwelveFutureFrame',G/'objects/ThreeTwelveFutureFrame.olean','f472815a02d2344bbf367f29aa6b1782864b420ce5e47a0b3dd145b14513b9ac'),('Return40TwelveRows50',T/'Return40TwelveRows50.olean','c0dc910f5214b3a46f4b24c859924caaa92321d05178e22575e98a29a80f905a'),('Return40SixPortScalars',P/'objects/Return40SixPortScalars.olean','0119e209224af1a3df82081ec0dbae307f0add100df05fcc4a56e7428e287e2f')]
objects=[]
for module,path,sha in objectspec:
 assert pin(path)['sha256']==sha;dest=J/(module.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 if path.stat().st_mode&511==292:os.link(path,dest);method='exact read-only hardlink'
 else:shutil.copyfile(path,dest);dest.chmod(0o444);method='exact read-only copy'
 assert pin(dest)==pin(path);objects.append(dict(module=module,path=str(dest),binding=pin(dest),permissions=292,original_path=str(path),restoration=method))
assert cv['generated_objects']['SixFifteenFutureReturn']==objects[1]['binding']
assert pv['generated_objects']['Return40SixPortScalars']==objects[4]['binding']
assert tv['object']==objects[3]['binding']
copy(C/'LEAN_VERIFICATION.json','supplier/SixFifteenFutureReturn/LEAN_VERIFICATION.json')
copy(C/'CHECKED_PUBLICATION_COMPLETE.json','supplier/SixFifteenFutureReturn/PUBLICATION_COMPLETE.json')
for f in ['01_official_replay.log','01_official_replay.resource.json','02_literal_audit.log','02_literal_audit.resource.json']:
 copy(C/f,'supplier/SixFifteenFutureReturn/'+f)
for f in ['ORIGINAL_COMPILE_AND_REPLAY_RECEIPT.json','ORIGINAL_COMPILE.log','ORIGINAL_COMPILE.resource.json']:
 copy(C/'reference'/f,'supplier/SixFifteenFutureReturn/'+f)
for n in ['SixFifteenFutureReturn.lean','SixFifteenFutureReturnAudit.lean']:copy(C/'source'/n,'supplier/SixFifteenFutureReturn/'+n)
shutil.copytree(th,R/'supplier/ThreeTwelveFutureFrame')
save('supplier/ThreeTwelveFutureFrame/INHERITED_COMPLETION_QUALIFICATION.json',[x for x in reg['additional_existing_report_recoveries'] if x['module']=='ThreeTwelveFutureFrame'])
save('supplier/ThreeTwelveFutureFrame/EXACT_INHERITED_EVIDENCE_MAP.json',reg['evidence']['ThreeTwelveFutureFrame'])
for d,module,source,audit,logs in [(T,'Return40TwelveRows50',T/'Return40TwelveRows50.lean',T/'Return40TwelveRows50Audit.lean',['compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']),(P,'Return40SixPortScalars',P/'source/Return40SixPortScalars.lean',P/'source/Return40SixPortScalarsAudit.lean',['01_compile.log','01_compile.resource.json','02_official_replay.log','02_official_replay.resource.json','03_literal_audit.log','03_literal_audit.resource.json'])]:
 copy(d/'LEAN_VERIFICATION.json','supplier/'+module+'/LEAN_VERIFICATION.json');copy(d/'CHECKED_PUBLICATION_COMPLETE.json','supplier/'+module+'/PUBLICATION_COMPLETE.json')
 copy(source,'supplier/'+module+'/source.lean');copy(audit,'supplier/'+module+'/audit.lean')
 for n in logs:copy(d/n,'supplier/'+module+'/'+n)
runtime=Path(base['runtime_root']);imports=['SixFifteenFutureReturn','ThreeTwelveFutureFrame','Return40TwelveRows50','Return40SixPortScalars']
assert [l[7:] for l in (S/(target+'.lean')).read_text().splitlines() if l.startswith('import ')]==imports
I=dict(schema=1,status='PREPARED_DISABLED_PENDING_ROOT_REVIEW',source_commit='c277dc47aabe2b88641616a0232b010e6f098c0d',source_readback='dcbc657d169bf9a851476ddeaf905047cd23ee22',source_root='research/checkpoints/f86-column50-six-high100-same-history-source-20261225',module=target,runtime_root=str(runtime),sources=sources,objects=objects,runtime_and_standard=base['runtime_and_standard'],runtime_map_reused_from=dict(path=str(C/'INPUT_BINDINGS.json'),binding=pin(C/'INPUT_BINDINGS.json'),current_success='c9081e9ede86387072f992e01a28a9acbd6938f9',current_readback='69cd69e6bc7de2c75f2f8f4c22ff686ec4a78880',whole_map_equal=True),explicit_imports=imports,explicit_project_imports=imports,transitive_foundation='P196.Foundations.LychrelDigitSums',search_path=dict(LEAN_PATH=str(J)+':'+str(runtime/'lean4/lib/lean'),LD_LIBRARY_PATH=str(runtime/'lean4/lib/lean'),PATH=str(runtime/'lean4/bin')+':/usr/bin:/bin'),other_environment='Inherited except exact pinned search variables; no historical full-environment identity claimed.',new_native_processes=0,accepted_supplier_reruns=0,global_pool_change=0,P196='UNDECIDED')
assert len(I['runtime_and_standard'])==1476;save('INPUT_BINDINGS.json',I)
save('PRIOR_ATTEMPT_HISTORY.json',dict(schema=1,prior_consumed_seconds='558.6059059059926',cost_reset=False,prior_before_SixFifteen_recovery='546.8372374849926',SixFifteen_recovery_charge='11.768668421',SixFifteen_recovery_receipt=pin(C/'LEAN_VERIFICATION.json'),SixFifteen_recovery_commit='c9081e9ede86387072f992e01a28a9acbd6938f9',SixFifteen_recovery_readback='69cd69e6bc7de2c75f2f8f4c22ff686ec4a78880',complete_prior_history=json.loads((C/'PRIOR_ATTEMPT_HISTORY.json').read_text()),native_processes_for_this_target=0,previous_target_attempts=0,old_timeout_cause='UNESTABLISHED',P196='UNDECIDED'))
save('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,target_source_unchanged=True,target_source=sources['source']['binding'],target_audit=sources['audit']['binding'],four_direct_suppliers=[dict(module='SixFifteenFutureReturn',commit='c9081e9ede86387072f992e01a28a9acbd6938f9',readback='69cd69e6bc7de2c75f2f8f4c22ff686ec4a78880',qualification='Successful original compile reused; two fresh authorized remaining stages passed.'),dict(module='ThreeTwelveFutureFrame',commit='ee399fd1132dc641f3374d76563e8b185f9fe141',readback='d0db4c3a32ac15e3540413cbc28768774e7365b1',qualification='Existing DATA-only postprocess count completion preserved; no new recovery or stage rerun.'),dict(module='Return40TwelveRows50',commit='373a93346c01944657ebd8266ff1defe75429c3c',qualification='New exact-interface replacement checked by Root; no identity claim for the missing 7260-byte draft.'),dict(module='Return40SixPortScalars',commit='79951d356ff1873a7c47c6eb0424b791177fdcb4',readback='0b88442e6a58616e89b9c6b60025290d7d751333',qualification='New exact-interface replacement checked; no identity claim for the missing 4647-byte draft.')],saved_successful_supplier_stages=12,accepted_supplier_stages_reexecuted=0,target_status='SOURCE_ONLY_PENDING_FIRST_NATIVE',P196='UNDECIDED'))
print(json.dumps(dict(status='SOURCE42_INPUTS_PREPARED_DISABLED',objects=5,runtime_standard=1476,source=sources,prior='558.6059059059926',native=0),indent=2))
