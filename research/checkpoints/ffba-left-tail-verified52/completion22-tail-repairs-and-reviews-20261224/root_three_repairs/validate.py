from pathlib import Path
import hashlib,json,re,shutil,difflib
out=Path('/tmp/p196_completion22_three_root_repairs_static_review')
out.mkdir(exist_ok=True)
newroot=Path('/tmp/p196_completion22_root_repairs')
oldroot=Path('/workspace/scratch/ffba608bf883/provenance/completion22_terminal_51696466392/failures')
specs=[
('RootEightPhaseNineSixteenPairs','9a289a6596265d0d8f9c108797190c2b14508818595cae09ab4412814b5063cf'),
('RootEightClosingSixEighteenWordWitnesses','5f5ceb7e409c90e7090449e987c7863ea99129faf6544d2d62ea985361fc15c2'),
('RootEightClosingSixFirstLowPhaseFiveOne','9f13dcc581aa256b4a0a77b8c11e51dadc3077a45893317512185a9e91712b84')]
sha=lambda b:hashlib.sha256(b).hexdigest()
headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\s[\s\S]*?(?= :=)',s)
records=[]
for name,wanted in specs:
 npath=newroot/name/(name+'.lean');opath=oldroot/('P196.UniformCapLeftTailDynamics.'+name)
 meta=json.loads((newroot/name/'repair.json').read_text())
 a=(opath/'source.lean').read_bytes();b=npath.read_bytes()
 assert sha(a)==meta['original_source_sha256']
 assert sha(b)==wanted==meta['source_sha256']
 for kind,key in [('receipt.json','original_receipt_sha256'),('compile.log','original_log_sha256')]:
  assert sha((opath/kind).read_bytes())==meta[key]
 old=a.decode();new=b.decode()
 assert headers(old)==headers(new)
 assert re.findall(r'(?m)^import .+$',old)==re.findall(r'(?m)^import .+$',new)
 assert re.findall(r'(?m)^set_option .+$',old)==re.findall(r'(?m)^set_option .+$',new)
 if name.endswith('SixteenPairs'):
  start='private theorem phase9_sixteen_pairs_finite'
  end='private theorem phase9_sixteen_pairs_numeric'
  before,ob=old.split(start);nbefore,nb=new.split(start)
  obody,after=ob.split(end);nbody,nafter=nb.split(end)
  assert before==nbefore and after==nafter
  oh,op=obody.split(' := by\n',1);nh,np=nbody.split(' := by\n',1)
  assert oh==nh and op=='  unfold PhaseNineSixteenPairs\n  decide +kernel\n\n'
  assert all(('have h'+x+'Cases : '+x+'.val=0 ∨ '+x+'.val=1') in np for x in ['b','c','d','e','f'])
  wline=next(x for x in np.splitlines() if 'have hwCases' in x)
  assert re.findall(r'w.val=(\d+)',wline)==[str(i) for i in range(19)]
  assert np.count('rcases ')==6 and np.rstrip().endswith('simp_all [PhaseNineSixteenPairs]')
  mode='PRIVATE_PROOF_ONLY_EXPLICIT_608_BRANCHES_NO_ENUMERATION_EXECUTED'
 else:
  addition=('open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n' if name.endswith('WordWitnesses') else 'open OpeningSixthContinuationInternal\n')
  assert new.count(addition)==1 and new.replace(addition,'',1)==old
  mode='ONE_NAMESPACE_LINE_ONLY'
 dest=out/name;dest.mkdir(exist_ok=True)
 for src,target in [(npath,'successor.lean'),(opath/'source.lean','original_source.lean.txt'),(opath/'receipt.json','original_receipt.json'),(opath/'compile.log','original_compile.log'),(newroot/name/'repair.json','author_repair.json')]:
  shutil.copyfile(src,dest/target)
 diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original',tofile='successor'))
 (dest/'proof_only.diff').write_text(diff)
 records.append({'module':meta['module'],'source_sha256':sha(b),'source_bytes':len(b),'original_source_sha256':sha(a),'original_receipt_sha256':meta['original_receipt_sha256'],'original_log_sha256':meta['original_log_sha256'],'headers_unchanged':len(headers(old)),'imports_unchanged':True,'options_unchanged':True,'mode':mode,'diff_sha256':sha(diff.encode())})
 assert npath.read_bytes()==b and (opath/'source.lean').read_bytes()==a
support=Path('/workspace/scratch/ffba608bf883/provenance/accepted289_source_recovery/accepted_sources/P196')
defs=[]
for rel in ['N152CarrySeparation/SevenFrameLiteralBridge.lean','UniformCapLeftTailDynamics/OpeningSixthEarlyEdges.lean']:
 p=support/rel;b=p.read_bytes();defs.append({'path':str(p),'sha256':sha(b),'bytes':len(b)})
 (out/Path(rel).name).write_bytes(b)
result={'status':'PASS_DATA_ONLY_EXACT_DELTAS','records':records,'definition_sources':defs,'compiler_calls':0,'checker_calls':0,'numerical_enumerations':0,'source_mutations':0,'accepted_reruns':0}
(out/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
