#!/usr/bin/env python3
"""Assemble the exact unexecuted c24b source packet; text and metadata only."""
from pathlib import Path
import hashlib,json,re,difflib
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
ROOT=B/'source47/f11_neutral_sources'
OUT=ROOT/'packet'
OLD=P/'root45/f11_neutral_next_source/packet_v3'
CAND=P/'root45/f11_neutral_sources_candidate'
H=lambda b:hashlib.sha256(b).hexdigest()
C=[]
def ck(label,ok):
 C.append({'label':label,'passed':bool(ok)})
 if not ok: raise AssertionError(label)
def save(name,value):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 d=value.encode() if isinstance(value,str) else (json.dumps(value,ensure_ascii=False,indent=2,sort_keys=True)+'\n').encode()
 p.write_bytes(d);return {'path':name,'sha256':H(d),'bytes':len(d)}
def copy(name,path,sha=None):
 d=path.read_bytes()
 if sha:ck('exact input '+str(path),H(d)==sha)
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(d)
 ck('exact copy '+name,p.read_bytes()==d)
 return {'path':name,'sha256':H(d),'bytes':len(d)}
def headers(s):
 out={}
 for m in re.finditer(r'(?m)^(?:private )?theorem\s+(\w+)',s):
  end=s.index(':= by',m.start())+len(':= by')
  out[m.group(1)]=s[m.start():end]
 return out
def imports(s):return re.findall(r'(?m)^import\s+(\S+)\s*$',s)
def tuple_fields(s):
 m=list(re.finditer(r'(?s)  exact ⟨hold,(.*?)⟩',s))[-1]
 return ['hold']+[x.strip() for x in m.group(1).split(',')]
def module_of(n):
 return ('P196.N152CarrySeparation.' if n=='NeutralRunInverse' else 'P196.UniformCapLeftTailDynamics.')+n
def main():
 ck('fresh packet',not OUT.exists());OUT.mkdir(parents=True)
 name='RootEightThirteenTwelveElevenNeutralSources';source_path=name+'.lean'
 source=(CAND/source_path).read_text();ss=H(source.encode())
 ck('exact c24b source',ss=='c24b71ff2375a82290e50fe6a217c5465752af584f23e173fc60428c7e760c29' and len(source.encode())==18614)
 copy(source_path,CAND/source_path,ss)
 parent_name='RootEightThirteenTwelveElevenNeutralNext'
 parent=(OLD/(parent_name+'.lean')).read_text()
 ck('exact47 parent',H(parent.encode())=='47f3482ccecf00d4c26c072ad58d99cfde630838a73c24b69142d491e2925cb6')
 ck('one exact direct import',imports(source)==[module_of(parent_name)])
 sh=headers(source);ph=headers(parent)
 oldep='returning_phase10_twelve_one_eleven_neutral_next';newep=oldep+'_sources'
 oldprefix=ph[oldep].replace('theorem '+oldep+'\n','theorem '+newep+'\n',1).removesuffix(':= by').rstrip()
 ck('complete old physical header literal prefix',sh[newep].startswith(oldprefix+' ∧'))
 oldfields=tuple_fields(parent);newfields=tuple_fields(source)
 ck('complete73 constructor literal prefix',len(oldfields)==73 and len(newfields)==74 and newfields[:73]==oldfields and newfields[-1]=='hcontinuation')
 ck('two unchanged resources', 'set_option maxHeartbeats 4000000' in source and 'set_option maxRecDepth 10000' in source)
 ck('no admitted proof',re.search(r'\b(sorry|admit)\b',source) is None)
 eps=re.findall(r'(?m)^#print axioms (\S+)$',source)
 ck('two endpoint audits',eps==['ThirteenTwelveElevenNeutralSources.eleven_neutral_next_sources',newep])
 full_eps=['UniformCapLeftTailDynamics.'+x for x in eps]
 save('registry.json',{'module':module_of(name),'source_path':source_path,'source_sha256':ss,'source_utf8_bytes':len(source.encode()),'imports':imports(source),'endpoints':full_eps,'status':'SOURCE_ONLY_PEER_AND_NATIVE_PENDING'})
 save('complete_headers.json',sh)
 save('physical_prefix_check.json',{'old_complete_header':ph[oldep],'new_complete_header':sh[newep],'old_constructor_fields':oldfields,'new_constructor_fields':newfields,'literal_prefix':True})
 old=(CAND/'history_ac8c7c24.lean.txt').read_text()
 ck('exact unexecuted preimage',H(old.encode())=='ac8c7c24b95b88483b8c2ff11eb0d777ed866b7308e591d640f46b4d31709c13')
 inverse=source.replace('rcases hlEq with rfl','subst l').replace('rcases hg9 with rfl','subst g')
 ck('exact two-site inverse',inverse==old)
 copy('history/ac8c7c24_source.lean.txt',CAND/'history_ac8c7c24.lean.txt')
 copy('history/original_source_boundary.json',CAND/'source_boundary.json')
 save('source.diff',''.join(difflib.unified_diff(old.splitlines(True),source.splitlines(True),fromfile='ac8c7c24',tofile='c24b71ff')))
 save('correction.json',{'kind':'UNEXECUTED_EXPLICIT_EQUALITY_ELIMINATION','old_sha256':H(old.encode()),'current_sha256':ss,'sites':['subst l -> rcases hlEq with rfl','subst g -> rcases hg9 with rfl'],'inverse_exact':True,'own_compiler_failure':False,'all_headers_imports_options_audits_unchanged':headers(old)==sh and imports(old)==imports(source)})
 corep=B/'accepted546_original_annex/core546.json';core=json.loads(corep.read_text())
 ck('exact current546 core',H(corep.read_bytes())=='bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e' and core['accepted_count']==len(core['pairs'])==546)
 by={x['module']:x for x in core['pairs']}
 copy('context/core546.json',corep)
 copy('context/accepted546_review.json',B/'accepted546_original_annex/review.json','6082e34078770fb99bcb1100f0f10f602cc715288580423e0722f84839e107bc')
 peer=B/'source47/f11_neutral_sources_inputs/parent_review_28e5.json'
 copy('adopted_reviews/parent47_cap_review.json',peer,'28e5ef0557e155928fcfaef0befffd9a7634be81d78b02b18234f39ff55dd934')
 copy('adopted_reviews/eleven85_cap_review.json',OLD/'adopted_reviews/f11_parent_review.json','5d0f9c53355d388e6205cc208037e1242c5aa435e8d22f922e323380b8091f36')
 copy('history/parent47_author_dependency_bindings.json',OLD/'dependency_bindings.json')
 support=[]
 paths=[(parent_name,OLD/(parent_name+'.lean'))]
 paths += [(p.name.removesuffix('.lean.txt'),p) for p in sorted((OLD/'support').glob('*.lean.txt'))]
 extra=['RootEightThirteenTwelveSixteenFollowingCarry','RootEightThirteenTwelveSixteenNineExclusion','RootEightThirteenTwelveLateHeadCorrelations','RootEightPhaseTenTwelveOneUniqueFront']
 paths += [(n,B/('continuation544/lean/P196/UniformCapLeftTailDynamics/'+n+'.lean')) for n in extra]
 supporttext={}
 for n,path in paths:
  d=path.read_bytes();mod=module_of(n);pin=copy('support/'+n+'.lean.txt',path);row=by.get(mod)
  ck('support source identity '+n,row is None or row['source_sha256']==pin['sha256'])
  support.append({'module':mod,'source_sha256':pin['sha256'],'bytes':pin['bytes'],'path':pin['path'],'accepted_tuple':row,'status':'ACCEPTED546_ORIGINAL' if row else 'SOURCE_REVIEWED_OWN_NATIVE_PENDING'})
  supporttext[n]=d.decode()
 ck('exact FollowingCarry341',H(supporttext['RootEightThirteenTwelveSixteenFollowingCarry'].encode())=='341ca264e124342981d0d5c59c66a2d2b128d677a6df861c304939249d0a7790')
 ck('exact source subject not accepted',module_of(name) not in by and module_of(parent_name) not in by)
 required={
  parent_name:[oldep],
  'RootEightThirteenTwelveSixteenFollowingCarry':['reverse_zero_head_upper'],
  'RootEightThirteenTwelveSixteenNineExclusion':['reverse_digits_cons','late_ten_ports','fifteen_source_front','thirteen_twelve_front_first'],
  'RootEightPhaseTenTwelveOneUniqueFront':['returning_phase10_twelve_one_phase7_thirteen_twelve'],
  'RootEightNeutralSixteenEarlierFront':['phase8_residual_cons'],
  'NeutralRunInverse':['neutral_cell','aligned_cons'],
 }
 api={}
 for mod,names in required.items():
  hh=headers(supporttext[mod]);api[mod]={}
  for n in names:
   ck('full API header '+mod+'.'+n,n in hh)
   api[mod][n]=hh[n]
 save('complete_api_headers.json',api)
 save('dependency_bindings.json',{'direct_imports':imports(source),'current_accepted_count':546,'current_core_sha256':H(corep.read_bytes()),'support':support,'parent_source_commit':'883c76feba8a9b8ce258cb091ff45d639109699d','parent_review_commit':'4c17ac2e0e663631085340c423381bb9633fc382','native_status':'PENDING_OWN_AND_TRANSITIVE_GATES','active544_unchanged':True,'historical_parent536_metadata_retained':True})
 save('author_claims.json',{'status':'SOURCE_ONLY_PEER_AND_NATIVE_PENDING','own_compiler_calls':0,'own_checker_calls':0,'scalar_enumeration_calls':0,'full_physical_fields_before':73,'full_physical_fields_after':74,'mathematics':['The complete late A/T maps exclude the actual L reverse1 outlet0 for F=11::14::N, using A=2::9::A2 and the actual T.tail reverse1 outlet0.','The actual high L reverse1 exit and complete phase8 residual force L=9::H, H.reverse inlet1 outlet1, and K=9::M.','The accepted neutral_cell inverse at low1/reverse0 gives the exact source n=4 or9 with S.reverse inlet0 outlet0, retaining the neutral9 branch.','M=aligned S ((n+1)/10)0++[8] and its actual reverse0 outlet1 imply S nonempty; no nonempty H premise is invented.','The complete phase8Residual M 0 9=H++[16] and all old Q/B/A/T/E/D words remain.'],'limitations':['No whole-F11 exclusion or attainability is asserted.','Every own and transitive pending source still requires its own original native acceptance.','Current544 targets and active original work are unchanged.']})
 copy('authoring/assemble_packet.py',Path(__file__))
 save('author_text_checks.json',{'status':'PASS','checks':C,'count':len(C),'proof_calls':0,'intake_calls':0,'object_reads':0})
 save('README.md','# F11 neutral continuation source\n\nExact c24b source, two endpoints, source-only. The conditional same-word result retains every prior physical field and appends the complete next neutral suffix. Full dependency sources, private alias declarations, accepted546 tuples, parent peers and unexecuted correction history are included. No compiler, checker, proof, numerical census or intake was run by this packet assembly. The active continuation544 is unchanged.\n')
 files=[]
 for p in sorted(OUT.rglob('*')):
  if p.is_file():files.append({'path':p.relative_to(OUT).as_posix(),'sha256':H(p.read_bytes()),'bytes':p.stat().st_size})
 manifest={'module':module_of(name),'module_count':1,'endpoint_count':2,'endpoints':full_eps,'source_path':source_path,'source_sha256':ss,'source_utf8_bytes':len(source.encode()),'status':'SOURCE_ONLY_PEER_AND_NATIVE_PENDING','files':files}
 save('manifest.json',manifest)
 print(json.dumps({'packet':str(OUT),'files':len(files)+1,'bytes':sum(p.stat().st_size for p in OUT.rglob('*') if p.is_file()),'checks':len(C),'source_sha256':ss,'manifest_sha256':H((OUT/'manifest.json').read_bytes())}))
if __name__=='__main__':
 try:main()
 except Exception as ex:
  ROOT.mkdir(parents=True,exist_ok=True);(ROOT/'authoring_failure.json').write_text(json.dumps({'error':str(ex),'checks':C,'proof_calls':0},indent=2)+'\n')
  raise
