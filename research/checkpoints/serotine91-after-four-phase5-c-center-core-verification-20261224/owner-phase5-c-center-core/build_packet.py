from pathlib import Path
import ast, hashlib, importlib.util, json, re
P=Path(__file__).resolve().parent
MOD='P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore'
NAME='exact_phase_five_c_profile_forces_second_center_gap'
SOURCE='ElevenSixFourteenAfterFourPhaseFiveCCenterCore.lean.txt'
def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(name,value):
    (P/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
s=(P/SOURCE).read_text()
original=(P/'history/diagnostic_core_v0'/SOURCE).read_text()
typ=s.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0]
profile=s.split('def PhaseFiveCCenterProfile ',1)[1].split(' : Prop :=\n',1)[1].split('\n\nprivate theorem',1)[0]
fulltyp=typ.replace('PhaseFiveCCenterProfile e u E L w','('+profile.strip()+')')
head='import '+MOD+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
example='example\n'+fulltyp+' := by\n  exact '+MOD+'.'+NAME+' e u A E L w he hu hAE hEL hw0 hHalf heg heu hU0 hT0 hR0 hQ1 hS0 hZ0 hProfile hsmall\n'
audit=head+example+'\n#print axioms '+MOD+'.'+NAME+'\n'
meta={'module':MOD,'imports':['P196.Foundations.LychrelDigitSums'],'endpoints':[MOD+'.'+NAME],
 'audit_layout':'batched','audit_header':head,'type_examples':[example],'source':pin(s),'audit':pin(audit),
 'status':'SOURCE_ONLY_EXACT_PROFILE_CORE_CANONICAL_ACCEPTANCE_PENDING'}
(P/'ImportedAudit.lean.txt').write_text(audit)
(P/'PROFILE.lean.txt').write_text(profile)
dump('ENDPOINTS.json',meta)
guard_path=P.parent/'after_first_four_next/lean_source.py'
spec=importlib.util.spec_from_file_location('phase5_center_guard',guard_path)
guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
(P/'lean_source.py').write_text(guard_path.read_text())
checks=[]
def check(n,v):checks.append({'name':n,'passed':bool(v)})
repair=json.loads((P/'DIAGNOSTIC_ALIAS_REPAIR.json').read_text())
check('sole accepted Foundation import',guard.imports(s)==['P196.Foundations.LychrelDigitSums'])
check('one public and two private declarations',len(re.findall(r'^theorem ',s,re.M))==1 and len(re.findall(r'^private theorem ',s,re.M))==2)
check('one21-clause actual profile',len(re.findall(r'^def ',s,re.M))==1 and profile.count(' ∧')+1==21)
check('all row aliases are actual successors',s.count('let T := nextColumns u L')==4)
check('SAME incoming agreement retained','(heu : ∀ j, j<L → nextColumns e E j=u j)' in typ)
check('two admissible supplied rows','(he : Admissible E e) (hu : Admissible L u)' in typ)
check('all widths linked','(hAE : E=A+1) (hEL : L=E+1)' in typ)
check('retained half bound strengthened','(hHalf : w≤A/2)' in typ and typ.endswith('    w<A/2'))
check('both parities explicit','A=2*w ∨ A=2*w+1' in s)
check('even case is SAME carry collision','rw [hIndex,hULow] at hUBack' in s)
check('accepted incoming and outgoing center APIs reused',s.count('even_center_overflow')==1 and s.count('odd_center_no_overflow')==3 and s.count('odd_center_overflow')==1)
check('five actual admissibility transports',s.count('NormalizationBridge.admissible_next')==5)
check('actual odd center chain12 4 10 2 2 5 10',all(t in s for t in ['u (w+1)=12','T (w+1)=4','R (w+1)=10','Q (w+1)=2','S (w+1)=2','Z (w+1)=5','W (w+1)=10']))
check('adjacent S10 and Z0 derived','have hS10 : S w=10' in s and 'have hZZero : Z w=0' in s)
check('W-small is retained actual premise','∀ j, j<L+1 → W j≤9' in typ)
check('no A-alias selection or pending import','chi' not in s and 'OrdinaryNinePrefix' not in s and 'AfterFirstFourContinuation' not in s)
check('no enumeration or induction','native_decide' not in s and 'induction' not in s)
check('private repair reverses whole source',s.replace(repair['inserted_text'],'')==original)
check('full public declaration unchanged',s.split('theorem '+NAME+'\n',1)[1]==original.split('theorem '+NAME+'\n',1)[1])
check('full1 audit unchanged after repair',audit==(P/'history/diagnostic_core_v0/ImportedAudit.lean.txt').read_text())
check('complete profile expanded in full1','PhaseFiveCCenterProfile' not in example and len(re.findall(r'^example\b',audit,re.M))==1)
check('native audit rendering exact',audit==head+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('canonical audit rendering exact',audit==head+example.rstrip()+'\n\n#print axioms '+MOD+'.'+NAME+'\n')
check('source lexical checks',not list(guard.banned_matches(guard.strip(s))) and not list(guard.meta_matches(guard.strip(s))))
check('audit lexical checks',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('parentheses balanced',s.count('(')==s.count(')') and audit.count('(')==audit.count(')'))
ast.parse(Path(__file__).read_text());check('text-only generator parses',True)
assert all(c['passed'] for c in checks),[c for c in checks if not c['passed']]
results={d:json.loads((P/'diagnostics'/d/'RESULT.json').read_text()) for d in ['core_v0','core_r1']}
for d,r in results.items():
    assert r['log']['sha256']==pin((P/'diagnostics'/d/'compile.log').read_bytes())['sha256']
activity={'canonical_native_executions':0,'isolated_diagnostic_compiler_processes':2,
 'old_native_executions':0,'checker_executions':0,'full_runtime_manifest_bound':False,
 'canonical_acceptance_claim':False,'ref_mutations':0}
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY_DIAGNOSTICS_SEPARATE','checks':checks,
 'count':len(checks),'source':pin(s),'audit':pin(audit),**activity})
dump('CONSTRUCTION.json',{'module':MOD,'public_type':typ,'expanded_public_type':fulltyp,
 'profile':profile,'audit_example':example,'source':pin(s),'audit':pin(audit)})
dump('PROVENANCE.json',{'status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_ORIGINAL_NATIVE_PENDING',
 'author':'direct196_frontier','source':pin(s),'audit':pin(audit),'full_public_types':1,
 'only_import':'P196.Foundations.LychrelDigitSums',
 'foundation_source_sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57',
 'foundation_original_object_sha256':'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4',
 'producer_continuation':{'owner':'b17ac29be05cb01ce3ce1412177ba68fb9b77074',
   'directory':'research/checkpoints/serotine91-after-first-four-continuation-20261224',
   'source_sha256':'e7d30959ce87cfb38ee48d30a737dcb4191c4039dfa7cec6699f75976df558c1',
   'imported_by_core':False,'status':'FULL_SOURCE_PASS189_PLUS24_NATIVE_PENDING'},
 'scope':'Exact actual profile only; both ancestor parities excluded at the next center. No all-arm exclusion or A-alias selection.',
 'diagnostic_results':results,**activity})
names=[SOURCE,'ImportedAudit.lean.txt','ENDPOINTS.json','PROFILE.lean.txt','MATHEMATICAL_NOTE.md',
 'OVERLAP_CHECK.json','DIAGNOSTIC_ALIAS_REPAIR.json','AUTHOR_CHECKS.json','CONSTRUCTION.json',
 'PROVENANCE.json','build_packet.py','lean_source.py']
for dirname in ['context','history','diagnostics']:
    names += [str(f.relative_to(P)) for f in sorted((P/dirname).rglob('*')) if f.is_file() and f.suffix!='.olean']
files={n:(P/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-phase5-c-center-source-packet-v1',
 'status':'INDEPENDENT_SOURCE_REVIEW_AND_CANONICAL_NATIVE_PENDING','module':MOD,
 'files':files,'pins':{n:pin(v) for n,v in files.items()},'source':pin(s),'audit':pin(audit),
 'full_public_types':1,'author_checks':len(checks),**activity})
print(json.dumps({'source':pin(s),'audit':pin(audit),'metadata':pin((P/'ENDPOINTS.json').read_bytes()),
 'packet':pin((P/'SOURCE_PACKET.json').read_bytes()),'files':len(files),'checks':len(checks)}))
