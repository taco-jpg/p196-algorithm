from pathlib import Path
import ast,difflib,hashlib,json,re
WORKSPACE=Path('/workspace/scratch/ab208c869d0b')
BASE=Path(__file__).resolve().parent
ORIG=WORKSPACE/'support_recovery_v14/uniform_nine_run'
FAIL=WORKSPACE/'research_cache/swapped_r_return_diagnostic'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,d):(BASE/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
source=(ORIG/'ElevenSixFourteenUniformNineRun.lean.txt').read_text()
audit=(ORIG/'ImportedAudit.lean.txt').read_text()
meta=(ORIG/'ENDPOINTS.json').read_text()
groups_raw=(ORIG/'LOCAL_WITNESS_GROUPS.json').read_text();groups=json.loads(groups_raw)
log=(FAIL/'records/00-ElevenSixFourteenUniformNineRun/compile.log').read_text()
result=(FAIL/'RESULT.json').read_text()
assert pin(source)['sha256']=='b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921'
assert pin(audit)['sha256']=='15aa1641c2d98b0ea4de2478e5fbe79418e214873206e0fddb3fc6dd8344a982'
assert pin(log)['sha256']=='7f65e784f1d937fec43f3964e47507db2dbb3e33faa32f29164919dcf91d29e1'
assert len(groups)==84
old='  unfold LocalFourExitDiagram\n  decide\n'
new='  unfold LocalFourExitDiagram\n  refine ⟨'+', '.join('?_ ' .strip() for _ in groups)+'⟩ <;> decide\n'
assert source.count(old)==1
repaired=source.replace(old,new)
assert repaired.replace(new,old)==source
body=source.split('def LocalFourExitDiagram (u13 u14 q13 q14 : Nat) : Prop :=\n',1)[1].split('\ntheorem local_four_exit_diagram',1)[0].strip()
expected='\n'.join('  -- '+g['name']+'\n  ('+g['formula']+')'+(' ∧'if i<len(groups)-1 else '')for i,g in enumerate(groups)).strip()
assert body==expected
name='ElevenSixFourteenUniformNineRun.r1.lean.txt'
(BASE/name).write_text(repaired)
(BASE/'ImportedAudit.lean.txt').write_text(audit)
(BASE/'ENDPOINTS.json').write_text(meta)
(BASE/'REPAIRED_LOCAL_PROOF.lean.txt').write_text(repaired.split('theorem local_four_exit_diagram',1)[1].split('\nend ',1)[0])
(BASE/'ORIGINAL_LITERAL_GROUPS.json').write_text(groups_raw)
(BASE/'SOURCE.diff').write_text(''.join(difflib.unified_diff(source.splitlines(True),repaired.splitlines(True),fromfile='original-b7061b76',tofile='r1-split-local-conjunction')))
checks=[]
def check(n,ok):checks.append({'name':n,'passed':bool(ok)})
check('single observed Decidable diagnostic',log.count('error:')==1 and ':473:2: error: failed to synthesize\n  Decidable' in log)
check('original failed compile returned no object',json.loads(result)['records'][0]['exit_code']==1 and json.loads(result)['records'][0]['object'] is None)
check('later generic target not executed',len(json.loads(result)['records'])==1)
check('original full source pin exact',pin(source)['bytes']==19288)
check('original full3 audit exact',pin(audit)['bytes']==10353)
check('exactly one proof replacement',source.count(old)==1 and repaired.count(new)==1)
check('whole source inverse exact',repaired.replace(new,old)==source)
check('84 groups reproduced exactly from original definition',body==expected)
check('one proof hole for each original top-level group',new.count('?_')==84)
check('groups are already present no new assignment',len(groups)==84)
check('same literal witnesses retained','refine ⟨4,7,9,0,rfl,rfl,rfl,rfl,?_⟩' in repaired)
check('same local predicate body retained',source.split('def LocalFourExitDiagram',1)[1].split('\ntheorem local_four_exit_diagram',1)[0]==repaired.split('def LocalFourExitDiagram',1)[1].split('\ntheorem local_four_exit_diagram',1)[0])
check('first two complete endpoint proofs byte exact',source.split('theorem local_four_exit_diagram',1)[0]==repaired.split('theorem local_four_exit_diagram',1)[0])
for n in ['same_rows_nine_run_step','same_rows_nine_run_or_first_four','local_four_exit_diagram']:
 def header(s):return s.split('theorem '+n,1)[1].split(' := by',1)[0]
 check('unchanged public header '+n,header(source)==header(repaired))
check('identical imports',re.findall(r'^import .*$',source,re.M)==re.findall(r'^import .*$',repaired,re.M))
check('identical options',re.findall(r'^set_option .*$',source,re.M)==re.findall(r'^set_option .*$',repaired,re.M))
check('identical axiom requests',re.findall(r'^#print axioms .*$',source,re.M)==re.findall(r'^#print axioms .*$',repaired,re.M))
check('public metadata byte exact',(BASE/'ENDPOINTS.json').read_text()==meta)
md=json.loads(meta)
check('full3 native audit renderer exact',md['audit_header']+'\n'.join(md['type_examples'])+'\n'+''.join('#print axioms '+e+'\n'for e in md['endpoints'])==audit)
check('no new unsafe axiom or tactic',not re.search(r'\b(?:sorry|admit|native_decide)\b',repaired))
check('no new import or arithmetic enumeration',repaired.count('#eval')==source.count('#eval')==0)
check('only proof shape changes',repaired[:repaired.index(new)]==source[:source.index(old)] and repaired[repaired.index(new)+len(new):]==source[source.index(old)+len(old):])
ast.parse(Path(__file__).read_text());check('repair builder syntax parsed',True)
assert all(c['passed']for c in checks),[c['name']for c in checks if not c['passed']]
delta={'status':'SOURCE_REPAIR_PREPARED_DIAGNOSTIC_PENDING','reason':'Observed Decidable synthesis failure at the single whole fixed local conjunction. Replace that one invocation with an explicit 84-field conjunction refinement, then apply decide separately to each unchanged closed group. The log does not prove a specific internal recursion or instance-search limit.',
 'original_source':pin(source),'repaired_source':pin(repaired),'unchanged_audit':pin(audit),
 'unchanged_metadata':pin(meta),'edit':{'old':old,'new':new,'occurrences':1,'exact_reverse':True},
 'observed_failure':{'bundle_blob':'c46139dbac58b121ea22d928290f115e5dd3829d','log':pin(log),'result':pin(result),
 'compile_seconds':28.049521492001077,'object':None,'later_generic_return_executed':False},
 'full3_headers_unchanged':True,'old_native':0,'new_diagnostic_for_repaired_source':False,
 'canonical_acceptance_claim':False}
dump('REPAIR.json',delta)
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY','count':len(checks),'checks':checks,'canonical_acceptance_claim':False})
(BASE/'PROOF.md').write_text('# UniformNineRun local-diagram proof repair\n\nThe fixed witness remains (u13,u14,q13,q14)=(4,7,9,0). The full LocalFourExitDiagram definition, all 84 original top-level groups, both generic point/run proofs, all three public types, metadata, full imported audit, imports, options, and axiom print requests are unchanged.\n\nThe original compiler reported failed Decidable synthesis for the entire nested conjunction at line473. The repair first constructs the same conjunction with exactly84 holes, then applies ordinary kernel-checked decide to each smaller unchanged closed group. No new assignment is searched, no arithmetic premise is weakened, and no global realization is added. No specific internal instance-search limit is inferred from the log.\n\nThe exact original failed source/log/result remain archived. This revision has only static checks so far; a fresh bounded local diagnostic still needs the native slot. Canonical acceptance remains pending.\n')
(BASE/'history').mkdir(exist_ok=True)
history={'Original_UniformNineRun.lean.txt':source,'Original_ImportedAudit.lean.txt':audit,'Original_ENDPOINTS.json':meta,'compile.log':log,'RESULT.json':result}
for n,s in history.items():(BASE/'history'/n).write_text(s)
names=[name,'ImportedAudit.lean.txt','ENDPOINTS.json','REPAIRED_LOCAL_PROOF.lean.txt','ORIGINAL_LITERAL_GROUPS.json','SOURCE.diff','REPAIR.json','AUTHOR_CHECKS.json','PROOF.md','build_repair.py']+['history/'+n for n in history]
files={n:(BASE/n).read_text() for n in names}
dump('SOURCE_PACKET.json',{'schema':'p196-uniform-nine-run-r1-local-conjunction-repair-v1','status':'SOURCE_REPAIR_PENDING_DIAGNOSTIC_AND_REVIEW',
 'module':md['module'],'files':files,'pins':{n:pin(s)for n,s in files.items()},'file_count':len(files),
 'source':pin(repaired),'audit':pin(audit),'author_check_count':len(checks),'old_native':0,'canonical_acceptance_claim':False})
dump('FREEZE.json',{'source':pin(repaired),'audit':pin(audit),'metadata':pin(meta),'packet':pin((BASE/'SOURCE_PACKET.json').read_bytes()),'files':len(files),'static_checks':len(checks),'old_native':0,'canonical_acceptance_claim':False})
print((BASE/'FREEZE.json').read_text())
