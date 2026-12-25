from pathlib import Path
import difflib,hashlib,json,re

here=Path(__file__).parent
work=Path('/dev/shm/p196-exact506-completion37')
name='P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwelveOneJoint'
original=(work/'lean'/Path(name.replace('.','/')+'.lean')).read_text()
assert hashlib.sha256(original.encode()).hexdigest()=='c2bdc6bd023c7d7861fab7fd0e52f904115fe275acce96049a89cae7a02359f2'
start=original.index(' := by\n',original.index('theorem joint_six_fronts'))+len(' := by\n')
end=original.index('\n#print axioms joint_six_fronts',start)
proof=(here/'joint_proof.lean.txt').read_text()
current=original[:start]+proof+original[end:]
assert current.replace(proof,original[start:end],1)==original
assert current[:start]==original[:start] and current[current.index('\n#print axioms joint_six_fronts'):]==original[end:]
target=here/'RootEightPhaseSevenTwelveOneJoint.lean'
assert not target.exists()
target.write_text(current)
(here/'original_failed_source.lean.txt').write_text(original)
(here/'exact_delta.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),current.splitlines(True),fromfile='original_c2bdc6',tofile='explicit_front_cases')))
receipt=work/'lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseSevenTwelveOneJoint/20261225T182516398001Z/receipt.json'
raw=receipt.read_bytes();r=json.loads(raw)
assert r['passed'] is False and r['steps'][0]['exit_code']==-9
(here/'original_builder_receipt.json').write_bytes(raw)
(here/'original_compile.log').write_bytes(receipt.with_name('compile.log').read_bytes())
report={'schema':'p196-completion37-joint-proof-repair/v1','status':'SOURCE_REPAIR_NATIVE_PENDING',
 'module':name,'original_source_sha256':hashlib.sha256(original.encode()).hexdigest(),
 'source_sha256':hashlib.sha256(current.encode()).hexdigest(),'source_utf8_bytes':len(current.encode()),
 'original_builder_receipt_sha256':hashlib.sha256(raw).hexdigest(),
 'observed_failure':{'compile_exit_code':-9,'seconds':r['steps'][0]['seconds'],'maxrss_kib':r['steps'][0]['maxrss_kib'],'empty_compile_log':True},
 'failure_interpretation':'Signal9 near971MiB; memory-pressure hypothesis, not a proved OOM cause.',
 'change':'Only joint_six_fronts proof body: split the existing first/second scalar rows explicitly and construct SixFronts with simp. No broad omega across disjunctive predicates.',
 'all_headers_imports_options_and_other_bodies_exact':True,'exact_inverse':True,
 'resource_limits_changed':False,'compiler_calls_for_new_source':0,'checker_calls_for_new_source':0,
 'accepted_proofs_replayed':0,'p196_decided':False}
(here/'repair.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
