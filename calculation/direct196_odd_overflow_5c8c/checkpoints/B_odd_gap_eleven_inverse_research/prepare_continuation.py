from pathlib import Path
import hashlib,json

WORK=Path('/workspace/scratch/5c8c105226cc')
B=Path('calculation/direct196_odd_overflow_5c8c')
C=B/'checkpoints/B_odd_gap_eleven_inverse_research'
old=json.loads((WORK/C/'checkpoint.json').read_text())
refs={p['path']:p for p in old['files']}
def info(path):
 data=(WORK/path).read_bytes()
 return dict(path=str(path),bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
for path,pin in refs.items():
 if path==str(C/'README.md'):continue
 if not (WORK/path).is_file():continue
 actual=info(Path(path))
 assert all(actual[k]==pin[k] for k in ['bytes','sha256','git_blob']),(path,actual,pin)
dirs=[
 'proof_extensions/B_odd_gap_eleven_third_centre_two_witness',
 'proof_extensions/B_odd_gap_eleven_third_nine_prefix_witness',
 'proof_extensions/B_odd_gap_eleven_growing_five_row_witness',
 'proof_extensions/B_odd_gap_eleven_sixth_predecessor_parity',
 'verification/B_odd_gap_eleven_third_centre_two_root_review',
 'verification/B_odd_gap_eleven_third_nine_prefix_repo_survey',
 'verification/B_odd_gap_eleven_centre_repo_survey',
 'verification/B_sixteen_ordinary_uniform_scope_repo_survey',
 'verification/B_eleven_ordinary_uniform_scope_repo_survey',
 'verification/FwdW3_4_18_10_repo_survey',
 'checkpoints/B_odd_gap_eleven_five_row_family_draft']
new=set(json.loads((WORK/C/'selected_adapter_paths.json').read_text()))
for d in dirs:
 new.update(str(p.relative_to(WORK)) for p in (WORK/B/d).rglob('*') if p.is_file())
new.update(str(C/p) for p in ['README.md','prepare_continuation.py','selected_adapter_paths.json'])
for path in new:refs[path]=info(Path(path))
cp=dict(schema='p196.odd-inverse-research-checkpoint.v2',status='SOURCE_RESEARCH_PENDING_NATIVE',p196_status='UNDECIDED',
 base=dict(commit='56945c7565f47d4d14611562234e8475638b8953',tree='9010f97693e271dc7f383d0e60cf9949989b0eb5'),
 additional_provenance_parent='ea2243aa9d588f3f434a33d39d9da79235b0439f',
 previous_checkpoint=dict(commit='cdc2bca55093d8f696c2e4abe18508cb4671f43e',sha256='ae217e791550cc3369e86484a74cc368690082e10eb8af59d5a579978b3a2027'),
 reused_sources=old.get('reused_sources',old.get('new_mathematical_sources',[])),
 new_mathematical_sources=[
  dict(module='BOddGapElevenThirdCentreTwoWitness',endpoints=2,peer='27/0+12',scope='Complete nongrowing third centre2 word, G3=4; no actual occurrence'),
  dict(module='BOddGapElevenThirdNinePrefixWitness',endpoints=2,peer='71/0+12',scope='Arbitrary two nine blocks; G3=9; no actual occurrence'),
  dict(module='BOddGapElevenGrowingFiveRowWitness',endpoints=3,peer='in progress separately',scope='Arbitrary m=2r+7 full five coefficient maps; two growths'),
  dict(module='BOddGapElevenSixthPredecessorParity',endpoints=3,peer='in progress separately',scope='Neutral finite half-walk accepts exactly odd r; growing walk empty')],
 published_actual_restriction=dict(commit='56945c7565f47d4d14611562234e8475638b8953',module='BFourthFifthCompatibility',endpoints=5,peer='36/0+14',status='SOURCE_ONLY_UNCOMPILED',scope='Actual Gprefix1,8,17 at t>=102 has G3 in0,1,9; SAME predecessor retained'),
 native_count=dict(owner='lean_environment',failed_candidate='4258494ca8330f3c5b04907f06633350044b1f22',failed_run=52201943191,failed_boundary='2d9cae63fa63a4ffa8d5a84f5cc35f08a2f017d9',
  selected_retry='46700b01f583381c23b9d836ce80b269c27d3065',run=52205520188,job=161437002917,attempt=1,
  status='Workflow SUCCESS reported; original log saved; derived acceptance interpretation in progress',
  original_saved_commit='51793343ce352e4d71d71c24670e3d37b313df3b',original_log_sha256='0553bdf41c61802040b760b7d00315c94a99fea22523ad8928a27ca2d0085772',original_endpoint='CLOSED; acquired once; do not reGET'),
 old_provider_audits=old.get('old_provider_audits'),
 next_native_chain=dict(owner='lean_environment',first='Complete count335 custody; accepted-only BFourthFifthCompatibility singleton',later='Separate old5/full66 + odd6 + first3 + secondcentre3 + exactcount1 = full79',adapter_commit='ea2243aa9d588f3f434a33d39d9da79235b0439f',adapter_status='SOURCE_ONLY_UNINSTALLED',accepted_dependencies_rebuilt=0),
 resolved_scope=dict(five_row='Finite J3 fixes F/G true centres4/2, U even centre10, V true centre14; physical/refinement wrappers pending',ordinary16='Fin1 fixedm51, not uniform; G4 differs9 versus4',ordinary11='Full5 audit Fin2 only; complete source unavailable after bounded routes',guard='Accepted FwdW3 [4,18,10] has code8655 and result some0; no exclusion'),
 remaining_mathematics='Attach arbitrary-r finite parity to SAME physical/canonical predecessor; generic corrected72b5 walk bridges are being extracted with zero novelty credit. No actual196 occurrence or complete family cover is asserted.',
 remaining_native='All newly saved mathematical modules remain source-only. New physical/actual consumers also need their distinct pending provider closure. Existing count originals, ordinary16 and partial109 scopes remain separate.',
 files=[refs[k] for k in sorted(refs)],guards=['No verified-tree edit','No workflow/ref activation','No original endpoint request by root','No repeated accepted proof action','No arbitrary parameter or orbit census'])
(WORK/C/'checkpoint.json').write_text(json.dumps(cp,indent=2)+'\n')
new.add(str(C/'checkpoint.json'))
print(json.dumps(dict(old_refs={k:v for k,v in refs.items() if k not in new},new_files={k:(WORK/k).read_text() for k in sorted(new)},checkpoint=cp)))
