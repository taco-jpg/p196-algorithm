#!/usr/bin/env python3
"""Package completed observations and exact custody; no proof or checker reevaluation."""
from pathlib import Path
import gzip
import hashlib
import json

root=Path('/workspace/scratch/uniform-one-small-return-full-independent-review195')
candidate=Path('/workspace/scratch/cap-one-small-return-full-source195')
packet=root/'packet'
assert not packet.exists()
packet.mkdir()
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
      'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
def save(name,raw):
    if not isinstance(raw,(str,bytes)):raw=json.dumps(raw,ensure_ascii=False,indent=2)+'\n'
    if isinstance(raw,str):raw=raw.encode()
    dest=packet/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    assert dest.read_bytes()==raw
    return {'file':name,**pin(raw)}
publication=json.loads((candidate/'PUBLICATION_COMPLETE.json').read_text())
current=json.loads((root/'INDEPENDENT_DATA_CURRENT.json').read_text())
assert current['passed']==240 and current['failed']==0
copied=[]
for source in sorted((candidate/'packet').rglob('*')):
    if source.is_file():
        name='candidate/'+source.relative_to(candidate/'packet').as_posix()
        copied.append(save(name,source.read_bytes()))
assert len(copied)==33
for source in sorted((root/'reference').iterdir()):
    if source.is_file():save('reference/'+source.name,source.read_bytes())
save('reference/CANDIDATE_PUBLICATION_COMPLETE.json',(candidate/'PUBLICATION_COMPLETE.json').read_bytes())
sidecar_pins=[]
for item in publication['readback']['files']:
    raw=(candidate/'readback'/item['file']).read_bytes()
    assert all(pin(raw)[key]==item[key] for key in ['bytes','sha256','git_blob_sha1'])
    sidecar_pins.append(save('reference/CandidateReadback/'+item['file'],raw))
for name in ['INDEPENDENT_REVIEW.py','INDEPENDENT_REVIEW_CURRENT.py','REVIEW_PREDICATE_CORRECTION.py',
             'REVIEW_PREDICATE_CORRECTION.json','INDEPENDENT_DATA_CURRENT.json','INDEPENDENT_INTERFACES.json']:
    save(name,(root/name).read_bytes())
save('INDEPENDENT_DATA_INITIAL.json',(root/'INDEPENDENT_DATA.json').read_bytes())
assessments=[
 {'topic':'Current composition ownership','finding':'Cap authored both new wrapper proofs. This review reads those proofs and their four current interfaces. The reviewer authored the bounded-Q2 supplier; its separate Root27-check/13-finding peer is reused without reviewing that proof as independent work.'},
 {'topic':'Caller boundary','finding':'The generic31 and actual50 telescopes are byte-identical to their corresponding parents after endpoint renaming. No new caller assumption is introduced, including P0=10, Q=1, or Q=2.'},
 {'topic':'Entire retained result','finding':'The four complete parent files are recovered by exact scoped inverses. Each new type retains its whole old selected-exit body as the left conjunct, with every surrounding parent branch unchanged.'},
 {'topic':'SAME witnesses','finding':'One parent call selects j/prior and then exit/oldData. The proof returns exactly those objects; it does not select a second ancestor, phase index, or exit.'},
 {'topic':'Returned guards','finding':'The actual proof introduces precisely the inherited twelve outer guards and five nested guards. The existing phaseB/exitFourteen/nextFourteen guards and new U-one/reflected-one/Q-one-or-two conditions remain in the returned conclusion.'},
 {'topic':'Conjunction projections','finding':'Parsing the actual old body shows oldData.1.1 is the interval/port result. Its fifth conjunct is OneEightLow111ExitPorts, and its seventh is the inclusive state interval. The proof selects the SAME exit using the first lower-bound conjunct and Nat.le_refl.'},
 {'topic':'Future boundary','finding':'The complete selected/selectedFuture span is exactly the already-reviewed parent span. The selected state yields its own FutureBoundary through selected.1.2.2; no low-C-zero or other frame is substituted.'},
 {'topic':'Both supplier applications','finding':'Each current source applies both public suppliers with exactly26 arguments in the same order. P/U/W/L/exit, all admissibility/growth/non-growth/small-output premises, the selected future and exit ports, and hOne/hHigh are preserved.'},
 {'topic':'Actual head derivation','finding':'The actual50 proof copies the entire existing folded_emission_overflow/hAP/hA0 derivation of P0=10. The generic31 parent already has that premise. No actual caller is strengthened.'},
 {'topic':'Q1 consequence','finding':'Under Q(exit+2)=1, the exact supplier returns a positive matched base at exit+3, base at most2, with the full same-U emission equation. The guard is not assumed at the public boundary.'},
 {'topic':'Q2 consequence','finding':'Under Q(exit+2)=2, the complete bounded-return predicate survives: SAME finish/base, positive base at most5, finish+1<W, matched equality, U emission, and every interval state. The new bound is finish at most exit+3, and only finish=exit+3 forces base at most2.'},
 {'topic':'Literal hygiene','finding':'Both full literal appendices equal the retained supplier literal results after capture-safe i-to-exit substitution. The new finish/base/s binders are local to their new clause. Every inherited expanded clause remains exact; both audits call the complete31/50 current endpoint.'},
 {'topic':'Imports and aliases','finding':'The held complete OneTwoReturn source explicitly imports OneImmediateReturn, making the Q1 API available through the bounded-Q2 import. The current actual T/R/Q abbreviations are the exact three transparent History24 definitions. Only bound-variable alpha-renaming is needed for generic hPU/hsmall.'},
 {'topic':'Queries and qualification','finding':'All two source and four audit axiom commands remain exact. This is source-only review; no Lean, replay, controller, author suite, historical suite, or runtime scan ran. No object, resource approval, global closure, or canonical admission follows.'}
]
assessment_pin=save('PROOF_ASSESSMENTS.json',{'schema':'p196-independent-small-return-proof-findings195-v1','findings':assessments})
data_pin=pin((root/'INDEPENDENT_DATA_CURRENT.json').read_bytes())
interface_pin=pin((root/'INDEPENDENT_INTERFACES.json').read_bytes())
sources=[{'file':row['file'],**{k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}} for row in publication['source_files']]
references={'schema':'p196-independent-small-return-source-authorities195-v1',
 'candidate':publication['candidate'],'candidate_readback':publication['readback'],
 'whole_candidate_files':copied,'sidecar_bodies':sidecar_pins,
 'parent':{'source_custody_commit':'15d75ef5068dac067debb3ee2cb4f8419651e9b2',
           'source_custody_root':'research/checkpoints/low111-exact-source-recovery195/source',
           'peer_file':'candidate/reference/ParentPeer/INDEPENDENT_SOURCE_REVIEW.json',
           'peer_readback_file':'candidate/reference/ParentPeer/SOURCE_READBACK.json',
           'qualification':'The genuine parent review was completed locally during the historical Git pause. Its remote fields were null at that freeze; the exact source custody is separately published.'},
 'q1':{'source_custody_commit':'62e67c5407026bca6a63d3abdbfbc53d4ed16727',
       'peer_file':'candidate/reference/Q1Peer/INDEPENDENT_SOURCE_REVIEW.json',
       'peer_readback_file':'candidate/reference/Q1Peer/SOURCE_READBACK.json'},
 'q2':{'source_commit':'4a67985fec74409598302d71ddcefffe0c6fa3e9',
       'source_readback':'8edcd4cdddd2b5d385e7674075a0589a1929e5c8',
       'genuine_root_peer':'23ac34766b6fa7878332755e5f5b309a3361b05e',
       'genuine_root_readback':'36fd8fb084eff2ed434cc806c3e72937dc5c6ef2',
       'reviewer_authored_supplier':True},
 'extra_whole_source_carriers':[
   {'file':'reference/OneEightLow111OneTwoReturn.lean','origin':'Previously whole-held Cloud source u195_Q2; import edge only inspected','identity':pin((root/'reference/OneEightLow111OneTwoReturn.lean').read_bytes())},
   {'file':'reference/SeventeenOneHistory24.lean','origin':'/workspace/scratch/uniform-fourteen-interior-generic-dependency183/sources/SeventeenOneHistory24.lean; exact three alias definitions only inspected','identity':pin((root/'reference/SeventeenOneHistory24.lean').read_bytes())}]}
save('REFERENCE_BINDINGS.json',references)
main={'schema':'p196-one-small-return-full-independent-source-review195-v1',
 'status':'PASS_INDEPENDENT_SOURCE_REVIEW_SOURCE_ONLY','reviewer':'uniform_gluing','author':'cap_continuation',
 'candidate':publication['candidate'],'candidate_readback':publication['readback'],
 'source_files':sources,'current_independent_checks':240,'failed_current_checks':0,
 'manual_proof_assessments':len(assessments),'data_report':{'file':'INDEPENDENT_DATA_CURRENT.json',**data_pin},
 'exact_interfaces':{'file':'INDEPENDENT_INTERFACES.json',**interface_pin},'proof_findings':assessment_pin,
 'public_arities':[31,50],'full_literal_arities':[31,50],'parent_whole_file_inverses':4,
 'complete_parent_conclusions_retained':True,'SAME_witnesses':['A','P','U','V','W','L','j','exit'],
 'returned_guards':{'outer':12,'nested':5,'new_Q1_Q2_are_conclusion_guards':True},
 'additional_caller_premises':0,'candidate_corrections_requested':0,
 'supplier_arguments':26,'source_axiom_queries':2,'literal_axiom_queries':4,
 'review_history':{'initial_passed':238,'initial_failed':2,'failure_kind':'Reviewer omitted alpha-normalization of forall k versus forall j in two type comparisons.',
   'preserved_initial':'INDEPENDENT_DATA_INITIAL.json','retained_passed_records':238,'reevaluated_predicates':2,
   'current_complete_checker_reruns':0,'candidate_edits':0},
 'independence':{'current_wrapper_authored_by_reviewer':False,
   'bounded_Q2_supplier_authored_by_reviewer':True,
   'Q2_authority':'Separate genuine Root23ac3476/36fd8fb0 reused without rerunning it.',
   'prior_involvement':'The reviewer authored and reviewed earlier ancestor/future suppliers and source/control evidence. No current Cap wrapper edit was authored in this review.'},
 'qualifications':['All four current source/audit files remain uncompiled by this review.',
   'Existing source peers are source authority, not a current complete native dependency admission.',
   'Q4 and every unrelated parent alternative remain unchanged.',
   'The bounded Q2 witness may return immediately with base at most5; base at most2 is asserted only for its delayed endpoint.',
   'The exact local carrier is ready for Root central Library/Git publication; no new remote review locator is claimed here.'],
 'runtime_actions':{'Lean':0,'official_replay':0,'controller':0,'author_suites':0,'historical_suites':0,'physical_runtime_scans':0},
 'new_object':None,'native_acceptance':False,'control_approval':False,'all7_originals':'OPEN','P196':'UNDECIDED'}
main_pin=save('INDEPENDENT_SOURCE_REVIEW.json',main)
save('README.md','# Independent source review: SAME-exit Q1/Q2 attachment\n\nCurrent candidate: `81d066f782f35c0936efa12b0b99df2199e9aafc`, complete readback `583d5662fe640d9fc1f788ffb7adec29e1a95822`.\n\nThe current generic31/actual50 composition passes 240 independent DATA observations 和 14 proof assessments. Every parent clause, SAME witness, original12+5 returned guards, 和 complete literal interface is retained. No candidate correction is requested.\n\nThe two initial failed observations concerned reviewer alpha-normalization only. Their exact records 和 checker are preserved; 238 passing records were reused, 和 only those two comparisons were reevaluated.\n\nThe reviewer authored the bounded-Q2 supplier. Its separate genuine Root review is reused; current Cap wrapper authorship is disjoint. The result remains SOURCE_ONLY_UNCOMPILED, with no native or control approval.\n')
save('SEAL_REVIEW.py',Path(__file__).read_bytes())
all_files={p.relative_to(packet).as_posix():p.read_bytes() for p in sorted(packet.rglob('*')) if p.is_file()}
readback_rows=[]
for name,raw in all_files.items():
    readback_rows.append({'file':name,**pin(raw),'whole_read':True})
readback={'schema':'p196-independent-small-return-complete-local-readback195-v1',
 'status':'PASS_COMPLETE_LOCAL_BODY_READBACK','packet':str(packet),'file_count':len(all_files),
 'total_bytes':sum(len(b) for b in all_files.values()),'files':readback_rows,
 'main':main_pin,'candidate_commit':publication['candidate']['commit'],
 'candidate_readback_commit':publication['readback']['commit'],
 'remote_review_commit':None,'remote_review_readback':None,'native_runs':0,'semantic_review_repeats':0}
readback_text=json.dumps(readback,ensure_ascii=False,indent=2)+'\n'
(root/'LOCAL_READBACK.json').write_text(readback_text)
payload={'schema':'p196-complete-independent-review-recovery-carrier195-v1',
 'root':str(root),'proposed_remote_root':'research/checkpoints/low111-u1-small-return-full-independent-review195',
 'candidate':publication['candidate'],'candidate_readback':publication['readback'],
 'files':[{'path':name,'content':raw.decode(),**pin(raw)} for name,raw in all_files.items()],
 'sidecar_files':[{'path':'LOCAL_READBACK.json','content':readback_text,**pin(readback_text)}]}
expanded=(json.dumps(payload,ensure_ascii=False,separators=(',',':'))+'\n').encode()
compressed=gzip.compress(expanded,mtime=0)
assert gzip.decompress(compressed)==expanded
carrier=root/'FULL_PACKET.json.gz';carrier.write_bytes(compressed)
decoded=json.loads(gzip.decompress(carrier.read_bytes()))
assert len(decoded['files'])==len(all_files)
assert all(item['content'].encode()==all_files[item['path']] for item in decoded['files'])
descriptor={'schema':'p196-independent-small-return-local-complete195-v1',
 'status':'PASS_GENUINE_SOURCE_REVIEW_COMPLETE_LOCAL_CUSTODY','root':str(root),'packet':str(packet),
 'main':{'path':str(packet/'INDEPENDENT_SOURCE_REVIEW.json'),**pin((packet/'INDEPENDENT_SOURCE_REVIEW.json').read_bytes())},
 'local_readback':{'path':str(root/'LOCAL_READBACK.json'),**pin(readback_text)},
 'compressed_carrier':{'path':str(carrier),**pin(compressed)},'expanded_carrier':pin(expanded),
 'file_count':len(all_files),'candidate_file_count':33,'candidate_readback_file_count':2,
 'current_checks':240,'failed_checks':0,'proof_assessments':14,'candidate_corrections':0,
 'source_arities':[31,50],'literal_arities':[31,50],'guards':[12,5],
 'whole_compressed_roundtrip':True,'remote_review_commit':None,'remote_review_readback':None,
 'publication_owner':'Root central publication','native_runs':0,'P196':'UNDECIDED'}
(root/'LOCAL_COMPLETE.json').write_text(json.dumps(descriptor,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(descriptor,ensure_ascii=False))
