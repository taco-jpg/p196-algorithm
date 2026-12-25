#!/usr/bin/env python3
"""Preserve substantive native-pending mathematics and original failed receipts."""
import base64,gzip,hashlib,io,json,tarfile
from pathlib import Path
CP=Path(__file__).resolve().parent
ROOT=CP.parents[2]
D=CP/'draft'
S=CP/'standalone_oddblock_salvage_staging'
F=CP/'standalone_oddblock_retry_staging/native_failure_02'
rows={}
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(p,existing=False):
 b=p.read_bytes();rel=p.relative_to(ROOT).as_posix();v=pin(b)
 rows[rel]=dict(path=rel,mode='100644',type='blob',**({'sha':v['git_blob']} if existing else {'content':b.decode()}),**({} if existing else v))
new_math=[]
for prefix in ['Original1110FifthSevenControl','Original1110FifthSevenMargin','Original1110FifthSevenAncestry']:
 for p in sorted(D.glob(prefix+'.*')):
  add(p);new_math.append(p.name)
for p in sorted((D/'oddblock_witness_diagnostic').rglob('*')):
 if p.is_file():add(p)
for n in ['artifact_intake.json','original_artifact_manifest.json','critical_evidence_manifest.json','intake_original_failure_02.py']:
 add(F/n)
buf=io.BytesIO()
critical=[]
with tarfile.open(fileobj=buf,mode='w',format=tarfile.PAX_FORMAT) as tf:
 for p in sorted((F/'original_receipts').rglob('*')):
  if not p.is_file():continue
  b=p.read_bytes();rel=p.relative_to(F/'original_receipts').as_posix()
  ti=tarfile.TarInfo(rel);ti.size=len(b);ti.mtime=0;ti.mode=0o644;tf.addfile(ti,io.BytesIO(b));critical.append(dict(path=rel,**pin(b)))
raw=buf.getvalue();packed=gzip.compress(raw,mtime=0)
transport=F/'original_critical_evidence.tar.gz.b64.txt'
transport.write_text(base64.b64encode(packed).decode()+'\n');add(transport)
manifest=F/'original_critical_evidence.transport.json'
manifest.write_text(json.dumps(dict(schema='exact-original-failure2-critical-evidence-v1',original_artifact_id=17811646778,original_run=51689181277,original_job=159783129746,original_zip_sha256='88bbde22b818c44a8e67ead7655d239e908bc35e08e23a55cc722d548e8ca1c2',encoding='base64(gzip(mtime=0,deterministic tar of unchanged original members))',archive=pin(packed),transport=pin(transport.read_bytes()),members=critical,verification='Original full321-member streaming CRC/SHA/Git audit retained;24 critical members include exact original source and receipt bytes. No new native execution.'),indent=2)+'\n');add(manifest)
control=json.loads((S/'packet/control.json').read_text())
assert control['root_review']['approved'] is False
for p in sorted(S.iterdir()):
 if p.is_file():add(p)
for p in sorted((S/'pre_release').rglob('*')):
 if p.is_file():add(p)
for p in sorted((S/'packet').rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(S/'packet').as_posix()
 if rel in ['control.json','gate.py','publish_receipt.py','ImportedExpandedAudit.lean'] or rel.startswith('provenance/') or rel.startswith('sources/'):
  add(p)
 else:
  assert pin(p.read_bytes())==control['packet_files'][rel],rel
  add(p,existing=True)
intake=CP/'intake/outer_one_support'
for p in sorted(intake.rglob('*')):
 if not p.is_file():continue
 if p.suffix in ['.lean','.json','.log'] and 'cache' not in p.parts:
  add(p,existing=p.name in ['OuterOneSupport.lean','OuterOneSupportScalar.lean','OuterOneSupportWitness.lean'])
c=json.loads((CP/'CONTINUATION_32.json').read_text())
c.update(schema='serotine8-original196-continuation-v33',source_parent='b4a1d2e1f1708ed614ebda9b34455054f74a5119',source_parent_tree='40fd1a78e9330fb8002dd3aa450b3d20bed7c10d',latest_serotine_cursor=5613,lease=dict(task='p196-serotine8-actual196-nongrowth-firsthit',fence=6,expires='2026-12-25T00:43:28.361Z'))
c['pending_two_actual_edges'].update(status='ACTUAL_NATIVE_RUNNING_NO_NEW_ACCEPTANCE',run=51692527880,job=159794182684,source_commit='b4a1d2e1f1708ed614ebda9b34455054f74a5119',activation='Same sole research branch activated after terminal prior attempt, fresh404 ref, zero candidate-head runs and twelve full critical readbacks. Observed00:32UTC stage6 in progress; exact subprocess unobserved. Active frozen packet unchanged.')
c['fifth_seven_sharpness_control'].update(status='COMPLETE_SOURCE_AND_INDEPENDENT_REVIEW_NATIVE_PENDING',endpoint='Direct196Nongrowth.original1110_fifth_seven_three_incoming_control',source=pin((D/'Original1110FifthSevenControl.lean.txt').read_bytes()),audit=pin((D/'Original1110FifthSevenControl.audit.lean.txt').read_bytes()),review=pin((D/'Original1110FifthSevenControl.frontier-review.json').read_bytes()))
c['fifth_seven_physical_margin']=dict(status='SOURCE_AND_API_REVIEW_COMPLETE_NATIVE_PENDING',statements=['Admissible widthL>=5 with prefix[18,1,1,1,7] forces L>=10 by reflection and odd-centre parity.','The same canonical orbit196(t) profile then forces t>=13 using accepted2L<=t+7.'],extra_time_or_grammar_premises=False,endpoints=['admissible_fifth_seven_width_ge_ten','actual196_fifth_seven_width_time_margin'])
c['fifth_seven_five_step_ancestry']=dict(status='SOURCE_AND_API_REVIEW_COMPLETE_FINITE_CERTIFICATES_AND_NATIVE_PENDING',inverse_rows=[[[18,1,1,1,7],[[9,0,10,10,3]]],[[9,0,10,10,3],[[4,10,4,15,1]]],[[4,10,4,15,1],[[2,5,2,7,10]]],[[2,5,2,7,10],[[1,2,11,3,5]]],[[1,2,11,3,5],[[10,1,9,13,1],[10,1,9,13,10]]]],row_status='Hand-derived candidate equalities NOT evaluated or natively verified; exact prospective kernel certificates. Existing saved-row provenance requested from R91 without table rerun.',actual_clock='10000',scope='Same five computed full words and widths; actual consumer retains canonical EXACTorbit196(t-5), all final coefficients and U+1=L. No time assumption.',endpoints=['five_actual_edges_fifth_seven_ancestry','actual196_fifth_seven_five_step_ancestry'])
c['fifth_seven_earlier_growth_in_progress']=dict(status='ACTIVE_UNPUBLISHED_SEPARATE_SOURCE_NOT_YET_FROZEN',author='root/invariant_audit',obligation='Use original accepted OuterOneSupport.output_support to exclude actual[1,5,2] predecessors and two low inverse arms; preserve same9-step actual196 history, then constrain earlier two growth steps.',existing_theorem_provenance=dict(source_commit='82a083ab7cb779fa4b696443a3ce7a400f2f8880',receipt_commit='d73dd02ccedee7929d450b3683e6ece5d17a0a2b',run=51667802971,job=159712448053),communication=dict(issue_comment=8050846162,serotine_events=[5547,5560,5584,5604]),reproof_of_existing_support=False)
c['new_math_pins']={n:pin((D/n).read_bytes()) for n in new_math}
c['oddblock_partial_salvage']=dict(status='INACTIVE_PACKET_INDEPENDENT_REVIEW_PENDING',products=2,endpoints=3,fresh_compiles=0,fresh_replays=0,fresh_imported_audits=1,root_review=False,preparation_invocations=0,original_witness_acceptance=False,original_full_four_cohort_acceptance=False,control=pin((S/'packet/control.json').read_bytes()),audit=pin((S/'packet/ImportedExpandedAudit.lean').read_bytes()),scope='Exact original2 compile/replay products reused with first3 full types selected verbatim from original4 audit. New one audit remains to be executed after independent review and actual preparation. Failed24-digit witness excluded from dependency closure.')
c['oddblock_diagnostic24']=dict(status='COMPLETE_INACTIVE_DIAGNOSTIC_SOURCE_NOT_NATIVELY_EXECUTED',source=pin((D/'oddblock_witness_diagnostic/Original1110OddBlockWitness.lean.txt').read_bytes()),change='Split remaining closed obligations into14 private declarations with ordinary#check boundaries. Public type, generic clock and grammar/nonimage assembly unchanged.',actual_failed_declaration='UNKNOWN_EMPTY_TIMEOUT_LOG',stdout_visibility_unverified=True)
c['selective_oddblock_retry'].update(independent_intake=pin((F/'artifact_intake.json').read_bytes()),critical_original_evidence_transport=pin(transport.read_bytes()),whole_original_zip_intake='321 members streamed through EOF/CRC/SHA/Git once. Original2 products/fourPASS compile-replay records exact. Current witness first compile timeout124,1200.027416073sec,emptylog,noobject,no replay/full4audit.')
c['checkpoint_publication_policy']='Remote checkpoint of actual new mathematical sources, original evidence and inactive salvage controls. Active2/3 source/workflow unchanged. No main update, native acceptance, extra execution or new original-support proof is implied.'
(CP/'CONTINUATION_33.json').write_text(json.dumps(c,indent=2,sort_keys=True)+'\n');add(CP/'CONTINUATION_33.json');add(Path(__file__))
payload=CP/'checkpoint33_publication_payload.json';payload.write_text(json.dumps(list(rows.values()),ensure_ascii=False))
print(json.dumps(dict(rows=len(rows),payload=pin(payload.read_bytes()),continuation=pin((CP/'CONTINUATION_33.json').read_bytes()),critical_members=len(critical),critical_transport=pin(transport.read_bytes()))))
