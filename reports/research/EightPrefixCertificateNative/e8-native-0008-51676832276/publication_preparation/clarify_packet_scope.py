from pathlib import Path
import hashlib,json,shutil,stat
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native');T=N/'tooling/native8_result_publication_v1';P=Path('/workspace/library-files/.scratch-e8-public-native8-results');D=P/'reports/research/EightPrefixCertificateNative/e8-native-0008-51676832276'
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
assert pin(D/'FILES.json')['sha256']=='dc30a999d1d3d8fe752dabcb183a282e708b471eb0dce0111642dcd62ef38ea5'
old=json.loads((D/'FILES.json').read_bytes());pk=json.loads((D/'result_packet/PACKER_RECEIPT.json').read_bytes())
assert pk['omitted_parent_members']==564 and pk['omitted_parent_bytes']==145854480 and pk['original_gate_manifest_unchanged'] and pk['all_current_target_and_failure_evidence_retained']
h=D/'publication_preparation/pre_scope_clarification';h.mkdir()
for name in ['FILES.json','SHA256SUMS','README.md']:shutil.copyfile(D/name,h/name)
shutil.copyfile(T/'FINAL_RECEIPT.json',h/'VALIDATION_RECEIPT.json')
shutil.copyfile(T/'CANDIDATE_TREE.json',h/'CANDIDATE_TREE.json')
shutil.copyfile(T/'UPLOAD_READ_YIELD_HISTORY.json',D/'publication_preparation/UPLOAD_READ_YIELD_HISTORY.json')
shutil.copyfile(Path(__file__),D/'publication_preparation/clarify_packet_scope.py')
text=(D/'README.md').read_text()
text+='\n## Exact external-parent boundary\n\nThe compact original packet retains the complete original gate manifest entries unchanged. Its original packer explicitly omits 564 inherited parent members (145854480 bytes); restoration requires the exact external 282-pair parent intake. Current target evidence, failures, original source provenance remain retained. The earlier wording about manifest members is preserved only as superseded publication metadata in `publication_preparation/pre_scope_clarification/`. Original proof/transport bytes were not changed.\n'
(D/'README.md').write_text(text)
old['evidence_boundary'].pop('all_original_gate_manifest_members_retained_in_original_packet')
old['evidence_boundary'].update(original_gate_manifest_entries_retained_unchanged=True,original_packet_preserves_current_target_and_failure_evidence=True,original_packer_omitted_parent_members=564,original_packer_omitted_parent_bytes=145854480,exact_external_parent_intake_required_pairs=282)
finding={'schema':'native8-packet-boundary-metadata-clarification-v1','status':'CORRECTED_BEFORE_PUBLICATION','basis':{'original_packer_receipt':pin(D/'result_packet/PACKER_RECEIPT.json'),'omitted_parent_members':564,'omitted_parent_bytes':145854480},'superseded_key':'all_original_gate_manifest_members_retained_in_original_packet','replacement':'All manifest entries remain intact; inherited payload members are explicitly omitted and require the exact external282 intake.','original_sources_objects_receipts_logs_archives_unchanged':True,'prior_catalog_validation_pass_preserved':True,'proof_intake_query_calls':0}
(D/'publication_preparation/PACKET_SCOPE_CLARIFICATION.json').write_text(json.dumps(finding,indent=2,sort_keys=True)+'\n')
rows=[]
for p in sorted(D.rglob('*')):
 if p.is_file() and p.relative_to(D).as_posix() not in ['FILES.json','SHA256SUMS']:
  rows.append({'path':p.relative_to(D).as_posix(),**pin(p),'mode':oct(stat.S_IMODE(p.stat().st_mode))})
old.update(files=rows,payload_file_count=len(rows),payload_bytes=sum(x['bytes'] for x in rows))
(D/'FILES.json').write_text(json.dumps(old,indent=2,sort_keys=True)+'\n')
sums={x['path']:x['sha256'] for x in rows};sums['FILES.json']=pin(D/'FILES.json')['sha256']
(D/'SHA256SUMS').write_text(''.join(h+'  '+p+'\n' for p,h in sorted(sums.items())))
v={'status':'SCOPE_METADATA_CLARIFIED_RAW_EVIDENCE_UNCHANGED','payload_files':len(rows)+2,'FILES.json':pin(D/'FILES.json'),'SHA256SUMS':pin(D/'SHA256SUMS'),'clarification':pin(D/'publication_preparation/PACKET_SCOPE_CLARIFICATION.json'),'prior_validated_tree':'62a24e3a1fd4ad18473dd2079d99e0abe187d01b'}
(T/'SCOPE_CLARIFICATION_RECEIPT.json').write_text(json.dumps(v,indent=2,sort_keys=True)+'\n');print(json.dumps(v))
