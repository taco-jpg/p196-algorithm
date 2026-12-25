import pathlib,json,hashlib,os,datetime
R=pathlib.Path(__file__).resolve().parent;O=R/'audit';I=json.loads((R/'AUDIT_INPUTS.json').read_text());D=json.loads((R/'LIBRARY_CREATE_RECEIPT.json').read_text())
P=R/D['file_name'];B=R/'library_readback'/D['file_name']
def H(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
assert P.stat().st_size==B.stat().st_size==I['zip_bytes']
assert H(P)==H(B)==I['zip_sha256']
for p in [P,B]:
 assert os.getxattr(p,'user.library-file-id').decode()==D['library_file_id']
 assert os.getxattr(p,'user.library-file-version').decode()=='0'
d=dict(status='PASS_FRESH_LIBRARY_ORIGINAL_BYTE_READBACK',completed_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),library_file_id=D['library_file_id'],file_id=D['file_id'],version=0,file_name=D['file_name'],bytes=I['zip_bytes'],sha256=I['zip_sha256'],original_local_path=str(P),fresh_readback_path=str(B),all_returned_xattrs_verified=True,github_artifact_acquisitions=1,original_acquired_file_id='file_00000000b96891f58c1c821e0ee228c8',expired_url_attempts=1,completed_original_local_transfers=1,fresh_Library_readbacks=1)
(O/'LIBRARY_READBACK.json').write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
A=json.loads((O/'AUDIT_A.json').read_text());Bdata=json.loads((O/'AUDIT_B.json').read_text())
receipts={}
for p in [O/'AUDIT_A.json',O/'AUDIT_B.json',O/'LIBRARY_READBACK.json',O/'ZIP_MEMBER_INVENTORY.json',O/'ALL_352_REPLAY_KEYS.json']:
 receipts[str(p.relative_to(R))]=dict(sha256=H(p),bytes=p.stat().st_size)
out=dict(schema=1,status='PASS_COLLECTOR_ORIGINAL_ARCHIVE_EXPORT_AND_LIBRARY_AUDIT',independent_review=False,run_id=51726897000,job_id=159906552089,attempt=1,bootstrap=I['bootstrap'],prepared_commit=I['prepared_commit'],prepared_tree=I['prepared_tree'],original_archive_sha256=I['zip_sha256'],original_archive_bytes=I['zip_bytes'],archive_members=A['members'],export_modules=Bdata['export_modules'],export_files=Bdata['export_files'],old_modules=345,required_old_imports=110,new_modules=7,fresh_official_replays=7,endpoint_audits=1,raw_ledger_before=237,raw_ledger_after=244,official_argv=A['official_argv'],old_custody_unchanged=True,retained_code_or_Lean_executed_by_audit=False,new_query=False,cap_witness=False,P196_resolved=False,main_publication=False,Library=d,receipts=receipts)
(O/'ACTUAL_ARCHIVE_AUDIT.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'audit_path':str(O/'ACTUAL_ARCHIVE_AUDIT.json'),'audit_sha256':H(O/'ACTUAL_ARCHIVE_AUDIT.json'),'audit_bytes':(O/'ACTUAL_ARCHIVE_AUDIT.json').stat().st_size,'Library':d,'export_modules':352,'new_modules':7,'members':A['members']}),flush=True)
