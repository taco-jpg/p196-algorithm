from pathlib import Path
import zipfile,json,hashlib,collections,re,tarfile,io,gzip,base64
root=Path('/workspace/scratch/0650993c5835/.incoming-original37-custody530')
def identity(b):
 return {'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
def match(got,expected,label):
 for k in ['bytes','git_blob','sha256']:
  if k in expected: assert got[k]==expected[k],(label,k,got[k],expected[k])
archive=root/'P196_Native37_Original_Artifact.zip'
ab=archive.read_bytes()
assert len(ab)==12215239 and hashlib.sha256(ab).hexdigest()=='786a737ea3ffa792551b90c8894bb2604c2c5fd57c2462f94c0028b7fe46f3c0'
with zipfile.ZipFile(archive) as z:
 names=set(z.namelist())
 assert len(names)==len(z.infolist())
 for n in names:
  assert not Path(n).is_absolute() and '..' not in Path(n).parts
 batch=json.loads(z.read('BATCH_RECEIPT.json'))
 restore=json.loads(z.read('RESTORE_MANIFEST.json'))
 subjects=restore['subjects']
 assert len(subjects)==100
 selected=['BATCH_RECEIPT.json','RUNTIME.json','RESTORE_RECEIPT.json','RESTORE_MANIFEST.json']
 inventory=[];modules=[];failures=[];seen_results=set();all_audits=0
 for j in range(100):
  pre=f'source_{j}/';source_name=pre+'SOURCE.lean.txt'
  target=subjects[j];all_audits+=len(target['audits'])
  if source_name in names:
   source=z.read(source_name);sid=identity(source);match(sid,target['source'],source_name)
   selected.append(source_name);source_verified=True
  else:
   sid=target['source'];source_name=None;source_verified=False
  row={'index':j,'module':target['module'],'source_member':source_name,'source':sid,
       'source_bytes_verified':source_verified,'audits':target['audits'],
       'imports':target['imports'],'status':'UNINVOKED','object':None}
  rn=pre+'RECEIPT.json';cn=pre+'SOURCE_CONSUMED.json'
  if rn in names:
   assert source_verified
   rb=z.read(rn);receipt=json.loads(rb)
   originals=[r for r in batch['results'] if r['module']==target['module']]
   assert len(originals)==1 and receipt==originals[0],(rn,'batch mismatch')
   assert target['module'] not in seen_results
   seen_results.add(target['module']);match(sid,receipt['source'],source_name)
   consumed=json.loads(z.read(cn))
   assert consumed['target']['module']==target['module']
   match(sid,consumed['target']['source'],cn)
   assert consumed['status']=='CONSUMED_BEFORE_PROCESS_ENTRY' and consumed['reentry_allowed'] is False
   row.update({'status':receipt['status'],'receipt_member':rn,'receipt':identity(rb),
       'consumed_member':cn,'consumed':identity(z.read(cn)),
       'original_invocations':receipt['original_invocations'],'exit_code':receipt['exit_code']})
   selected.extend([rn,cn])
   for stream in ['STDOUT','STDERR']:
    sn=pre+stream+'.txt';sb=z.read(sn)
    match(identity(sb),receipt[stream.lower()],sn)
    selected.append(sn);row[stream.lower()]={'member':sn,**identity(sb)}
   objs=[n for n in names if n.startswith(pre) and n.endswith('.olean')]
   candidate=receipt.get('candidate_object')
   if candidate is not None:
    assert len(objs)==1,(pre,'object count')
    oid=identity(z.read(objs[0]));match(oid,candidate,objs[0])
    row['object']={'member':objs[0],**oid}
    assert receipt['status']=='PASS' and receipt['adoptable_object'] is True
   else:
    assert not objs,(pre,'unexpected object')
    assert receipt['status']!='PASS'
   installed=pre+'INSTALLED_SUPPLIER.json'
   if installed in names:
    ib=z.read(installed);ins=json.loads(ib)
    assert ins in batch['installed_new_suppliers']
    selected.append(installed)
    row['installed_supplier']={'member':installed,**identity(ib)}
   if receipt['status']!='PASS':failures.append(row)
  else:
   assert cn not in names and not source_verified
   un=pre+'UNINVOKED.json';ub=z.read(un);uninvoked=json.loads(ub)
   assert uninvoked in batch['blocked'] and uninvoked['module']==target['module']
   match(sid,uninvoked['source'],un)
   selected.append(un);row['uninvoked']={'member':un,**identity(ub)}
  modules.append(row)
 assert len(seen_results)==47
 assert all_audits==459,all_audits
 selected=list(dict.fromkeys(selected))
 for n in selected:
  b=z.read(n);text=b.decode('utf-8')
  assert not re.search(r'(?:ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|Bearer\s+[A-Za-z0-9._-]{20,}|["\x27](?:session_token|access_token|refresh_token)["\x27]\s*:\s*["\x27][^"\x27]+)',text),('sensitive content requires exclusion',n)
  inventory.append({'member':n,**identity(b)})
 buf=io.BytesIO()
 with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tar:
  for n in selected:
   b=z.read(n);ti=tarfile.TarInfo(n);ti.size=len(b);ti.mtime=0;ti.mode=0o644
   ti.uid=ti.gid=0;ti.uname=ti.gname=''
   tar.addfile(ti,io.BytesIO(b))
 packed=gzip.compress(buf.getvalue(),compresslevel=9,mtime=0)
 (root/'Original37CompactEvidence.tar.gz').write_bytes(packed)
 enc=base64.b64encode(packed).decode('ascii')+'\n'
 (root/'Original37CompactEvidence.tar.gz.b64').write_text(enc)
 report={'schema':'p196.original37.copy-only-custody.v1',
  'authority':'Root781 Serotine19242; sole child /root/incoming_review;633 collision notice requested',
  'original_run_id':52579175207,'original_job_id':162691261970,'original_attempt':1,
  'original_head':'825fc3b7cbaa3801a725aa5a02d0abe9467763f8',
  'artifact_id':18172101069,'artifact_name':'p196-494839-native311-52579175207-1',
  'archive':{'bytes':12215239,'sha256':'786a737ea3ffa792551b90c8894bb2604c2c5fd57c2462f94c0028b7fe46f3c0'},
  'selected_source_count':100,'selected_audit_endpoint_count':all_audits,
  'source_bodies_present_and_verified':47,'uninvoked_source_bodies_absent_not_reconstructed':53,
  'original_status_counts':dict(collections.Counter(r['status'] for r in modules)),
  'original_batch_receipt':identity(z.read('BATCH_RECEIPT.json')),
  'original_results':47,'installed_new_suppliers':34,
  'original_accepted_provider_invocations':batch['accepted_provider_invocations'],
  'original_automatic_reentry_allowed':batch['automatic_reentry_allowed'],
  'objects_verified_from_original_archive':34,
  'object_total_bytes':sum((r['object'] or {}).get('bytes',0) for r in modules),
  'objects_exported_in_compact_carrier':False,
  'object_custody':'Exact raw objects remain in the authenticated original artifact members named below. No new object, compiler/checker replay or admission is created by this custody report.',
  'compact_carrier':identity(packed),'compact_base64':identity(enc.encode()),
  'compact_member_count':len(selected),'compact_members':inventory,'modules':modules,
  'observer_history':[{'outcome':'STOPPED_BEFORE_CARRIER_WRITE','reason':'First custody constructor indexed optional candidate_object on a non-PASS receipt. The exact original schema omits that field. This selected constructor uses get and separately requires every such original result to be non-PASS and object-free. No original bytes changed.'},{'outcome':'STOPPED_BEFORE_CARRIER_WRITE','reason':'Second custody constructor assumed all100 selected source bodies were present. Exact archive has47 consumed bodies and53 UNINVOKED records without source bodies. The selected constructor preserves that distinction and does not fetch, reconstruct or invoke uninvoked sources.'}],
  'copy_only':{'lean_calls':0,'checker_calls':0,'runner_calls':0,'accepted_provider_replays':0,
   'ref_mutations':0,'source_changes':0,'direct_download_workflow_artifact_calls':0,
   'prepared_existing_reference_materializations':1}}
 (root/'CUSTODY.json').write_text(json.dumps(report,indent=2)+'\n')
 (root/'BATCH_RECEIPT.json').write_bytes(z.read('BATCH_RECEIPT.json'))
 (root/'FAILURES.json').write_text(json.dumps(failures,indent=2)+'\n')
 print(json.dumps({'original_status_counts':report['original_status_counts'],
  'selected_sources':100,'selected_audit_endpoints':all_audits,'objects_verified':34,
  'compact_member_count':len(selected),'compact_carrier':report['compact_carrier'],
  'compact_base64':report['compact_base64'],
  'custody_bytes':(root/'CUSTODY.json').stat().st_size,'failure_count':len(failures)},indent=2))
