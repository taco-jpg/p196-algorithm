from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ffba608bf883/ffba_recovery91'); O=R/'root107_checkpoint/source133';O.mkdir(parents=True,exist_ok=True)
J=lambda x:json.dumps(x,indent=2,ensure_ascii=False)+'\n'
def ident(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_computed':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(p):return (R/p).read_text()
def parse(p):return json.loads(read(p))
checks=[]
def ck(n,v):
 checks.append({'name':n,'ok':bool(v)})
 if not v:raise AssertionError(n)
rows=[
('second8_eleven_one_ten_preimages','second8_eleven_one_ten_preimages_tail_peer','second8-eleven-one-ten-preimages','4e5706a4083ad4b5fe6604bf5e644d10c7e030f0087aeef99520d274472d3f4c',492,'root','left_tail_research','Actual t10 excludes fourth13/15 using coupled whole phase46/48 maps; fourth10/17 remain.'),
('second8_eleven_one_nine_fifteen','second8_eleven_one_nine_fifteen_cap_peer','second8-eleven-one-nine-fifteen','9b29e73d4741686e98459929044baf6611a6b36dcc1ba98bc3802ed9ce4443a6',426,'left_tail_research','left_cap_formalization','Actual t9/fourth15 forces full Q45 prefix8,9,5,15,8 and correlated Q46..49 boundary; necessary only.'),
('second8_eleven_one_nine_fifteen_terminal','second8_eleven_one_nine_fifteen_terminal_cap_peer','second8-eleven-one-nine-fifteen-terminal','a639178fa8f016e631f97ef151288a0272effbf7fd6fc2423f4fbef7adf53e5e',372,'left_tail_research','left_cap_formalization','Same actual Q45.last12/16, Q47.last10, Q48.last2 follow from complete phase46/48 maps; compatible with accepted phase45 domain.'),
('second8_eleven_one_sixteen_remaining','second8_eleven_one_sixteen_remaining_cap_peer','second8-eleven-one-sixteen-remaining','227de09098b298a4d4a77b120473e7ca0c0252d269d1203bb5c5f02a93a1361b',705,'environment_recovery','left_cap_formalization','Remaining t16 arms exclude L.head4, retaining full Q47=16,11,8,8,J and Q48=14,3,17,17,E, distinct actual inlets and all correlated rows.')]
base='research/checkpoints/ffba-left-tail-verified52/'
pub={};adoptions=[];ledger=parse('native634_original_intake/source_ledger.json')
ck('prior129',len(ledger['current_entries'])==129)
for ad,pd,slug,want,n,author,peer,meaning in rows:
 at=read(ad+'/COMPLETE_AUTHOR_MAP.json');A=json.loads(at);af=A.get('files',A)
 mt=read(pd+'/COMPLETE_PEER_MAP.json');M=json.loads(mt);pf=M['files'];rt=read(pd+'/review.json');report=json.loads(rt)
 bt=read(pd+'/LOCAL_BINDING.json')
 srcname=report['subject']['module'].split('.')[-1]+'.lean';s=af[srcname];si=ident(s)
 ck(slug+' subject',si['sha256']==want==report['subject']['sha256'])
 ck(slug+' body coverage',len(re.findall(r'^(?:private )?theorem\s',s,re.M))==len(report['body_findings']))
 ck(slug+' peerchecks',report['validation']['independent_checks']==n)
 ck(slug+' peerpass',report['validation'].get('failed',0)==0 and all(x.get('status','PASS').startswith('PASS') and x.get('result','PASS')=='PASS' for x in report['body_findings']))
 ck(slug+' no source correction',not report.get('source_corrections'))
 ck(slug+' no open objection',not report.get('open_source_objections'))
 for p,t in af.items():
  matches=[q for q in [R/ad/'author_packet'/p,R/ad/p] if q.is_file() and q.read_text()==t]
  ck(slug+' author literal '+p,bool(matches));pub[base+slug+'-source-20261223/'+p]=t
 for p,t in pf.items():
  ck(slug+' peer literal '+p,read(pd+'/'+p)==t);pub[base+slug+'-complete-peer-20261223/'+p]=t
 for f,t in [('COMPLETE_AUTHOR_MAP.json',at),('LOCAL_BINDING.json',read(ad+'/LOCAL_BINDING.json'))]:pub[base+slug+'-source-20261223/'+f]=t
 for f,t in [('COMPLETE_PEER_MAP.json',mt),('LOCAL_BINDING.json',bt)]:pub[base+slug+'-complete-peer-20261223/'+f]=t
 entry={'module':report['subject']['module'],'source_sha256':want,'source_git_blob':si['git_blob_computed'],'source_bytes':si['bytes'],'bodies':len(report['body_findings']),'audits':len(re.findall(r'^#print axioms ',s,re.M)),'state':'SOURCE_ONLY_PEER_PASS_NATIVE_PENDING','source_path':base+slug+'-source-20261223/'+srcname,'author':author,'reviewer':peer,'peer_report_path':base+slug+'-complete-peer-20261223/review.json','peer_report_sha256':ident(rt)['sha256'],'peer_report_git':ident(rt)['git_blob_computed'],'peer_checks':n,'native_status':'NOT_COMPILED_NOT_ACCEPTED','significance':meaning}
 ck(slug+' new source',not any(e['source_sha256']==want for e in ledger['current_entries']));ledger['current_entries'].append(entry)
 adoptions.append({'module':entry['module'],'subject':si,'author_map':ident(at),'peer_map':ident(mt),'peer_report':ident(rt),'peer_binding':ident(bt),'full_author_files':len(af),'full_peer_files':len(pf),'complete_body_findings':report['body_findings'],'complete_peer_metadata':{k:v for k,v in report.items() if k!='body_findings'},'native_acceptance':False})
ledger['previous_publication']='35140bf2cf784c4ca07e205987eef18fd2f9aa16';ledger['counts']={}
for e in ledger['current_entries']:ledger['counts'][e['state']]=ledger['counts'].get(e['state'],0)+1
ledger['current_native_note']='Accepted648 unchanged; four new complete source/peer packets published, native-pending. Native635 fixed on35140; this source publication does not alter its candidate scope.'
ck('accepted648 unchanged',ledger['current_authority']['accepted_count']==648)
ck('133 unique entries',len(ledger['current_entries'])==133 and len({e['source_sha256'] for e in ledger['current_entries']})==133)
pub[base+'current_source_ledger.json']=J(ledger)
pub[base+'source133-complete-peer-adoption-20261223/source_ledger.json']=J(ledger)
adoption={'schema':'ffba-source133-root-adoption/v1','status':'PASS','accepted_count_unchanged':648,'parent_commit':'35140bf2cf784c4ca07e205987eef18fd2f9aa16','full_peers':adoptions,'checks':checks,'source_or_proof_execution':False,'old_validators_replayed':False}
pub[base+'source133-complete-peer-adoption-20261223/ROOT_ADOPTION.json']=J(adoption)
pub[base+'source133-complete-peer-adoption-20261223/build_publication.py']=Path(__file__).read_text()
pub[base+'source133-complete-peer-adoption-20261223/issue505_prior_accepted645.md']=read('root107_checkpoint/issue505_prior_accepted645.md')
pub[base+'source133-complete-peer-adoption-20261223/issue505_current_accepted648.md']=read('root107_checkpoint/issue505_accepted648.md')
pub[base+'original634-root-intake-20261223/PUBLICATION_AUTHENTICATION.json']=read('native634_original_intake/PUBLICATION_AUTHENTICATION.json')
manifest={'schema':'ffba-source133-publication-manifest/v1','accepted_count':648,'ledger_records':133,'parent_commit':'35140bf2cf784c4ca07e205987eef18fd2f9aa16','unchanged_workflows':67,'files':{p:ident(t) for p,t in pub.items()}}
pub[base+'source133-complete-peer-adoption-20261223/MANIFEST.json']=J(manifest)
(O/'ROOT_ADOPTION.json').write_text(J(adoption));(O/'source_ledger.json').write_text(J(ledger));(O/'PUBLICATION_FILE_MAP.json').write_text(J(pub));(O/'MANIFEST.json').write_text(J(manifest))
print(J({'status':'PASS','checks':len(checks),'files':len(pub),'payload_bytes':sum(len(t.encode()) for t in pub.values()),'map':ident(J(pub)),'counts':ledger['counts']}))

