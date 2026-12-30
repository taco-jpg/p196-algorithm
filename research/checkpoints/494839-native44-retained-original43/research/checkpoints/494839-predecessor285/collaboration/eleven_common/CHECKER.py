from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_common_future'
P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def records(s,m,p,wanted=None):
 _,rs=parse(s,m,p,wanted)
 for r in rs:
  full=r['full']
  if '\nset_option ' in full:
   full=full.split('\nset_option ',1)[0].rstrip();r['full']=full
   r['span']['char_end']=r['span']['char_start']+len(full)
   r['span']['byte_end']=r['span']['byte_start']+len(full.encode())
   r['body']=full[len(r['type'])+len(r['separator']):]
   for k in ['full','type','body']:r[k+'_pin']=pin(r[k])
  ck(m+':'+r['name']+':span',s[r['span']['char_start']:r['span']['char_end']]==r['full'])
  ck(m+':'+r['name']+':reconstruction',r['type']+r['separator']+r['body']==r['full'])
  ck(m+':'+r['name']+':source',r['source']==pin(s))
 return rs

subjects=[];own=[]
for name in ['Terminal17ElevenCommonFutureAlgebra','Terminal17ElevenCommonFutureActual']:
 path=D/'source/P196/W20ScalarT240'/f'{name}.lean';s=path.read_text();m='P196.W20ScalarT240.'+name
 ck(name+':no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
 rs=records(s,m,str(path));own.extend(rs)
 subjects.append({'module':m,'path':str(path),'source':pin(s),'source_text':s,'declarations':rs,
  'imports':re.findall(r'^import (.+)$',s,re.M),'options':re.findall(r'^set_option (.+)$',s,re.M),
  'audits':re.findall(r'^#print axioms (.+)$',s,re.M),'native_status':'NOT_INVOKED','native_owner':'Root'})
 save('source/'+name+'.lean.txt',s)

specs=[
 ('Terminal17FifteenOuterAlgebra','runtime_pending/high17_fifteen_outer/source/P196/W20ScalarT240/Terminal17FifteenOuterAlgebra.lean',['TwoOutput','TwoCases','two_selection_output','two_selection_last','two_tail_certificate','ten_one_future']),
 ('Terminal17FifteenFutureAlgebra','runtime_pending/high17_fifteen/route_literal_repair/source/P196/W20ScalarT240/Terminal17FifteenFutureAlgebra.lean',['cut21','cut23','tail22','tail23','tail24','tail25','FourthValues','TailSelected','TailGate','tail_certificate','ten_fourth_values']),
 ('Terminal17ElevenSixthEightNine','semantic_pending/phase17_eleven_early_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthEightNine.lean',['caps_low11_high13_eleven_sixth_cut_profile','caps_low11_high13_eleven_return_ten']),
 ('Terminal17ElevenNinePortsActual','semantic_pending/phase17_eleven_nine_ports/source/P196/W20ScalarT240/Terminal17ElevenNinePortsActual.lean',['ActualNineProfile','caps_low11_high13_eleven_sixth_nine_profile']),
 ('Terminal25TenFullActual','root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal25TenFullActual.lean',['ActualProfile','caps_phase25_ten_full_profile']),
 ('Terminal25TenFullAlgebra','root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25TenFullAlgebra.lean',['Profile']),
 ('Terminal17HighSixthAlgebra','root_pending/checkpoint278/source/P196/W20ScalarT240/Terminal17HighSixthAlgebra.lean',['sourceFifth','row18','row19','row20','row21','row22']),
 ('Terminal17HighSixthActual','runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile','caps_low11_high13_sixth_profile']),
 ('Terminal17ElevenSixthAlgebra','semantic_pending/phase17_eleven_sixth/source/P196/W20ScalarT240/Terminal17ElevenSixthAlgebra.lean',['index_eleven']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/source/P196/W20ScalarT240/Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('ActualPrefixForward','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','edge_ports','highCarryAt_eq']),
 ('Terminal76BoundaryAlgebra','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry'])]
whole=[];called=[]
for name,relative,wanted in specs:
 path=R/relative;s=path.read_text();m='P196.W20ScalarT240.'+name
 whole.append({'module':m,'path':str(path),'source':pin(s),'source_text':s})
 called.extend(records(s,m,str(path),wanted));save('reference/'+name+'.lean.txt',s)
by_name={w['module'].rsplit('.',1)[1]:w for w in whole}
native_dirs={
 'Terminal17FifteenOuterAlgebra':'root_pending/checkpoint283/native/fifteen_outer_algebra_first',
 'Terminal17ElevenSixthEightNine':'root_pending/checkpoint284/native/eleven_eight_nine_first',
 'Terminal17ElevenNinePortsActual':'root_pending/checkpoint283/native/eleven_nine_ports_actual_first',
 'Terminal25TenFullActual':'root_pending/checkpoint280/native/phase25_ten_full_actual_first'}
accepted=[]
for name,relative in native_dirs.items():
 path=R/relative/'RECEIPT.json';rt=path.read_text();r=json.loads(rt);s=by_name[name]['source']
 ck(name+':accepted source',r['source_git_blob']==s['git_blob'] and r['source_sha256']==s['sha256'])
 ck(name+':accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 raw=Path(r['object']).read_bytes()
 ck(name+':raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 save('accepted/'+name+'.json',rt)
 accepted.append({'module':'P196.W20ScalarT240.'+name,'source':s,'receipt':pin(rt),'receipt_path':str(path),'raw':pin(raw),'object_path':r['object'],'mode':'RESTORE_ONLY'})
direct={i for s in subjects for i in s['imports']}-{s['module'] for s in subjects}
ck('all direct imports bound',direct=={x['module'] for x in accepted})
ck('accepted Runtime scalar identities',by_name['Terminal17FifteenOuterAlgebra']['source']['git_blob']=='1302035d5a0171ffa25b85923b7835266d073bff' and by_name['Terminal17FifteenFutureAlgebra']['source']['git_blob']=='e0a19b235648f3fbaae8e28a6b73874b551dff02')
ck('two-source audit order',[len(s['audits']) for s in subjects]==[2,2])
algebra,actual=[s['source_text'] for s in subjects]
ck('one new eight-cell row identity',algebra.count('decide +kernel')==1)
ck('existing tail classifier reused','tail_certificate 2 t e f g h' in actual and 'two_tail_certificate t e f small' in actual)
ck('no Actual kernel enumeration','decide +kernel' not in actual)
for token in ['source : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0)',
 'p.ccut.trans nine.cut19','p.inner21.symm.trans cut21four',
 '22 (by decide) 5 (by decide) hw5 5','23 (by decide) 5 (by decide) hw5 5',
 '24 (by decide) 5 (by decide) hw5 4','fcut.trans p.fcut.symm',
 'simpa only [value23,←gcut] using recurrence','inner23.symm.trans cut23four',
 'original : Terminal17HighSixth.ActualProfile','future : Terminal25TenFull.ActualProfile']:
 ck('same-row binding:'+token,token in actual)
for s in subjects:
 for r in s['declarations']:
  if r['name'].startswith('caps_'):
   ck(r['name']+':original caller',all(t in r['type'] for t in ['hc : capsB width rows=true','base=0 ∨ base=80 ∨ base=160','hentry','h13one','hv']))
   ck(r['name']+':no added width gate','(hw' not in r['type'])

adoptions=[]
for name,relative in [
 ('Terminal17ElevenEarlySixthAlgebra','eleven_early_instance_first'),
 ('Terminal17ElevenEarlySixthActual','eleven_early_actual_first'),
 ('Terminal17ElevenSixthEightNine','eleven_eight_nine_first')]:
 nd=R/'root_pending/checkpoint284/native'/relative
 rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(name+':new accepted outcome',r['status']=='PASS' and r['exit_code']==0)
 ck(name+':clean actual output',err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 audits=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(name+':source audit count',len(audits)=={'Terminal17ElevenEarlySixthAlgebra':8,'Terminal17ElevenEarlySixthActual':4,'Terminal17ElevenSixthEightNine':6}[name])
 for f,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('adoption/'+name+'/'+f,t)
 adoptions.append({'module':'P196.W20ScalarT240.'+name,'receipt':pin(rt),'path':str(nd),'source_git_blob':r['source_git_blob'],'observed_clean_audits':len(audits),'raw_sha256':r['object_sha256'],'raw_bytes':r['object_bytes']})
adoption=save('ACCEPTED_EARLY_JOIN.json',{'status':'THREE_ROOT_ORIGINALS_ACCEPTED','records':adoptions,
 'historical_failed_source':'5d318113a20b1f96d7bfb923ded8589403c50b66','historical_failed_path':str(R/'root_pending/checkpoint284/native/eleven_early_algebra_first'),
 'exact_repair_index':'f2d7ec8fe0371726cd18960a3af42800f991848a','replay_calls':0})
api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':subjects,'own_declarations':own,'called_declarations':called,'whole_suppliers':whole})
contract=save('CONTRACT.json',{
 'status':'SOURCE_ONLY_NOT_INVOKED','caller':'Original SAME caps/rows/base, low11 entry, H13cut4=1, actual Q17 fifth11. Width6 is derived internally.',
 'conclusions':['Both surviving actual sixth8/9 arms have Q21 fifth=9+H19cut6.',
  'H19cut6zero gives Q21 fifth9, H21cut5one and H22cut5one; H19cut6one gives Q21 fifth10 and H21cut5zero.',
  'H23cut5zero and H24cut5one; full common rows are Q23[16,11,8,15,9], Q24[14,3,18,10,9], Q25[8,12,10,1].',
  'H25cut4=H27cut4=0, H29cut2=1 and the exact common Q26..Q29 prefixes are retained.'],
 'proof_connections':['The only new finite kernel statement is an eight-assignment full row identity for sixth8. The sixth9 actual source reuses accepted c0d, including its true H19cut6one.',
  'The accepted 95a full upstream witness is retained. Actual phase22 cut5 is identified to its original f through the same physical highCarryAt; the new23/24 suffixes remain separate.',
  'The accepted Runtime TailGate at route2 consumes actual H21cut4one, H23cut4zero and the accepted SAME-word phase25 TenFull fourth cover. No phase17 fifth15 premise is borrowed.',
  'The accepted two_tail_certificate and ten_one_future supply the common full future. No downstream finite table is reevaluated or reproduced.'],
 'qualification':'This is a correlated restriction, not a whole fifth11 contradiction. Runtime owns the separate Q21[9,5,13,8,10,5] obstruction; Root owns later pair/triple continuations.',
 'author_native_calls':0,'author_queries':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'READY_FOR_ROOT_FIRST_NATIVE_INTAKE','native_owner':'Root',
 'new_sources':[{k:s[k] for k in ['module','path','source','imports','audits','native_status']} for s in subjects],
 'new_source_count':2,'expected_source_audits':[2,2],'expected_total_audits':4,'accepted_direct_imports':accepted,
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'transitive_count':None,
 'qualification':'Every direct import is bound to its accepted original and exact raw. Root common objects retain the transitive cones; no fresh total is asserted.',
 'accepted_import_mode':'RESTORE_ONLY','author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'FIFTH11_COMMON_FUTURE_SOURCE_ONLY_COMPLETE','subjects':[{'module':s['module'],'path':s['path'],'source':s['source']} for s in subjects],
 'api':api,'contract':contract,'native_boundary':boundary,'accepted_early_join':adoption,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole),'audits':4,
 'author_native_calls':0,'author_queries':0})
print(json.dumps({'sources':[s['source'] for s in subjects],'handoff':handoff,'index':index,'api':api,'contract':contract,'native_boundary':boundary,'checks':len(checks),'files':len(files)+2}))
