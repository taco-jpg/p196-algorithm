from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_cut19_one'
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
for name in ['Terminal21NineSmallAlgebra','Terminal21NineSmallActual']:
 path=D/'source/P196/W20ScalarT240'/f'{name}.lean';s=path.read_text();m='P196.W20ScalarT240.'+name
 ck(name+':no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
 rs=records(s,m,str(path));own.extend(rs)
 subjects.append({'module':m,'path':str(path),'source':pin(s),'source_text':s,'declarations':rs,
  'imports':re.findall(r'^import (.+)$',s,re.M),'options':re.findall(r'^set_option (.+)$',s,re.M),
  'audits':re.findall(r'^#print axioms (.+)$',s,re.M),'native_status':'NOT_INVOKED','native_owner':'Root'})
 save('source/'+name+'.lean.txt',s)

specs=[
 ('Terminal17ElevenCommonFutureAlgebra','semantic_pending/phase17_eleven_common_future/source/P196/W20ScalarT240/Terminal17ElevenCommonFutureAlgebra.lean',['eight_rows']),
 ('Terminal17ElevenCommonFutureActual','semantic_pending/phase17_eleven_common_future/source/P196/W20ScalarT240/Terminal17ElevenCommonFutureActual.lean',['ActualProfile','caps_low11_high13_eleven_common_future']),
 ('Terminal17ElevenNinePortsActual','semantic_pending/phase17_eleven_nine_ports/source/P196/W20ScalarT240/Terminal17ElevenNinePortsActual.lean',['ActualNineProfile','caps_low11_high13_eleven_sixth_nine_profile']),
 ('Terminal17HighSixthActual','runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile']),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/source/P196/W20ScalarT240/Terminal11LowWidthExtension.lean',['caps_low11_high13_width_seven']),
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

boundary_path=R/'semantic_pending/phase25_eleven_fourth/packet/accepted/Terminal76BoundaryAlgebra.json'
boundary_text=boundary_path.read_text();boundary_row=json.loads(boundary_text)
ck('Boundary accepted source',by_name['Terminal76BoundaryAlgebra']['source']==boundary_row['source'])
boundary_raw=Path(boundary_row['path']).read_bytes()
ck('Boundary accepted raw',pin(boundary_raw)==boundary_row['object'])
save('accepted/Terminal76BoundaryAlgebra.json',boundary_text)
accepted=[{'module':boundary_row['module'],'source':boundary_row['source'],'receipt':pin(boundary_text),
 'receipt_path':str(boundary_path),'raw':boundary_row['object'],'object_path':boundary_row['path'],
 'original_result':boundary_row['original_result'],'mode':'RESTORE_ONLY'}]
adoptions=[]
for name,relative,expected in [
 ('Terminal17ElevenCommonFutureAlgebra','eleven_common_future_algebra_first','45ef80ba696c2764acf0a987427f2a4600ce92ad'),
 ('Terminal17ElevenCommonFutureActual','eleven_common_future_actual_first','3484098338f0d9f7ec9a4f9f4ea8ba0396b92aee')]:
 nd=R/'root_pending/checkpoint285/native'/relative
 rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 source=by_name[name]['source']
 ck(name+':exact accepted source',source['git_blob']==expected==r['source_git_blob'] and source['sha256']==r['source_sha256'])
 ck(name+':sole accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 ck(name+':clean retained output',err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 audits=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(name+':two exact clean audits',len(audits)==2)
 raw=Path(r['object']).read_bytes()
 ck(name+':raw exact',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 for f,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('accepted/'+name+'/'+f,t)
 row={'module':'P196.W20ScalarT240.'+name,'source':source,'receipt':pin(rt),'receipt_path':str(nd/'RECEIPT.json'),
  'raw':pin(raw),'object_path':r['object'],'observed_clean_audits':2,'mode':'RESTORE_ONLY'}
 adoptions.append(row)
 if name=='Terminal17ElevenCommonFutureActual':accepted.append(row)
direct={i for s in subjects for i in s['imports']}-{s['module'] for s in subjects}
ck('all direct imports accepted',direct=={r['module'] for r in accepted})

prior=D.parent/'phase17_eleven_common_future/packet'
for name,expected in [('HANDOFF.json','fea5b21fa896d6d1d9ef487965ed3459f494d9d3'),
 ('INDEX.json','f966e95094612d77ab83c2528de698905b3fb0b9'),
 ('COMPLETE_API.json','890808ce7dba82b2091aa825fb614189bda68b57')]:
 s=(prior/name).read_text();ck('historical author packet:'+name,pin(s)['git_blob']==expected)
 save('common_future_author/'+name,s)
adoption=save('ACCEPTED_COMMON_FUTURE.json',{'status':'TWO_ROOT_ORIGINALS_ACCEPTED','records':adoptions,
 'historical_author_handoff':'fea5b21fa896d6d1d9ef487965ed3459f494d9d3',
 'qualification':'The original source-only author snapshot is retained unchanged; these two measured Root outcomes are an additive acceptance overlay.',
 'author_native_calls':0,'accepted_replay_calls':0})

algebra,actual=[s['source_text'] for s in subjects]
ck('audit count',[len(s['audits']) for s in subjects]==[4,4])
ck('four new closed kernel certificates',algebra.count('decide +kernel')==4)
ck('no actual enumeration','decide +kernel' not in actual)
for token in [
 '19 (by decide) 7 (by decide) hw 7','20 (by decide) 7 (by decide) hw 6',
 '21 (by decide) 6 (by decide) hw 6','22 (by decide) 6 (by decide) hw 6',
 '23 (by decide) 6 (by decide) hw 6',
 'a.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7',
 'a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6',
 'b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6',
 'let d : Fin 2 := ⟨highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6',
 'carry_gate _ _ 6 0 a.val v','carry_gate _ _ 5 1 a.val y.val',
 'carry_gate _ _ 5 1 b.val','carry_gate _ _ 5 1 d.val (1+c.val)',
 'p.original.ccut.symm.trans c0','p.original.ecut.symm.trans cuts.1',
 'p.original.fcut.symm.trans cuts.2','p.hcut.symm.trans p.last24',
 'caps_low11_high13_width_seven','p.original.xval.symm.trans s.1']:
 ck('actual source binding:'+token,token in actual)
for r in subjects[1]['declarations']:
 if r['name'].startswith('caps_low11_'):
  ck(r['name']+':original caller',all(t in r['type'] for t in ['hc : capsB width rows=true','base=0 ∨ base=80 ∨ base=160','hentry','h13one','hv']))
  ck(r['name']+':no extra width/carry gate','(hw' not in r['type'] and '(cut' not in r['type'])
generic=next(r for r in subjects[1]['declarations'] if r['name']=='caps_phase21_951389_small_excluded')
ck('generic obstruction true supplied cuts',all(t in generic['type'] for t in ['(cut21','(cut22','(cut24']) and '(cut23' not in generic['type'])
ck('generic threshold exact','≤14' in generic['type'] and '6≤width' in generic['type'])

api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':subjects,
 'own_declarations':own,'called_declarations':called,'whole_suppliers':whole})
contract=save('CONTRACT.json',{
 'status':'SOURCE_ONLY_NOT_INVOKED','original_caller':'SAME caps/rows/base, low11 entry, H13cut4=1 and actual Q17 fifth11; no additional width/carry premise.',
 'new_scalar_certificates':[
  {'name':'zero19_upper','finite_assignments':40,'claim':'Actual Q19 first six [6,7,14,11,6,12] plus H19cut6zero bounds the actual next Q21 sixth by14 after two exact edges.'},
  {'name':'small_nine_rows','finite_assignments':60,'claim':'Q21 [9,5,13,8,9,y], y<=14, with both true cut5 values one at21 and22 forces Q23 [16,11,8,15,9,0].'},
  {'name':'last_step','finite_assignments':2,'claim':'One true phase23 suffix gives Q24 [14,3,18,10,9,1+c].'},
  {'name':'last_zero','finite_assignments':4,'claim':'The actual phase24 cut5 recurrence then has quotient zero for every independent binary cut6 inlet.'}],
 'conclusions':['The H19cut6zero arm of the accepted common future contradicts its actual H24cut5one.',
  'Original fifth11 caller therefore forces actual H19cut6one.',
  'The same original caller forces Q21 [9,5,13,8,10], H21cut5zero, H23cut5zero and H24cut5one.'],
 'same_row_checks':['Actual Q19 seventh is bounded by its own cut6/cut7 recurrence; no seventh coefficient at another phase is identified with it.',
  'Phase19 and20 retain depth7 inputs and independent true omitted carries; phase20 crops to depth6.',
  'Phase21 and22 recurrences use index5 with distinct true cut6 inlets. Phase23 carries a separate inlet into the exact Q24 sixth; the final phase24 cut6 remains independent.',
  'The accepted common-future witness retains its original95a source profile. Sixth9 reuses the accepted actual NinePorts endpoint; sixth8 uses only the accepted full-row identity.',
  'Width7 is derived from the accepted original-caller width theorem, rather than added as a public premise.'],
 'qualification':'This narrows the surviving fifth11 arm; it does not claim a whole fifth11 exclusion. Runtime owns the distinct shared Q21 fifth10 sixth-column continuation.',
 'author_native_calls':0,'author_queries':0,'accepted_source_replays':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'READY_FOR_ROOT_FIRST_NATIVE_INTAKE','native_owner':'Root',
 'new_sources':[{k:s[k] for k in ['module','path','source','imports','audits','native_status']} for s in subjects],
 'new_source_count':2,'expected_source_audits':[4,4],'expected_total_audits':8,'accepted_direct_imports':accepted,
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'transitive_count':None,
 'qualification':'Both direct imports have exact accepted original/raw bindings. Root common objects retain their transitive cones; no recomputed total or compiler call is asserted.',
 'accepted_import_mode':'RESTORE_ONLY','author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'FIFTH11_CUT19_ONE_SOURCE_ONLY_COMPLETE',
 'subjects':[{'module':s['module'],'path':s['path'],'source':s['source']} for s in subjects],
 'api':api,'contract':contract,'native_boundary':boundary,'accepted_common_future':adoption,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole),'audits':8,
 'author_native_calls':0,'author_queries':0})
print(json.dumps({'sources':[s['source'] for s in subjects],'handoff':handoff,'index':index,'api':api,
 'contract':contract,'native_boundary':boundary,'checks':len(checks),'files':len(files)+2}))

