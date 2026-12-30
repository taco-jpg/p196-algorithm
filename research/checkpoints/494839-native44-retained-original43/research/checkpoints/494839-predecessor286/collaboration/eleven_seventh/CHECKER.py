from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_seventh';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def save(n,v):
 t=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
def records(s,m,p,wanted=None):
 _,rs=parse(s,m,p,wanted)
 for r in rs:
  full=r['full']
  if r['name']=='norm' and '\n  | []' in full:
   n=full.index('\n  | []');r['type']=full[:n];r['separator']='\n';r['body']=full[n+1:]
   for k in ['full','type','body']:r[k+'_pin']=pin(r[k])
  if '\nset_option ' in full:
   full=full.split('\nset_option ',1)[0].rstrip();r['full']=full
   r['span']['char_end']=r['span']['char_start']+len(full)
   r['span']['byte_end']=r['span']['byte_start']+len(full.encode())
   r['body']=full[len(r['type'])+len(r['separator']):]
   for k in ['full','type','body']:r[k+'_pin']=pin(r[k])
  ck(m+':'+r['name']+':span',s[r['span']['char_start']:r['span']['char_end']]==r['full'])
  ck(m+':'+r['name']+':inverse',r['type']+r['separator']+r['body']==r['full'])
  ck(m+':'+r['name']+':source',r['source']==pin(s))
 return rs
subjects=[];own=[]
for n,expected in [('Terminal17ElevenSeventhAlgebra','8a2b2310abe552d0f333d9911a95a3303cfce235'),('Terminal17ElevenSeventhActual','26e5b514fa160d95ee6e490fcf6035f0d4d32082')]:
 p=D/'source/P196/W20ScalarT240'/f'{n}.lean';s=p.read_text();m='P196.W20ScalarT240.'+n
 ck(n+':exact source',pin(s)['git_blob']==expected)
 ck(n+':no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
 ds=records(s,m,str(p));own.extend(ds)
 subjects.append({'module':m,'path':str(p),'source':pin(s),'source_text':s,'declarations':ds,
  'imports':re.findall(r'^import (.+)$',s,re.M),'options':re.findall(r'^set_option (.+)$',s,re.M),
  'audits':re.findall(r'^#print axioms (.+)$',s,re.M),'native_status':'NOT_INVOKED','native_owner':'Root'})
 save('source/'+n+'.lean.txt',s)
specs=[
 ('Terminal17ElevenPhase21Sixth','semantic_pending/phase17_eleven_phase21_sixth/source/P196/W20ScalarT240/Terminal17ElevenPhase21Sixth.lean',[
  'caps_phase20_sixth_five_link','caps_low11_high13_eleven_phase20_six_prefix','caps_low11_high13_eleven_phase21_sixth_cover','caps_low11_high13_eleven_phase20_seventh_correlation']),
 ('Terminal21NineSmallActual','semantic_pending/phase17_eleven_cut19_one/syntax_repair/source/P196/W20ScalarT240/Terminal21NineSmallActual.lean',['caps_low11_high13_eleven_cut19_six_one']),
 ('Terminal17ElevenCommonFutureActual','semantic_pending/phase17_eleven_common_future/source/P196/W20ScalarT240/Terminal17ElevenCommonFutureActual.lean',['ActualProfile','caps_low11_high13_eleven_common_future']),
 ('Terminal17ElevenCommonFutureAlgebra','semantic_pending/phase17_eleven_common_future/source/P196/W20ScalarT240/Terminal17ElevenCommonFutureAlgebra.lean',['eight_rows']),
 ('Terminal17ElevenNinePortsActual','semantic_pending/phase17_eleven_nine_ports/source/P196/W20ScalarT240/Terminal17ElevenNinePortsActual.lean',['ActualNineProfile','caps_low11_high13_eleven_sixth_nine_profile']),
 ('Terminal17HighSixthActual','runtime_pending/high17_sixth/source/P196/W20ScalarT240/Terminal17HighSixthActual.lean',['ActualProfile']),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/source/P196/W20ScalarT240/Terminal11LowWidthExtension.lean',['caps_low11_high13_width_seven']),
 ('ColumnNormalization','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('ActualPrefixForward','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['forwardPrefix','caps_forward_prefix']),
 ('Terminal76BoundaryAlgebra','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry','norm'])]
whole=[];called=[]
for n,rel,wanted in specs:
 p=R/rel;t=p.read_text();m='P196.W20ScalarT240.'+n
 whole.append({'module':m,'path':str(p),'source':pin(t),'source_text':t})
 called.extend(records(t,m,str(p),wanted));save('reference/'+n+'.lean.txt',t)
by_name={w['module'].rsplit('.',1)[1]:w for w in whole}
nd=R/'root_pending/checkpoint286/native/phase21_sixth_first'
rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
ck('351a exact source',r['source_git_blob']==by_name['Terminal17ElevenPhase21Sixth']['source']['git_blob'])
ck('351a sole accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
ck('351a exact outputs',pin(out)['sha256']==r['stdout_sha256'] and pin(err)['sha256']==r['stderr_sha256'])
ck('351a five clean audits',len(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==5 and err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
raw=Path(r['object']).read_bytes();ck('351a raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
for n,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('accepted/Terminal17ElevenPhase21Sixth/'+n,t)
accepted=[{'module':'P196.W20ScalarT240.Terminal17ElevenPhase21Sixth','source':by_name['Terminal17ElevenPhase21Sixth']['source'],
 'receipt':pin(rt),'receipt_path':str(nd/'RECEIPT.json'),'raw':pin(raw),'object_path':r['object'],'mode':'RESTORE_ONLY'}]
invpath=R/'runtime_pending/actual_continuation/return_seven_algebras/IMPORTS.json';inventory=invpath.read_text()
def find_row(x):
 if isinstance(x,dict):
  if x.get('module')=='P196.W20ScalarT240.Terminal76BoundaryAlgebra':return x
  for y in x.values():
   r=find_row(y)
   if r:return r
 if isinstance(x,list):
  for y in x:
   r=find_row(y)
   if r:return r
row=find_row(json.loads(inventory));ck('Boundary exact accepted source',row['source']==by_name['Terminal76BoundaryAlgebra']['source'])
bp=R/'root_pending/checkpoint235/native/objects/P196/W20ScalarT240/Terminal76BoundaryAlgebra.olean'
ck('Boundary exact accepted raw',pin(bp.read_bytes())==row['object'])
save('accepted/BOUNDARY_ROW.json',row)
accepted.append({'module':row['module'],'source':row['source'],'raw':row['object'],'object_path':str(bp),'mode':'RESTORE_ONLY',
 'accepted_inventory':pin(inventory),'accepted_inventory_path':str(invpath),'original_result':row['original_result']})
imports=set(y for x in subjects for y in x['imports']);internal={x['module'] for x in subjects}
ck('all external direct imports accepted',imports-internal=={x['module'] for x in accepted})
ck('five plus three prints',[len(x['audits']) for x in subjects]==[5,3])
actual=subjects[1]['source_text']
for d in subjects[1]['declarations']:
 if d['name'].startswith('caps_'):
  ck(d['name']+':original caller',all(t in d['type'] for t in ['hc : capsB width rows=true','base=0 ∨ base=80 ∨ base=160','hentry','h13one','hv']))
  ck(d['name']+':no extra gate','(hw' not in d['type'] and '(cut' not in d['type'] and 'Selection' not in d['type'])
  ck(d['name']+':small arithmetic only','omega' not in d['body'])
for token in ['17 (by decide) 7 (by decide) hw 7','18 (by decide) 7 (by decide) hw 7','19 (by decide) 7 (by decide) hw 7',
 'highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7',
 'highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7',
 'highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7',
 'highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7',
 'gate17 small19','rw [urow] at sources','original := ⟨x,t,A,B,C,D,E,F,G,H,p,hx⟩',
 'q19fixed := q19fixed, q20 := q20fixed']:
 ck('actual suffix/profile:'+token,token in actual)
api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':subjects,
 'own_declarations':own,'called_declarations':called,'whole_suppliers':whole})
contract=save('CONTRACT.json',{'status':'SOURCE_ONLY_NOT_INVOKED',
 'caller':'Original SAME caps/rows/base, low11 prefix, actual H13cut4one and actual Q17fifth11; width7 is derived internally.',
 'tail_columns':['Q19seventh','H19cut7','Q20seventh','Q21sixth','H20cut6'],
 'tail_cases':[[10,0,1,6,0],[10,1,2,7,0],[11,0,3,8,0],[14,1,10,6,1],[15,0,11,7,1],[15,1,12,8,1]],
 'source_sixth8_columns':['Q19seventh','Q17seventh','H17cut7'],
 'source_sixth8_cases':[[10,10,1],[10,15,0],[11,11,0],[11,15,1],[14,12,1],[14,17,0],[15,13,0],[15,17,1]],
 'source_sixth9':'Q17seventh=0 or2, with Q19seventh=10+2*Q17seventh+actual H17cut7.',
 'connections':['The new phase19 scalar identity and accepted phase20 correlation give the six exact tail tuples without a numerical diagnostic.',
  'A new two-cell finite statement over 152 bounded assignments only checks depth7 phase17/18 prefixes against the same actual Q19 six-prefix and new seventh cover. No old classifier is evaluated again.',
  'Actual17/18/19 cut7 witnesses are captured independently. Actual20cut7 is retained from the accepted351a bridge, separately from its actual cut6.',
  'The output retains the complete older CommonFuture witness, every full actual17..20 depth7 prefix, and all source/tail correlations. No cross-base identification or unknown-row periodicity is used.'],
 'qualification':'Further upstream restrictions only; no whole fifth11 exclusion claimed. Runtime retains shared21-to29 transport.',
 'author_native_calls':0,'author_queries':0,'accepted_native_replays':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'TWO_NEW_SOURCES_ACCEPTED_EXTERNAL_IMPORTS','native_owner':'Root',
 'new_sources':[{k:x[k] for k in ['module','path','source','imports','audits','native_status']} for x in subjects],
 'new_source_count':2,'expected_total_audits':8,'accepted_external_direct_imports':accepted,
 'order':['Terminal17ElevenSeventhAlgebra','Terminal17ElevenSeventhActual'],
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'author_native_calls':0,
 'qualification':'Invoke each new subject once in order; Actual remains blocked unless Algebra passes. Reuse accepted external objects only.'})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'ELEVEN_SEVENTH_SOURCE_ONLY_COMPLETE','subjects':[x['source'] for x in subjects],
 'api':api,'contract':contract,'native_boundary':boundary,'index':index,'checks':{'passed':len(checks),'failed':0},
 'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole),'audits':8,'author_native_calls':0,'author_queries':0})
print(json.dumps({'sources':[x['source'] for x in subjects],'handoff':handoff,'index':index,'api':api,'contract':contract,
 'native_boundary':boundary,'checks':len(checks),'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole)}))
