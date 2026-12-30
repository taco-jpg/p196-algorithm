from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_seventh/tail_certificate_repair'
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
def records(s,m,p):
 _,rs=parse(s,m,str(p))
 for r in rs:
  if '\nset_option ' in r['full']:
   full=r['full'].split('\nset_option ',1)[0].rstrip();r['full']=full
   r['span']['char_end']=r['span']['char_start']+len(full)
   r['span']['byte_end']=r['span']['byte_start']+len(full.encode())
   r['body']=full[len(r['type'])+len(r['separator']):]
   for k in ['full','type','body']:r[k+'_pin']=pin(r[k])
  ck(m+':'+r['name']+':span',s[r['span']['char_start']:r['span']['char_end']]==r['full'])
  ck(m+':'+r['name']+':inverse',r['type']+r['separator']+r['body']==r['full'])
 return rs
old_packet=R/'semantic_pending/phase17_eleven_seventh/packet'
prior=json.loads((old_packet/'COMPLETE_API.json').read_text())
m='P196.W20ScalarT240.Terminal17ElevenSeventhAlgebra'
op=R/'semantic_pending/phase17_eleven_seventh/source/P196/W20ScalarT240/Terminal17ElevenSeventhAlgebra.lean'
np=D/'source/P196/W20ScalarT240/Terminal17ElevenSeventhAlgebra.lean'
old,new=op.read_text(),np.read_text()
ck('failed original source exact',pin(old)['git_blob']=='8a2b2310abe552d0f333d9911a95a3303cfce235')
ck('successor exact',pin(new)['git_blob']=='9247693d19e30ee08c51ddac9c8c94d7f23f9388')
A=records(old,m,op);B=records(new,m,np)
aa={x['name']:x for x in A if x['kind']!='instance'}
bb={x['name']:x for x in B if x['kind']!='instance'}
for n in aa:
 ck(n+':old type unchanged',aa[n]['type']==bb[n]['type'])
 if n!='tail_selection':ck(n+':old full block unchanged',aa[n]['full']==bb[n]['full'])
for i,x in enumerate(x for x in A if x['kind']=='instance'):
 ck('old instance '+str(i)+':unchanged',x['full'] in new)
for typ in ['import','set_option','#print axioms']:
 ck(typ+':exact list',re.findall('^'+re.escape(typ)+' .+$',old,re.M)==re.findall('^'+re.escape(typ)+' .+$',new,re.M))
start=new.index('private noncomputable instance (u c v y h : Nat)')
end=new.index('theorem tail_selection (u c v y h : Nat)')
added=new[start:end]
restored=new[:start]+new[end:]
restored=restored.replace(bb['tail_selection']['body'],aa['tail_selection']['body'],1)
ck('whole exact inverse',restored==old)
ck('no trust bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|Classical|^axiom\b',new,re.M))
ck('public proof has no omega','omega' not in bb['tail_selection']['body'])
ck('private certificate finite dimensions','∀ u : Fin 19, ∀ c h : Fin 2, ∀ k : Fin 3' in bb['tail_certificate']['type'])
ck('private certificate kernel decision',bb['tail_certificate']['body'].strip()=='by\n  decide +kernel')
ck('no source gate replay edit',all(aa[n]['full']==bb[n]['full'] for n in ['SourceGate','source_eight','source_nine','source_selection']))
subject=dict(prior['subjects'][0]);subject.update(path=str(np),source=pin(new),source_text=new,declarations=B,native_status='NOT_INVOKED_SUCCESSOR')
actual=prior['subjects'][1]
actual_path=Path(actual['path']);ck('unchanged pending Actual exact',pin(actual_path.read_bytes())==actual['source'])
own=B+actual['declarations']
api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':[subject,actual],
 'own_declarations':own,'called_declarations':prior['called_declarations'],'whole_suppliers':prior['whole_suppliers']})
save('source/Terminal17ElevenSeventhAlgebra.lean.txt',new)
save('source/Terminal17ElevenSeventhActual.lean.txt',actual_path.read_text())
save('original/Terminal17ElevenSeventhAlgebra.lean.txt',old)
inverse=save('EXACT_INVERSE.json',{'old_source':pin(old),'new_source':pin(new),
 'added_private_region':added,'old_tail_body':aa['tail_selection']['body'],'new_tail_body':bb['tail_selection']['body'],
 'inverse':'Delete the exact added_private_region, then replace new_tail_body by old_tail_body once.',
 'reconstructed':pin(restored),'ordinary_types_preserved':len(aa),'other_ordinary_blocks_preserved':len(aa)-1,
 'old_instances_preserved':sum(x['kind']=='instance' for x in A),'imports_options_audits_exact':True})
nd=R/'root_pending/checkpoint286/native/eleven_seventh_algebra_first'
rt=(nd/'RECEIPT.json').read_text();receipt=json.loads(rt)
ck('failure source exact',receipt['source_git_blob']==pin(old)['git_blob'])
ck('measured rejected original',receipt['exit_code']==-9 and receipt['object_sha256'] is None and receipt['axiom_prints']==0)
for f in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:
 t=(nd/f).read_text();save('original/'+f,t)
 if f!='RECEIPT.json':ck(f+':empty original',t=='')
boundary_old=json.loads((old_packet/'NATIVE_BOUNDARY.json').read_text())
boundary_row=next(x for x in boundary_old['accepted_external_direct_imports'] if x['module']=='P196.W20ScalarT240.Terminal76BoundaryAlgebra')
ck('accepted Boundary unchanged',pin(Path(boundary_row['object_path']).read_bytes())==boundary_row['raw'])
boundary=save('NATIVE_BOUNDARY.json',{'native_owner':'Root','new_source':{k:subject[k] for k in ['module','path','source','imports','audits','native_status']},
 'new_source_count':1,'expected_audits':5,'accepted_direct_imports':[boundary_row],
 'pending_unchanged_actual':{k:actual[k] for k in ['module','path','source','imports','audits','native_status']},
 'qualification':'Actual stays blocked until this changed Algebra passes; its original remains unentered. Reuse accepted imports only.',
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'author_native_calls':0})
contract=save('CONTRACT.json',{'status':'STATEMENT_PRESERVING_WORKLOAD_REPAIR_NOT_INVOKED',
 'measured_failure':{'exit_code':-9,'seconds':receipt['elapsed_seconds'],'stdout':'EMPTY','stderr':'EMPTY','audits':0,'object':None,
  'cause':'UNATTRIBUTED','declaration':'UNATTRIBUTED'},
 'change':'Only the public tail_selection proof is factored through a new private closed 228-assignment scalar certificate. Six small constructive decision instances handle the TailCases disjunction. SourceGate cells remain byte-exact.',
 'mathematical_scope':'The same six TailCases and all SourceCases predicates and public theorem statements are unchanged. This is not a claim that tail_selection was the failure site.',
 'kernel_policy':'Ordinary decide +kernel over a closed bounded proposition; no classical oracle, native_decide, new axiom, option increase or limit change.',
 'author_native_calls':0,'author_queries':0,'accepted_native_replays':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'ELEVEN_SEVENTH_TAIL_CERTIFICATE_REPAIR_COMPLETE_SOURCE_ONLY','source':pin(new),
 'unchanged_actual':actual['source'],'api':api,'inverse':inverse,'contract':contract,'native_boundary':boundary,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'ordinary_types_preserved':len(aa),
 'other_ordinary_blocks_preserved':len(aa)-1,'audits':5,'author_native_calls':0})
print(json.dumps({'source':pin(new),'handoff':handoff,'index':index,'api':api,'inverse':inverse,'contract':contract,
 'native_boundary':boundary,'checks':len(checks),'files':len(files)+2}))
