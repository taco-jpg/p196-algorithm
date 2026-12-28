from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase21_ten_nine_excluded'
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
  ck(m+':'+r['name']+':reconstruction',r['type']+r['separator']+r['body']==r['full'])
  ck(m+':'+r['name']+':source',r['source']==pin(s))
 return rs

name='Terminal21TenNineExcluded';mod='P196.W20ScalarT240.'+name
path=D/'source02/P196/W20ScalarT240'/f'{name}.lean';s=path.read_text()
ck('source exact',pin(s)['git_blob']=='51cca26d85caeca842a8719692167c2bac99bf65')
old_path=D/'source/P196/W20ScalarT240'/f'{name}.lean';old=old_path.read_text()
ck('uninvoked predecessor exact',pin(old)['git_blob']=='d825ff72c2b4d36eed799744a2e7c35aa64c5c7b')
ck('only keyword quoting',re.sub(r'\bprefix\b','«prefix»',old)==s and s.replace('«prefix»','prefix')==old)
keyword_inverse=save('KEYWORD_INVERSE.json',{'old':pin(old),'new':pin(s),'old_path':str(old_path),'new_path':str(path),
 'rule':'Quote only the four standalone occurrences of the identifier prefix, retaining its actual Lean binder name.',
 'predecessor_status':'NOT_INVOKED','native_failure_attribution':None})
save('historical/'+name+'.lean.txt',old)
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',s,re.M))
own=records(s,mod,str(path))
subject={'module':mod,'path':str(path),'source':pin(s),'source_text':s,'declarations':own,
 'imports':re.findall(r'^import (.+)$',s,re.M),'options':re.findall(r'^set_option (.+)$',s,re.M),
 'audits':re.findall(r'^#print axioms (.+)$',s,re.M),'native_status':'NOT_INVOKED','native_owner':'Root'}
save('source/'+name+'.lean.txt',s)
specs=[
 ('Terminal21EightTenTailActual','runtime_pending/shared_twenty_one_ten_tail/binder_repair/source/P196/W20ScalarT240/Terminal21EightTenTailActual.lean',['TailActualProfile','caps_phase21_ten_tail_profile']),
 ('Terminal21EightTenTailAlgebra','runtime_pending/shared_twenty_one_ten_tail/source/P196/W20ScalarT240/Terminal21EightTenTailAlgebra.lean',['six22','HighSixthCases','nine_carry_zero']),
 ('ShiftedColumnDeadEnds','semantic_pending/phase17_eleven_nine_ports/source/P196/W20ScalarT240/ShiftedColumnDeadEnds.lean',['shifted_no_low_dead_end']),
 ('Terminal21NineSmallActual','semantic_pending/phase17_eleven_cut19_one/syntax_repair/source/P196/W20ScalarT240/Terminal21NineSmallActual.lean',['caps_low11_high13_eleven_phase21_ten']),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/source/P196/W20ScalarT240/Terminal11LowWidthExtension.lean',['caps_low11_high13_width_seven']),
 ('ColumnNormalization','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['lowCarryAt','highCarryAt','highDigitAt','highDigitAt_eq','highCarryAt_eq','edge_ports']),
 ('Tail','semantic_pending/phase17_eleven_nine_ports/packet/reference/Tail.lean.txt',['leftLow_le_one']),
 ('Terminal76BoundaryAlgebra','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry','leftLow','norm'])]
whole=[];called=[]
for n,rel,wanted in specs:
 p=R/rel;t=p.read_text();m='P196.W20ScalarT240.'+n
 whole.append({'module':m,'path':str(p),'source':pin(t),'source_text':t})
 called.extend(records(t,m,str(p),wanted));save('reference/'+n+'.lean.txt',t)
by_name={w['module'].rsplit('.',1)[1]:w for w in whole}
ck('exact Runtime pending successor',by_name['Terminal21EightTenTailActual']['source']['git_blob']=='1abdad722b52432e8093e049b2ca76d3a3ca2c5b')
accepted=[]
for n,rel,count in [('ShiftedColumnDeadEnds','root_pending/checkpoint283/native/shifted_low_dead_first',2),
 ('Terminal21NineSmallActual','root_pending/checkpoint285/native/eleven_cut19_syntax_first',4)]:
 nd=R/rel;rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt)
 out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(n+':source exact',by_name[n]['source']['git_blob']==r['source_git_blob'])
 ck(n+':sole accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 ck(n+':clean output',err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 ck(n+':observed audits',len(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==count)
 raw=Path(r['object']).read_bytes();ck(n+':raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 for f,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('accepted/'+n+'/'+f,t)
 accepted.append({'module':'P196.W20ScalarT240.'+n,'source':by_name[n]['source'],'receipt':pin(rt),
  'receipt_path':str(nd/'RECEIPT.json'),'raw':pin(raw),'object_path':r['object'],'mode':'RESTORE_ONLY'})
rp=R/'runtime_pending/shared_twenty_one_ten_tail/packet'
for name,expected in [('HANDOFF.json','1ef08e257fdb880a23850f4df5e5de6eedd9a27a'),
 ('INDEX.json','8a4574fd0f3695bb54f2b82774b15a053d65848c'),
 ('COMPLETE_API.json','b1ce7df37564e9e43395cea2a338434ff94f30a4')]:
 text=(rp/name).read_text();ck('Runtime author snapshot:'+name,pin(text)['git_blob']==expected)
 save('runtime_author/'+name,text)
r_old_path=R/'runtime_pending/shared_twenty_one_ten_tail/source/P196/W20ScalarT240/Terminal21EightTenTailActual.lean'
r_old=r_old_path.read_text();r_new=by_name['Terminal21EightTenTailActual']['source_text']
ck('Runtime predecessor exact',pin(r_old)['git_blob']=='bdf8a957d846356137e04048b3df51757201bbc9')
ck('Runtime exact quote inverse',re.sub(r'\bprefix\b','«prefix»',r_old)==r_new and r_new.replace('«prefix»','prefix')==r_old)
r_inv=save('RUNTIME_QUOTE_INVERSE.json',{'old':pin(r_old),'new':pin(r_new),'old_path':str(r_old_path),
 'new_path':by_name['Terminal21EightTenTailActual']['path'],'rule':'Only standalone prefix identifiers are quoted; their Lean names and mathematical contracts are unchanged.',
 'qualification':'Read-only downstream source binding. Runtime owns the repair and Root owns its first changed-source original.'})
save('runtime_author/rejected_actual.lean.txt',r_old)
for f in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:
 t=(R/'root_pending/checkpoint285/native/shared21_actual_first'/f).read_text();save('runtime_failed_original/'+f,t)
ck('no duplicate forward transport','caps_forward_prefix' not in s and 'decide +kernel' not in s)
ck('three audits',len(subject['audits'])==3)
for token in ['caps_phase21_ten_tail_profile','nine_carry_zero','p.acut.symm.trans aa','p.bcut.symm.trans bb','p.ccut.symm.trans cc',
 '(norm [9,5,13,8,10,9] l).2=1','(norm [18,11,6,18,0,9] l).2=0',
 'highDigitAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=9',
 'edgeA edgeB\' clockA advanceA clockB advanceB 6 (by decide) hw',
 'loA hiA loB cutB hiC digitB','caps_low11_high13_width_seven']:
 ck('same-row/cut binding:'+token,token in s)
generic=next(r for r in own if r['name']=='caps_phase21_ten_sixth_nine_excluded')
ck('generic exact original cuts',all(x in generic['type'] for x in ['(cut21','(cut23','(cut24','(hz','6≤width']) and 'hentry' not in generic['type'])
for r in own:
 if r['name'].startswith('caps_low11_'):
  ck(r['name']+':original caller',all(x in r['type'] for x in ['hc : capsB width rows=true','base=0 ∨ base=80 ∨ base=160','hentry','h13one','hv']))
  ck(r['name']+':no extra width/carry gate','(hw' not in r['type'] and '(cut' not in r['type'])
pending={'module':by_name['Terminal21EightTenTailActual']['module'],'source':by_name['Terminal21EightTenTailActual']['source'],
 'path':by_name['Terminal21EightTenTailActual']['path'],'status':'AUTHOR_REPAIR_SOURCE_ONLY_ROOT_FIRST_NATIVE_PENDING','exact_inverse':r_inv}
ck('every direct import bound',set(subject['imports'])=={x['module'] for x in accepted}|{pending['module']})
api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':[subject],
 'own_declarations':own,'called_declarations':called,'whole_suppliers':whole,'runtime_repair_inverse':r_inv})
contract=save('CONTRACT.json',{'status':'SOURCE_ONLY_NOT_INVOKED',
 'generic_caller':'SAME caps/rows/base, width>=6, Q21.take5=[9,5,13,8,10], actual H21cut5=0,H23cut5=0,H24cut5=1 and actual Q21sixth=9.',
 'generic_conclusion':'False via the accepted nonadvancing shifted low dead end at phase22/cut6.',
 'exact_actual_entry':{'A21':[9,5,13,8,10,9],'B22':[18,11,6,18,0,9],
  'lowA6':1,'highA6':0,'lowB6':0,'highB6':0,'highC23cut6':0,'previousHighBdigit5':9},
 'connections':['The existing Runtime TailActualProfile retains four actual cut6 inlets. Its existing nine_carry_zero supplies the three zeros; no eight-edge transport or finite table is repeated.',
  'The exact literal prefixes determine forward carries for either real exterior input bit. The phase22 highDigitAt at index5 uses its actual high cut6.',
  'SAME edges21->22->23 enter shifted_no_low_dead_end at i=6. The destination uses cut6; the accepted theorem retains the identical source21 scalar exit at width.',
  'Original fifth11 wrappers derive generic cut premises from accepted c7df and width7 internally. The final upper bound uses the actual phase21 cut5/cut6 recurrence.'],
 'original_caller':'Only original caps/base, low11 prefix, actual H13cut4=1 and actual Q17fifth=11.',
 'original_conclusions':['Actual Q21sixth is not9.','Actual Q21sixth<=8.'],
 'qualification':'The generic result serves both coordinated fifth11 and fifth15 origins. No whole fifth11 contradiction is claimed. Runtime retains shared future transport.',
 'source_quote_inverse':keyword_inverse,'runtime_source_qualification':'Current1abdad exactly quotes prefix identifiers in rejectedbdf8; its first native remains Root-owned.',
 'author_native_calls':0,'author_queries':0,'accepted_native_replays':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'CONDITIONAL_ON_RUNTIME_SHARED_ACTUAL_ACCEPTANCE','native_owner':'Root',
 'new_sources':[{k:subject[k] for k in ['module','path','source','imports','audits','native_status']}],
 'new_source_count':1,'expected_total_audits':3,'accepted_direct_imports':accepted,'pending_direct_imports':[pending],
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'transitive_count':None,
 'qualification':'Invoke this one source only after current1abdad is accepted. Reuse accepted objects; preserve rejectedbdf8 and uninvoked d825.',
 'author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'SHARED_PHASE21_SIXTH_NINE_OBSTRUCTION_SOURCE_ONLY_COMPLETE',
 'source':subject['source'],'path':subject['path'],'api':api,'contract':contract,'native_boundary':boundary,
 'index':index,'keyword_inverse':keyword_inverse,'runtime_inverse':r_inv,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole),'audits':3,
 'author_native_calls':0,'author_queries':0})
print(json.dumps({'source':subject['source'],'handoff':handoff,'index':index,'api':api,'contract':contract,
 'native_boundary':boundary,'checks':len(checks),'files':len(files)+2}))

