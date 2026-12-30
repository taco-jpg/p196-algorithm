from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_phase21_sixth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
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
name='Terminal17ElevenPhase21Sixth';mod='P196.W20ScalarT240.'+name
path=D/'source/P196/W20ScalarT240'/f'{name}.lean';s=path.read_text()
ck('exact source',pin(s)['git_blob']=='351a7c42567a4e6a3e8790d4d9b5a2246ae327e9')
ck('no bypass or finite classification',not re.search(r'\bsorry\b|\badmit\b|native_decide|decide \+kernel|^axiom\b',s,re.M))
own=records(s,mod,str(path))
subject={'module':mod,'path':str(path),'source':pin(s),'source_text':s,'declarations':own,
 'imports':re.findall(r'^import (.+)$',s,re.M),'options':re.findall(r'^set_option (.+)$',s,re.M),
 'audits':re.findall(r'^#print axioms (.+)$',s,re.M),'native_status':'NOT_INVOKED','native_owner':'Root'}
save('source/'+name+'.lean.txt',s)
specs=[
 ('Terminal21TenNineExcluded','semantic_pending/phase21_ten_nine_excluded/source02/P196/W20ScalarT240/Terminal21TenNineExcluded.lean',['caps_low11_high13_eleven_phase21_sixth_le_eight']),
 ('Terminal17FifteenEightTenActual','runtime_pending/high17_fifteen_eight_ten/append_repair/source/P196/W20ScalarT240/Terminal17FifteenEightTenActual.lean',['caps_phase21_ten_five_cut_one_excluded']),
 ('Terminal21NineSmallActual','semantic_pending/phase17_eleven_cut19_one/syntax_repair/source/P196/W20ScalarT240/Terminal21NineSmallActual.lean',['caps_low11_high13_eleven_cut19_six_one','caps_low11_high13_eleven_phase21_ten']),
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
accepted=[]
for n,rel,count in [
 ('Terminal21TenNineExcluded','root_pending/checkpoint286/native/sixth9_excluded_first',3),
 ('Terminal17FifteenEightTenActual','root_pending/checkpoint285/native/fifteen_eight_ten_append_first',7)]:
 nd=R/rel;rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt)
 out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(n+':exact source',by_name[n]['source']['git_blob']==r['source_git_blob'])
 ck(n+':sole accepted original',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 ck(n+':exact output',pin(out)['sha256']==r['stdout_sha256'] and pin(err)['sha256']==r['stderr_sha256'])
 ck(n+':clean output',err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 ck(n+':audits',len(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==count)
 raw=Path(r['object']).read_bytes();ck(n+':exact raw',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 for f,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('accepted/'+n+'/'+f,t)
 accepted.append({'module':'P196.W20ScalarT240.'+n,'source':by_name[n]['source'],'receipt':pin(rt),
  'receipt_path':str(nd/'RECEIPT.json'),'raw':pin(raw),'object_path':r['object'],'mode':'RESTORE_ONLY'})
ck('two exact accepted direct imports',set(subject['imports'])=={x['module'] for x in accepted})
ck('five exact audits',len(subject['audits'])==5)
for r in own:
 if r['name'].startswith('caps_low11_'):
  ck(r['name']+':original caller',all(t in r['type'] for t in ['hc : capsB width rows=true','base=0 ∨ base=80 ∨ base=160','hentry','h13one','hv']))
  ck(r['name']+':no extra gates','(hw' not in r['type'] and '(cut' not in r['type'] and 'Selection' not in r['type'])
for token in ['20 (by decide) 7 (by decide) hw 6 (by decide)',
 'a.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 7',
 'highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=(v.val+a.val)/10',
 'rw [←vval,←acut] at recurrence','Terminal17ElevenCommonFuture.eight_rows b c d',
 'Terminal17ElevenNinePorts.caps_low11_high13_eleven_sixth_nine_profile',
 'Terminal17FifteenEightTen.caps_phase21_ten_five_cut_one_excluded',
 'Terminal21TenNine.caps_low11_high13_eleven_phase21_sixth_le_eight',
 '9*highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6']:
 ck('exact carry/edge reuse:'+token,token in s)
for r in own:
 if r['name'].startswith('caps_'):ck(r['name']+':no broad arithmetic','omega' not in r['body'])
api=save('COMPLETE_API.json',{'schema':'P196_COMPLETE_AUTHOR_SOURCE_API_V1','subjects':[subject],
 'own_declarations':own,'called_declarations':called,'whole_suppliers':whole})
contract=save('CONTRACT.json',{'status':'SOURCE_ONLY_NOT_INVOKED',
 'generic_caller':'SAME caps/rows/base, width>=7 and actual Q20.take6=[12,15,9,3,14,5].',
 'generic_conclusion':'The actual seventh v and actual H20cut7 a satisfy H20cut6=(v+a)/10 and Q21sixth=v%10+5+(v+a)/10>=5.',
 'original_caller':'Only original caps/rows/base, Q11.take3=[1,7,5*k11], actual H13cut4=1 and actual Q17fifth=11.',
 'original_conclusions':['Actual Q20.take6=[12,15,9,3,14,5].','Actual Q21sixth is 6,7,or8.',
  'Actual Q20seventh+5=actual Q21sixth+9*actual H20cut6; Q20seventh is 1,2,3,10,11,or12.'],
 'connections':['The accepted two original Q17 sixth arms give the same actual Q20 prefix after accepted H19cut6one; each branch keeps its original actual suffixes.',
  'The only new forward call is phase20 depth7 to phase21 depth6. Its Fin2 witness is explicitly typed as the same row20 Hcut7; the separate recurrence joins Hcut6 to that witness.',
  'A direct symbolic step identity proves the lower bound, with no finite census. The existing generic sixth5 exclusion and accepted shifted22 sixth9 exclusion remove the two endpoints.',
  'All arithmetic is isolated in scalar-only helpers. The original caller supplies no extra width, late-row, selection, or cut premise.'],
 'qualification':'A genuine original-fifth11 restriction; no whole-arm contradiction claimed. Runtime retains the shared phase21-to29 transport.',
 'author_native_calls':0,'author_queries':0,'accepted_native_replays':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'EXACT_TWO_ACCEPTED_DIRECT_IMPORTS_ROOT_FIRST_NATIVE_ONLY','native_owner':'Root',
 'new_sources':[{k:subject[k] for k in ['module','path','source','imports','audits','native_status']}],
 'new_source_count':1,'expected_total_audits':5,'accepted_direct_imports':accepted,'pending_direct_imports':[],
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'transitive_count':None,
 'qualification':'Reuse both exact accepted imports and their existing object closures. No accepted source recompile or old query.',
 'author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'ORIGINAL_ELEVEN_PHASE21_SIXTH_SOURCE_ONLY_COMPLETE','source':subject['source'],'path':subject['path'],
 'api':api,'contract':contract,'native_boundary':boundary,'index':index,'checks':{'passed':len(checks),'failed':0},
 'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole),'audits':5,'author_native_calls':0,'author_queries':0})
print(json.dumps({'source':subject['source'],'handoff':handoff,'index':index,'api':api,'contract':contract,'native_boundary':boundary,
 'checks':len(checks),'files':len(files)+2,'own':len(own),'called':len(called),'whole':len(whole)}))
