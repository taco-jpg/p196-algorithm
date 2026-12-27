"""Independent source and retained diagnostic review; no Lean or query call."""
from pathlib import Path
import json,hashlib,copy,shutil,re
R=Path('/workspace/scratch/494839441414');W=Path(__file__).parent;A=R/'root_actual_incoming_repair';B=R/'frontier_clock_zero_incoming_column'
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,d):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True);s=json.dumps(d,ensure_ascii=False,indent=2)+'\n';p.write_text(s);return pin(s)
checks=[]
def ck(n,v):
 checks.append({'id':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
for src,dst in [(A/'source/ClockZeroIncomingColumnActual.lean.txt','subject/CURRENT.lean.txt'),(A/'history/ClockZeroIncomingColumnActual.lean.txt','subject/ORIGINAL.lean.txt'),(A/'REPAIR.json','subject/REPAIR.json'),(B/'COMPLETE_API.json','reference/PRIOR_COMPLETE_API.json'),(B/'IMPORTS_AND_QUALIFICATIONS.json','reference/PRIOR_IMPORTS_AND_QUALIFICATIONS.json'),(R/'root_native4_image_repair/source/ClockZeroIncomingColumnImage.lean.txt','reference/CURRENT_Image.lean.txt')]:
 shutil.copyfile(src,W/dst)
for p in (B/'reference').glob('*.lean.txt'):shutil.copyfile(p,W/'reference'/p.name)
before=(W/'subject/ORIGINAL.lean.txt').read_text();after=(W/'subject/CURRENT.lean.txt').read_text();diag=(W/'subject/ORIGINAL_STDOUT.txt').read_text();repair=json.loads((W/'subject/REPAIR.json').read_text())
ck('exact_before_pin',pin(before)==repair['before']);ck('exact_after_pin',pin(after)==repair['after']);ck('exact_diagnostic',pin(diag)['git_blob']==repair['diagnostic'])
ck('exact_current_expected',pin(after)=={'git_blob':'4969864e05a6f7f9990dbad702c7493aeeb8f493','bytes':5728,'sha256':'3b3b0c12e109d21cc5fb5f365edca5c78f219bc141872a8f495832bdcd922704'})
ck('two_inverse_regions',len(repair['edits'])==2)
fwd=before;back=after
for i,e in enumerate(repair['edits']):
 ck('one_before_occurrence.'+str(i),fwd.count(e['before'])==1);fwd=fwd.replace(e['before'],e['after'])
 ck('one_after_occurrence.'+str(i),back.count(e['after'])==1);back=back.replace(e['after'],e['before'])
ck('whole_forward_equal',fwd==after);ck('whole_inverse_equal',back==before)
ck('same_imports',re.findall(r'(?m)^import (.*)$',before)==re.findall(r'(?m)^import (.*)$',after))
ck('same_options',re.findall(r'(?m)^set_option (.*)$',before)==re.findall(r'(?m)^set_option (.*)$',after))
ck('same_prints',re.findall(r'(?m)^#print axioms (.*)$',before)==re.findall(r'(?m)^#print axioms (.*)$',after))
ck('four_prints',len(re.findall(r'(?m)^#print axioms ',after))==4)
ck('observed_first_error',':31:33: error: omega could not prove the goal:' in diag)
ck('observed_second_error',':116:4: error: omega could not prove the goal:' in diag)
ck('distinct_unreduced_indices','(14 + 1)' in diag and '[]) 15)' in diag)
ck('four_failed_axiom_audits',diag.count('sorryAx')==4)
old_api=json.loads((W/'reference/PRIOR_COMPLETE_API.json').read_text())
old_own=[r for r in old_api['own'] if r['module'].endswith('ClockZeroIncomingColumnActual')]
def full_after(name):
 start=after.index('theorem '+name);tail=after[start:]
 stop=re.search(r'(?m)^(/--|#print axioms |end )',tail)
 full=(tail[:stop.start()]if stop else tail).rstrip()+'\n';k=full.index(':= by\n')
 return start,full,full[:k],full[k+2:]
current=[];bodies=[]
for old in old_own:
 name=old['name'];start,full,typ,body=full_after(name)
 ck('full_old_declaration.'+name,old['full'] in before)
 ck('public_type_exact.'+name,typ==old['type'])
 ck('current_whole_reconstruction.'+name,typ+':='+body==full)
 for f in ['full','type','body']:ck('old_interval_pin.'+name+'.'+f,pin(old[f])==old[f+'_pin'])
 row={'name':name,'module':old['module'],'source':pin(after),'source_file':'subject/CURRENT.lean.txt','start_byte':len(after[:start].encode()),'end_byte':len(after[:start+len(full)].encode()),'full':full,'type':typ,'body':body,'separator':':=','full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)};current.append(row)
 bodies.append({'name':name,'before':old,'after':row,'body_unchanged':old['body']==body})
ck('two_complete_bodies_unchanged',sum(x['body_unchanged']for x in bodies)==2)
ck('two_changed_bodies_expected',{x['name']for x in bodies if not x['body_unchanged']}=={'edge_incoming_column_data','caps_phase21_fourth_ports_from_third'})
image=(W/'reference/CURRENT_Image.lean.txt').read_text();called=[]
for old in old_api['own']:
 if old['module'].endswith('ClockZeroIncomingColumnImage') and old['name']in ['admissible','admissibleB','image_necessary','admissibleB_eq_true_iff']:
  r=copy.deepcopy(old);ck('image_api_unchanged.'+r['name'],r['full']in image);start=image.index(r['full']);r.update(source=pin(image),source_file='reference/CURRENT_Image.lean.txt',start_byte=len(image[:start].encode()),end_byte=len(image[:start+len(r['full'])].encode()));called.append(r)
for old in old_api['called']:
 r=copy.deepcopy(old);p=B/r['source_file'];t=p.read_text();ck('full_called_source.'+r['name'],pin(t)==r['source']);ck('full_called_declaration.'+r['name'],r['full']in t)
 for f in ['full','type','body']:ck('called_pin.'+r['name']+'.'+f,pin(r[f])==r[f+'_pin'])
 called.append(r)
norm=next(r for r in called if r['name']=='normalization_mem_iff');physical=next(r for r in called if r['name']=='edge_original_cell')
ck('physical_actual_same_source_column','OriginalCell (fun i => src.getD i 0)' in physical['full'] and '(fun i => dst.getD i 0) j' in physical['full'] and 'edge_original_cell width t Q R he hg j hj' in after)
ck('coefficient_bound_in_original_normalization','<19' in norm['full'].replace(' ',''))
ck('direct_bound_fix_only',"have hu' : Q.getD j 0≤18 := Nat.le_of_lt_succ hu" in after)
ck('actual_index15_bound_normalized','change highCarry (b+21) (rows.getD (b+21) []) 15≤1 at heta' in after)
ck('actual_index15_output_normalized','highCarry (b+21) (rows.getD (b+21) []) 15)%10=' in after)
ck('actual_low_port_equation_retained','· exact hlow.symm' in after)
ck('width16_fourth_image','(hw16 : 16≤width)' in after)
ck('width15_previous_cell','(hw15 : 15≤width)' in after)
api=save('COMPLETE_API.json',{'schema':'p196-incoming-actual-proof-repair-api-review-v1','status':'SOURCE_PEER_PASS_NOT_INVOKED','own':current,'called':called,'standard_library':['Nat.le_of_lt_succ','List.all_eq_true','List.mem_range','Bool.and_eq_true','decide_eq_true_eq'],'native_calls':0})
comparison=save('COMPARISON.json',{'schema':'p196-incoming-actual-repair-independent-comparison-v1','status':'PASS','checks':checks,'count':len(checks),'full_before_after_declarations':bodies,'source_inverse':repair,'api':api,'reasoning':{'coefficient_bound':'The original normalization API supplies hu : coefficient<19 on the identical Q,j occurrence. Nat.le_of_lt_succ consumes that exact proposition; reducible function application and18+1 are handled by term elaboration instead of arithmetic atom preprocessing.','parity':'heta and hout now mention the same actual highCarry at literal depth15. The output equation gives w congruent to l+eta modulo2, and eta<=1 gives eta=(w+l)%2. The unchanged hlow equation supplies the same actual low exit; no independent witness is introduced.','diagnostic_limit':'The exact stdout proves two elaboration errors and four sorryAx-bearing prints for the old source. This peer does not invent an unavailable final process/object outcome.'},'query_or_proof_execution':0})
review=save('REVIEW.json',{'schema':'p196-incoming-actual-proof-repair-independent-review-v1','verdict':'PASS_SOURCE_MATH_API_AND_EXACT_TWO_REGION_REPAIR','subject':pin(after),'before':pin(before),'original_diagnostic':pin(diag),'whole_inverse':pin((W/'subject/REPAIR.json').read_bytes()),'comparison':comparison,'complete_api':api,'checks':len(checks),'public_types_unchanged':4,'prints_unchanged':4,'limits_unchanged':True,'concrete_findings':['Both observed defects are proof-expression normalization problems. No actual-row, index-bound, carry, or arithmetic statement is weakened.','The source still uses the same physical source/target and both original carry recurrences. Width16 and width15 remain explicit for their respective endpoints.','All complete changed and unchanged declarations and18 called APIs are preserved.'], 'qualification':'Source-only peer. Current successor has not been invoked by this reviewer; original failed source/diagnostic retained. Runtime owns any native action.'})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())}for p in sorted(W.rglob('*'))if p.is_file()and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-incoming-actual-repair-review-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'CLOSED_INDEPENDENT_SOURCE_PEER_NOT_NATIVE_ACCEPTANCE','source':pin(after),'review':review,'comparison':comparison,'api':api,'index':index,'original_diagnostic':pin(diag),'no_subject_or_query_invocation':True})
print(json.dumps({'review':review,'comparison':comparison,'api':api,'index':index,'handoff':handoff,'checks':len(checks),'called':len(called)},indent=2))
