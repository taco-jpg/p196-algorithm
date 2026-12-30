from pathlib import Path
import json,re,sys,difflib
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_cp274_actual_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
current=R/'root_pending/checkpoint274/source/P196/W20ScalarT240';ref=R/'semantic_pending/root_low_fifth_peer/packet/reference/P196/W20ScalarT240'
items=[
 ('Terminal11LowSixthActual',current/'Terminal11LowSixthActual.lean',None,'d63b9d2db6b080e9311f3b41bcdc79aedee07985'),
 ('Terminal13LowFifthRefined',current/'Terminal13LowFifthRefined.lean',None,'e28a22253cccb6d612bcd34908b058cb1d04df09'),
 ('Terminal21SelectedFutureActual',current/'Terminal21SelectedFutureActual.lean',None,'0695b955eac33244528cc3f1a86fb8af63844b63'),
 ('Terminal11LowSixthAlgebra',current/'Terminal11LowSixthAlgebra.lean',['prefix11','prefix12','sourceCut','row12','row13','HighSourceCover','HighTailProfile','HighProfile','high_certificate','high_tail_thirteen'],'a8c674a817d6ea93204ec19ff0329ee4b3018feb'),
 ('Terminal11ZeroFiveFifthClosed',R/'root_pending/checkpoint272/source/P196/W20ScalarT240/Terminal11ZeroFiveFifthClosed.lean',['SourceCase','caps_phase11_zero_five_good_profile'],'666d95b060388c09786fdfe0cc786366a076fc40'),
 ('Terminal11ZeroFiveFifthAlgebra',ref/'Terminal11ZeroFiveFifthAlgebra.lean.txt',['offset'],None),
 ('Terminal13LowFifthActual',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthActual.lean',['caps_phase13_low_fifth_cover'],'bda84d64cd03d9e469a49e417d0c238fc33fa0f3'),
 ('Terminal13LowFifthAlgebra',R/'frontier_pending/phase13_low_fifth/source/P196/W20ScalarT240/Terminal13LowFifthAlgebra.lean',['FifthCover'],'d6de027eb32ba86cd03216f5329b0398e389a45a'),
 ('Terminal13LowSixZeroExcluded',R/'frontier_pending/phase13_zero_six_zero/source/P196/W20ScalarT240/Terminal13LowSixZeroExcluded.lean',['LowFifthCover','caps_phase13_zero_fifth_refined'],'ec6a478785c8e6646d612cc39e0338620336e884'),
 ('Terminal13LowFifthFuture',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthFuture.lean',['caps_low11_high13_selected'],'7f662a9f9d01b677754c828ad22c02bca7bef002'),
 ('Terminal21TripleFutureActual',R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal21TripleFutureActual.lean',['ActualTripleProfile','caps_phase21_triple_profile'],'11e3c7f134ef8b045121ea6009caec57131fdf3c'),
 ('Terminal21TripleFutureAlgebra',R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile'],'c57f5767a76cd06e4c8b9b7337bf634e102bea85'),
 ('Terminal21SelectedFutureAlgebra',R/'semantic_pending/phase21_selected_future/source/P196/W20ScalarT240/Terminal21SelectedFutureAlgebra.lean',['FutureProfile','selected_entry','entry_future'],'468c4849dd1f22198d7c87e247f997b0f3a97540'),
 ('Spec',ref/'Spec.lean.txt',['capsB','edgeB','scalarCarry'],'de7351243e4138128234e625253cd72c0a45e6e8'),
 ('ColumnNormalization',ref/'ColumnNormalization.lean.txt',['edge_ports','highCarryAt','highCarryAt_eq'],'cfdebe634cd209b4b2d14224c280c69b395cac4c'),
 ('ActualPrefixForward',ref/'ActualPrefixForward.lean.txt',['caps_forward_prefix','forwardPrefix'],None),
 ('Terminal76BoundaryAlgebra',R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'],None)]
own=[];called=[];whole=[];texts={};allrecords={}
for n,path,names,sha in items:
 s=path.read_text();m=pre+n;texts[n]=s
 if sha:ck(n+' exact source pin',pin(s)['git_blob']==sha)
 rel=('source/' if names is None else 'reference/')+m.replace('.','/')+'.lean.txt';txt(rel,s);whole.append({'module':m,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if names is None else 'reference'})
 rs=parse(s,m,rel,names)[1];allrecords[n]={r['name']:r for r in rs}
 if names is None:own+=rs
 else:called+=rs
 for r in rs:
  sp=r['span'];label=m+':'+r['name'];ck(label+' character span',s[sp['char_start']:sp['char_end']]==r['full']);ck(label+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(label+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(label+' '+f,pin(r[f])==r[f+'_pin'])
low=texts['Terminal11LowSixthActual'];combined=texts['Terminal13LowFifthRefined'];selected=texts['Terminal21SelectedFutureActual'];algebra=texts['Terminal11LowSixthAlgebra']
before_dir=R/'root_pending/checkpoint274/native/low11_sixth_actual_first';before=(before_dir/'SOURCE.lean.txt').read_text();br={r['name']:r for r in parse(before,pre+'Terminal11LowSixthActual','before')[1]};cr=allrecords['Terminal11LowSixthActual']
ck('proof repair declaration set exact',set(br)==set(cr))
for n,r in br.items():
 ck(n+' original type exact',r['type']==cr[n]['type'])
 if n!='caps_low11_sixth_high_profile':ck(n+' complete unchanged block',r['full']==cr[n]['full'])
ck('imports/options unchanged',before[:before.index('private theorem')]==low[:low.index('private theorem')])
edits=[]
for op,a,b,c,d in difflib.SequenceMatcher(None,before,low,autojunk=False).get_opcodes():
 if op!='equal':edits.append({'before_span':[a,b],'after_span':[c,d],'before':before[a:b],'after':low[c:d]})
reconstructed=before
for e in reversed(edits):a,b=e['before_span'];reconstructed=reconstructed[:a]+e['after']+reconstructed[b:]
ck('exact forward inverse',reconstructed==low)
recovered=low
for e in reversed(edits):a,b=e['after_span'];recovered=recovered[:a]+e['before']+recovered[b:]
ck('exact backward inverse',recovered==before)
inverse=save('EXACT_INVERSE.json',{'before':pin(before),'current':pin(low),'before_source':before,'current_source':low,'edits':edits,'type_changes':0,'scope':'Only the measured norm/drop-versus-highCarryAt proof normalization in the high profile body; acut/bcut aliases retain their original aa/ba evidence.'})
for fn in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('history/rejected_low11_sixth/'+fn,(before_dir/fn).read_text())
old=json.loads((before_dir/'RECEIPT.json').read_text());out=(before_dir/'STDOUT.txt').read_text();ck('measured original failure retained',old['exit_code']==1 and "tactic 'rewrite' failed" in out and 'sorryAx' in out and 'List.drop 6' in out)
for mod in ['Terminal11LowSixthActual','Terminal13LowFifthRefined','Terminal21SelectedFutureActual']:
 for r in allrecords[mod].values():
  if r['kind']!='theorem' or r['visibility']=='private':continue
  ck(mod+':'+r['name']+' same original caps/base caller',all(t in r['type'] for t in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*']))
  ck(mod+':'+r['name']+' no hidden finite selection premise',not any(t in r['type'] for t in ['(selection :','(Selection :','(gate11 :','(gate13 :','(cover13 :']))
template=cr['caps_low11_template']['body'];ck('four source cases consumed',template.count('refine ⟨')==4 and all('refine ⟨'+str(j)+',' in template for j in range(4)))
ck('template consumes exact same actual SourceCase','Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile\n      width rows hc base hb hw k hentry' in template)
ck('template old offset and fifth equalities retained',all(t in template for t in ['offset,j1,y11','offset,j1,ys','offset,j2,y1','offset,j2,ys']))
ck('template actual cut5 not next cut6',cr['caps_low11_template']['type'].count(')) 5=sourceCut')==1)
profile=cr['caps_low11_sixth_high_profile'];ck('sixth value copied from same actual source','z.val=(rows.getD (base+11) []).getD 5 0' in profile['type'] and 'let z := (rows.getD (base+11) []).getD 5 0' in profile['body'])
ck('full six-prefix retains source sixth','(rows.getD (base+11) []).take 6=prefix11 k.val j.val ++ [z.val]' in profile['type'])
for bit,phase,cut in [('a',11,6),('b',12,6),('c',13,5)]:ck('independent '+bit+' suffix association',f'{bit}.val=highCarryAt (rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) {cut}' in profile['type'])
ck('actual phase11 nonmoving 6 to6', '11 (by decide) 6 (by decide) hw 6 (by decide)' in profile['body'])
ck('actual phase12 moving 6 to5','12 (by decide) 6 (by decide) hw 5 (by decide)' in profile['body'])
ck('adjacent cut11 recurrence uses true cut6','rw [←acut] at rec11' in profile['body'] and 'rec11.symm.trans cut5' in profile['body'])
ck('cover13 derives from same original caps','width rows hc base hb (by omega) k hentry\n  rw [h13one] at cover' in profile['body'])
ck('full actual Q12 Q13 substituted without changing inlets','simpa only [q12,q13] using result' in profile['body'])
ck('refined13 preserves cut5 scalar port','simpa only [ca] using high_tail_thirteen' in cr['caps_phase13_one_fifth_refined']['body'])
ck('actual sixth caller width6', '(hw : 6≤width)' in profile['type'])
ck('high profile has three correlated tail branches',all(x in algebra for x in ['q12=prefix12 k j ++ [9] ∧ b=0 ∧ c=1','q12=prefix12 k j ++ [9] ∧ b=1 ∧ c=0','q12=prefix12 k j ++ [18] ∧ c=1']))
ck('combined exact low and high actual cuts', 'k11 hentry low.1' in combined and 'k11 hentry high.1' in combined)
ck('combined width6 unchanged',all('(hw : 6≤width)' in r['type'] for r in allrecords['Terminal13LowFifthRefined'].values() if r['kind']=='theorem' and r['visibility']=='public'))
ck('combined high fifth from exact same prefix','fifth_of_prefix _ 12 twelve.1' in combined and 'fifth_of_prefix _ 13 thirteen.1' in combined)
ck('combined low cover exact dependency','Terminal13LowSixZero.LowFifthCover v a' in combined)
ck('selected original width5 unchanged','(hw : 5≤width)' in allrecords['Terminal21SelectedFutureActual']['caps_low11_high13_future']['type'])
ck('selected19 binary bound obtained internally','have c19b := ports19.2.2.2.2.1 4' in selected)
ck('selected21 entry same actual prefix normalized','rw [take_getD _ 3 2 (by decide)] at entry' in selected)
ck('selected phase22 primitive uses independent actual inward bit','obtain ⟨b,_ba,e22⟩ := caps_forward_prefix width rows hc base hb\n    22' in selected)
ck('selected future carries21/23/24 bound literally',all(f'(highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) 3)' in selected for t in [21,23,24]))
native=[]
for name,sha,prints in [('low11_sixth_algebra_first','a8c674a817d6ea93204ec19ff0329ee4b3018feb',2),('low11_sixth_actual_cut_alias_first','d63b9d2db6b080e9311f3b41bcdc79aedee07985',3),('low13_nine_cover_first','e28a22253cccb6d612bcd34908b058cb1d04df09',3),('selected21_future_actual_first','0695b955eac33244528cc3f1a86fb8af63844b63',1)]:
 p=R/'root_pending/checkpoint274/native'/name;rt=(p/'RECEIPT.json').read_text();d=json.loads(rt);out=(p/'STDOUT.txt').read_text();ck(name+' accepted sole original',d['status']=='PASS' and d['exit_code']==0 and d['original_invocations']==1 and d['source_git_blob']==sha);ck(name+' exact copied source',pin((p/'SOURCE.lean.txt').read_bytes())['git_blob']==sha);ck(name+' all exact clean prints',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==prints and 'sorryAx' not in out);raw=pin(Path(d['object']).read_bytes());ck(name+' exact accepted raw',raw['bytes']==d['object_bytes'] and raw['sha256']==d['object_sha256']);rp=txt('native/'+name+'/RECEIPT.json',rt);txt('native/'+name+'/STDOUT.txt',out);txt('native/'+name+'/STDERR.txt',(p/'STDERR.txt').read_text());native.append({'source':sha,'receipt':rp,'object':raw,'clean_audits':prints,'historical_receipt_axiom_prints':d['axiom_prints'],'elapsed_seconds':d['elapsed_seconds'],'owner':'Root'})
prints=[{'module':r['module'],'command':'#print axioms '+n} for r in whole if r['role']=='primary' for n in re.findall(r'^#print axioms (\S+)$',r['source_text'],re.M)];counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_ROOT_CP274_ACTUAL_PEER_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Bounded independent Root actual/template/carry caller review. Existing accepted supplier proofs are bound through complete direct contracts, not replayed. Reviewer-authored selected21 PURE is explicitly separate.'})
review=save('REVIEW.json',{'status':'INDEPENDENT_ROOT_CP274_ACTUAL_PEER_CLOSED','subjects':[x['pin'] for x in whole if x['role']=='primary'],'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['The four accepted SourceCase arms dispatch to new template indices0/1/2/3 without changing k11, the original Q11 fifth, its actual cut5, or the paired Q12 prefix.','The new sixth z is copied from Q11.getD5 and appended to the identical actual five-prefix. Its bound comes from that same actual source edge.','a,b,c are separately the actual H11cut6,H12cut6,H13cut5. Phase11 retains six coefficients, phase12 moves six to five; no suffix bits are identified.','Both finite premises are discharged internally: adjacent actual cut11 recurrence plus template cut5; accepted actual13 FifthCover specialized by the caller actual H13cut4=1.','HighTailProfile keeps the true Q12 sixth9/18 and cut12/6 correlation; the corollary yields exactly actual Q13 fifth12/cut5one or13/cut5zero.','The combined NineCover uses the identical caps/base/low11 caller, dispatches on the actual H13cut4, and imports the accepted Frontier zero-case endpoint with width6. It does not claim a global caps contradiction.','The selected21 actual adapter preserves its original width5/high13 premise and the exact actual21/23/24 depth3 inlets; the independent actual22 inward bit is obtained from the primitive edge.','The rejected5610 norm/drop rewrite failure is retained. Currentd63b adds typed acut/bcut aliases and changes only that one proof body; every public type and five other blocks are exact.','All four current Root source originals, audit logs, and raw objects match their complete local accepted receipts; no source or compiler replay occurred.'],'native':native,'inverse':inverse,'reviewer_native_calls':0,'query_calls':0,'source_edits':0,'pure_author_credit_separate':True})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_ROOT_CP274_ACTUAL_PEER_CLOSED','sources':[x['pin'] for x in whole if x['role']=='primary'],'index':index,'api':api,'review':review,'inverse':inverse,'comparison':comparison,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_qualification':'Three current Root actual subjects accepted3+3+1; direct new finite supplier accepted2. Rejected source and raw receipts retained.','reviewer_native_calls':0,'query_calls':0});print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'inverse':inverse,'checks':len(checks),'counts':counts}))
