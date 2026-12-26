#!/usr/bin/env python3
"""Independent exact-source, API, mathematical and literal-audit review. DATA only."""
import argparse,hashlib,json,re,sys
from pathlib import Path
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+event)
sys.addaudithook(guard)
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def compact(s):return re.sub(r'\s+','',s)
def end_group(s,i):
 pairs={'(':')','[':']','{':'}'};stack=[]
 for j in range(i,len(s)):
  c=s[j]
  if c in pairs:stack.append(pairs[c])
  elif c in ')]}':
   assert stack and stack.pop()==c
   if not stack:return j+1
 raise AssertionError('unterminated group')
def declarations(s):
 ms=list(re.finditer(r'^(private )?(theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b',s,re.M));result={}
 for q,m in enumerate(ms):
  t=s[m.start():ms[q+1].start() if q+1<len(ms) else len(s)];t=re.split(r'^end ',t,flags=re.M)[0].rstrip()+'\n';rest=t[m.end()-m.start():];depth=0;cut=None
  for i in range(len(rest)-1):
   if depth==0 and rest[i:i+2]==':=' and (m[2]=='def' or re.match(r':=\s*by\b',rest[i:])):cut=i;break
   if rest[i] in '([{':depth+=1
   elif rest[i] in ')]}':depth-=1
  assert cut is not None,m[3]
  result[m[3]]={'kind':m[2],'private':bool(m[1]),'header':rest[:cut].strip(),'body':rest[cut+2:].strip(),'text':t}
 return result
def binders(h):
 names=[];i=0
 while True:
  while i<len(h) and h[i].isspace():i+=1
  if i>=len(h) or h[i] not in '([{':break
  j=end_group(h,i);names.extend(h[i+1:j-1].split(':',1)[0].strip().split());i=j
 while i<len(h) and h[i].isspace():i+=1
 assert h[i]==':';return names,h[:i+1],h[i+1:]
def term(s,i):
 while s[i].isspace():i+=1
 if s[i]=='(':j=end_group(s,i);return s[i:j],j
 m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[i:]);assert m,s[i:i+80];return m[0],i+len(m[0])
def expand(h,defs):
 names=sorted(defs,key=len,reverse=True);pat=re.compile(r'\b(?:'+'|'.join(names)+r')\b');order=[];steps=0
 while True:
  m=pat.search(h)
  if not m:return h,order
  name=m[0];d=defs[name];i=m.end();args=[]
  for _ in d['parameters']:a,i=term(h,i);args.append(a)
  sub={k:'('+a+')' for k,a in zip(d['parameters'],args)}
  body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda z:sub.get(z[0],z[0]),d['body'])
  h=h[:m.start()]+'('+body+')'+h[i:];steps+=1;assert steps<1000
  if name not in order:order.append(name)
def split_top(s,symbol='∧'):
 out=[];depth=0;start=0
 for i,c in enumerate(s):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  if c==symbol and depth==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:].strip());return out
def review(raw):
 inp=json.loads(raw);praw=inp['source_packet'];p=json.loads(praw);checks=[]
 def ok(n,v):
  if not v:raise AssertionError(n)
  checks.append({'name':n,'pass':True})
 def has(n,body,terms):
  for t in terms:ok(n+' '+t,compact(t) in compact(body))
 ok('genuine complete source packet',pin(praw)=={'bytes':984913,'sha256':'78fd25b16828a0dd99455884e63ad7735bececc12a44ed54fce60d72848452c6','git_blob':'a3a5b9daddba5ae5edded3bdf30fdf74c90f3a1b'})
 fs=p['files'];ok('all31 packet files',len(fs)==p['file_count']==31)
 for n,d in fs.items():ok('whole packet member '+n,pin(d['content'])=={k:d[k] for k in ['bytes','sha256','git_blob']})
 text=lambda n:fs[n]['content'];obj=lambda n:json.loads(text(n))
 source=text('OneLowTwoBackOddOneTenCorridor.lean.txt');audit=text('ImportedAudit.lean.txt');meta=obj('ENDPOINTS.json');c=obj('CONSTRUCTION.json');prov=obj('PROVENANCE.json')
 parent=text('context/Parent.lean.txt');previous=text('context/PreviousFiniteCorridor.lean.txt');pc=obj('context/ParentConstruction.json')
 pr=json.loads(inp['parent_source_review']);fr=json.loads(inp['finite_helper_source_review']);por=json.loads(inp['parent_original_review'])
 module='P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor';pm='P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn'
 publics=['actual_low_one_zero_one_back_zero_one_zero_covered','physical_one_ten_same_mask_incoming','same_mask_paired_first_non_nine','selected_odd_eight_one_ten_corridor']
 counts=[15,24,19,29];ds=declarations(source);pd=declarations(parent);fd=declarations(previous)
 ok('current source and audit all independent pins',pin(source)==p['source']==meta['source']==c['source'] and pin(audit)==p['audit']==meta['audit']==c['audit'])
 ok('module full4 and exact15/24/19/29 scope',p['module']==meta['module']==c['module']==module and p['full_endpoint_count']==meta['full_endpoint_count']==4 and p['argument_counts']==counts)
 ok('sole actual import',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==prov['literal_imports']==[pm])
 ok('all and only four public endpoints',[n for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==publics)
 for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('unchanged strict source option '+opt,opt in source)
 ok('no sorry axiom unsafe native_decide or opaque assumption',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque)\b',source) is None)
 ok('no unavailable historical contradiction or induction tactic',not re.search(r'\bby_contra\b|Nat\.strong_induction_on|(?<!\.)\ble_refl\b',source))
 ok('parent full source approval identity',pin(inp['parent_source_review'])['git_blob']=='690e836ea4780f038fc74a2933a8032817a3af39' and pr['status']=='PASS_SOURCE_API_MATHEMATICS' and pr['check_count']==208 and pr['finding_count']==21)
 ok('parent source and full3 audit exactly approved',pr['source']==pin(parent)==prov['parent']['source'] and pr['audit']==pin(text('context/ParentImportedAudit.lean.txt'))==prov['parent']['audit'])
 ok('finite helper source approval identity',pin(inp['finite_helper_source_review'])['git_blob']=='7ea53a8c339b382f403b74350e5ee0afab5db824' and fr['check_count']==552 and fr['finding_count']==23 and fr['source']==pin(previous))
 ok('parent original evidence distinct from final admission',pin(inp['parent_original_review'])['git_blob']=='f187358e8afaa38d0796471497eedaf24d237dc8' and por['status']=='PASS_INDEPENDENT_ORIGINAL_EVIDENCE_PENDING_ROOT_ADMISSION' and por['check_count']==195 and por['finding_count']==16 and por['source']==pin(parent) and por['audit']==pin(text('context/ParentImportedAudit.lean.txt')))
 ok('all inherited definitions match independent parent approval',pc['source_definitions']==pr['definitions'])
 copies=obj('COPIED_HELPERS.json');origins=copies['origins'];bodies=copies['bodies']
 parent_names=['back_equation','growth_identity','incoming_a_base','matched_balance','matched_incoming','grown_width_lt','predecessor_successor','strict_of_le_ne','nine_before_selected','zero_back_upper','quotient_one','sum_two_remainders','zero_inner_at_nine','one_inner_at_nine','incoming_supplies_same_mask_frame']
 finite_names=['exit_not_nine','rank_drops_two','shifted_pair_index','advance_start','previous_pair_before_selected','strictly_before','beyond_two_columns','empty_initial_interval','two_nine_columns_before_selected','same_selected_cover']
 ok('exact25 copied helpers split15 parent plus10 previous',list(bodies)==parent_names+finite_names and set(origins)==set(bodies))
 for name in parent_names+finite_names:
  old=pd if name in parent_names else fd;path='context/Parent.lean.txt' if name in parent_names else 'context/PreviousFiniteCorridor.lean.txt';oldsource=parent if name in parent_names else previous
  ok('literal complete helper '+name,ds[name]['text']==old[name]['text']==bodies[name] and ds[name]['private'])
  ok('exact helper origin '+name,origins[name]=={'path':path,'source':pin(oldsource)})
 ok('copied helper include exact','\n'.join(bodies.values())==text('CopiedHelpers.lean.inc'))
 ok('complete source text from literal parts',source==c['header']+'\n'.join(text(n) for n in c['parts'])+'\nend '+module+'\n')
 for n,q in c['part_pins'].items():ok('literal construction part '+n,pin(text(n))==q)
 defs={**pr['definitions'],**{n:{'parameters':binders(d['header'])[0],'body':d['body']} for n,d in ds.items() if d['kind']=='def'}}
 ok('all inherited and current predicates authenticated',defs==c['source_definitions'])
 alpha={};maps={};corpus='\n'.join(d['body'] for d in defs.values())
 for name,d in defs.items():
  locals_=list(dict.fromkeys(re.findall(r'(?:\blet\s+|[∀∃]\s*)([A-Za-z_][A-Za-z_0-9]*)',d['body'])))
  mp={k:'audit_'+name+'_'+k for k in locals_};ok('no formal shadowing '+name,not set(d['parameters'])&set(locals_))
  ok('fresh alpha symbols '+name,all(re.search(r'\b'+re.escape(v)+r'\b',corpus) is None for v in mp.values()))
  b=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:mp.get(m[0],m[0]),d['body']);inv={v:k for k,v in mp.items()}
  ok('whole alpha inverse '+name,re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:inv.get(m[0],m[0]),b)==d['body'])
  alpha[name]={'parameters':d['parameters'],'body':b};maps[name]=mp
 ok('complete audit definition maps regenerated',alpha==c['audit_definitions'] and maps==c['audit_local_binder_renamings'])
 endpoints=[]
 for name,count,e in zip(publics,counts,meta['endpoints']):
  d=ds[name];args,premises,result=binders(d['header']);expanded,order=expand(d['header'],alpha)
  example='example '+expanded+' := by\n  simpa only ['+','.join(order)+'] using ('+module+'.'+name+' '+' '.join(args)+')\n'
  ok('whole public source type '+name,e['source_type']==d['header'] and e['name']==name and e['fully_qualified_name']==module+'.'+name)
  ok('all literal binders '+name,args==e['argument_names'] and len(args)==e['argument_count']==count)
  ok('complete expanded endpoint '+name,expanded==e['expanded_type'] and order==e['unfolded_definitions'])
  ok('complete audit example '+name,example==e['complete_audit_example'])
  ok('all nested predicates fully expanded '+name,not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in defs))
  endpoints.append({'endpoint':module+'.'+name,'argument_count':count,'argument_names':args,'complete_public_header':'theorem '+name+'\n'+d['header'],'complete_literal_audit':example})
 opens=re.findall(r'^open (.+)$',source,re.M)
 expected='import '+module+'\n\n'+''.join('open '+n+'\n' for n in opens)+'open '+module+'\nset_option autoImplicit false\n\n'+'\n'.join(e['complete_literal_audit'] for e in endpoints)+'\n'+''.join('#print axioms '+e['endpoint']+'\n' for e in endpoints)
 ok('entire94133 byte audit independently reconstructed',audit==expected)
 ok('four full examples and four axiom commands',len(re.findall(r'^example\b',audit,re.M))==4 and re.findall(r'^#print axioms (\S+)',audit,re.M)==[e['endpoint'] for e in endpoints])
 oldargs,oldprem,oldresult=binders(pd['selected_odd_eight_nine_return']['header']);args,prem,result=binders(ds[publics[3]]['header'])
 ok('all original29 parent premises unchanged',args==oldargs==c['parent_arguments'] and prem==oldprem==c['literal_parent_premises'])
 ok('entire original parent conclusion retained',result=='\n  ('+oldresult.strip()+') ∧\n  (u (i+1)=8 → i+2<selected → OddOneTenCorridor e u E L i selected)' and oldresult==c['literal_parent_conclusion'])
 selected=ds[publics[3]]['body']
 has('whole selected parent application',selected,['selected_odd_eight_nine_return '+' '.join(oldargs),'refine ⟨hParent,?_⟩','intro hEight hNextStrict','hParent.2 hEight hNextStrict'])
 has('same original selected progress transport',selected,['let m := ((i+1)+1)+1','have hAtFrame : OddOneTenFrame e u E L m := hFrame','have hAtBefore : m+1≤selected := hNextLe','hPrefix j (Nat.le_trans (after_three_start i) hj) hStrict','same_mask_paired_first_non_nine e u E L m selected he hu hEL heg heu hU0 hT0 hR0 hAtFrame hAtBefore hSelectedRoom hAtPrefix hExit','have hStopBefore : (m+2*count)+1≤selected := hStop.2.1','returned_distance i m selected count (after_three_strict i) hStopBefore','exact ⟨hProgress,count,hStop,hDrop⟩'])
 rows=[(4,9,9,9,0,1,0),(5,12,4,9,1,0,0),(6,14,9,9,1,1,0),(5,12,4,10,1,0,1),(5,12,5,11,1,1,0),(6,13,6,14,0,0,1),(9,9,9,9,0,1,0)]
 row_text=['('+ ' ∧ '.join(n+'='+str(v) for n,v in zip(['x','t','r','q','eta','theta','phi'],r))+')' for r in rows]
 ok('exact seven correlated rows',compact(defs['OddOneTenRows']['body'])==compact(' ∨ '.join(row_text)))
 strict_rows=[tuple(r[j] for j in [0,1,2,4,5,6]) for r in rows[:3]]
 ok('all three strict departures literal',compact(defs['OddOneTenStrictDepartures']['body'])==compact(' ∨ '.join('('+' ∧ '.join(n+'='+str(v) for n,v in zip(['x','t','r','eta','theta','phi'],r))+')' for r in strict_rows)))
 ok('all three selected departures literal',compact(defs['OddOneTenSelectedDepartures']['body'])==compact(' ∨ '.join(row_text[3:6])))
 outgoing=[(0,0,1),(0,1,0),(0,1,1),(0,1,0),(0,1,0),(0,1,0),(1,0,1)]
 for i,(x,t,r,q,eta,theta,phi) in enumerate(rows):
  equations=[('U emission',t==(x+1)%10+(x+eta)%10),('T emission',r==t%10+(t+theta)%10),('R emission',q==(r+1)%10+(r+phi)%10),('U actual reflected cut',(x+eta)//10==0),('T actual reflected cut',(t+theta)//10==1),('R actual reflected cut',(r+phi)//10==0),('all actual inward bits',all(z in (0,1) for z in [eta,theta,phi])),('three outgoing quotients',((x+1)//10,t//10,(r+1)//10)==outgoing[i]),('derived current E base',x-1==[3,4,5,4,4,5,8][i])]
  for n,v in equations:ok('literal row '+str(i+1)+' '+n,v)
 point_body=defs['OddOneTenPoint']['body'];point_fields=split_top(point_body[point_body.index('OddOneTenRows'):]);ok('point keeps full rows and three actual forward recurrences',len(point_fields)==4 and [compact(x) for x in point_fields[1:]]==[compact(x) for x in ['carry u (p+1)=(u p+1)/10','carry T (p+1)=T p/10','carry R (p+1)=(R p+1)/10']])
 scalar=ds['small_same_mask_rows']['body']
 has('symbolic small-value proof',scalar,['(x+1)%10=x+1','(x+eta)%10=x+eta','t=2*x+1+eta','9≤t ∧ t≤14','by_cases hTNine : t=9','small_t_nine x t eta','one_inner_at_nine theta hTheta','by_cases hRNine : r=9','small_r_nine x t r eta theta','zero_inner_at_nine phi hPhi','Nat.mod_add_div t 10','Nat.mod_add_div (t+theta) 10','rw [hTB.symm] at hSumMod','r+20=2*t+theta','r≤9 := zero_back_upper r phi hRB','r≤8','q=2*r+1+phi','small_linear_covered_rows x t r q eta theta phi'])
 ok('small t9 symbolic constraints',compact(ds['small_t_nine']['header'])==compact('(x t eta : Nat) (hEta : eta≤1) (hT : t=2*x+1+eta) (hNine : t=9) : x=4 ∧ eta=0'))
 ok('small r9 symbolic constraints',compact(ds['small_r_nine']['header'])==compact('(x t r eta theta : Nat) (hEta : eta≤1) (hTheta : theta≤1) (hT : t=2*x+1+eta) (hR : r+20=2*t+theta) (hNine : r=9) : x=6 ∧ t=14 ∧ eta=1 ∧ theta=1'))
 has('linear Q-cover split',ds['small_linear_covered_rows']['body'],['rcases hCover with h9 | h10 | h11 | h14','x=5 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=0','x=5 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=1','x=5 ∧ t=12 ∧ r=5 ∧ eta=1 ∧ theta=1 ∧ phi=0','x=6 ∧ t=13 ∧ r=6 ∧ eta=0 ∧ theta=0 ∧ phi=1'])
 point=ds[publics[0]]['body']
 has('actual low101 back010 point',point,['by_cases hHigh : 7≤u p','OneLowTwoBackOddEightNineReturn.actual_low_one_zero_one_back_zero_one_zero u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hHigh','have hSmall : u p≤6','show carry u L=0 from hU0','show carry T L=0 from hTNG','NormalizationBridge.admissible_next u L hu','NormalizationBridge.admissible_next T L hTAdm','back_equation T L p hTAdm hp','back_equation R L p hRAdm hp','folded_emission_no_overflow u L p hp hu.2.2.2.1 hU0','folded_emission_no_overflow T L p hp hTAdm.2.2.2.1 hTNG','folded_emission_no_overflow R L p hp hRAdm.2.2.2.1 hRNG','L-1-p=L-(p+1)','rw [hIndex,hUL] at hTF','rw [hIndex,hTLow,Nat.add_zero] at hRF','rw [hIndex,hRLow] at hQF'])
 for q in ['u','T','R']:ok('actual bounded inward carry '+q,compact('carry_bounded '+q+' L') in compact(point))
 ok('existing lower7 point public15 is the exact source authority',binders(pd['actual_low_one_zero_one_back_zero_one_zero']['header'])[0]==['u','L','m','hu','hm','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB','hLower'])
 ok('no future lower7 public premise', 'hHigh' not in binders(ds[publics[0]]['header'])[0] and 'hLower' not in binders(ds[publics[0]]['header'])[0])
 incoming=ds[publics[1]]['body'];incoming_fields=split_top(defs['OddOneTenIncoming']['body'])
 ok('complete incoming15 conjunction fields',len(incoming_fields)==15 and compact(incoming_fields[0])=='OddOneTenPointuLp' and compact(incoming_fields[9])=='ep=(up-1)+9*carrye(E-p)' and compact(incoming_fields[10])=='carrye(p+1)=carrye(E-p)')
 has('actual matched E incoming',incoming,['hpL : p<L := Nat.lt_trans hpE (grown_width_lt E L hLE)','actual_low_one_zero_one_back_zero_one_zero_covered u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover','row_value_bounds','one_offset_bounds (u p) hLower hUpper','carry_bounded e E he.2.2.1 (E-(p-1))','carry_bounded e E he.2.2.1 (E-p)','carry_bounded e E he.2.2.1 (E-(p+1))','carry_bounded e E he.2.2.1 (p+1) (Nat.succ_le_of_lt hpE)','growth_identity e E p he heg hp0 hpE','rw [heu p hpL,hPrevious] at hGrowth','one_previous_growth','matched_balance (e p) (u p) (carry e (E-(p-1))) (carry e (E-p)) (carry e (p+1)) (output e p) 1 (u p-1)','matched_incoming e u E L p 1 (u p-1) he hLE heg heu hp0 hpE hPrevious hLow hValue hC1 hC8','⟨hPoint,hLower,hUpper,hOld,hBack,hInner,hNext,hGrowthAt,hBalance, hIncoming.1,hIncoming.2,?_,?_,?_,?_⟩'])
 for v,b in [(4,3),(5,4),(6,5),(9,8)]:
  ok('both E aliases preserved for U'+str(v),compact('(u p='+str(v)+' → OddMatchedCases (e p) (carry e (E-p)) (carry e (p+1)) '+str(b)+')') in compact(defs['OddOneTenIncoming']['body']))
  ok('matched actual carry branch '+str(b),compact('matched_cases (e p) (carry e (E-p)) (carry e (p+1)) '+str(b)+' hBack hAt hIncoming.2') in compact(incoming))
 finite=ds[publics[2]]['body'];fargs,fprem,fresult=binders(ds[publics[2]]['header'])
 ok('finite19 exact public premise list',fargs==['e','u','E','L','b','selected','he','hu','hLE','heg','heu','hU0','hT0','hR0','hFrame','hBefore','hSelectedE','hPrefix','hExit'])
 has('finite premise geometry',fprem,['hFrame : OddOneTenFrame e u E L b','hBefore : b+1≤selected','hSelectedE : selected<E','∀ j, b+1≤j → j<selected →'])
 has('actual finite rank and same selected recursion',finite,['∀ d c, selected-(c+1)=d → OddOneTenFrame e u E L c → c+1≤selected → b+1≤c+1 →','induction d using Nat.strongRecOn with','| ind d ih =>','hpE : c+1<E := Nat.lt_of_le_of_lt hCursor hSelectedE','same_selected_cover Q (b+1) (c+1) selected hFrom hCursor hPrefix hExitAt','physical_one_ten_same_mask_incoming e u E L (c+1) he hu hLE heg heu (Nat.zero_lt_succ c) hpE hPrevious hLow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover','by_cases hNine : u (c+1)=9'])
 has('first nine derives second room',finite,['incoming_nine_eight e u E L (c+1) hCurrent hNine','hFirstQ : Q (c+1)=9 := hFirst.2.2.2.1','nine_before_selected Q (c+1) selected hCursor hFirstQ hExitAt','hSecondLe : c+2≤selected := Nat.succ_le_of_lt hFirstStrict','hSecondE : c+2<E := Nat.lt_of_le_of_lt hSecondLe hSelectedE','have hPredSecond : (c+2)-1=c+1 := predecessor_successor (c+1)'])
 physical_parent_call='OneLowTwoBackOddEightNineReturn.physical_eight_matched_same_mask_nine e u E L (c+2) he hu hLE heg heu (Nat.zero_lt_succ (c+1)) hSecondE hPreviousSecond hLowSecond hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB'
 has('second complete point restores original frame',finite,[physical_parent_call,'hSecondPoint : OddOneZeroOnePoint u L (c+2) := hSecond.1','hSecondQ : Q (c+2)=9 := hSecondPoint.2.2.2.1','incoming_supplies_same_mask_frame e u E L (c+2) hSecond','two_nine_columns_before_selected Q (c+1) selected hCursor hExitNotNine hFirstQ hSecondQ','rank_drops_two selected c d hSize hNextBefore','ih (selected-((c+2)+1)) hDrop (c+2) rfl hNextFrame hNextBefore (advance_start (b+1) c hFrom)'])
 ok('same exact parent physical23 public argument count',len(binders(pd['physical_eight_matched_same_mask_nine']['header'])[0])==23)
 has('whole prior pair and point induction',finite,['refine ⟨count+1,?_⟩','rw [shifted_pair_index c count]','⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNotNine,hFinalIncoming,?_,?_,hFinalPosition⟩','⟨hAt,previous_pair_before_selected c selected hNextBefore, hCurrent,hNine,hSecond,hNextFrame⟩','s<count := Nat.lt_of_succ_lt_succ hs','simpa only [Nat.succ_eq_add_one,shifted_pair_index c s] using hOld','by_cases hFirstIndex : j=c+1','by_cases hSecondIndex : j=c+2','hEarlierPoints j (beyond_two_columns c j hLower hFirstIndex hSecondIndex) hUpper'])
 has('non-nine stop strict and equality arms',finite,['refine ⟨0,?_⟩','⟨hAt,hCursor,hpE,hNine,hCurrent,?_,?_,?_⟩','False.elim ((Nat.not_lt_zero s) hs)','False.elim (empty_initial_interval c j hLower hUpper)','by_cases hEqual : c+1=selected','hExitCurrent : Q (c+1)=10 ∨ Q (c+1)=11 ∨ Q (c+1)=14','selected_departure_rows','hQCurrent : Q (c+1)=9 := hPrefix (c+1) hFrom hStrict','strict_departure_rows','exact hgo (selected-(b+1)) b rfl hFrame hBefore (Nat.le_refl (b+1))'])
 stop=defs['OddOneTenStop']['body'];stop_fields=split_top(stop[stop.index('OddOneTenFrame'):]);pair_fields=split_top(defs['OddOneTenPairRecord']['body'])
 ok('all eight final stop fields retained',len(stop_fields)==8 and compact(stop_fields[1])=='stop≤selected' and compact(stop_fields[2])=='stop<E' and compact(stop_fields[3])=='ustop≠9' and compact(stop_fields[4])=='OddOneTenIncomingeuELstop')
 ok('no unjustified final stop successor room','stop+1<E' not in compact(stop) and 'stop<selected' in compact(stop) and 'stop=selected' in compact(stop))
 ok('all six prior pair fields retained',len(pair_fields)==6 and [compact(x) for x in pair_fields]==[compact(x) for x in ['OddOneTenFrame e u E L b','b+2<selected','OddOneTenIncoming e u E L (b+1)','u (b+1)=9','OddEightIncoming e u E L (b+2)','OddOneTenFrame e u E L (b+2)']])
 progress=defs['OddEightNineProgress']['body'];progress_fields=split_top(progress[progress.index('OddEightFollowing'):])
 ok('exact inherited22-field progress transport',len(progress_fields)==22 and compact(progress_fields[5])=='m+1≤selected' and compact(progress_fields[-1])=='OddOneTenFrameeuELm')
 has('whole parent progress conjunction projection',selected,['⟨_hFollowing,_hKStrict,_hMLe,_hME,_hMStrict,hNextLe,_hNextE,_hRank, _hUK,_hTK,_hRK,_hQK,_hULM,_hTLM,_hRLM,_hUBM,_hTBM,_hRBM, _hEAt,_hLowAt,_hIncoming,hFrame⟩ := hProgressCopy'])
 ok('existing strongRecOn Foundation import availability','Nat.strongRecOn' in text('context/Foundation.lean.txt') and 'Nat.strongRecOn' in previous)
 ok('no additional hidden source import or search tactic',len(re.findall(r'^import ',source,re.M))==1 and not re.search(r'\b(?:omega\?|aesop|exact\?|decide\+kernel|native_decide)\b',source))
 findings=[
 'Independent source/API/mathematics review binds the complete genuine a3a5 packet. No source correction is required.',
 'The only semantic import is the exact 3c0d parent. Its existing208+21 source review is reused; its distinct195+16 original-evidence review is bound without inventing a Root admission.',
 'The four complete public statements have literal15/24/19/29 arguments. All four expanded examples and axiom commands are independently reconstructed byte-for-byte.',
 'Twenty-five private declarations are exact whole copies:15 from the immediate parent and10 primitive helpers from the previously reviewed finite corridor. No whole theorem credit is transferred from the latter.',
 'The new point uses actual low101/back010 at SAME p and the original Q9/10/11/14 cover. Every inward carry is actual and bounded by admissibility.',
 'The high branch applies the existing lower7 point only after deriving7<=U_p by a local case split; no future lower bound is a public premise.',
 'For U_p<=6, the first remainders do not wrap and T=2U+1+eta. The reflected T quotient gives9<=T<=14.',
 'The T9 branch forces U4, inward010, R9 and Q9. The T>=10 branch uses exact quotient/remainder equalities to obtain R+20=2T+theta.',
 'Within the latter branch, R9 forces U6/T14/inward110/Q9. R<=8 makes Q=2R+1+phi; the four existing Q alternatives yield the remaining four rows by linear arithmetic.',
 'Only the seven supplied correlated rows were substituted into actual emissions and quotient equations. No assignment census or orbit-realization claim was used.',
 'The physical24 theorem retains all actual E carry bounds, the exact growth and column balances, and the complete point. Its U4..9 bounds imply offset U-1 in1..8.',
 'The copied matched-incoming theorem is used with predecessor base1 and offset U-1. Both matched E alternatives at bases3,4,5,8 are retained with actual equal reflected and forward carries.',
 'A U9 next point gives Q9 at that SAME cursor, excluding selected equality against the retained Q10/11/14 exit. This derives the next physical room without an extra premise.',
 'The exact parent physical23 theorem gives a second complete all-nine point and matched E1/E10 frame. Both Q9 values derive c+3<=selected and a strictly smaller truncated-natural rank.',
 'Strong recursion uses selected-(c+1), SAME e/u/E/L and SAME selected. The generalized cursor carries the original prefix lower bound; no selected witness is replaced.',
 'Each completed pair stores both complete incoming profiles, the original and restored frames, first U9 and second strictness. The induction also retains every earlier individual complete nine point.',
 'The zero-count stop retains the entire incoming profile. The strict branch gives exactly U4/U5/U6 with Q9; selected equality gives exactly U5/Q10, U5/Q11 or U6/Q14.',
 'The final stop is only asserted <=selected and <E. No stop+1<E or universal future U9 is added; equality at the final cursor is preserved.',
 'The whole selected29 parent hypothesis list and conclusion are unchanged. The new corridor appears only under the existing U_(i+1)=8 and i+2<selected guards.',
 'The selected wrapper extracts the actual restored frame and m+1<=selected from the complete22-field parent progress, transports the original prefix, and proves the returned distance drop internally.',
 'All inherited definitions are authenticated against the complete parent review. Fresh audit-local renamings have exact inverses and avoid formal capture across the four full statements.',
 'Existing Foundation strongRecOn and qualified Nat APIs are used; strict source limits and imports are unchanged. This DATA review does not claim Lean compilation or kernel verification of this new module.',
 'No native proof execution, provider-original acquisition, binary acquisition, source mutation, ref update or final admission is performed.'
 ]
 return {'schema':'p196-independent-odd-one-ten-corridor-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS','reviewer':'verification_route','source_author':'support_witness_lean','packet':pin(praw),'source':pin(source),'audit':pin(audit),'module':module,'full_endpoint_count':4,'argument_counts':counts,'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'full_endpoint_table':endpoints,'complete_literal_audit':audit,'complete_public_source':source,'definitions':defs,'copied_helpers':{'split':{'immediate_parent':15,'previous_finite_primitives':10},'origins':origins,'complete_bodies':bodies},'exact_supplied_rows':rows,'outgoing_low_rows':outgoing,'parent':{'source':pin(parent),'audit':pin(text('context/ParentImportedAudit.lean.txt')),'source_review':pin(inp['parent_source_review']),'original_evidence_review':pin(inp['parent_original_review']),'root_admission_claimed':False,'complete_preserved_premises':oldprem,'complete_preserved_conclusion':oldresult},'previous_finite_helper_source_review':pin(inp['finite_helper_source_review']),'source_correction_required':False,'execution':{'python_data_only':True,'native':0,'provider_original':0,'binary_reads':0,'ref_actions':0},'reproduction_qualification':'Actual Python reproduces exact source/API/audit and declared proof-structure checks. The handwritten mathematical deductions were inspected independently; DATA checks do not claim kernel execution.'}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();raw=Path(a.inputs).read_bytes();r=review(raw);out=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(out);print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(out),'native':0}))
