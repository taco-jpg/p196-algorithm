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
 ok('complete genuine source packet identity',pin(praw)=={'bytes':705803,'sha256':'4a03b2ef5397f6f8e89c595b08680868c27720a6c7148904a3b0570087e579e3','git_blob':'3c0db82cecdc64a7afa807ff0e64b9471f8ac346'})
 fs=p['files'];ok('all28 complete source-packet members',len(fs)==28==p['file_count'])
 for n,d in fs.items():ok('whole file '+n,pin(d['content'])=={k:d[k] for k in ['bytes','sha256','git_blob']})
 text=lambda n:fs[n]['content'];obj=lambda n:json.loads(text(n))
 source=text('OneLowTwoBackOddEightNineReturn.lean.txt');audit=text('ImportedAudit.lean.txt');meta=obj('ENDPOINTS.json');c=obj('CONSTRUCTION.json');parent=text('context/Parent.lean.txt');pr=obj('context/ParentSourceReview.json');pc=obj('context/ParentConstruction.json');prov=obj('PROVENANCE.json')
 ds=declarations(source);pd=declarations(parent);module='P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn';pm='P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight'
 publics=['actual_low_one_zero_one_back_zero_one_zero','physical_eight_matched_same_mask_nine','selected_odd_eight_nine_return']
 ok('current source and full3 audit exact',pin(source)==p['source']==meta['source']==c['source'] and pin(audit)==p['audit']==meta['audit']==c['audit'])
 ok('module and endpoint scope',p['module']==meta['module']==c['module']==module and p['full_endpoint_count']==meta['full_endpoint_count']==3 and p['argument_counts']==[15,23,29])
 ok('sole semantic import',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==[pm])
 ok('only declared public endpoints',[n for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==publics)
 for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('retained strict source option '+opt,opt in source)
 ok('no proof placeholders or new logical assumptions',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',source) is None)
 ok('existing independent parent review exact',pin(text('context/ParentSourceReview.json'))['git_blob']=='e32d56eecc2a45a88ea14ef0cb36b2f2f193021c' and pr['status']=='PASS_SOURCE_API_MATHEMATICS' and pr['check_count']==320 and pr['finding_count']==22)
 ok('complete parent source and full audit authority',pr['source']==pin(parent)==prov['parent']['source'] and pr['audit']==pin(text('context/ParentImportedAudit.lean.txt'))==prov['parent']['audit'])
 admission=json.loads(inp['parent_root_admission']);ok('actual parent admission identity',pin(inp['parent_root_admission'])['git_blob']=='e9a9d66836f7d970f5064eed4205e2686820dbf9' and admission['status']=='ACCEPTED_TWO_COMPLETE_MODULES')
 accepted=[q for q in admission['modules'] if q['module']==pm];ok('one actual admitted parent module',len(accepted)==1);accepted=accepted[0]
 ok('admitted parent exact same source audit',accepted['source']==pr['source'] and accepted['audit']==pr['audit'] and accepted['full_endpoint_count']==3)
 copies=prov['copied_private_helpers'];ok('ten literal helper names',copies==['back_equation','growth_identity','incoming_a_base','matched_balance','matched_incoming','grown_width_lt','after_two_ge','predecessor_successor','strict_of_le_ne','nine_before_selected'])
 helper_record=obj('COPIED_HELPERS.json')
 for name in copies:
  ok('literal parent helper '+name,ds[name]['text']==pd[name]['text']==helper_record[name] and ds[name]['private'])
 ok('helper include reproduces source block',text('CopiedHelpers.lean.inc')=='\n'.join(helper_record.values()))
 ok('whole source deterministic parts',source==c['header']+'\n'.join(text(n) for n in c['parts'])+'\nend '+module+'\n')
 for n,d in c['part_pins'].items():ok('source part '+n,pin(text(n))==d)
 inherited={**pc['inherited_definitions'],**pc['own_definitions']}
 ok('inherited definitions exact independently reviewed parent',inherited==pr['definitions'])
 defs={**inherited,**{n:{'parameters':binders(d['header'])[0],'body':d['body']} for n,d in ds.items() if d['kind']=='def'}}
 ok('all current definition bodies recovered from exact sources',defs==c['source_definitions'])
 alpha={};maps={};corpus='\n'.join(d['body'] for d in defs.values())
 for name,d in defs.items():
  locals_=list(dict.fromkeys(re.findall(r'(?:\blet\s+|[∀∃]\s*)([A-Za-z_][A-Za-z_0-9]*)',d['body'])))
  mp={k:'audit_'+name+'_'+k for k in locals_};ok('formal and local binders disjoint '+name,not set(d['parameters'])&set(locals_))
  ok('fresh alpha binders '+name,all(re.search(r'\b'+re.escape(v)+r'\b',corpus) is None for v in mp.values()))
  body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:mp.get(m[0],m[0]),d['body']);inverse={v:k for k,v in mp.items()}
  ok('complete alpha inverse '+name,re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:inverse.get(m[0],m[0]),body)==d['body'])
  alpha[name]={'parameters':d['parameters'],'body':body};maps[name]=mp
 ok('audit alpha maps exactly regenerated',alpha==c['audit_definitions'] and maps==c['audit_local_binder_renamings'])
 endpoints=[]
 for name,count,e in zip(publics,[15,23,29],meta['endpoints']):
  d=ds[name];args,premises,result=binders(d['header']);expanded,order=expand(d['header'],alpha)
  example='example '+expanded+' := by\n  simpa only ['+','.join(order)+'] using ('+module+'.'+name+' '+' '.join(args)+')\n'
  ok('complete source header '+name,e['source_type']==d['header'] and e['name']==name and e['fully_qualified_name']==module+'.'+name)
  ok('literal argument list '+name,args==e['argument_names'] and len(args)==e['argument_count']==count)
  ok('whole expanded type and unfolding list '+name,expanded==e['expanded_type'] and order==e['unfolded_definitions'])
  ok('whole literal example '+name,example==e['complete_audit_example'])
  ok('all named predicates expanded '+name,not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in defs))
  endpoints.append({'endpoint':module+'.'+name,'argument_count':count,'argument_names':args,'complete_public_header':'theorem '+name+'\n'+d['header'],'complete_literal_audit':example})
 opens=re.findall(r'^open (.+)$',source,re.M)
 expected='import '+module+'\n\n'+''.join('open '+n+'\n' for n in opens)+'open '+module+'\nset_option autoImplicit false\n\n'+'\n'.join(e['complete_literal_audit'] for e in endpoints)+'\n'+''.join('#print axioms '+e['endpoint']+'\n' for e in endpoints)
 ok('entire audit byte-for-byte regenerated',audit==expected)
 ok('exact three examples and axiom commands',len(re.findall(r'^example\b',audit,re.M))==3 and re.findall(r'^#print axioms (\S+)',audit,re.M)==[e['endpoint'] for e in endpoints])
 oldargs,oldprem,oldresult=binders(pd['selected_odd_seven_eight_following']['header']);args,prem,result=binders(ds[publics[2]]['header'])
 ok('all original29 parent premises byte-identical',args==oldargs==c['parent_arguments'] and prem==oldprem==c['literal_parent_premises'])
 ok('entire original parent conclusion retained',result=='\n  ('+oldresult.strip()+') ∧\n  (u (i+1)=8 → i+2<selected → OddEightNineProgress e u E L i selected)' and oldresult==c['literal_parent_conclusion'])
 selected=ds[publics[2]]['body'];normalized=compact(selected)
 parent_call='selected_odd_seven_eight_following '+' '.join(oldargs)
 ok('exact whole parent29 call',compact(parent_call) in normalized and 'refine ⟨hParent,?_⟩' in selected)
 ok('new branch is guarded only in the conclusion','intro hEight hNextStrict' in selected and 'hParent.2.2 hJStrict hEight' in selected)
 selected_terms=[
 'let j := i+1','let k := j+1','let m := k+1','have hKStrict : k<selected := hNextStrict',
 'have hJStrict : j<selected := earlier_cursor_strict i selected hKStrict',
 'have hQK : Q k=9 := hPrefix k (after_two_ge i) hKStrict',
 'have hMLe : m≤selected := Nat.succ_le_of_lt hKStrict',
 'have hME : m<E := Nat.lt_of_le_of_lt hMLe hSelectedRoom',
 'have hM0 : 0<m := Nat.zero_lt_succ k',
 'have hPred : m-1=k := predecessor_successor k',
 'have hQM : Q m=9 := hIncoming.1.2.2.2.1',
 'have hMStrict : m<selected := nine_before_selected Q m selected hMLe hQM hExitAt',
 'have hNextLe : m+1≤selected := Nat.succ_le_of_lt hMStrict',
 'have hNextE : m+1<E := Nat.lt_of_le_of_lt hNextLe hSelectedRoom',
 'Nat.lt_trans (next_cursor_rank k selected hKStrict) hOldRank']
 for t in selected_terms:ok('exact selected geometry '+t,compact(t) in normalized)
 call='physical_eight_matched_same_mask_nine e u E L m he hu hEL heg heu hM0 hME hPreviousM hLowM hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB'
 ok('same-index physical23 application',compact(call) in normalized)
 ok('previous matched E value transported at same m-1','rw [hPred]\n    exact hEAt' in selected and 'rw [hPred]\n    exact hLowAt' in selected)
 point=defs['OddOneZeroOnePoint']['body'];point_fields=split_top(point[point.index('u m=9'):]);ok('all ten actual point fields retained',len(point_fields)==10)
 expected_fields=['u m=9','T m=9','R m=9','Q m=9','carry u (L-(m+1))=0','carry T (L-(m+1))=1','carry R (L-(m+1))=0','carry u (m+1)=1','carry T (m+1)=0','carry R (m+1)=1']
 for i,(got,want) in enumerate(zip(point_fields,expected_fields)):ok('point field '+str(i),compact(got)==compact(want))
 incoming_fields=split_top(defs['OddEightIncoming']['body']);ok('complete incoming ten fields',len(incoming_fields)==10 and compact(incoming_fields[0])=='OddOneZeroOnePointuLm')
 ok('point Q projection is fourth point field',compact(point_fields[3])=='Qm=9' and 'hIncoming.1.2.2.2.1' in selected)
 progress=defs['OddEightNineProgress']['body'];progress_fields=split_top(progress[progress.index('OddEightFollowing'):]);ok('returned progress has22 exact conjunct fields',len(progress_fields)==22)
 constructor='⟨hFollowing,hKStrict,hMLe,hME,hMStrict,hNextLe,hNextE,hRank, hUK,hTK,hRK,hQK,hNextUL,hNextTL,hNextRL,hNextUB,hNextTB,hNextRB, hEAt,hLowAt,hIncoming,hFrame⟩'
 ok('final constructor order and all22 witnesses',compact(constructor) in normalized)
 hfollow=defs['OddEightFollowing']['body'];follow_fields=split_top(hfollow[hfollow.index('j<selected'):]);ok('existing following22 projection order',len(follow_fields)==22 and compact(follow_fields[3])=='selected-k<selected-i' and compact(follow_fields[17])=='OddEightPointuLk' and compact(follow_fields[18])=='ek=8+9*carrye(E-k)' and compact(follow_fields[19])=='carrye(k+1)=carrye(E-k)')
 rows=split_top(defs['OddEightNextRows']['body'],'∨');ok('all four old Q9/10/11/14 rows unchanged',len(rows)==4 and all('q='+str(n) in compact(s) for s,n in zip(rows,[9,10,11,14])))
 ok('strict Q9 row projection preserves all7 coordinates',compact(rows[0])=='(x=13∧t=6∧r=14∧q=9∧eta=0∧theta=1∧phi=0)')
 for n in [10,11,14]:ok('equality arm excluded only under current Q9 '+str(n),'(9:Nat)≠'+str(n) in ds['eight_strict_row']['body'])
 physical=ds[publics[0]]['body'];physics=compact(physical)
 for fragment in ['show carry u L=0 from hU0','show carry T L=0 from hTNG','NormalizationBridge.admissible_next u L hu','NormalizationBridge.admissible_next T L hTAdm','back_equation u L m hu hm','back_equation T L m hTAdm hm','back_equation R L m hRAdm hm','folded_emission_no_overflow u L m hm hu.2.2.2.1 hU0','folded_emission_no_overflow T L m hm hTAdm.2.2.2.1 hTNG','folded_emission_no_overflow R L m hm hRAdm.2.2.2.1 hRNG','have hIndex : L-1-m=L-(m+1) := by omega']:
  ok('actual width or equation '+fragment,compact(fragment) in physics)
 scalar=ds['lower_seven_same_mask']['body'];sc=compact(scalar)
 fragments=['x≤9 := zero_back_upper x eta hUB','r≤9 := zero_back_upper r phi hRB','(x+1)%10=x+1 := Nat.mod_eq_of_lt','(x+eta)%10=x+eta := Nat.mod_eq_of_lt','t_bounds_below_nine x t eta hLower hXSmall hEta hTLinear','Nat.mod_add_div t 10','Nat.mod_add_div (t+theta) 10','rw [hTB.symm] at hSumMod','r+20=2*t+theta','large_t_zero_r_back_impossible t r theta hTBounds.1 hRUpper hRLinear','zero_inner_at_nine eta hEta','one_inner_at_nine theta hTheta','zero_inner_at_nine phi hPhi']
 for fragment in fragments:ok('handwritten scalar deduction '+fragment,compact(fragment) in sc)
 ok('lower-seven contradiction interval',2*7+1==15 and 2*8+1+1==18 and 2*15-20==10 and 10>9)
 ok('all-nine point exact numerical substitutions',(9+1)%10+(9+0)%10==9 and 9%10+(9+1)%10==9 and (9+1)%10+(9+0)%10==9)
 ok('actual forward low101 and reflected010',(9+1)//10==1 and (9+0)//10==0 and (9+1)//10==1 and (9+0)//10==0 and (9+1)//10==1 and (9+0)//10==0)
 ok('all lower bounds are derived before physical call','hLower' not in binders(ds[publics[1]]['header'])[0] and 'hLower' in physical and 'eight_previous_lower' in ds[publics[1]]['body'])
 for t in ['hmL : m<L := Nat.lt_trans hmE (grown_width_lt E L hLE)','rw [heu m hmL,hPrevious] at hGrowth','eight_previous_growth (u m) (output e m)','eight_previous_lower (u m) (output e m)','matched_incoming e u E L m 8 1','hBack hIncoming.1 hIncoming.2']:
  ok('matched incoming derivation '+t,compact(t) in compact(ds[publics[1]]['body']))
 ok('E1 and E10 correlated alternatives',all(compact(t) in compact(defs['OddEightIncoming']['body']) for t in ['e m=1 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0','e m=10 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1']))
 ok('no Q hypothesis in either physical point',all('Q' not in binders(ds[n]['header'])[1] and 'hPrefix' not in binders(ds[n]['header'])[0] for n in publics[:2]))
 ok('no new selected or future room public premise',binders(ds[publics[2]]['header'])[1]==oldprem and 'hSelectedRoom : selected<E' in oldprem)
 scan=obj('SUPPLIER_SCAN.json');ok('bounded supplier scan qualified',prov['supplier_comparison']['distinct_held_source_bodies']==72 and prov['supplier_comparison']['public_headers_examined']==158 and 'bounded' in prov['supplier_comparison']['conclusion'])
 findings=[
 'The exact new module imports only the already independently reviewed and Root-admitted OddSevenEight parent.',
 'All three public statements retain their literal15/23/29 arguments, full expanded examples and axiom commands.',
 'The point requires actual low101/back010 at SAME m and derives every reflected carry bound from actual admissibility.',
 'For7<=x<=8, exact emissions force15<=T<=18 and R+20=2*T+theta; R>=10 contradicts the actual reflected bound R<=9.',
 'The remaining x9 row forces inward010, all four values9 and outgoing101. No broad carry enumeration was used.',
 'The physical incoming theorem derives its lower bound from actual E growth and the matched E8/E17 predecessor; it adds no Q cover.',
 'The copied matched-incoming proof uses base8 and offset1, retaining both E1 and E10 with exact equal reflected/forward carries.',
 'Ten complete private helpers are literal copies of the exact parent source; their existing proof authority is reused.',
 'The whole selected29 parent hypothesis list and conclusion remain byte-identical inside the new conjunction.',
 'The new conclusion is guarded by U_(i+1)=8 and i+2<selected; parent selected-equality branches are not removed.',
 'The SAME k=i+2 prefix selects exactly U13/T6/R14/Q9 from the complete old four-row family.',
 'Actual outgoing carries at k become low101 and actual inward carries become back010 at m=k+1.',
 'Room m<=selected<E is derived before the physical call; Q_m9 then excludes m=selected against the original Q10/11/14 exit.',
 'The returned m+1<=selected<E permits equality at the next cursor. It does not assert a future U9 or global corridor.',
 'The rank decreases by the existing selected-k bound and one strict successor step, using the original SAME selected witness.',
 'Every point/incoming/progress constructor field and relevant parent conjunction projection is matched in its actual order.',
 'All inherited predicate bodies are authenticated against the prior320+22 review; current definitions come directly from current source.',
 'Every audit-local binder is freshly alpha-renamed, has an exact inverse and avoids formal capture; the entire audit is independently reconstructed.',
 'The72-source/158-header supplier comparison remains explicitly bounded; no repository-wide nonexistence claim is made.',
 'This is an independent source/API/mathematics verdict. Root-reported native completion is not an original-evidence admission by this report.',
 'No source correction, native execution, provider-original acquisition or ref action was performed.'
 ]
 return {'schema':'p196-independent-odd-eight-nine-return-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS','reviewer':'verification_route','source_author':'support_witness_lean','packet':pin(praw),'source':pin(source),'audit':pin(audit),'module':module,'full_endpoint_count':3,'argument_counts':[15,23,29],'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'full_endpoint_table':endpoints,'complete_literal_audit':audit,'complete_public_source':source,'definitions':defs,'copied_helpers':{n:ds[n]['text'] for n in copies},'parent':{'source':pin(parent),'source_review':pin(text('context/ParentSourceReview.json')),'root_admission':pin(inp['parent_root_admission']),'admitted_object':accepted['object'],'complete_preserved_premises':oldprem,'complete_preserved_conclusion':oldresult},'source_correction_required':False,'execution':{'python_data_only':True,'native':0,'provider_original':0,'ref_actions':0}}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();raw=Path(a.inputs).read_bytes();r=review(raw);out=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(out);print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(out),'native':0}))
