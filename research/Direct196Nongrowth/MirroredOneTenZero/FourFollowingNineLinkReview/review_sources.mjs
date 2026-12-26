#!/usr/bin/env python3
"""Independent source/API/audit data review; no Lean, providers, or source edits."""
import argparse,hashlib,json,pathlib,re,sys
PINS={
'FourFollowing.json':(761563,'2ddaada16af724a99bfae3ec068dc35e8f719369c8568949811e9765d78b3333','2b50f8d81790107e1846d93e76d84cc199facee1'),
'NineLink.json':(1227877,'5d71d9dc30c7141598eec2a56fed5eb2ab0f0db61db7241e2a34226956cf8323','abef10e580f55fff874e16b7abe602e9fb6240f6'),
'FirstFourReview.json':(83619,'35eb2455f47adabd386ce560366ad6188fd2546dc40d0bf126baafaffaac1cc0','64336722b0e6087b7911dcbcde39e6bcae46c945'),
'CompleteReview.json':(101558,'0dfdd324473c982c107a950e124269378306a908fc7804da969138d9dfa65b77','b974e2a2dffee68a6305342bba20aba27f9baff0'),
'HistoricalReview.json':(36973,'48c51fe0c416e3b4981fbb0ecab22f7d19c66516df3a4d615c665caab4fa6197','e7925ee4270d17d672ba893732bfbd1f7c6e6d32'),
'CompletePacket.json':(764419,'ea469bb4ac594081157c6192c3e4966ca5d15b9a2e1f4669e9006638a183d546','0cb50233e445ab24c8fc8d574de1ff0d1a49d4c6')}
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(s):return re.sub(r'\s+','',s)
def decls(s):
 ms=list(re.finditer(r'^(?:(private) )?(def|theorem) (\w+)\b',s,re.M));out={}
 for i,m in enumerate(ms):
  end=ms[i+1].start() if i+1<len(ms) else len(s)
  z=re.search(r'^(?:#print|end )',s[m.end():end],re.M)
  if z:end=m.end()+z.start()
  out[m[3]]=dict(kind=m[2],private=bool(m[1]),text=s[m.start():end].rstrip())
 return out
def sig(s):return s.split(':= by',1)[0].rstrip()
def binders(s):
 m=re.match(r'(?:(?:private )?theorem|def)\s+\w+\s*',s);p=m.end() if m else 0;out=[]
 while p<len(s):
  while p<len(s) and s[p].isspace():p+=1
  if p==len(s) or s[p] not in '({[':break
  start=p;stack=[s[p]];p+=1
  while stack:
   c=s[p]
   if c in '({[':stack.append(c)
   elif c in ')}]':assert stack.pop()=={')':'(','}':'{',']':'['}[c]
   p+=1
  names,sep,t=s[start+1:p-1].partition(':');assert sep
  out.extend(dict(name=n,type=t.strip()) for n in names.split())
 while p<len(s) and s[p].isspace():p+=1
 assert s[p]==':',(s[p:p+40],s[:80])
 return out,s[p+1:].strip()
def atom(s,p):
 while p<len(s) and s[p].isspace():p+=1
 if s[p]=='(':
  start=p+1;d=1;p+=1
  while d:
   if s[p]=='(':d+=1
   if s[p]==')':d-=1
   p+=1
  return s[start:p-1],p
 m=re.match(r"[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+",s[p:]);assert m,s[p:p+50]
 return m[0],p+m.end()
def call_args(s,name,n):
 ms=list(re.finditer(r'(?<![\w.])'+re.escape(name)+r'\b',s));assert len(ms)==1,(name,len(ms))
 p=ms[0].end();out=[]
 for _ in range(n):a,p=atom(s,p);out.append(a)
 return out
def expand(s,definitions):
 specs={}
 for n,raw in definitions.items():
  h,b=raw.split(':=',1);bs,_=binders(h);specs[n]=([a['name'] for a in bs],b.strip())
 for _ in range(1000):
  matches=[(m.start(),n,m.end()) for n in specs if (m:=re.search(r'\b'+re.escape(n)+r'\b',s))]
  if not matches:return s
  start,n,p=min(matches);params,b=specs[n];values={}
  for a in params:values[a],p=atom(s,p)
  if params:b=re.sub(r'\b(?:'+'|'.join(params)+r')\b',lambda m:'('+values[m[0]]+')',b)
  s=s[:start]+'('+b+')'+s[p:]
 raise AssertionError('expansion limit')
def row_checks(row,low,back):
 x,t,r,q,eta,theta,phi,ul,tl,rl=row;rs=[]
 for a,y,lo,ba,it,nxt in zip([x,t,r],[t,r,q],low,back,[eta,theta,phi],[ul,tl,rl]):
  rs.extend([(a+lo)//10==nxt,(a+it)//10==ba,(a+lo)%10+(a+it)%10==y])
 return all(rs)
def linear(*terms):
 out={}
 for c,p in terms:
  for k,v in p.items():out[k]=out.get(k,0)+c*v
 return {k:v for k,v in out.items() if v}
class Review:
 def __init__(self,target,root,findings):
  self.target=target;self.checks=[];self.inputs={};self.inventory={};self.findings=findings
  for fn,ex in PINS.items():
   b=(root/fn).read_bytes();p=pin(b);assert tuple(p.values())==ex,fn
   self.inputs[fn]=json.loads(b);self.inventory[fn]=p
  self.p=self.inputs[target+'.json'];self.files=self.p['files'];self.module=self.p['module']
  self.source=self.files[self.module.rsplit('.',1)[1]+'.lean.txt']['content']
  self.audit=self.files['ImportedAudit.lean.txt']['content'];self.ds=decls(self.source)
  self.meta=json.loads(self.files['ENDPOINTS.json']['content'])
  self.c=json.loads(self.files['CONSTRUCTION.json']['content'])
  self.prov=json.loads(self.files['PROVENANCE.json']['content'])
  self.defs=json.loads(self.files['AUDIT_DEFINITIONS.json']['content'])
  self.contexts={}
  for label in ['FourFollowing.json','NineLink.json','CompletePacket.json']:
   for path,it in self.inputs[label]['files'].items():
    if path.endswith('.lean.txt') and 'Audit' not in path:self.contexts[label+':'+path]=it['content']
 def check(self,name,ok,evidence=None):
  self.checks.append(dict(name=name,passed=bool(ok),evidence=evidence))
  assert ok,name
 def has(self,name,needle,text=None):self.check(name,needle in (self.source if text is None else text),needle)
 def call(self,label,text,name,expected):
  actual=call_args(text,name,len(expected));self.check(label,list(map(norm,actual))==list(map(norm,expected)),dict(supplier=name,argument_count=len(actual),arguments=actual))
 def common(self):
  for path,it in self.files.items():
   p=pin(it['content']);self.check('Packet member '+path,all(p[k]==it[k] for k in p),p)
  self.check('Full2 source-only scope',self.p['full_endpoints']==2 and self.p['native_executions']==0)
  self.check('Source metadata',self.meta['source']==pin(self.source),pin(self.source))
  self.check('Audit metadata',self.meta['audit']==pin(self.audit),pin(self.audit))
  self.check('Module metadata',self.meta['module']==self.module==self.c['module'])
  self.check('Fixed options',all(x in self.source for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
  self.check('No admissions or known unsupported tactic names',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|Nat\.strong_induction_on',self.source))
  public={n:d for n,d in self.ds.items() if d['kind']=='theorem' and not d['private']}
  self.check('Exactly two public declarations',list(public)==[d['name'] for d in self.c['declarations']])
  self.check('Source axiom query inventory',re.findall(r'^#print axioms (\S+)',self.source,re.M)==list(public))
  self.check('Audit axiom query inventory',re.findall(r'^#print axioms (\S+)',self.audit,re.M)==[self.module+'.'+n for n in public])
  self.check('Audit current import',re.findall(r'^import (\S+)',self.audit,re.M)==[self.module])
  self.check('Literal source imports',re.findall(r'^import (\S+)',self.source,re.M)==[x['module'] for x in self.meta['imports']])
  for n,raw in self.c['definitions'].items():self.check('New definition literal '+n,raw.rstrip()==self.ds[n]['text'],pin(raw))
  self.copies={}
  for n,raw in self.c['copied_helpers'].items():
   self.check('Whole copied declaration '+n,raw==self.ds[n]['text']+'\n\n',pin(raw))
   origins=[]
   for label,s in self.contexts.items():
    if label.startswith(self.target+'.json:') and ':context/' not in label:continue
    d=decls(s).get(n)
    if d and d['text']+'\n\n'==raw:origins.append(label)
   self.check('Copy has exact supplied origin '+n,bool(origins),origins)
   self.check('Copy recorded pin '+n,self.prov['literal_copies'][n]['declaration']==pin(raw))
   self.copies[n]=dict(pin=pin(raw),contexts=origins)
  parentdefs=json.loads(self.inputs['FourFollowing.json']['files']['context/FirstFour.AUDIT_DEFINITIONS.json']['content'])
  self.def_records={}
  for n,raw in self.defs.items():
   origins=[]
   for label,s in self.contexts.items():
    d=decls(s).get(n)
    if d and d['kind']=='def' and d['text']==raw.rstrip():origins.append(label)
   inherited=parentdefs.get(n)==raw
   self.check('Audit definition authority '+n,bool(origins) or inherited,dict(pin=pin(raw),literal_contexts=origins,reviewed_parent_map=inherited))
   self.def_records[n]=dict(pin=pin(raw),contexts=origins,inherited_parent_map=inherited)
  self.types=[]
  for d,ep,example in zip(self.c['declarations'],self.meta['endpoints'],self.c['type_examples']):
   n=d['name'];full=self.ds[n]['text'];s=sig(full);bs,g=binders(s)
   self.check('Exact public binder count '+n,len(bs)==ep['argument_count'],bs)
   self.check('Public contract renderer '+n,s=='theorem '+n+'\n'+d['arguments']+' :\n'+d['goal'])
   self.check('Public proof renderer '+n,full=='theorem '+n+'\n'+d['arguments']+' :\n'+d['goal']+' := by\n'+d['proof'].rstrip())
   self.check('Qualified endpoint '+n,ep['name']==self.module+'.'+n)
   self.check('Endpoint whole example '+n,ep['type_example']==example)
   expanded=expand(d['arguments']+' :\n'+d['goal'],self.defs)
   actual=sig(example).removeprefix('example').strip()
   self.check('Independent complete audit expansion '+n,norm(expanded)==norm(actual),dict(expanded_contract=pin(expanded),example=pin(example)))
   self.check('Full example in audit '+n,example in self.audit)
   self.call('Audit full endpoint application '+n,example,self.module+'.'+n,[b['name'] for b in bs])
   self.check('Public proof has no broad omega '+n,not re.search(r'\bomega\b',full.split(':= by',1)[1]))
   self.types.append(dict(name=self.module+'.'+n,argument_count=len(bs),literal_public_type=s,expanded_imported_example=example))
  rendered=self.c['audit_header']+'\n'.join(self.c['type_examples'])+'\n'+'\n'.join('#print axioms '+n for n in self.c['endpoints'])+'\n'
  self.check('Whole audit bytes reproduced',rendered==self.audit,pin(rendered))
  self.check('Full endpoint metadata',self.meta['full_endpoints']==2 and len(self.meta['endpoints'])==2)
  for k in ['native_executions','provider_original_acquisitions','ref_actions','scalar_assignment_searches']:self.check('Author scope disclosure '+k,self.prov[k]==0)
 def four(self):
  parent=self.files['context/FirstFour.lean.txt']['content']
  old=decls(parent)['one_ten_zero_paired_first_four_or_exit']['text']
  cur=self.ds['one_ten_zero_paired_first_four_following']['text']
  ob,og=binders(sig(old));nb,ng=binders(sig(cur))
  self.check('Finite input binders exactly retained',ob==nb)
  self.check('Whole parent result retained first',ng.startswith(og+' ∧'))
  self.call('Exact parent full20 application',cur,'ElevenFiveFourMirroredOneTenZeroFirstFour.one_ten_zero_paired_first_four_or_exit',[b['name'] for b in ob])
  self.has('Same n and stop returned','refine ⟨hSelectedCopy,n,hStop,hPosition,?_⟩',cur)
  self.call('Same physical stop full14 application',cur,'physical_one_ten_zero_four_following',['e','u','E','L','p+2*n','he','hu','hEL','heg','heu','hU0','hTTwo','hProfile','hFour'])
  phy=self.ds['physical_one_ten_zero_four_following']['text'];bs,g=binders(sig(phy))
  self.check('Physical exact14 premises',[b['name'] for b in bs]==['e','u','E','L','p','he','hu','hEL','heg','heu','hU0','hTTwo','hProfile','hFour'])
  self.check('Physical whole parent retained',norm(g)==norm('OneTenZeroBoundaryProfile e u E L p ∧ OneTenZeroFourFollowing e u E L p'))
  for label,needle in [('whole successor','hProfile.2.2.2.2.2 hFour'),('actual rows','have hRows := hProfile.2.2.1'),('complete P13','have hP13 := hFourNext.2.2.2.2.2')]:self.has('Projection '+label,needle,phy)
  self.call('Derived q+1 room',phy,'next_room_from_t_zero',['T','E','L','p+1','hEL','hNextE','hTAtNext','hTTwo'])
  self.call('Matched E base3 offset1',phy,'matched_e_step',['e','E','p+1','3','1','he','Nat.zero_lt_succ p','hNextE','heg','by decide','by decide','hPrevious','hELow','hOutput'])
  self.has('All old and new fields returned','exact ⟨hProfile,hFourNext,hNextNextE,hUFour,hTNine,hRNine,hQNine,\n      hUInner,hTInner,hRInner,hUNext,hTNext,hRNext,hE.1,hE.2,hAliases⟩',phy)
  bad=self.ds['physical_three_two_impossible']['text']
  self.check('New physical contradiction private',self.ds['physical_three_two_impossible']['private'] and binders(sig(bad))[1]=='False')
  self.has('Exact zero-plus scalar target','value+beta+1=0+10*low',self.ds['three_two_balance']['text'])
  self.has('Explicit scalar zero substitution','one_ten_zero_incoming_values 0 (e q)',bad)
  self.has('Next actual E growth','growth_identity e E (q+1)',bad)
  self.call('Exact accepted private contradiction reuse',bad,'physical_zero_low_nine_impossible',['u','L','q+1','hu','hNextL','hU0','hUNext','hUInner','hTInner','hLower'])
  profile=self.ds['OneTenZeroFourFollowing']['text']
  self.has('Old E3/12 profile remains','ZeroBackFourNext e u E L p ∧ p+2<E',profile)
  self.has('E1 alias remains','e (p+1)=1 ∧ carry e (E-(p+1))=0',profile)
  self.has('E10 alias remains','e (p+1)=10 ∧ carry e (E-(p+1))=1',profile)
  oldreview=self.inputs['FirstFourReview.json']
  self.check('Prior completed330+20 authority',oldreview['check_count']==330 and oldreview['mathematical_finding_count']==20 and not oldreview['source_correction_required'])
  self.check('Prior exact source authority',oldreview['source']==pin(parent))
  self.check('Prior full audit authority',oldreview['audit']==pin(self.files['context/FirstFour.ImportedAudit.lean.txt']['content']))
  growth=dict(alpha=1,digit=-1,beta=-1,constant=-1)
  column=dict(digit=1,ell=10,value=-1,alpha=-1)
  target=dict(value=1,beta=1,constant=1,ell=-10)
  self.check('Three-two subtraction-free linear certificate',linear((-1,growth),(-1,column))==target,dict(growth=growth,column=column,target=target,combination=[-1,-1]))
  for row in [[2,4,9,9,0,0,0,0,0,1],[4,9,9,9,1,0,0,0,1,1]]:self.check('Declared inherited P13 row '+str(row[:4]),row_checks(row,[0,1,1],[0,0,0]),row)
  self.authorities=dict(FirstFour=self.inventory['FirstFourReview.json'])
 def nine(self,four_report):
  parent=self.files['context/four_following.lean.txt']['content']
  same=self.inputs['FourFollowing.json']['files']['ElevenFiveFourMirroredOneTenZeroFourFollowing.lean.txt']['content']
  self.check('Exact immediate parent source',parent==same)
  self.check('Immediate parent independent verdict',four_report['source']==pin(parent) and not four_report['source_correction_required'])
  old=decls(parent)['one_ten_zero_paired_first_four_following']['text'];cur=self.ds['one_ten_zero_paired_four_next_rows']['text']
  ob,og=binders(sig(old));nb,ng=binders(sig(cur))
  self.check('All finite20 input binders retained',ob==nb)
  self.check('Entire prior finite result retained',ng.startswith(og+' ∧'))
  self.call('Parent full20 application',cur,'ElevenFiveFourMirroredOneTenZeroFourFollowing.one_ten_zero_paired_first_four_following',[b['name'] for b in ob])
  self.has('Same witness and every previous result','refine ⟨hSelectedCopy,n,hStop,hPosition,hFollowing,?_⟩',cur)
  self.has('Old stop margin projected','hStop.2.2.2.2.2.2 hFour',cur)
  self.call('Physical full20 same-stop call',cur,'physical_one_ten_zero_four_next_rows',['e','u','E','L','start','p+2*n','selected','he','hu','hEL','heg','heu','hU0','hT0','hR0','hTTwo','hStopStart','hMargin','hSelectedCopy','hFollowing hFour'])
  phy=self.ds['physical_one_ten_zero_four_next_rows']['text'];bs,g=binders(sig(phy))
  self.check('Physical exact20 premises',[b['name'] for b in bs]==['e','u','E','L','start','p','selected','he','hu','hEL','heg','heu','hU0','hT0','hR0','hTTwo','hStart','hBefore','hSelected','hFollowing'])
  self.check('Same selected certificate retained',norm(g)==norm('MirroredSelectedExit u L start selected ∧ OneTenZeroNextRows e u E L p selected'))
  self.call('Derived p+3 interior room',phy,'next_room_from_t_zero',['T','E','L','p+2','hEL','hCurrentE','hTB','hTTwo'])
  self.call('Historical exact17 call',phy,'ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero',['u','L','p+2','hu','hCurrentL','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB','hLower','hUpper','hCover'])
  self.call('Same matched E base1 offset8',phy,'matched_e_step',['e','E','p+2','1','8','he','Nat.zero_lt_succ (p+1)','hCurrentE','heg','by decide','by decide','hPrevious','hLow','hOutput'])
  self.call('Complete selected-boundary exact29 call',phy,'ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected',['e','u','E','L','p+3','selected','he','hu','hEL','heg','heu','Nat.zero_lt_succ (p+2)','hNextE','hNextPrevious','hNextLow','hU0','hT0','hR0','hUNext','hUAt','hTNext','hTAt','hRNext','hRAt','hTTwo','hNextOrder','hSelected.2.1','hExitCases','hNextPrefix'])
  h=decls(self.files['context/historical.lean.txt']['content'])['physical_low_zero_one_one_back_one_zero_zero']['text']
  c=decls(self.files['context/complete.lean.txt']['content'])['physical_eight_seventeen_zero_one_one_selected']['text']
  self.check('Historical supplier public17',len(binders(sig(h))[0])==17)
  self.check('Complete supplier public29',len(binders(sig(c))[0])==29)
  nextrow=self.ds['OneTenZeroNextRows']['text'];controlled=self.ds['OneTenZeroControlledNine']['text']
  for label,needle in [
   ('equality','(p+2)=selected'),('strict U10','u (p+2)=9 ∨ u (p+2)=10'),
   ('selected U10','u (p+2)=10 ∧ Q (p+2)=10'),
   ('selected U11','u (p+2)=11 ∧ (Q (p+2)=11 ∨ Q (p+2)=14)'),
   ('U9-only activation','u (p+2)=9 → OneTenZeroControlledNine')]:self.has('Next profile retains '+label,needle,nextrow)
  for label,needle in [
   ('non-strict next order','p+3≤selected'),('strict U14','u (p+3)=9 ∨ u (p+3)=14'),
   ('selected equality','(p+3)=selected ∧ u (p+3)=11'),
   ('E8','e (p+2)=8 ∧ carry e (E-(p+2))=0'),
   ('E17','e (p+2)=17 ∧ carry e (E-(p+2))=1')]:self.has('Controlled profile retains '+label,needle,controlled)
  self.has('Complete result returned unabridged','exact ⟨hE.1,hE.2,hEAliases,hNextOrder,hComplete⟩',phy)
  for key,path,count in [('HistoricalReview.json','context/historical.lean.txt',121),('CompleteReview.json','context/complete.lean.txt',440)]:
   r=self.inputs[key];self.check('Existing review count '+key,r['check_count']==count)
   self.check('Actual supplier source authority '+key,r['source']==pin(self.files[path]['content']))
  rows=[[9,9,9,9,1,0,0,0,1,1],[10,1,4,9,1,1,0,1,0,0],[10,1,4,10,1,1,1,1,0,0],[11,2,5,11,0,0,0,1,0,0],[11,2,6,14,0,1,1,1,0,0]]
  for row in rows:
   self.check('Declared historical row '+str(row[:4]),row_checks(row,[0,1,1],[1,0,0]),row)
   u,q=row[0],row[3]
   self.check('Literal strict/equality classification '+str([u,q]),(q==9 and u in [9,10]) or (q in [10,11,14] and ((u==10 and q==10) or (u==11 and q in [11,14]))),dict(u=u,q=q))
  growth=dict(value=1,alpha=1,digit=-1,base=-1,beta=-1);column=dict(digit=1,low=10,x=-1,alpha=-1);value=dict(value=1,base=-1,offset=-1);target=dict(x=1,beta=1,offset=-1,low=-10)
  self.check('Matched incoming linear certificate',linear((-1,growth),(-1,column),(1,value))==target,dict(growth=growth,column=column,value=value,target=target,combination=[-1,-1,1]))
  self.authorities=dict(FourFollowing=pin(json.dumps(four_report,ensure_ascii=False,indent=2)+'\n'),Historical=self.inventory['HistoricalReview.json'],Complete=self.inventory['CompleteReview.json'])
 def finish(self,findings_pin,history_pin):
  return dict(schema='p196-independent-one-ten-zero-source-review-v1',status='PASS_SOURCE_API_MATH_FULL2_NO_NATIVE',reviewer='/root/support_witness_lean',module=self.module,source_packet=self.inventory[self.target+'.json'],source=pin(self.source),audit=pin(self.audit),endpoint_metadata=pin(self.files['ENDPOINTS.json']['content']),full_endpoints=2,literal_imports=re.findall(r'^import (\S+)',self.source,re.M),full_endpoint_table=self.types,copied_helper_authorities=self.copies,audit_definition_authorities=self.def_records,prior_review_authorities=self.authorities,input_inventory=self.inventory,findings_input=findings_pin,reviewer_harness_history=history_pin,check_count=len(self.checks),checks=self.checks,mathematical_finding_count=len(self.findings),findings=self.findings,source_correction_required=False,execution=dict(python_data_review=True,lean_compiler_invocations=0,lean_checker_invocations=0,provider_original_acquisitions=0,reference_actions=0,scalar_assignment_searches=0,supplied_row_substitutions_only=True),native_qualification='No native execution or canonical theorem/object acceptance is claimed. Existing source/API reviews retain their own scope; all compiled dependencies require their separately admitted exact objects.')

def dumps(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True,type=pathlib.Path);ap.add_argument('--findings',required=True,type=pathlib.Path);ap.add_argument('--history',required=True,type=pathlib.Path);ap.add_argument('--output',required=True,type=pathlib.Path);a=ap.parse_args()
 a.output.mkdir(parents=True,exist_ok=True)
 fraw=a.findings.read_bytes();findings=json.loads(fraw);hraw=a.history.read_bytes();history=json.loads(hraw)
 assert history['source_edits']==0 and history['native_processes']==0
 four=Review('FourFollowing',a.inputs,findings['FourFollowing']);four.common();four.four();fr=four.finish(pin(fraw),pin(hraw));fb=dumps(fr);(a.output/'FOUR_FOLLOWING_REVIEW.json').write_bytes(fb)
 nine=Review('NineLink',a.inputs,findings['NineLink']);nine.common();nine.nine(fr);nr=nine.finish(pin(fraw),pin(hraw));nb=dumps(nr);(a.output/'NINE_LINK_REVIEW.json').write_bytes(nb)
 record=dict(schema='p196-one-ten-zero-source-review-reproduction-v1',python=sys.version,checker=pin(pathlib.Path(__file__).read_bytes()),inputs=four.inventory,findings=pin(fraw),harness_history=pin(hraw),reports=dict(FourFollowing=pin(fb),NineLink=pin(nb)),command=['python3','independent_review.py','--inputs','inputs','--findings','FINDINGS.json','--history','HARNESS_HISTORY.json','--output','results'],native_processes=0,provider_original_requests=0,source_edits=0)
 (a.output/'REPRODUCTION.json').write_bytes(dumps(record))
 print(json.dumps(dict(FourFollowing=dict(checks=fr['check_count'],findings=fr['mathematical_finding_count'],report=pin(fb)),NineLink=dict(checks=nr['check_count'],findings=nr['mathematical_finding_count'],report=pin(nb)),native_processes=0)))
if __name__=='__main__':main()
