from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent;p=Path('/workspace/scratch/cap-normal-sixteen-matched-return-positive-next-0001/packet');parentroot=Path('/workspace/scratch/cap-normal-sixteen-upper-nine-matched-return-0001/packet')
s=(p/'source/NormalSixteenMatchedReturnPositiveNext.lean').read_text();a=(p/'audit/NormalSixteenMatchedReturnPositiveNextAudit.lean').read_text();ps=(p/'reference/PARENT_SOURCE.lean.txt').read_text();pa=(p/'reference/PARENT_AUDIT.lean.txt').read_text();obs=[]
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(name,condition):
 obs.append({'name':name,'pass':bool(condition)})
 if not condition:raise AssertionError(name)
def norm(x):return re.sub(r'\s+',' ',x).strip()
def decl(text,name):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(name)+r'\b',text);assert m;start=m.end();return text[start:text.index(':=',start)].strip()
def split(t):
 d=0
 for n,c in enumerate(t):
  if c in '({[':d+=1
  elif c in ')}]':d-=1
  elif c==':' and d==0:return t[:n].strip(),t[n+1:].strip()
 raise ValueError('colon')
def args(h):
 out=[];depth=0;start=0
 for n,c in enumerate(h):
  if c=='(':
   if depth==0:start=n+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:out.extend(h[start:n].split(':',1)[0].split())
 return out
def final_conj(t):
 d=0;at=None
 for n,c in enumerate(t):
  if c in '({[':d+=1
  elif c in ')}]':d-=1
  elif c=='∧' and d==0:at=n
 assert at is not None;return t[:at].strip(),t[at+1:].strip()
def atom(t,i):
 while i<len(t) and t[i].isspace():i+=1
 start=i
 if t[i]=='(':
  d=0
  while i<len(t):
   d+=int(t[i]=='(')-int(t[i]==')');i+=1
   if d==0:return t[start:i],i
  raise ValueError('term')
 m=re.match(r"[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+",t[i:]);assert m;return m.group(),i+len(m.group())
def expand(text,templates):
 for name,definition in templates.items():
  pattern=re.compile(r"(?<![A-Za-z0-9_'.])"+re.escape(name)+r"(?![A-Za-z0-9_'.])");cursor=0;out=[]
  for match in pattern.finditer(text):
   if match.start()<cursor:continue
   index=match.end();sub={}
   for parameter in definition['args']:
    value,index=atom(text,index);sub[parameter]='('+value+')'
   body=re.sub(r'\b[A-Za-z_][A-Za-z0-9_]*\b',lambda m:sub.get(m.group(),m.group()),definition['body']);out.extend([text[cursor:match.start()],'('+body+')']);cursor=index
  out.append(text[cursor:]);text=''.join(out)
 return text
for i,file in [(0,p/'source/NormalSixteenMatchedReturnPositiveNext.lean'),(1,p/'audit/NormalSixteenMatchedReturnPositiveNextAudit.lean')]:
 r=json.loads((root/f'REMOTE_{i}.json').read_text());check('whole remote '+file.name,r['content']==file.read_text() and r['sha']==pin(file.read_text())['git_blob_sha1'])
r=json.loads((root/'REMOTE_2.json').read_text());side=[x for x in p.parent.rglob('SOURCE_READBACK.json') if x.read_text()==r['content']];check('whole current readback',len(side)==1 and r['sha']=='7a01abb069f63aba2771c5b7bb1865e639c835c8')
check('whole parent source exact',ps==(parentroot/'source/NormalSixteenUpperNineMatchedReturn.lean').read_text());check('whole parent audit exact',pa==(parentroot/'audit/NormalSixteenUpperNineMatchedReturnAudit.lean').read_text())
copies=json.loads((p/'EXACT_COPY_BINDINGS.json').read_text())['copies']
for row in copies:
 old=ps[row['parent_character_offset']:row['parent_character_offset']+row['characters']];new=s[row['current_character_offset']:row['current_character_offset']+row['characters']];check('full helper '+row['name'],old==new and pin(old)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
templates=json.loads((p/'LITERAL_EXPANSION_TEMPLATES.json').read_text())['templates'];pt=json.loads((parentroot/'LITERAL_EXPANSION_TEMPLATES.json').read_text())['templates'];check('all inherited literal templates exact',templates==pt)
def definition(text,name):
 start=re.search(r'(?m)^def '+re.escape(name)+r'\b',text).end();start=text.index(':=',start)+2;m=re.search(r'(?m)^(?:private )?(?:def|abbrev|theorem) |^#print|^end ',text[start:]);return text[start:start+m.start()].strip()
for name,file in [('MatchedArrival',parentroot/'source/NormalSixteenUpperNineMatchedReturn.lean'),('MatchedReturn',parentroot/'source/NormalSixteenUpperNineMatchedReturn.lean'),('UpperNineState',parentroot/'reference/UpperNineAncestorRun.lean.txt'),('FutureEntry',parentroot/'reference/UpperNineAncestorRun.lean.txt'),('UpperFourSixRows',parentroot/'reference/UpperFourSixteenExclusion.lean.txt'),('P196.Research.NormalSixteenSixRowsFutureCut.Frame',parentroot/'reference/SixRowsFutureCut.lean.txt')]:check('predicate template '+name,norm(definition(file.read_text(),name.rsplit('.',1)[-1]))==norm(templates[name]['body']))
check('matched literal includes reflected-nine term',templates['Matched']['body']=='A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)')
names=['same_matched_return_next_base_positive','same_upper_matched_arrival_has_positive_next','same_u26_nine_one_nine_upper_matched_return_positive_next']
for name,arity in zip(names,[20,31,51]):
 st=decl(s,name);lt=decl(a,'literal_'+name);check('source arity '+name,len(args(split(st)[0]))==arity);check('literal arity '+name,len(args(split(lt)[0]))==arity)
 if arity!=51:check('independent full literal expansion '+name,norm(expand(st,templates))==norm(lt))
old='same_u26_nine_one_nine_upper_matched_returns';h,conclusion=split(decl(s,names[2]));oldh,oldconclusion=split(decl(ps,old));lh,lc=split(decl(a,'literal_'+names[2]));oldlh,oldlc=split(decl(pa,'literal_'+old));left,right=final_conj(conclusion);lleft,lright=final_conj(lc)
check('complete source51 telescope exact',h==oldh);check('complete literal51 telescope exact',lh==oldlh);check('complete parent source conclusion exact',left=='('+oldconclusion+')');check('complete parent literal conclusion exact',lleft=='('+oldlc+')');check('new actual full literal consequence exact',norm(expand(right,templates))==norm(lright))
check('same selected parent witnesses',"obtain ⟨j,base,after,returned,run,later⟩ := previous.2" in s and 'exact ⟨j,base,after,returned,next,run,later⟩' in s);check('no proof placeholders',re.search(r'\b(?:sorry|admit|axiom)\b',s+'\n'+a) is None)
record={'schema':1,'status':'PASS_ROOT_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED','candidate':'01e90df5f939bd63f4aab330b8e65e08bfadbc7d','readback':'5868ddccd585c2af7448850797c0862ea4219bcf','source':pin(s),'audit':pin(a),'observations':obs,'public_argument_counts':[20,31,51],'complete_parent_source_and_literal_preserved':True,'same_j_base_run':True,'manual_proof_review':['Assuming P-next=base, bounded base2/3/5 forces reflected P-next carry0 and U-next=2base−1 from the same growing emission.','The existing six correlated rows supply incoming cuts. Base2 gives U-next3 and contradicts those cuts; base3 gives U-next5 and forces T-next too large for its incoming cut; base5 gives U-next9 and conflicts with the explicitly conditional Q9 successor support.','Every new row has room from MatchedReturn i+2<V and the retained exact widths; no new room or caller premise is introduced.','Positive nextBase is selected from the same existing MatchedReturn witness; the actual51 wrapper uses the original selected j/base/run and all eight returned guards.'],'parent_state':'0f45 source-only, independently reviewed separately; no current parent native acceptance inferred','open_boundary':'Qj=11/14/15 has next lowQ1; this theorem does not extend the Q9-only future-frame transfer or prove a recurrence/global closure.','author88_suite_reruns':0,'native_executions':0,'native_authority':False,'P196':'UNDECIDED'}
(root/'ROOT_SOURCE_REVIEW.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({'status':record['status'],'independent_observations':len(obs),'source':record['source'],'audit':record['audit']}))
