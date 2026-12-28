from pathlib import Path
import hashlib,json,re,sys

B=Path(__file__).resolve().parent
paths=json.loads((B/'INPUT_PATHS.json').read_text())
texts={k:Path(v).read_text() for k,v in paths.items()}
records=[]
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def check(name,ok,detail=None):
 records.append(dict(name=name,pass_=bool(ok),detail=detail))
 if not ok:raise AssertionError(name)
def norm(s):return re.sub(r'\s+',' ',s).strip()
def decls(s):
 ms=list(re.finditer(r'(?m)^(private )?(theorem|def) (\w+)',s));out={}
 for i,m in enumerate(ms):
  end=ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())
  out[m.group(3)]=s[m.start():end].rstrip()
 return out
def theorem_type(s,n):
 start=s.index('theorem '+n)+len('theorem '+n)
 return s[start:s.index(':=',start)]
def example_type(s,last=False):
 matches=list(re.finditer(r'(?m)^example\s*$',s));start=(matches[-1] if last else matches[0]).end()
 return s[start:s.index(':=',start)]
def binders(h):
 i=0;groups=[]
 while i<len(h):
  if h[i].isspace():i+=1;continue
  if h[i]==':':return groups,h[i+1:].strip()
  assert h[i]=='(',h[i:i+60]
  start=i;depth=1;i+=1
  while depth:
   depth+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[start:i])
 raise ValueError('Header separator absent')
def arg_names(groups):return [n for g in groups for n in g[1:g.index(':')].split()]
def application(s):
 parts=[];start=None;depth=0
 for i,c in enumerate(s+' '):
  if start is None:
   if c.isspace():continue
   start=i
  depth+=(c=='(')-(c==')')
  if c.isspace() and depth==0:parts.append(s[start:i]);start=None
 assert depth==0
 return parts

source=texts['source'];audit=texts['audit'];pt=json.loads(texts['public_types']);co=json.loads(texts['composition']);parts=json.loads(texts['parts'])
parent_review=json.loads(texts['parent_genuine']);supplier_review=json.loads(texts['supplier_genuine'])
check('current source exact requested hash',fp(source)['sha256']=='e5ab94a1da3868fcc629edfb9619b579a71b56ef6cd980d02adf0826789e1e40')
check('current audit exact requested hash',fp(audit)['sha256']=='1a48f6fcb937b0a91d3345b7b2f104ddc0809491a17f18191e043f72122bb811')
for k,descriptor in [('source',pt['source']),('audit',pt['audit'])]:
 for field,value in fp(texts[k]).items():check(k+' public descriptor '+field,descriptor[field]==value)
for key,review,role in [('parent_source',parent_review,'source'),('parent_audit',parent_review,'audit'),('supplier_source',supplier_review,'source'),('supplier_audit',supplier_review,'audit')]:
 for field,value in fp(texts[key]).items():check(key+' prior genuine '+field,review[role][field]==value)
check('parent genuine exact candidate',parent_review['candidate']['commit']=='7c1a23a693efdad11ccfd6cdf89511c6a726f5b9')
check('supplier genuine exact candidate',supplier_review['candidate']['commit']=='15ea64a76d9641bc547817268a071e334e83b16a')
check('parent source review remains source only',parent_review['native_acceptance'] is False and parent_review['new_object'] is None)
check('supplier review retains component-only scope',supplier_review['full_original196_endpoint_compiled'] is False)
name=pt['endpoint'].split('.')[-1];pn=parts['parent_endpoint'].split('.')[-1]
st=theorem_type(source,name);at=example_type(audit);pst=theorem_type(texts['parent_source'],pn);pat=example_type(texts['parent_audit'])
for k,x in [('complete_source_type',st),('full_type',st),('complete_literal_audit_type',at),('full_literal_type',at)]:check('exact metadata '+k,pt[k].strip()==x.strip())
sg,sc=binders(st);ag,ac=binders(at);pg,pc=binders(pst);pag,pac=binders(pat)
names=arg_names(sg)
check('original seventeen arguments',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
check('source parent and literal telescopes exact',sg==ag==pg==pag)
check('fourteen original premise arguments',len(names)-3==14)
for k,n in [('original_binders',17),('original_premises',14),('conclusion_implications',5),('new_public_premises',0)]:check('public count '+k,pt[k]==n)
prefix=co['original_prefix']
for k,t in [('source',st),('audit',at),('parent source',pst),('parent audit',pat)]:check(k+' full original prefix exact',t.startswith(prefix))
check('five outer implication guards retained',prefix.count('→')-''.join(sg).count('→')==5)
check('full parent source conclusion exact',co['entire_parent_source_conclusion']==pst[len(prefix):].rstrip())
check('full parent literal conclusion exact',co['entire_parent_literal_conclusion']==pat[len(prefix):].rstrip())
check('source whole parent conjunction exact',st[len(prefix):].strip()=='(    '+co['entire_parent_source_conclusion']+'    ) ∧\n    '+co['current_guarded_appendix'] or norm(st[len(prefix):])==norm('('+co['entire_parent_source_conclusion']+') ∧ '+co['current_guarded_appendix']))
check('audit whole expanded parent conjunction exact',norm(at[len(prefix):])==norm('('+co['entire_parent_literal_conclusion']+') ∧ '+co['current_guarded_appendix']))
check('old same witness body retained literally',co['parent_same_witness_body'] in co['current_guarded_appendix'])
check('appendix is identical in source and expanded audit',co['current_guarded_appendix'] in st and co['current_guarded_appendix'] in at)
check('four guards exactly',co['guarded_only']==['Q23=1','Q24=9','Q25=9','U26=9'])
check('same four witness names',co['same_witnesses']==['a','p','V','W'])
check('new result has no predicate aliases',not re.search(r'\b(?:RunFrame|Frame|NineteenSupport|NinePlateau|TwentiethMiddleRows)\b',parts['new_result_expanded']))
check('expanded parent literal retained beyond source aliases',len(co['entire_parent_literal_conclusion'])>len(co['entire_parent_source_conclusion']))
ds=decls(source);dp=decls(texts['parent_source'])
check('exact current declaration list',list(ds)==['row_bit','seven_index','actual_growing_data',name])
for n in ['row_bit','seven_index','actual_growing_data']:check('whole exact private copy '+n,ds[n]==dp[n],fp(ds[n]))
proof=ds[name].split(':=',1)[1].removeprefix(' by').strip()
check('full current proof matches frozen composition',proof==co['public_proof'].strip().removeprefix(':= by').strip())
for n,s in co['copied_public_spans'].items():
 check('exact copied public span '+n,s in source and s in texts['parent_source'],fp(s))
check('same witness retained before new guards','refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody, ?_⟩\n  intro hQ23one hQ24nine hQ25nine hU26nine' in proof)
check('parent supplied original arguments','t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine' in proof)
check('whole parent is first conjunction','refine ⟨hPrevious, ?_⟩' in proof)
for fragment in ['have hOld := hBody.1.1','have hA0 := hOld.2.1.1','have hRows23 := hOld.2.2.2','have hRows24 := (hBody.1.2 hQ23one).2.2.2.2.2.2','have h25 := (hBody.2 hQ23one).1','have hV26 := h25.1','have hA24 := h25.2.2.1','have hAl25 := h25.2.2.2.1','have hPl25 := h25.2.2.2.2.1','rw [hP24seven] at hA24','simp only [Nat.reduceSub] at hA24']:
 check('current selected binding '+fragment,fragment in proof)
supplier_name='same_u26_nine_enters_uniform_phase';ss=theorem_type(texts['supplier_source'],supplier_name);ssg,ssc=binders(ss);ssnames=arg_names(ssg)
check('actual supplier has exactly forty-nine arguments',len(ssnames)==49)
call=proof.split('P196.Research.UniformNineEntry.'+supplier_name,1)[1].split('  simpa only',1)[0]
args=application(call)
expected=['(columnSum a V)','(columnSum p W)','(columnSum d L)','V','W','L','hA','hP','hUad','hTad','hRad','hQad','hB','hV26','hWV','hLW','hGrowA','hGrowP','hAP','hPU','hA0','hA24','hAl25','hP25','hPl25','hcU','hcT','hcR','hg','h0','h1','hsmall','hQ20twelve','hQ21ten','hQ22seventeen','hQ23one','hQ24nine','hQ25nine','hOne24.1','hOne24.2.1','hR23','hOne24.2.2','hU25','hT25','hR25','hUh26','hTh26','hRh26','hU26nine']
check('actual application has exact forty-nine ordered arguments',args==expected)
for n,a,e in zip(ssnames,args,expected):check('supplier argument '+n,a==e,{'actual':a})
sag,sac=binders(example_type(texts['supplier_audit'],True))
check('supplier literal audit retains every argument',sag==ssg)
expanded=re.sub(r'\b(?:A|P|U)\b',lambda m:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[m[0]],sac).replace('(27 + 1)','28')
expanded=re.sub(r'(?<!carry )\(columnSum ([apd]) ([VWL])\)(?=\s+\d)',r'columnSum \1 \2',norm(expanded))
check('new result exactly instantiates checked expanded supplier conclusion',norm(expanded)==norm(parts['new_result_expanded']))
check('closing proof expands only the two exact frame definitions and closed index','simpa only [P196.Research.FutureNineSevenTransition.RunFrame,\n    P196.Research.FutureNineFrame.Frame, Nat.reduceAdd] using hEntry' in proof)
check('no new public omega','omega' not in proof)
check('no hidden admission/axiom/evaluation primitive',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b',source))
check('only the two required imports',re.findall(r'(?m)^import (.+)$',source)==[parts['parent_module'],'UniformNineEntry'])
check('full literal audit invokes exact original seventeen arguments',pt['endpoint']+'\n    '+' '.join(names) in audit)
check('current source-only metadata',pt['source_only_uncompiled'] is True and co['full_source_compiled'] is False and co['new_public_premises']==0)
report={'schema':1,'status':'PASS_BOUNDED_NEW_ORIGINAL_ATTACHMENT_SOURCE_DATA','check_count':len(records),'failed':0,'records':records,'inputs':{k:{'local':paths[k],**fp(s)} for k,s in texts.items()},'source':fp(source),'audit':fp(audit),'complete_source_type':st.strip(),'complete_literal_audit_type':at.strip(),'actual_supplier_arguments':[{'formal':n,'actual':a} for n,a in zip(ssnames,args)],'same_witnesses':['a','p','V','W'],'original_binders':17,'original_premises':14,'original_conclusion_implications':5,'historical_suites_rerun':0,'lean_executions':0,'native_acceptance':False,'new_object':None,'candidate_immutable_binding':'PENDING_FINAL_AUTHOR_PACKET'}
out=B/(sys.argv[1] if len(sys.argv)>1 else 'INDEPENDENT_DATA_REPORT.json');assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(records),'failed':0,'report':fp(out.read_bytes())}))
