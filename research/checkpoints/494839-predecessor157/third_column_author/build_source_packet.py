from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
def pin(s):
 b=s.encode();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(name,v):
 t=json.dumps(v,indent=2,ensure_ascii=False)+'\n';(ROOT/name).write_text(t);return pin(t)
rx=re.compile(r'(?m)^(?:(?:private|protected|noncomputable|unsafe)\s+)*(def|theorem|lemma|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)\b')
def decls(text):
 ms=list(rx.finditer(text));out=[]
 for i,m in enumerate(ms):
  full=text[m.start():ms[i+1].start() if i+1<len(ms) else len(text)]
  stop=re.search(r'(?m)^(?:#print|end |namespace |set_option |/--|/-!)',full)
  full=(full[:stop.start()] if stop else full).rstrip();kind,name=m.groups()
  if kind in ('theorem','lemma'):
   sep=re.search(r'\s:= by(?:\n|$)',full) or re.search(r'\s:=',full);assert sep,name
   n=full.index(':=',sep.start());typ=full[:n];body=full[n+2:];separator=':='
  elif name=='norm':
   n=full.index('\n  |');typ=full[:n];body=full[n+1:];separator='\n'
   assert typ=='def norm : List Nat → Nat → List Nat × Nat'
  elif kind=='structure':
   n=full.index('\n');typ=full[:n];body=full[n+1:];separator='\n'
  else:
   n=full.index(':=');typ=full[:n];body=full[n+2:];separator=':='
  assert typ+separator+body==full
  out.append({'kind':kind,'name':name,'full':full,'type':typ,'separator':separator,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)})
 return out
selected={
 'Spec':['leftRows','leftRow','clock','advance','cut','norm','leftLow','scalarCarry'],
 'ExceptionalPrefix':['partialRaw','partialEdgeB'],
 'PrefixPhysical':['rawWindow_take_partialRaw','edge_partial_prefix'],
 'JointPhysical':['lowCarry','highCarry'],
 'OuterHead':['HeadData','caps_head_data'],
 'PrefixWindowCaps':['caps_window_partial_edge'],
 'ActualPrefixForward':['partial_edge_forward'],
 'Terminal20ThreeFiveFourteenLowCoreSupport':['partial_bounds','take_succ_getD','high_carry_step']}
sources=json.loads((ROOT/'api/ORIGINAL_SOURCES.json').read_text())['sources'];apis=[];orig=[]
for s in sources:
 p=pin(s['text']);assert p['git_blob']==s['expected_git_blob'];short=s['module'].split('.')[-1]
 ns=re.findall(r'(?m)^namespace (.+)',s['text']);assert len(ns)==1
 orig.append({'module':s['module'],'pin':p,'imports':re.findall(r'(?m)^import (\S+)',s['text'])})
 ds={d['name']:d for d in decls(s['text'])}
 for name in selected[short]:apis.append({'module':s['module'],'namespace':ns[0],'qualified_name':ns[0]+'.'+name,'source':p,**ds[name]})
lean=(ROOT/'PersistentThirdColumnSupport.lean.txt').read_text();ds=decls(lean)
assert len(ds)==5 and sum(d['kind']=='theorem' for d in ds)==3
assert not re.search(r'(?m)^axiom\b|\bsorry\b|\badmit\b|native_decide|#eval',lean)
prints=re.findall(r'(?m)^#print axioms (\S+)',lean)
assert prints==['three_projection','projected_inward_le_one','caps_three_extra_prefix']
qualified=['W20ScalarT240.PersistentThirdColumnSupport.'+p for p in prints]
ap=save('CALLED_API.json',{'schema':'P196.third-column-complete-called-api.v1','sources':orig,'declarations':apis,'scope':'Complete retained definitions/APIs; no object intake or execution.'})
dp=save('DECLARATIONS.json',{'schema':'P196.third-column-complete-new-declarations.v1','source':pin(lean),'namespace':'W20ScalarT240.PersistentThirdColumnSupport','declarations':ds,'prints':qualified,'status':'NOT_INVOKED'})
ip=save('IMPORTS_AND_STATUS.json',{'schema':'P196.third-column-source-imports-status.v1','source':pin(lean),'module':'P196.W20ScalarT240.PersistentThirdColumnSupport','imports':re.findall(r'(?m)^import (\S+)',lean),'prints':qualified,'called_api':ap,'declarations':dp,'status':'SOURCE_ONLY_NOT_INVOKED','Lean_invocations':0,'object':None})
cp=save('AUTHOR_SOURCE_CHECK.json',{'schema':'P196.third-column-author-source-check.v1','subject':pin(lean),'full_declarations':len(ds),'theorems':3,'prints':3,'exact_original_sources':len(sources),'full_called_api_records':len(apis),'all_original_source_git_pins_exact':True,'new_decl_no_placeholders':True,'norm_equation_signature_split_exact':True,'called_api':ap,'declarations':dp,'imports':ip,'mathematical_query_invocations':0,'Lean_invocations':0,'qualification':'Static source identities and complete declaration/API capture only; no elaboration, kernel proof or mathematical enumeration.'})
print(json.dumps({'called_api':ap,'declarations':dp,'imports':ip,'author_check':cp,'counts':{'sources':len(sources),'api_records':len(apis),'declarations':len(ds),'prints':3}}))
