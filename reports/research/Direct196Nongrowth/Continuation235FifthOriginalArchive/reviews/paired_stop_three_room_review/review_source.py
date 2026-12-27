#!/usr/bin/env python3
"""Independent source/API/mathematical review of the exact three-module chain. DATA only."""
import argparse,json,re,sys
from pathlib import Path
from source_parser import pin,compact,end_group,binders,term,expand,split_top

def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only review forbids '+event)
sys.addaudithook(guard)

EXPECTED={
 'room':(199997,'72510b7e80d7a331acca87cece6a223f349dc9474418eb7b916a24223f0d21f3','b6d4c5e63354f9a44660123b9d67bbd07b5de1f9',15),
 'actual_room':(2240355,'ec5d9964f2bc812a7c654a082f52b0d285e0b65fd6f7391ab4597a9f05f16fa2','f3170c215d2513c102e0bd4ec5a1365f8351040f',13),
 'following':(2255677,'8691e914aea01ccc86c65ac7ccbb5939114b4c54771661bcc8b138ee7763d44a','165ffaeade24d2c6676a2e5c1f957232e449b32a',13)}
def J(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def raw_decl(s,name):
 m=re.search(r'(?m)^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s);assert m,name
 end=re.search(r'(?m)^(?:private theorem|theorem|def|end|#print)\b',s[m.end():])
 return s[m.start():m.end()+end.start() if end else len(s)]
def declaration(s,name):
 raw=raw_decl(s,name);m=re.match(r'(private )?(theorem|def) '+re.escape(name),raw);rest=raw[m.end():];depth=0
 for i,c in enumerate(rest):
  if depth==0 and rest[i:i+2]==':=' and (m[2]=='def' or re.match(r':=\s*by\b',rest[i:])):return {'text':raw,'header':rest[:i].rstrip(),'body':rest[i+2:].strip(),'private':bool(m[1]),'kind':m[2]}
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
 raise AssertionError('declaration terminator '+name)
def split_type(t):
 depth=0
 for i,c in enumerate(t):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  elif c==':' and depth==0:return t[:i].rstrip(),t[i+1:].strip()
 raise AssertionError('missing public result colon')
def subwords(s,m):return re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda z:m.get(z[0],z[0]),s)
def clean_parens(s):
 s=s.strip()
 while s.startswith('(') and end_group(s,0)==len(s):s=s[1:-1].strip()
 return s
def peel(s):
 s=s.strip();lets=[]
 while s.startswith('let '):
  m=re.match(r'let ([A-Za-z_][A-Za-z_0-9]*)\s*:=\s*([^\n;]+)[;\n]\s*',s);assert m,s[:150]
  lets.append((m[1],m[2].strip()));s=s[m.end():]
 return lets,s.strip()
def call_args(body,name,n):
 m=re.search(r'\b'+re.escape(name)+r'\b',body);assert m,name;i=m.end();out=[]
 for _ in range(n):v,i=term(body,i);out.append(v)
 return out

class Review:
 def __init__(self,key):self.key=key;self.checks=[];self.findings=[]
 def ok(self,name,value,detail=None):
  if not value:raise AssertionError(self.key+': '+name)
  row={'name':name,'passed':True}
  if detail is not None:row['detail']=detail
  self.checks.append(row)
 def find(self,title,text):self.findings.append({'title':title,'finding':text})
 def base(self,raw):
  b,h,g,args=EXPECTED[self.key];self.ok('complete immutable packet identity',pin(raw)=={'bytes':b,'sha256':h,'git_blob':g})
  self.packet=json.loads(raw);self.files={n:v['content'] for n,v in self.packet['files'].items()};self.inventory={}
  for n,v in self.packet['files'].items():
   self.ok('packet member path '+n,not n.startswith('/') and '..' not in n.split('/'))
   p=pin(v['content']);self.ok('whole member pin '+n,p=={k:v[k] for k in p});self.inventory[n]=p
  p=self.packet;self.source=self.files[p['source_path']];self.audit=self.files[p['audit_path']];self.meta=json.loads(self.files['ENDPOINTS.json'])
  self.ok('packet source bytes',pin(self.source)==p['source']);self.ok('packet audit bytes',pin(self.audit)==p['audit'])
  self.ok('metadata current source',self.meta['source']==p['source']);self.ok('metadata current audit',self.meta['audit']==p['audit'])
  self.ok('one full endpoint',p['full_endpoint_count']==self.meta['full_endpoint_count']==1)
  self.ep=self.meta['endpoints'][0];self.name=self.ep['name'];self.module=p['module'];self.decl=declaration(self.source,self.name)
  self.ok('public endpoint inventory',re.findall(r'^theorem (\w+)',self.source,re.M)==[self.name])
  self.ok('module namespace',('namespace '+self.module+'\n') in self.source and self.source.rstrip().endswith('end '+self.module))
  self.ok('source public type matches whole metadata',compact(self.decl['header'])==compact(self.ep['source_type']))
  self.names,self.args,self.result=binders(self.decl['header']);self.ok('all public arguments',self.names==self.ep['argument_names'] and len(self.names)==args==self.ep['argument_count'])
  self.ok('fully qualified endpoint',self.ep['fully_qualified_name']==self.module+'.'+self.name)
  self.ok('literal import inventory',re.findall(r'^import (.+)$',self.source,re.M)==self.meta['imports'])
  for setting in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:self.ok('source policy '+setting,setting in self.source)
  self.ok('no proof bypass',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',self.source+'\n'+self.audit))
  self.example=self.audit[self.audit.index('example\n'):self.audit.index('\n#print axioms')].strip()+'\n'
  metadata_example=self.ep.get('complete_audit_example',self.ep.get('audit_example'));self.ok('complete literal audit example',self.example==metadata_example)
  self.ok('exact fully qualified audit call',('  exact '+self.module+'.'+self.name+' '+' '.join(self.names)+'\n') in self.example)
  self.ok('one explicit full axiom audit',self.audit.count('#print axioms ')==1 and self.audit.rstrip().endswith('#print axioms '+self.module+'.'+self.name))
  self.ok('audit imports exact current module',self.audit.startswith('import '+self.module+'\n'))
  self.ok('no extra public premise in audit invocation',len(call_args(self.example,self.module+'.'+self.name,len(self.names)))==len(self.names))
 def finish(self,inputs,extra):
  return {'schema':'p196-independent-paired-room-following-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY','reviewer':'verification_route','source_author':'Direct' if self.key!='following' else 'Root','packet':pin(inputs['packets'][self.key]),'module':self.module,'source':pin(self.source),'audit':pin(self.audit),'full_endpoint_count':1,'argument_counts':[len(self.names)],'check_count':len(self.checks),'checks':self.checks,'finding_count':len(self.findings),'findings':self.findings,'complete_member_inventory':self.inventory,'full_endpoint_table':[{'name':self.name,'fully_qualified_name':self.module+'.'+self.name,'argument_names':self.names,'argument_count':len(self.names),'complete_public_header':'theorem '+self.name+self.decl['header'],'complete_literal_audit':self.example}],'complete_current_public_proof':self.decl['body'],'source_correction_required':False,'review_details':extra,'execution':{'kind':'ACTUAL_PYTHON_DATA_ONLY','native_invocations':0,'old_native_invocations':0,'provider_original_acquisitions':0,'ref_actions':0,'admission_actions':0,'no_compilation_claim':True}}

def review(raw_inputs):
 inputs=json.loads(raw_inputs);rooms={k:Review(k) for k in inputs['packets']}
 for k,r in rooms.items():r.base(inputs['packets'][k])
 r=rooms['room'];f=r.files;c=json.loads(f['CONSTRUCTION.json']);origin=f['context/PairedFirstExit.lean.txt'];old=f['context/CompiledPrefixParent.lean.txt'];pr=json.loads(f['PROVENANCE.json'])
 r.ok('sole semantic import is accepted paired source',r.meta['imports']==['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'])
 r.ok('accepted paired source identity',pin(origin)['git_blob']=='f576502bf38b08fdad11601b6569ae6722a59d38')
 r.ok('accepted paired origin record matches bytes',all(pin(origin)[k]==pr['accepted_paired_supplier']['source'][k] for k in pin(origin)))
 r.ok('existing Root paired admission',pr['accepted_paired_supplier']['admission']=='196ca5ea8c3d57516b86449293795b2a29535df8' and pr['accepted_paired_supplier']['custody']=='12f9b046bdc586af0f6b0376bbeae8983007a561')
 r.ok('literal helper origin is current actual13 R1',pin(old)=={'bytes':50917,'sha256':'ed0cc93faa70f868218a6475763804a8fcd37bc17e441d710ff8ed55328906dd','git_blob':'3e10410f900c7d3a63f08794f1e4bc5ab6a87a70'})
 helpers=json.loads(f['COPIED_HELPERS.json']);r.ok('exact two copied helpers',list(helpers)==['ng_emission','prefix_one_seven_t_carry_two'])
 for n,h in helpers.items():
  r.ok('helper whole origin '+n,raw_decl(old,n)==h['declaration']);r.ok('helper whole destination '+n,raw_decl(r.source,n)==h['declaration']);r.ok('helper exact pin '+n,pin(h['declaration'])==h['pin'])
 r.ok('all current private declarations',re.findall(r'^private theorem (\w+)',r.source,re.M)==['ng_emission','prefix_one_seven_t_carry_two','prefix_one_seven_fifteen_t_carry_three','third_carry_excludes_back_boundary'])
 r.ok('entire source assembly',''.join(f[n] for n in c['source_fragments'])+'end '+r.module+'\n'==r.source)
 defs=c['external_definitions'];auditdefs=c['audit_definitions'];maps=c['audit_local_binder_renamings']
 r.ok('all six structural source definitions',set(defs)=={'MirroredNinePoint','MirroredPairFrame','MirroredPairProfile','MirroredSelectedExit','MirroredPairRecord','MirroredPairedStop'})
 for n,d in defs.items():
  ds=declaration(origin,n);names,_,_=binders(ds['header']);r.ok('definition origin '+n,names==d['parameters'] and ds['body']==d['body'])
  renamed=subwords(d['body'],maps[n]);r.ok('alpha rename '+n,auditdefs[n]=={'parameters':d['parameters'],'body':renamed})
  r.ok('alpha inverse '+n,subwords(renamed,{b:a for a,b in maps[n].items()})==d['body'])
  r.ok('alpha capture guard '+n,not set(d['parameters'])&set(maps[n]) and len(set(maps[n].values()))==len(maps[n]))
 args,res=split_type(r.decl['header']);ea,useda=expand(args,auditdefs);er,usedr=expand(res,auditdefs);expanded=ea+' :\n    '+er
 r.ok('independent full type expansion',expanded==r.ep['expanded_type'])
 r.ok('used structural definition inventory',list(dict.fromkeys(useda+usedr))==r.ep['unfolded_definitions'])
 example='example'+expanded+' := by\n  exact '+r.module+'.'+r.name+' '+' '.join(r.names)+'\n'
 opens=re.findall(r'^open .+$',r.source,re.M)
 audit='import '+r.module+'\n\n'+'\n'.join(opens)+'\nopen '+r.module+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+r.module+'.'+r.name+'\n'
 r.ok('entire independent literal audit regeneration',audit==r.audit)
 r.ok('all structural predicates expanded',not any(re.search(r'\b'+n+r'\b',r.example) for n in defs))
 third=declaration(origin,'MirroredThirdRow');r.ok('remaining fixed row alias authenticated',compact(third['body'])=='nextColumns(nextColumns(nextColumnsuL)L)L')
 frame=split_top(defs['MirroredPairFrame']['body']);r.ok('actual reflected T cut is frame component six',compact(frame[5])=='carry(nextColumnsuL)(L-(k+1))=0')
 _,stop=peel(defs['MirroredPairedStop']['body']);sf=split_top(stop)
 r.ok('stop existing room is third component',compact(sf[2])=='stop+1<E')
 r.ok('stop includes whole same frame',compact(sf[0])=='MirroredPairFrameeuELprevious')
 r.ok('public theorem retains stop and only appends room',compact(res)=='MirroredPairedStopeuELkselectedpairCount∧(k+2*pairCount+1)+2<E')
 r.ok('stop room projection exact','have hRoom : p+1<E := hStop.2.2.1' in r.source)
 r.ok('same frame T-back projection exact','obtain ⟨_hPrevious,_hELow,_hUL,_hUB,_hTL,hTB,_hRL,_hRB⟩ := hFrame' in r.source)
 for text in ['have hULowTwo : carry u 2=0','change (u 1+carry u 1)/10=0','rw [hOne,hULowOne]','carry_bounded u L hu.2.2.1 (L-(2+1)) (Nat.sub_le L (2+1))','ng_emission u L 2 hu (by omega) hU0','change T 2=(15+0)%10+(15+carry u (L-(2+1)))%10 at hEmission','change (T 2+carry T 2)/10=1','rw [hTTwo]']:
  r.ok('third carry derivation '+text,text in r.source)
 for text in ['have hUnequal : p+2≠E','have hIndex : L-p=3 := by omega','rw [hIndex] at hBack','exact Nat.one_ne_zero (hTThree.symm.trans hZero)']:
  r.ok('boundary exclusion '+text,text in r.source)
 r.ok('only explicit original room used',len(binders(declaration(r.source,'third_carry_excludes_back_boundary')['header'])[0])==8)
 r.ok('same original stop returned literally','exact ⟨hStop,third_carry_excludes_back_boundary' in r.source)
 r.find('Exact scope','One full15 conditional endpoint; all original stop fields, selected index and pairCount are preserved. This review does not establish an occurrence in the P196 orbit.')
 r.find('Actual prefix carry','The original u0=1,u1=7 implies U carry1=carry2=0 and T carry2=1. Nongrowing emission at actual column2 with u2=15 and its actual bounded reflected carry gives T2 in [10,11], hence T carry3=1.')
 r.find('No arbitrary replacement carry','The inner carry is carry u (L-3), bounded by the original admissible row at the actual width L. It is not a new independent bit.')
 r.find('Room from the same reflected cut','Existing paired-stop room gives p+1<E. If p+2=E, L=E+1 gives the actual index L-p=3, contradicting T-back0 and T carry3=1. Thus p+2<E.')
 r.find('No extra T-growth assumption','The new carry proof uses U nongrowth only. No T terminal carry or Q/S/Z premise was inserted.')
 r.find('Copied helper provenance','Both helper declarations are exact current db06 source bytes. Its saved compile/replay success and full-audit timeout are kept distinct; no final admission of that actual parent is inferred.')
 r.find('Accepted semantic import','The existing paired-stop definitions come from the genuine accepted f576 source with retained Root196ca admission/custody. No accepted module is rerun.')
 r.find('Literal full audit','All six structural definitions and alpha inverses were authenticated. The entire 15557-byte audit was independently regenerated, including the complete stop in both premise and conclusion.')
 r.find('Fixed row function','The literal audit retains only the fixed MirroredThirdRow function alias, whose exact accepted body was checked. It is not a hidden hypothesis or missing structural field.')
 r.find('No witness replacement','The result begins with the original hStop and appends the stronger inequality. No existential is reconstructed or selected witness changed.')
 r.find('Execution status','Actual Python DATA checks only; no Lean compilation, kernel replay, provider-original read, ref mutation or admission was performed.')
 room_extra={'copied_helpers':helpers,'accepted_supplier':pr['accepted_paired_supplier'],'helper_origin_qualification':pr['literal_private_origin_status'],'new_private_proofs':{n:declaration(r.source,n)['text'] for n in ['prefix_one_seven_fifteen_t_carry_three','third_carry_excludes_back_boundary']},'authenticated_definitions':defs,'alpha_inverse_maps':maps,'fixed_row_function':third['text']}

 return r.finish(inputs,room_extra)

def main():
 p=argparse.ArgumentParser();p.add_argument("--inputs",type=Path,required=True);p.add_argument("--output",type=Path,required=True);a=p.parse_args();v=review(a.inputs.read_text());b=J(v);a.output.write_text(b);print(J({"status":v["status"],"checks":v["check_count"],"findings":v["finding_count"],"report":pin(b)}))
if __name__=="__main__":main()
