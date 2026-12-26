#!/usr/bin/env python3
"""Independent data-only source/API review; no Lean or subprocess execution."""
import argparse, hashlib, json, pathlib, re
MODULE = 'P196.Direct196Nongrowth.OneLowTwoBackNineCorridor'
SUPPLIER = 'P196.Direct196Nongrowth.OneLowTwoBackBoundary'
INPUTS = {
 'SOURCE_PACKET.json': (33776,'bc2aad6ee58038aefb151d0bc1bbb2b622aa57fee5b878a3e74feb26ca301f56','06bb832fce0b2963f1646efd7db79668900b1ce3'),
 'SOURCE_PACKET_V2.json': (59555,'e6382d2646bceca33ff776b2d4cf12fca67f83f6b0d8a25a0d6b531bd2f9b96e','3c33360c8fe2e923dfbecc1a038d862724a2085b'),
 'CC808_HELPER_SOURCE.lean.txt': (45566,'b7783e2c844b81d32a47a9e225e57a2dbda95cb8b3e92c7a6264bb9a0239ff7c','5b3fb39c6157860461d4780755f8e8a26abbd4a4'),
 'ACCEPTED_BOUNDARY.lean.txt': (11946,'296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb','139d6701dc53c4101444fd641a96917c2d38aa4b'),
 'BOUNDARY_ADMISSION.json': (18146,'751981c08c4db08059ff0d2361d97e693c662b60463ae54b792fb24bfc1f990e','b85513b3c95b1d0978d493a093aa1cd49dc4a880')}
NAMES = ['nine_step','two_nine_return','first_non_nine_same_selected']
HELPERS = ['incoming_a_base','back_equation','growth_identity','matched_frame_balance','matched_e_step']
ROWS = [[4,9,9,9,0,1,1],[6,14,9,9,1,1,1],[8,17,14,9,0,0,1],
        [8,17,15,10,0,1,0],[8,17,15,11,0,1,1],[8,18,17,14,1,1,0],[9,9,9,9,0,1,1]]
def pin(raw):
 if isinstance(raw,str): raw=raw.encode()
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def compact(s): return re.sub(r'\s+','',s)
def declarations(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)\b',s)); out={}
 for i,m in enumerate(ms):
  stop=ms[i+1].start() if i+1<len(ms) else len(s)
  end=re.search(r'(?m)^end ',s[m.end():stop])
  if end: stop=m.end()+end.start()
  out[m.group(1)]=s[m.start():stop].rstrip()
 return out
def theorem_type(s):
 return s[re.match(r'(?:private )?theorem\s+\w+',s).end():s.index(' := by')].strip()
def atom(s,pos):
 while pos<len(s) and s[pos].isspace(): pos+=1
 if s[pos]=='(':
  depth=0
  for end in range(pos,len(s)):
   depth+=(s[end]=='(')-(s[end]==')')
   if depth==0:return s[pos:end+1],end+1
  raise ValueError('Unbalanced atom')
 m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[pos:])
 if not m:raise ValueError('Expected atom: '+s[pos:pos+60])
 return m.group(),pos+m.end()
def binder_names(s):
 pos=0;out=[]
 while pos<len(s):
  while pos<len(s) and s[pos].isspace():pos+=1
  if pos==len(s) or s[pos]!='(':break
  a,pos=atom(s,pos); names=a[1:-1].split(':',1)[0].strip().split()
  if not names or not all(re.fullmatch(r'[A-Za-z_]\w*',x) for x in names):raise ValueError('Binder')
  out+=names
 if not s[pos:].lstrip().startswith(':'):raise ValueError('Result colon')
 return out
def unparen(s):return s[1:-1] if s.startswith('(') and atom(s,0)[1]==len(s) else s
def frame(args):
 e,u,E,L,i,b=map(unparen,args)
 return (f'({e} (({i})-1)=({b})+9*carry {e} ({E}-(({i})-1)) ∧ carry {e} ({i})=carry {e} ({E}-(({i})-1)) ∧ '
 f'carry {u} ({i})=1 ∧ carry {u} ({L}-({i}))=0 ∧ carry (nextColumns {u} {L}) ({i})=0 ∧ '
 f'carry (nextColumns {u} {L}) ({L}-({i}))=1 ∧ carry (nextColumns (nextColumns {u} {L}) {L}) ({i})=0 ∧ '
 f'carry (nextColumns (nextColumns {u} {L}) {L}) ({L}-({i}))=1)')
def rows(args):
 terms=list(map(unparen,args))
 return '('+' ∨\n      '.join('('+' ∧ '.join(f'{t}={v}' for t,v in zip(terms,row))+')' for row in ROWS)+')'
def expand(s,name,n,render):
 pos=0;out=[];count=0;p=re.compile(r'\b'+name+r'\b')
 while True:
  m=p.search(s,pos)
  if not m:out.append(s[pos:]);break
  out.append(s[pos:m.start()]);end=m.end();args=[]
  for _ in range(n):a,end=atom(s,end);args.append(a)
  out.append(render(args));pos=end;count+=1
 return ''.join(out),count
def applications(s,name,n):
 out=[]
 for m in re.finditer(r'\b'+name+r'\b',s):
  end=m.end();args=[]
  for _ in range(n):a,end=atom(s,end);args.append(a)
  out.append(args)
 return out
def main(input_dir,output):
 root=pathlib.Path(input_dir);checks=[]
 def check(label,condition,evidence=None):
  if not condition:raise ValueError(label)
  r={'id':label,'pass':True}
  if evidence is not None:r['evidence']=evidence
  checks.append(r)
 def same(label,a,b):check(label,a==b,a)
 inputs={}
 for name,expected in INPUTS.items():
  raw=(root/name).read_bytes();p=pin(raw)
  for k,v in zip(['bytes','sha256','git_blob'],expected):same('input/'+name+'/'+k,p[k],v)
  inputs[name]=raw.decode()
 old=json.loads(inputs['SOURCE_PACKET.json']);new=json.loads(inputs['SOURCE_PACKET_V2.json'])
 adm=json.loads(inputs['BOUNDARY_ADMISSION.json']);source=new['files']['OneLowTwoBackNineCorridor.lean']['content']
 old_source=old['files']['OneLowTwoBackNineCorridor.lean']['content'];audit=new['files']['ImportedAudit.lean']['content']
 meta=json.loads(new['files']['ENDPOINTS.json']['content']);accepted=inputs['ACCEPTED_BOUNDARY.lean.txt']
 sd,od,bd,hd=map(declarations,[source,old_source,accepted,inputs['CC808_HELPER_SOURCE.lean.txt']])
 for version,p in [('v1',old),('v2',new)]:
  same(version+'/module',p['module'],MODULE);same(version+'/native_at_freeze',p['native'],0);same(version+'/acceptance_at_freeze',p['acceptance'],0)
  for n,d in p['files'].items():
   for k,v in pin(d['content']).items():same(version+'/file/'+n+'/'+k,v,d[k])
 same('v2/schema',new['schema'],'p196-one-low-two-back-nine-corridor-source-v2')
 same('v2/version',new['source_version'],2);same('v2/original_packet',new['original_source_packet'],INPUTS['SOURCE_PACKET.json'][2])
 same('v2/exact_history',new['files']['history/OneLowTwoBackNineCorridor.v1.lean']['content'],old_source)
 for n in ['ImportedAudit.lean','ENDPOINTS.json']:same('v2/unchanged/'+n,new['files'][n],old['files'][n])
 for k in ['dependency','helper_provenance','construction','public_endpoints']:same('v2/unchanged/'+k,new[k],old[k])
 before='    rcases hRows with h | h | h | h | h | h | h\n    all_goals omega\n  obtain ⟨hT,hR,hQ,hUBack,hTBack,hRBack⟩ := hNineRows'
 after='    rcases hRows with h | h | h | h | h | h | h\n'+'    · omega\n'*6+'    · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,\n        h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩\n  obtain ⟨hT,hR,hQ,hUBack,hTBack,hRBack⟩ := hNineRows'
 recipes=[(before,after),
 ('      refine ⟨i,base,le_refl i,by omega,hBase,hFrame,hNot,?_⟩','      refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNot,?_⟩'),
 ('      · refine ⟨i,base,le_refl i,by omega,hBase,hFrame,hNine,?_⟩','      · refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNine,?_⟩'),
 ('      start 8 (le_refl start) (by omega) (Or.inr rfl) hFrame','      start 8 (Nat.le_refl start) (by omega) (Or.inr rfl) hFrame')]
 t=old_source
 for i,(a,b) in enumerate(recipes):same(f'delta/{i}/forward_count',t.count(a),1);t=t.replace(a,b)
 same('delta/full_forward',t,source);t=source
 for i,(a,b) in reversed(list(enumerate(recipes))):same(f'delta/{i}/inverse_count',t.count(b),1);t=t.replace(b,a)
 same('delta/full_inverse',t,old_source);same('delta/byte_change',len(source.encode())-len(old_source.encode()),162)
 same('delta/qualified_reflexivity',len(re.findall(r'\bNat\.le_refl\b',source)),3)
 same('delta/unqualified_reflexivity',len(re.findall(r'(?<!\.)\ble_refl\b',source)),0)
 same('delta/declared_spans',new['repair']['source_spans'],4)
 same('source/imports',re.findall(r'(?m)^import (\S+)$',source),[SUPPLIER])
 same('source/options',re.findall(r'(?m)^set_option (\S+) (\S+)$',source),[('autoImplicit','false'),('Elab.async','false'),('maxRecDepth','100000'),('maxHeartbeats','4000000')])
 same('source/public_theorems',re.findall(r'(?m)^theorem (\w+)',source),NAMES)
 same('source/decl_order',list(sd),['Frame']+HELPERS+['nine_step','two_nine_return','corridor_exit_aux','first_non_nine_same_selected'])
 same('source/old_decl_order',list(od),list(sd));clean=re.sub(r'/\-.*?\-/','',source,flags=re.S)
 for bad in ['sorry','admit','axiom','unsafe','partial','implemented_by','run_tac','#eval']:check('source/absent/'+bad,not re.search(r'(?<!\w)'+re.escape(bad)+r'(?!\w)',clean))
 same('source/frame_unchanged',sd['Frame'],od['Frame'])
 expected_frame='''def Frame (e u : Nat → Nat) (E L i base : Nat) : Prop :=
 e (i-1)=base+9*carry e (E-(i-1)) ∧ carry e i=carry e (E-(i-1)) ∧
 carry u i=1 ∧ carry u (L-i)=0 ∧ carry (nextColumns u L) i=0 ∧ carry (nextColumns u L) (L-i)=1 ∧
 carry (nextColumns (nextColumns u L) L) i=0 ∧ carry (nextColumns (nextColumns u L) L) (L-i)=1'''
 same('source/frame_eight_fields',compact(sd['Frame']),compact(expected_frame));same('source/frame_conjunctions',sd['Frame'].count('∧'),7)
 same('source/two_nine_whole_unchanged',sd['two_nine_return'],od['two_nine_return']);helper_pins={}
 for n in HELPERS:same('helper/'+n+'/parent',sd[n],hd[n]);same('helper/'+n+'/unchanged',sd[n],od[n]);helper_pins[n]=pin(sd[n])
 same('helper/provenance',new['helper_provenance']['literal_private_helpers'],HELPERS);same('helper/not_imported',new['helper_provenance']['imported'],False)
 same('helper/parent_packet',new['helper_provenance']['source_packet'],'cc80841a2829be4eb350802fc255224cdb07195a')
 same('accepted/status',adm['status'],'ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL6_TYPE_AXIOM');same('accepted/module',adm['module'],SUPPLIER)
 same('accepted/source_pin',pin(accepted),adm['source']);same('accepted/dependency_source',new['dependency']['source'],adm['source'])
 same('accepted/object_descriptor',new['dependency']['object'],adm['object']);same('accepted/admission_pin',new['dependency']['admission'],pin(inputs['BOUNDARY_ADMISSION.json']))
 same('accepted/custody',new['dependency']['custody'],'89380800bf4cc284ca4e47e93011ac3b342ae0c8')
 expected_rows='('+') ∨\n  ('.join(' ∧ '.join(f'{x}={v}' for x,v in zip(['x','y','z','q','eta','theta','phi'],r)) for r in ROWS)+')'
 same('accepted/full7_rows',compact(bd['BoundaryRows'].split(':=',1)[1]),compact(expected_rows))
 for n,a in [('actual_boundary_rows',15),('matched_eight_predecessor_lower',12),('selected_boundary_rows',9)]:same('accepted/'+n+'/arity',len(binder_names(theorem_type(bd[n]))),a)
 same('rows/U9',[r for r in ROWS if r[0]==9],[[9,9,9,9,0,1,1]])
 same('rows/non9_values',sorted(set(r[0] for r in ROWS if r[0]!=9)),[4,6,8])
 same('rows/selected_equality',[r for r in ROWS if r[3] in [10,11,14]],ROWS[3:6])
 same('rows/selected_U8',sorted(set(r[0] for r in ROWS if r[3] in [10,11,14])),[8])
 same('rows/final_projection',compact(re.search(r'· exact ⟨([^⟩]+)⟩',sd['nine_step']).group(1)),'h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2')
 same('API/order',[m['name'] for m in meta],NAMES);same('API/packet_order',new['public_endpoints'],[dict(name=n,arguments=20) for n in NAMES])
 public=[];nf=nr=0
 rendered=('import '+MODULE+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen '+SUPPLIER+'\nopen '+MODULE+
 '\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
 for m in meta:
  n=m['name'];h=theorem_type(sd[n]);names=binder_names(h)
  same('API/'+n+'/v1_exact',h,theorem_type(od[n]));same('API/'+n+'/source_type',h,m['source_type'])
  same('API/'+n+'/names',names,m['argument_names']);same('API/'+n+'/arity',len(names),20);same('API/'+n+'/metadata_arity',m['arguments'],20)
  full,f=expand(h,'Frame',6,frame);full,r=expand(full,'BoundaryRows',7,rows);nf+=f;nr+=r
  same('audit/'+n+'/independent_expansion',compact(full),compact(m['full_type']))
  check('audit/'+n+'/no_Frame',not re.search(r'\bFrame\b',full));check('audit/'+n+'/no_BoundaryRows',not re.search(r'\bBoundaryRows\b',full))
  call=n+' '+' '.join(names);rendered+='example '+m['full_type']+' := by\n  exact '+call+'\n#print axioms '+MODULE+'.'+n+'\n\n'
  public.append(dict(name=n,arguments=len(names),argument_names=names,source_type=h,full_type=m['full_type'],literal_audit_application=call))
 same('audit/Frame_expansions',nf,6);same('audit/BoundaryRows_expansions',nr,1);same('audit/whole_raw_renderer',rendered,audit)
 same('audit/axiom_requests',re.findall(r'(?m)^#print axioms (\S+)$',audit),[MODULE+'.'+n for n in NAMES])
 nb=sd['nine_step'].split(' := by',1)[1];fb=sd['first_non_nine_same_selected'].split(' := by',1)[1]
 same('call/nine/actual_boundary_rows',applications(nb,'actual_boundary_rows',15),[['u','L','i','hu','hiL','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB','hCover']])
 same('call/exit/actual_boundary_rows',applications(fb,'actual_boundary_rows',15),[['u','L','j','hu','(by omega)','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB','(hCover j hStartJ hJSelected)']])
 same('call/exit/matched_lower',applications(fb,'matched_eight_predecessor_lower',12),[['e','u','E','L','j','he','hEL','heg','heu','hJ0','hJRoom','hPreviousEight']])
 same('call/exit/selected_rows',applications(fb,'selected_boundary_rows',9),[['(u j)','(T j)','(R j)','(Q j)','(carry u (L-(j+1)))','(carry T (L-(j+1)))','(carry R (L-(j+1)))','hRows','hExit']])
 same('call/nine/matched_history',applications(nb,'matched_e_step',14),[['e','E','i','base','(9-base)','he','hi0','hi','heg','hC0','hC8','hPrevious','hLow','hNext']])
 anchors={
 'step/actual_U_next':('nine_step','carry u (i+1)=(u i+1)/10 := hOutU'),
 'step/actual_T_next':('nine_step','carry T (i+1)=T i/10 := hOutT'),
 'step/actual_R_next':('nine_step','carry R (i+1)=R i/10 := hOutR'),
 'step/complement_lower':('nine_step','have hC0 : 1≤9-base := by omega'),
 'step/complement_upper':('nine_step','have hC8 : 9-base≤8 := by omega'),
 'step/row_agreement':('nine_step','rw [heu i hiL,hNine]'),
 'step/all_eight_fields':('nine_step','exact ⟨hHistory.1,hHistory.2,hLowU,hUBack,hLowT,hTBack,hLowR,hRBack⟩'),
 'return/explicit_room':('two_nine_return','(hRoom : i+1<E)'),
 'return/first_base8':('two_nine_return','nine_step e u E L i 8 he hu hEL heg heu'),
 'return/intermediate_base1':('two_nine_return','change Frame e u E L (i+1) 1 at hFrame1'),
 'return/second_base1':('two_nine_return','nine_step e u E L (i+1) 1 he hu hEL heg heu'),
 'return/final_base8':('two_nine_return','change Frame e u E L (i+2) 8 at hFrame2'),
 'return/actual_history':('two_nine_return','have hE1 : e i=1+9*carry e (E-i) := hFrame1.1'),
 'induction/generalized_i_base':('corridor_exit_aux','∀ i base, start≤i → i+gap=selected → (base=1 ∨ base=8) →'),
 'induction/finite_gap':('corridor_exit_aux','induction gap with'),
 'induction/base_same_selected':('corridor_exit_aux','have hIsel : i=selected := by omega'),
 'induction/base_contradiction':('corridor_exit_aux','rw [hIsel] at hQ\n        omega'),
 'induction/successor_rank':('corridor_exit_aux','ih (i+1) (9-base) (by omega) (by omega) hNextBase hNextFrame'),
 'induction/base_alternation':('corridor_exit_aux','have hNextBase : 9-base=1 ∨ 9-base=8 := by omega'),
 'induction/current_prefix':('corridor_exit_aux','· simpa only [hki] using hNine'),
 'induction/later_prefix':('corridor_exit_aux','· exact hPrefix k (by omega) hklt'),
 'induction/current_non9':('corridor_exit_aux','⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNine,?_⟩'),
 'exit/selected_room':('first_non_nine_same_selected','(hSelectedRoom : selected<E)'),
 'exit/start_guard':('first_non_nine_same_selected','(hStart0 : 0<start) (hStartSelected : start≤selected)'),
 'exit/equality_cover':('first_non_nine_same_selected','· exact Or.inr (by simpa only [hEq] using hSelected)'),
 'exit/strict_cover':('first_non_nine_same_selected','· exact Or.inl (hBefore j hj (by omega))'),
 'exit/same_selected_gap':('first_non_nine_same_selected','hSelectedRoom start hStart0 hCover hSelected (selected-start)'),
 'exit/same_start_base8':('first_non_nine_same_selected','start 8 (Nat.le_refl start) (by omega) (Or.inr rfl) hFrame'),
 'exit/retained_frame':('first_non_nine_same_selected','have hFrameJ := hF'),
 'exit/actual_ports':('first_non_nine_same_selected','rcases hF with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩'),
 'exit/three_values':('first_non_nine_same_selected','have hValues : u j=4 ∨ u j=6 ∨ u j=8 := by'),
 'exit/base8_only':('first_non_nine_same_selected','have hEightBase : b=8 → u j=8 := by'),
 'exit/equality_U8':('first_non_nine_same_selected','have hSelectedEight : j=selected → u j=8 := by'),
 'exit/full_return':('first_non_nine_same_selected','exact ⟨j,b,hStartJ,hJSelected,hB,hFrameJ,hNot,hPrefix,hValues,\n    hEightBase,hSelectedEight,(fun hj => hBefore j hStartJ hj),hRows⟩')}
 for label,(n,anchor) in anchors.items():same('proof/'+label,sd[n].count(anchor),1)
 check('induction/no_strong_recursion_API','strong_induction' not in source and 'strongRecOn' not in source)
 same('induction/zero',sd['corridor_exit_aux'].count('| zero =>'),1);same('induction/succ',sd['corridor_exit_aux'].count('| succ gap ih =>'),1)
 same('exit/same_witnesses',re.findall(r'∃ ([^,]+),',theorem_type(sd[NAMES[-1]])),['j b'])
 for n in NAMES+['corridor_exit_aux']:same('all_types/'+n+'/unchanged',theorem_type(sd[n]),theorem_type(od[n]))
 hist=new['files']
 def record(n):return json.loads(hist['history/attempt1/'+n]['content'])
 activation,result,receipt,reuse=map(record,['ACTIVATION.json','RESULT.json','evidence/compile.json','evidence/dependency-reuse.json'])
 log=hist['history/attempt1/evidence/compile.log']['content']
 same('failure/status',result['status'],'FAILED');same('failure/native',result['native_processes'],1);same('failure/old_native',result['old_native'],0)
 same('failure/credit',result['acceptance_credit'],0);same('failure/axioms',result['axioms'],None);same('failure/receipt',result['stages'],[receipt])
 same('failure/exit',receipt['exit_code'],1);same('failure/stage',receipt['stage'],'compile');same('failure/stage_status',receipt['status'],'FAIL')
 same('failure/seconds',receipt['seconds'],3.1547770060001312);same('failure/log_pin',pin(log)['sha256'],receipt['log_sha256'])
 same('failure/source',receipt['source_sha256'],pin(old_source)['sha256']);same('failure/audit',receipt['audit_source_sha256'],pin(audit)['sha256'])
 same('failure/activation_blob',result['activation_blob'],pin(hist['history/attempt1/ACTIVATION.json']['content'])['git_blob'])
 same('failure/activation_source',activation['source'],pin(old_source));same('failure/activation_audit',activation['audit'],pin(audit))
 same('failure/boundary_source',activation['boundary']['source'],new['dependency']['source']);same('failure/boundary_object',activation['boundary']['object'],new['dependency']['object'])
 same('failure/reuse_pin',receipt['dependency_reuse_sha256'],pin(hist['history/attempt1/evidence/dependency-reuse.json']['content'])['sha256'])
 same('failure/reuse_old_native',reuse['old_native'],0);same('failure/reuse_members',len(reuse['files']),5)
 same('failure/caps',receipt['limits'],dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200));same('failure/thread',receipt['LEAN_NUM_THREADS'],'1')
 check('failure/warning_error','-DwarningAsError=true' in receipt['command']);check('failure/j1','-j1' in receipt['command'])
 same('failure/source_autoImplicit','set_option autoImplicit false' in old_source,True);same('failure/no_argv_autoImplicit','-DautoImplicit=false' in receipt['command'],False)
 errors=re.findall(r'OneLowTwoBackNineCorridor\.lean:(\d+):(\d+): error: ([^\n]+)',log)
 same('failure/four_errors',errors,[('133','14','omega could not prove the goal:'),('225','21',"unknown identifier 'le_refl'"),('242','23',"unknown identifier 'le_refl'"),('284','15',"unknown identifier 'le_refl'")])
 same('failure/full3',result['full_endpoints'],3);same('failure/repair_native',new['repair']['original_native'],1);same('failure/repair_seconds',new['repair']['original_seconds'],receipt['seconds'])
 findings=[
 ('Scope','The independent review covers the full current V2 source, all three public 20-argument types, expanded audit, literal helper provenance and four observed-error repairs. It does not execute Lean.'),
 ('Accepted supplier','The sole research import is the accepted OneLowTwoBackBoundary source bound by b85513b3. Its exact 15-, 12- and 9-argument APIs are used; no cc808 module import or old proof rebuild occurs.'),
 ('Actual frame','Frame retains SAME e/u rows and E/L widths, predecessor base and matched E carry, and all six actual U/T/R low/back ports. All eight conjuncts are returned after a nine step.'),
 ('Literal helper reuse','All five private declarations, including entire proof bodies, equal the cc808 source. Admissibility bounds and actual reflected/forward carry quotients remain present.'),
 ('Unique U9 row','The accepted seven-row table has exactly one U9 arm: T=R=Q=9 with outgoing reflected carries 0/1/1. The six other arms contradict supplied U9.'),
 ('Observed alias repair','V2 directly projects the six final-row conjunction fields across reducible T/R/Q aliases. It changes no premise, case, public type or audit.'),
 ('Matched history','For base in {1,8}, c=9-base lies in 1..8. Actual E-to-U agreement and U9 supply the reused matched_e_step hypotheses, giving the next base and actual matched E carries.'),
 ('Forward ports','Actual outgoing quotient identities give U-low-next=1 and T/R-low-next=0/0, while the reflected 0/1/1 fields are preserved.'),
 ('Two-column room','two_nine_return explicitly assumes i+1<E, both U9 values and both Q covers. Two steps change base 8 to 1 to 8 and retain the intermediate actual E equality.'),
 ('Finite rank','corridor_exit_aux inducts on a natural gap, universally quantifying i/base with i+gap=selected. SAME selected and start remain fixed throughout.'),
 ('Accurate room','start>0, start<=i, i+gap=selected and explicit selected<E give 0<i<E. L=E+1 supplies i<L. No stronger room is inferred from selected<L.'),
 ('Rank-zero boundary','At gap zero the current column equals the SAME selected column. U9 would force Q9 there, contradicting its original Q10/11/14 certificate.'),
 ('History continuity','At a U9 successor the IH begins at i+1 with base 9-base. The prefix treats k=i by current U9 and all larger k by the unchanged IH prefix.'),
 ('Non9 alternatives','The entire accepted seven-row predicate is returned. U!=9 narrows values to U4/U6/U8 without globally excluding U4/U6.'),
 ('Conditional U8','Only base=8 invokes the accepted lower bound 7<=U; selected equality separately invokes the accepted selected-row theorem. Each implication forces U8 with its actual context.'),
 ('Strict/equality retention','The strict j<selected arm keeps Q9. The equality arm keeps all Q10/11/14 alternatives and correlated carries. No selected witness or row is replaced.'),
 ('Whole audit','Independent substitution expands all six Frame occurrences and the complete seven-row BoundaryRows predicate and reproduces the entire 6,615-byte full3 audit.'),
 ('Failure preservation','The original compile-only exit1, four exact errors, source/audit/log/receipt/dependency bindings and original resource limits remain preserved. Source-local autoImplicit=false differs from the actual argv.'),
 ('Execution qualification','This is a source/API/math verdict. The separate current-original evidence review determines compile/replay/audit validity; this source report alone grants no native acceptance.')]
 report=dict(schema='p196-independent-nine-corridor-source-v2-review-v1',status='PASS_SOURCE_API_MATHEMATICS_AND_OBSERVED_ERROR_DELTA',
 reviewer='/root/verification_route',author='/root',module=MODULE,source_owner='eb858255619becdea31314ffc2a64b1bebcdc62b',
 packet=pin(inputs['SOURCE_PACKET_V2.json']),source=pin(source),audit=pin(audit),endpoints_metadata=pin(new['files']['ENDPOINTS.json']['content']),
 scope=dict(new_modules=1,full_endpoints=3,public_arguments=[20,20,20],reviewer_native=0,reviewer_old_native=0,provider_original_acquisitions=0,ref_mutations=0,acceptance_credit=0),
 inputs={n:pin(r) for n,r in inputs.items()},accepted_supplier=dict(module=SUPPLIER,source=pin(accepted),admission=pin(inputs['BOUNDARY_ADMISSION.json']),object_descriptor_only=new['dependency']['object']),
 helper_declarations=helper_pins,delta_recipes=[dict(before=a,after=b) for a,b in recipes],public_endpoints=public,actual_boundary_rows=ROWS,
 preserved_failure=dict(result=pin(hist['history/attempt1/RESULT.json']['content']),log=pin(log),observed_errors=errors,native=1,old_native=0,seconds=receipt['seconds'],acceptance=0),
 checks_passed=len(checks),checks=checks,findings_count=len(findings),findings=[dict(topic=t,finding=f) for t,f in findings],
 conclusion='No source/API/mathematical blocker in exact V2. Native evidence and final admission are separate.')
 raw=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode();pathlib.Path(output).write_bytes(raw)
 print(json.dumps(dict(status=report['status'],checks=len(checks),findings=len(findings),report=pin(raw))))
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input-dir',required=True);p.add_argument('--output',required=True);a=p.parse_args();main(a.input_dir,a.output)
