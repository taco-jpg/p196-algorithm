#!/usr/bin/env python3
"""Check one newly compiled Sparse object and query its ordered endpoint axioms."""
import ctypes,hashlib,json,os,pathlib,re,resource,signal,subprocess,sys,time
R=pathlib.Path('/workspace/scratch/41adaf5a294f')
D=R/'post_v13_defect_delta';B=D/'local_lean';T=R/'toolchains/lean-4.19.0-linux'
C=pathlib.Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
NS='P196.FoldedDFAMonitor.NativeEncodingCompleteness.'
TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}
STAGE_GUARD=None
TARGETS={
'ChunkedLookup':('LookupRepair',['chunkedLookup_eq_flatMap','flatMap_length_eq_widths','chunkedLookup_getD_mem'],'7d463977b1ece5b471c1f8c25bb6a3980566755e2e8874fc4375fe9d9daaebfe','da75fd0f7a17df198e2c927a276d255853cf1968406a3d2336c1bc83227562e3'),
'InitialClauseTransport':('InitialClauseTransport',['initialChunks_valid','initial_width_sum','initial_flatMap_exact','initialClause_mem','initialClause_entailed'],'83ae7fd62a5341b29494e4db9f994d40f2ecdd20c5d474338bfa4225a5bcb870','6bcdaf3cfe6ba004782b5c8e6985c1526c1e7acbadce503f98ba086782084ca8'),
'SignedRenaming':('RupComposition',['eval_signedClause','eval_signedCNF','unsat_signedCNF','eval_clause_perm','unsat_of_clausewise_perm','unsat_of_mapped_clause_perms'],'c965d28d4760e8e81a94a60f101231be7b506b4f99e8a99e4c2f050eb0f1c377','eab462dfd2377f91427934585727cd5377e7ae59be45efbeac108bd4353582d3'),
'RupSequence':('RupComposition',['rup_sequence_entails','rup_sequence_unsat','local_unsat_of_renamed_formula'],'34c1e46e813d2af74606cc2567d01a3fbc2eeeafeada72c8e1b7c1fd0ec10e19','bed8dba0dcc9ac8db22b0acb6f418ed7fdf7e55c1cde3c043c63e443eb02c5ec'),
'FirstSavedConsequence':('FirstSavedConsequence',['first_literal_binding','first_saved_local_unsat','first_learned_consequence'],'0133cbf955508f9549bf74925fca2de23cb7ff188726943be6c2d348e9bba5ea','982ace4ea1f0d95fd9bfb91a414cd60e376637e6caf15ad9506e562ba45a6739')}
TARGETS.update({
'LiteralRup':('RupComposition',['literal_clause_sat','literal_formula_sat','literal_rup_unsat','first_literal_rup_check','first_literal_unsat'],'986b7bf1065d4b8abbedefe41975615f6e7b2bdd107b31ec6f1b3cb236c407b2','ee3c8e0dae0257fffe3bd34c5a39205052af58cf06aa2ced8529d7439df1a9e4'),
'LiteralClause':('RupComposition',['literalClause_list'],'0b68a1a514432ce7adc5b0092862481980c267a1af6fc96576ebde0da7173d1a','ae43061fd88ca77ca7dbc8e96108010fc21d4873ad3f0ef8ecaa53d2532d7641'),
'SavedRupControl31111':('RupComposition.SavedStep31111',['local_rup_check','local_unsat','renamed_local_formula','saved_local_unsat','saved_clause_entailment'],'bd29b000b074216cff325085bfe117a1f1f72a4d2e2bcb60d0c20b633f2769ed','7c493ab824ed714de0970d52112cdbd74c4272e1f06f02349fc0947d239377fc')
})
TARGETS['FirstPatternReuse']=('RupComposition',['first_pattern_signed_binding','first_pattern_unsat','first_pattern_signed_instance'],'b6e2a50c426c34ccb0db7bb5e16c1bc4eaf80fde41d79255a251ddf05fd6b1f9','9dc7ce333c246cea617056b4e2d85aaa84746585e8b0066cf37928ca317df663')
TARGETS['SavedTraceAccess']=('SavedTraceAccess',['traceChunks_valid','certificate_eq_traceChunks','traceAction_exact','locationChunks_valid','location_width_sum','locationValue_lt','final_learned_clause_empty'],'687b4ed01479d69d3af9905f11353e99826a05acdff103c6b7ffdac1edd03de9','b8587e6fd51bcf0ae88f6de21f4f839198b9c69f28cee7a9e4358d5df9dcd6ed')
TARGETS['SavedTraceAssembly']=('SavedTraceAssembly',['savedClause_initial','savedClause_learned','savedClause_final_empty','savedClause_initial_entailed','hintsPriorAt_sound','compactCore_unsat_of_saved_local_claims'],'29091ac8814fe8e72ad4b14b4f3dbf8a6efae90a9a7b936170f6b056166e8a20','23e14a8227e8cf07272fd377f993961ec0ff55fc344ebfbb04b11faea439f907')
TARGETS['SavedHintOrderCore']=('SavedHintOrder',['checkHintRange_sound','hint_indices_prior_of_range'],'87a1215d725e4762d648c9bf1afd6b40679395d00354078ed9d30965c8362e48','a3333aaf06ab0a534da7dacff1bb49686312ebe4d5a4bb545aed71f10f94d675')
TARGETS['SavedHintOrder.Part000']=('SavedHintOrder',['range000_checked'],'070dfeb1f0f4da4b3f9f23981c39d72d6eb11c924925178416a3bc505d29f7f6','0b36e633e193b9ce9c6cc54d0d479e8a4626f192ae9cdf55b9f8640bb3a68dcc')
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save(p,x):
 p.parent.mkdir(parents=True,exist_ok=True);q=p.with_suffix('.tmp');q.write_text(json.dumps(x,indent=2)+'\n');os.replace(q,p)
def closure(m):
 out={};todo=[m]
 while todo:
  z=todo.pop()
  if z in out:continue
  p=B.joinpath(*z.split('.'));s=p.with_suffix('.lean')
  out[z]={'source':sha(s),'object':sha(p.with_suffix('.olean'))}
  for line in s.read_text().splitlines():
   if line.startswith('import '):todo.extend(x for x in line[7:].split() if x.startswith('P196.'))
 return out
def main():
 name=sys.argv[1];space,eps,sp,op=TARGETS[name];m=NS+name;before=closure(m)
 if before[m]!={'source':sp,'object':op}:raise RuntimeError('target pin')
 if sha(C)!='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9':raise RuntimeError('checker pin')
 h=D/'transport_kernel_verification'/name
 for p in h.glob('attempt_*/receipt.json'):
  z=json.loads(p.read_text())
  if z.get('status')=='PASS'and z.get('before')==before:raise RuntimeError('already successful; no repeat')
 n=max([int(p.name[-4:])for p in h.glob('attempt_*')],default=0)+1
 o=h/f'attempt_{n:04d}';o.mkdir(parents=True,exist_ok=False)
 env=os.environ.copy();env.update(LEAN_PATH=str(B),LEAN_NUM_THREADS='1',PATH=str(T/'bin')+os.pathsep+env['PATH'],LD_LIBRARY_PATH='/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/loader_empty:'+str(T/'lib')+':'+str(T/'lib/lean'))
 names=['Agent104.DFASafety.'+space+'.'+e for e in eps]
 audit=o/'AxiomAudit.lean';audit.write_text('import '+m+'\n'+'\n'.join('#print axioms '+e for e in names)+'\n')
 rec={'schema':'p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.same_object_helper_receipt.v1','module':m,'before':before,'endpoints':names,'status':'RUNNING','steps':[],'checker_sha256':sha(C),'compiler_sha256':sha(T/'bin/lean'),'source_recompile':False,'address_space_limit_bytes':8*1024**3,'timeout_by_stage':dict(TIMEOUTS),'environment':{k:env[k]for k in ['LEAN_PATH','LEAN_NUM_THREADS','LD_LIBRARY_PATH']}}
 parent=os.getpid()
 def limits():
  if ctypes.CDLL(None).prctl(1,signal.SIGKILL,0,0,0)!=0 or os.getppid()!=parent:os._exit(125)
  resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 save(o/'receipt.json',rec)
 commands=[('official_kernel_replay',[str(C),'--verbose',m]),('imported_axiom_audit',[str(T/'bin/lean'),'-j1','-s262144','-DwarningAsError=true',str(audit)])]
 for kind,cmd in commands:
  if not callable(STAGE_GUARD):raise RuntimeError('Missing exact Sparse stage guard')
  STAGE_GUARD(kind)
  log=o/(kind+'.log');start=time.monotonic()
  with log.open('w')as f:
   try:rc=subprocess.run(cmd,cwd=B,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=TIMEOUTS[kind],preexec_fn=limits).returncode
   except subprocess.TimeoutExpired:rc=None
  rec['steps'].append({'stage':kind,'command':cmd,'returncode':rc,'timeout_seconds':TIMEOUTS[kind],'seconds':time.monotonic()-start,'log_sha256':sha(log)});save(o/'receipt.json',rec)
  if rc!=0:
   rec['status']='INCOMPLETE_OR_FAILED';save(o/'receipt.json',rec);print(json.dumps(rec));print(log.read_text());return
 text=(o/'imported_axiom_audit.log').read_text()
 for e in names:
  if "'"+e+"'"not in text:raise RuntimeError('missing endpoint')
 for z in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text,re.S):
  if not {x.strip()for x in z.split(',')if x.strip()}<={'propext','Quot.sound','Classical.choice'}:raise RuntimeError('unexpected axiom')
 if 'sorryAx'in text or 'Lean.ofReduceBool'in text:raise RuntimeError('forbidden axiom')
 rec['after']=closure(m)
 if rec['after']!=before:raise RuntimeError('changed input')
 rec['status']='PASS';save(o/'receipt.json',rec);print(json.dumps(rec));print(text)
if __name__=='__main__':main()
