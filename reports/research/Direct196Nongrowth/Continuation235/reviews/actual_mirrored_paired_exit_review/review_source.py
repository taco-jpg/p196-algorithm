#!/usr/bin/env python3
"""Independent whole-statement composition and observed-proof-delta review. DATA only."""
import argparse,hashlib,json,re,sys
from pathlib import Path
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(d):return {k:d[k] for k in ['bytes','sha256','git_blob']}
def compact(s):return re.sub(r'\s+','',s)
def group_end(s,i):
 pairs={'(':')','[':']','{':'}'};stack=[]
 for j in range(i,len(s)):
  if s[j] in pairs:stack.append(pairs[s[j]])
  elif s[j] in ')]}':
   assert stack and stack.pop()==s[j]
   if not stack:return j+1
 raise AssertionError('unbalanced group')
def declaration(s,name):
 m=re.search(r'^(private )?(theorem|def) '+re.escape(name)+r'\b',s,re.M);assert m,name
 nxt=re.search(r'^(?:private )?(?:theorem|def) |^#print axioms|^end ',s[m.end():],re.M);stop=m.end()+nxt.start() if nxt else len(s);text=s[m.start():stop].rstrip()+'\n';rest=text[m.end()-m.start():];depth=0
 for j in range(len(rest)-1):
  if depth==0 and rest[j:j+2]==':=' and (m[2]=='def' or re.match(r':=\s*by\b',rest[j:])):return {'header':rest[:j].strip(),'body':rest[j+2:].strip(),'text':text,'private':bool(m[1]),'kind':m[2]}
  if rest[j] in '([{':depth+=1
  elif rest[j] in ')]}':depth-=1
 raise AssertionError('declaration terminator '+name)
def binders(h):
 args=[];i=0
 while True:
  while i<len(h) and h[i].isspace():i+=1
  if i>=len(h) or h[i] not in '([{':break
  j=group_end(h,i);args.extend(h[i+1:j-1].split(':',1)[0].strip().split());i=j
 while h[i].isspace():i+=1
 assert h[i]==':';return args,h[:i+1],h[i+1:]
def term(s,i):
 while s[i].isspace():i+=1
 if s[i]=='(':j=group_end(s,i);return s[i:j],j
 m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[i:]);assert m;return m[0],i+len(m[0])
def subst(s,mp):
 return re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda z:mp.get(z[0],z[0]),s)
def semicolons(s):return re.sub(r'(\blet [A-Za-z][A-Za-z0-9_]* :=[^\n;]+)(\n)',r'\1;\2',s)
def review(raw):
 x=json.loads(raw);checks=[]
 def ok(n,v):
  if not v:raise AssertionError(n)
  checks.append({'name':n,'pass':True})
 f=x['files'];body=lambda k:f[k]['content'];js=lambda k:json.loads(body(k))
 for n,d in f.items():ok('whole collected text '+n,pin(d['content'])==core(d) and d['whole_text_actually_read'])
 p=js('current_packet');o=js('original_packet');fs=p['files'];old=o['files'];txt=lambda n:fs[n]['content'];oldtxt=lambda n:old[n]['content'];pj=lambda n:json.loads(txt(n))
 ok('genuine current R1 packet',f['current_packet']['git_blob']=='db06cfe8322911500b65bca18177adb6bc165201' and f['current_packet']['bytes']==992587)
 ok('complete original rejected-source packet',f['original_packet']['git_blob']=='0085bf1ef6a8bd815be6bbc599695454c27653d3' and f['original_packet']['bytes']==982266)
 for label,files in [('current',fs),('original',old)]:
  for n,d in files.items():ok(label+' packet member '+n,pin(d['content'])==core(d))
 module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit';oldmodule='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet';name='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit';oldname='actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_inlet';pairedmodule='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'
 source=txt(p['source_path']);audit=txt(p['audit_path']);v0source=oldtxt(o['source_path']);v0audit=oldtxt(o['audit_path']);meta=pj('ENDPOINTS.json');ometa=json.loads(oldtxt('ENDPOINTS.json'));delta=pj('CONCLUSION_DELTA.json');repair=pj('REPAIR.json');proof=txt('Proof.lean.inc');oldproof=oldtxt('Proof.lean.inc')
 ok('module scope and source/full audit pins',p['module']==o['module']==meta['module']==module and pin(source)==p['source']==meta['source'] and pin(audit)==p['audit']==meta['audit'] and p['full_endpoint_count']==1 and p['endpoint_argument_counts']==[13])
 ok('exact literal imports',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==[oldmodule,pairedmodule])
 sd=declaration(source,name);od=declaration(v0source,name);pd=declaration(body('parent_source'),oldname)
 ok('one public theorem only',re.findall(r'^theorem (\w+)',source,re.M)==[name])
 ok('R1 full public header unchanged',sd['header']==od['header'])
 ok('R1 whole expanded audit unchanged',audit==v0audit and pin(audit)==repair['unchanged_audit'])
 ok('fresh metadata only updates source pin',meta==dict(ometa,source=pin(source)))
 align='  change columnSum e E k=8 at hEValue\n  change carry (columnSum e E) (E-k)=0 at hEB\n  change carry (columnSum e E) (k+1)=0 at hELNext\n'
 ok('one exact three-alias insertion',proof.count(align)==1 and align not in oldproof)
 ok('one exact available API replacement',proof.count('Nat.succ_le_of_lt hStrict')==1 and oldproof.count('Nat.succ_le_iff.mpr hStrict')==1)
 recovered=proof.replace(align,'',1).replace('Nat.succ_le_of_lt hStrict','Nat.succ_le_iff.mpr hStrict',1)
 ok('whole proof forward inverse exact',recovered==oldproof==txt('ORIGINAL_Proof.lean.inc'))
 ok('whole source inverse exact',source.replace(proof,oldproof,1)==v0source and source.count(proof)==1)
 ok('R1 narrow bytes and truthful history',len(source.encode())-len(v0source.encode())==132 and repair['original_packet']==pin(body('original_packet')) and repair['original_source']==pin(v0source) and repair['added_local_type_alignments']==3 and repair['formal_statement_changes']==0)
 ok('only builder destination changes',txt('build_source.py')==oldtxt('build_source.py').replace("D=R/'research_cache/actual_mirrored_paired_exit'","D=R/'research_cache/actual_mirrored_paired_exit_r1'",1))
 for n in ['CarryHelper.lean.inc','CONCLUSION_DELTA.json','PROOF.md']:ok('unchanged R1 supporting source '+n,txt(n)==oldtxt(n))
 basic=body('nat_basic');api='theorem succ_le_of_lt {n m : Nat} (h : n < m) : succ n ≤ m := h';ok('replacement theorem exists in actual runtime source',api in basic)
 ok('source contains no unimplemented theorem or new axiom',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',source) is None)
 for t in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('unchanged strict option '+t,t in source)
 psr=js('parent_source_review');por=js('parent_original_review');ok('genuine parent delimiter review reused',f['parent_source_review']['git_blob']=='aa25184fc52b1994f5ca260d1a4412599584a9ea' and psr['check_count']==96 and psr['finding_count']==11)
 ok('genuine parent original full1 report reused',f['parent_original_review']['git_blob']=='f73c9d237ba4efccf43cb7f3d3ce7e2cba118ed9' and por['check_count']==1073 and por['finding_count']==23)
 ok('same parent source and full13 audit',psr['source']==por['source']==core(f['parent_source'])==delta['old_source'] and psr['audit']==por['audit']==core(f['parent_audit'])==delta['old_audit'])
 args,prem,res=binders(sd['header']);pargs,pprem,pres=binders(pd['header']);simple='→ k<selected ∧ ∃ pairCount, MirroredPairedStop (columnSum e E) u E L k selected pairCount'
 ok('all original13 public binders and premises exact',args==pargs==delta['argument_names']==['t','d','L','hd','hL','hp','hcU','hcT','hcR','hcQ','hcS','hcZ','hpal'] and prem==pprem)
 ok('only final selected guarantee strengthened',pd['header'].count('→ k<selected')==1 and sd['header'].count(simple)==1 and sd['header'].replace(simple,'→ k<selected')==pd['header'])
 ep=meta['endpoints'][0];ok('full endpoint metadata corresponds to source',ep['source_type']==sd['header'] and ep['argument_names']==args and ep['argument_count']==13 and ep['fully_qualified_name']==module+'.'+name)
 ok('same actual196 prefix and six carry clocks',all(t in prem for t in ['[1,7,15,11,6,14]','Canonical (orbit 196 t) d L','Palindrome (orbit 196 (t+7))','hcU','hcT','hcR','hcQ','hcS','hcZ']))
 supplied=x['existing_supplier']['record'];paired=body('paired_source');sp=core(f['paired_source']);ok('literal accepted paired supplier source',sp==core(supplied['source'])==delta['paired_supplier']['whole_source'] and sp['git_blob']=='f576502bf38b08fdad11601b6569ae6722a59d38')
 ok('paired supplier acceptance record explicitly retained',supplied['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT' and supplied['acceptance_blob']=='196ca5ea8c3d57516b86449293795b2a29535df8' and x['existing_supplier']['packet']['git_blob']=='5e2b1bb0963eec89d4a8a5b396454dee6b6d0bc7')
 supplier_decl=declaration(paired,'mirrored_paired_first_non_nine');sargs,_,_=binders(supplier_decl['header']);saved=[e for e in supplied['endpoints'] if e['endpoint'].endswith('.mirrored_paired_first_non_nine')]
 ok('accepted supplier full20 API exact',len(sargs)==20 and len(saved)==1 and compact(saved[0]['public_header'])==compact(supplier_decl['header']))
 call_at=proof.index('mirrored_paired_first_non_nine')+len('mirrored_paired_first_non_nine');call=[]
 for _ in sargs:t,call_at=term(proof,call_at);call.append(t)
 want=['(columnSum e E)','u','E','L','k','k','selected','heAdm','hu','hLE','heg','heu','hcU','hcT','hcR','hTTwo','hPairFrame','(Nat.le_succ k)','(Nat.succ_le_of_lt hStrict)','hSelected']
 ok('all20 actual supplier arguments exact',call==want)
 ok('whole13 parent application exact',compact(oldmodule.split('.')[-1]+'.'+oldname+' '+' '.join(args)) in compact(proof))
 ok('original witness tuple is retained',all(t in compact(proof) for t in [compact('refine ⟨hparent.1,?_⟩'),compact('refine ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles, hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond,?_⟩'),compact('refine ⟨hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame, n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored,?_⟩')]))
 ok('same selected witness retained',all(t in proof for t in ['intro selected hSelectedExit','hOldSelected selected hSelectedExit','have hSelected : MirroredSelectedExit u L k selected := hSelectedExit','exact ⟨hStrict,hPairExit.2⟩']))
 for t in ['let i := ((x+2)+n)','let j := (i+1)+1','let m := j+1','let k := m+1']:
  ok('actual cursor definition '+t,t in proof)
 ok('canonical E and U admissibility derived from retained histories',compact('NormalizationBridge.canonical_admissible (orbit 196 t) d L hd') in compact(proof) and compact('NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he') in compact(proof))
 ok('all eight frame witnesses retain actual carry ports',compact('⟨hMatched,hCarry,hUL,hUB,hTL,hTB,hRL,hRB⟩') in compact(proof))
 ok('matched E8 and reflected0 align definitionally before rewriting',proof.index(align)<proof.index('have hMatched') and 'hELNext.trans hEB.symm' in proof)
 helper=declaration(body('helper_source'),'ng_emission')['text'].strip();got=declaration(source,'ng_emission')['text'].strip();ok('literal accepted ng_emission helper',helper==got and pin(helper)==delta['helper_literal_origin']['copied_ng_emission'] and core(f['helper_source'])==delta['helper_literal_origin']['whole_source'])
 carryhelper=declaration(source,'prefix_one_seven_t_carry_two');ok('whole new carry helper exact',carryhelper['text']==txt('CarryHelper.lean.inc'))
 h=carryhelper['body']
 for t in ['carry_bounded u L hu.2.2.1 (L-(0+1))','carry_bounded u L hu.2.2.1 (L-(1+1))','ng_emission u L 0 hu','ng_emission u L 1 hu','(u 0+0)/10=0','2≤T 0 ∧ T 0≤3','14≤T 1 ∧ T 1≤15','(T 0+0)/10=0','(T 1+carry T 1)/10=1']:
  ok('actual low-two carry derivation '+t,compact(t) in compact(h))
 ok('prefix helper exact arithmetic intervals',1//10==0 and 1+1==2 and 1+1+1==3 and 7+7==14 and 7+7+1==15 and 3//10==0 and 14//10==15//10==1)
 ok('no extra T-low2 public premise','hTTwo' not in args and 'prefix_one_seven_t_carry_two u L hu (by omega) hcU hZero hOne' in proof)
 for n in [0,1]:ok('actual hp prefix projection '+str(n),'congrArg (fun w : List Nat => w.getD '+str(n)+' 0) hp' in proof)
 names=['MirroredThirdRow','MirroredNinePoint','MirroredPairFrame','MirroredPairProfile','MirroredPairRecord','MirroredPairedStop'];defs={n:declaration(paired,n)['body'] for n in names}
 ok('paired stop complete seven-conjunct contract',all(t in defs['MirroredPairedStop'] for t in ['MirroredPairFrame e u E L previous','stop≤selected ∧ stop+1<E ∧ u stop≠9','∀ r, r<n → MirroredPairRecord e u E L selected (k+2*r)','∀ j, k<j → j<stop → MirroredNinePoint u L j','stop<selected','stop=selected','stop=10','stop=11','stop=14']))
 ok('whole previous pair record retained',compact(defs['MirroredPairRecord'])=='MirroredPairFrameeuELk∧k+2<E∧k+2<selected∧MirroredPairProfileeuELk')
 fresh=['pairedPrevious','pairedStop','pairedIndex','pairedColumn','pairedPointT','pairedPointR','pairedPointQ','pairedLeft','pairedRight','pairedProfileT','pairedProfileR','pairedProfileQ','pairCount']
 for n in fresh:ok('fresh audit binder '+n,re.search(r'\b'+n+r'\b',body('parent_audit')) is None)
 def frame(at):return semicolons(subst(defs['MirroredPairFrame'],dict(e='(columnSum e E)',u='u',E='E',L='L',k='('+at+')')))
 def point(at):return semicolons(subst(defs['MirroredNinePoint'],dict(u='u',L='L',j='('+at+')',T='pairedPointT',R='pairedPointR',Q='pairedPointQ')))
 def profile(at):return semicolons(subst(defs['MirroredPairProfile'],dict(e='(columnSum e E)',u='u',E='E',L='L',k='('+at+')',p='pairedLeft',q='pairedRight',T='pairedProfileT',R='pairedProfileR',Q='pairedProfileQ')))
 def record(at):return '('+frame(at)+') ∧ ('+at+')+2<E ∧ ('+at+')+2<selected ∧ ('+profile(at)+')'
 third='nextColumns (nextColumns (nextColumns u L) L) L pairedStop'
 expanded='let pairedPrevious := k+2*pairCount;\n                    let pairedStop := pairedPrevious+1;\n                    ('+frame('pairedPrevious')+') ∧\n                    pairedStop≤selected ∧ pairedStop+1<E ∧ u pairedStop≠9 ∧\n                    (∀ pairedIndex, pairedIndex<pairCount → ('+record('k+2*pairedIndex')+')) ∧\n                    (∀ pairedColumn, k<pairedColumn → pairedColumn<pairedStop → ('+point('pairedColumn')+')) ∧\n                    ((pairedStop<selected ∧ '+third+'=9) ∨\n                      (pairedStop=selected ∧ ('+third+'=10 ∨ '+third+'=11 ∨ '+third+'=14)))'
 ok('whole new result independently expanded from exact accepted definitions',expanded==delta['expanded_new_result'])
 extra='→ k<selected ∧ (∃ pairCount, '+expanded+')';expected=body('parent_audit').replace(oldmodule,module).replace(oldname,name).replace('→ k<selected',extra)
 ok('entire278820-byte audit forward reconstruction',audit==expected)
 ok('entire273752-byte parent audit exact inverse',audit.count(extra)==1 and audit.replace(extra,'→ k<selected').replace(module,oldmodule).replace(name,oldname)==body('parent_audit'))
 example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n';ok('metadata contains literal full audit',ep['audit_example']==ep['full_expanded_type']==example)
 ok('no new opaque predicate omitted from audit',not any(re.search(r'\b'+n+r'\b',audit) for n in names))
 ok('one whole example and exact public axiom command',len(re.findall(r'^example\b',audit,re.M))==1 and re.findall(r'^#print axioms (\S+)',audit,re.M)==[module+'.'+name])
 ok('complete strict and selected equality arms retained',all(t in expanded for t in ['pairedStop<selected','pairedStop=selected',third+'=9',third+'=10',third+'=11',third+'=14']))
 fail=pj('ORIGINAL_RESULT.json');receipt=pj('ORIGINAL_evidence_compile.json');log=txt('ORIGINAL_evidence_compile.log');activation=js('original_activation')
 ok('actual original failed source compile bound',fail['status']=='FAILED' and fail['native_processes']==1 and fail['old_native']==0 and fail['stages']==[receipt] and receipt['exit_code']==1 and receipt['source_sha256']==pin(v0source)['sha256'] and receipt['audit_source_sha256']==pin(audit)['sha256'] and receipt['log_sha256']==pin(log)['sha256'])
 ok('actual failure activation remains exact',fail['activation_blob']==f['original_activation']['git_blob'] and core(activation['source'])==pin(v0source) and core(activation['audit'])==pin(audit))
 ok('two exact observed error sites preserved',len(re.findall(r' error:',log))==2 and 'type mismatch' in log and "unknown constant 'Nat.succ_le_iff.mpr'" in log and 'hEValue' in log)
 ok('failed printed sorryAx is never accepted evidence','sorryAx' in log and fail['axioms'] is None and fail['acceptance_credit']==0 and 'object_sha256' not in receipt)
 ok('all five failed-object replay audit absences retained',len(x['original_failure_absences'])==5 and all(x['original_failure_absences'].values()))
 findings=[
 'Current review binds db06 R1; old0085 is retained solely as the observed rejected-source history.',
 'The entire original13 actual196 public premise list and all old conclusions survive unchanged except the final selected-exit guarantee strengthening.',
 'The same original x,r,n and selected witnesses are forwarded by the existing tuple constructors; only a new pairCount witness is returned.',
 'The complete actual mirrored selected certificate, including six carries, previous Q9 and prefix, is used definitionally with start=k.',
 'The accepted20-argument paired theorem is applied with SAME e/u/E/L/k/selected. No replacement selected witness or new room premise appears.',
 'Original prefix1,7 and actual U nongrowth imply T0 in2..3, T1 in14..15, hence actual T carry2=1. This is derived internally.',
 'The ng_emission helper is copied literally from the exact coupled-prefix supplier. The new carry helper uses only actual admissibility and two interior indices.',
 'Canonical U and E admissibility come from the retained actual histories at t and t-1.',
 'The inlet values E_k8, reflected E carry0 and next E carry0 supply the matched E8 frame, with actual low010/back101 ports.',
 'Three R1 change statements only expose definitionally equal local k indices before simp/trans; no mathematical premise or result is altered.',
 'Nat.succ_le_of_lt exists in the actual runtime Nat/Basic source and transforms old k<selected into k+1<=selected; the unavailable old API remains in failure history.',
 'All complete pair profiles and earlier nine-point records are retained, including E1/E10 and E8/E17 alternatives with their carry correlations.',
 'Both strict Q9 and SAME-selected Q10/11/14 terminal arms are retained exactly.',
 'Fresh paired audit binders and explicit let semicolons avoid inherited-name capture; the entire expanded audit has an exact forward/inverse comparison against the parent.',
 'Full13 metadata has unchanged types and audit; its source pin is correctly refreshed. It is not described as whole-byte-identical metadata.',
 'The original strict compile failed with exactly two errors, no object/replay/audit. Printed sorryAx belongs only to rejected elaboration and carries no acceptance credit.',
 'Parent remaining12 has the separately published1073+23 original evidence report; Root final admission remains separate from this source review.',
 'The accepted generic supplier is reused through its preserved genuine196ca record and exact source/API; no old binary or native work was repeated.',
 'R1 source, audit, helper bodies and resource options are fully pinned. The whole proof inverse reproduces old0085 exactly.',
 'No current original completion or final acceptance is claimed here; this report is source/API/mathematics plus the narrow observed-error delta.',
 'No source correction, native process, provider-original acquisition or ref action occurred during independent review.'
 ]
 return {'schema':'p196-independent-actual13-paired-exit-r1-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS_AND_OBSERVED_DELTA','reviewer':'verification_route','source_author':'root','packet':core(f['current_packet']),'original_packet':core(f['original_packet']),'source':pin(source),'audit':pin(audit),'module':module,'full_endpoint_count':1,'argument_counts':[13],'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'full_endpoint_table':[{'endpoint':module+'.'+name,'argument_count':13,'argument_names':args,'complete_public_header':'theorem '+name+'\n'+sd['header'],'complete_literal_audit':example}],'complete_literal_audit':audit,'complete_current_proof':proof,'complete_original_proof':oldproof,'exact_repair':{'three_local_alignments':align,'api_old':'Nat.succ_le_iff.mpr','api_new':'Nat.succ_le_of_lt','whole_source_inverse':True,'whole_audit_unchanged':True,'actual_runtime_api':api,'runtime_source':core(f['nat_basic'])},'parent':{'source':core(f['parent_source']),'audit':core(f['parent_audit']),'source_review':core(f['parent_source_review']),'original_review':core(f['parent_original_review']),'original_result':por['original_result'],'root_admission':'SEPARATE_ROOT_DECISION'},'paired_supplier':{'source':sp,'acceptance_blob':supplied['acceptance_blob'],'actual_argument_mapping':dict(zip(sargs,call)),'complete_public_header':supplier_decl['header'],'definitions':defs,'qualified_existing_record':x['existing_supplier']},'failure':{'result':pin(txt('ORIGINAL_RESULT.json')),'receipt':pin(txt('ORIGINAL_evidence_compile.json')),'raw_log':pin(log),'complete_raw_log':log,'original_activation':core(f['original_activation']),'actual_absences':x['original_failure_absences']},'source_correction_required':False,'execution':{'native':0,'provider_original':0,'ref_actions':0,'python_data_only':True}}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();r=review(Path(a.inputs).read_bytes());raw=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(raw);print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(raw),'native':0}))
