import pathlib,hashlib,json,re
root=pathlib.Path("/tmp/p196-root10-source/research/checkpoints/serotine10-one-nine-both10176-fourth-frontier-20261224")
old=pathlib.Path("/tmp/p196-root10-source/research/checkpoints/serotine10-one-nine-719-fourth-frontier-20261224/sources/OneNineSevenOneNineFrontier.lean.txt").read_text()
new=(root/'sources/OneNineBoth10176Frontier.lean.txt').read_text()
audit=(root/'ImportedTypes.lean.txt').read_text()
history=pathlib.Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-incoming10176-7114-caller-20261224/intake/r94-original-canonical-history.lean.txt").read_text()
caller=pathlib.Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-incoming10176-7114-caller-20261224/sources/Incoming10176SevenOneFourteenFuture.lean.txt").read_text()
checks=[]
def check(name,condition):
 assert condition,name
 checks.append(name)
def sha(t):return hashlib.sha256(t.encode()).hexdigest()
check('new source exact e403',sha(new)=='e40398e3f2dc8e5f5d4b52142038d7554e1051ecb817e3665c6746a12ef1392a')
check('old reviewed source exact 568b',sha(old)=='568b399d99a98e36c62d60a052ea0689495af82bcfed83f9247b411012c3d92b')
check('accepted original history exact dcfe',sha(history)=='dcfe4ba0c87a55aa6b828dc81b7d3b6f2b8835c2584915c69b22f5da2c98108f')
check('original 7114 caller exact 592c',sha(caller)=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25')
check('full audit exact',sha(audit)=="43fc33395c508825cd1d1a46768e983e2a465da450ae8c0efac39a16146a2b2b")
def private(t):return t[t.index('private theorem incoming_three_carries'):t.index('  exact ⟨hs, hv, hw⟩')+len('  exact ⟨hs, hv, hw⟩')]
check('private actual carry transport byte-identical',private(old)==private(new))
def common(t):
 a=t.index('  let q := columnSum g W',t.index('theorem three_one_nine_'))
 return t[a:t.index('  intro a b c d f r',a)]
check('entire finite supplied-e transport and time bound unchanged',common(old)==common(new))
pairs=[('OneNineSevenOneNineFrontier','OneNineBoth10176Frontier'),('EarlierSevenOneNineFourth','EarlierBoth10176Fourth'),('OneNineSevenOneNine','OneNineBoth10176'),('three_one_nine_seven_one_nine_fourth','three_one_nine_both10176_fourth'),('complete_one_nine_seven_one_nine_profiled_run','complete_one_nine_both10176_profiled_run'),('first_hit_one_nine_seven_one_nine_cases','first_hit_one_nine_both10176_cases'),('not_conjecture_iff_one_nine_seven_one_nine_frontier','not_conjecture_iff_one_nine_both10176_frontier')]
norm=old
for a,b in pairs:norm=norm.replace(a,b)
def clean(t):return re.sub(r'\s+',' ',re.sub(r'/\-.*?\-/','',t,flags=re.S)).strip()
check('previous record and all global wrappers unchanged modulo names/comments',clean(norm[norm.index('structure OneNineBoth10176ProfiledRun'):])==clean(new[new.index('structure OneNineBoth10176ProfiledRun'):]))
for k,j,v in [(1,4,'r R'),(2,5,'f F'),(3,6,'d D'),(4,7,'c C'),(5,8,'b B'),(6,9,'a A')]:
 check('actual time rewrite '+str(k),f't-3-{k} = t-{j}' in new)
check('original five supplied rows in exact-history call',"g r f d c W R F D C hg hr' hf' hd' hc' hp" in new)
check('9 projection from actual D prefix', 'have hd9 : columnSum d D 2 = 9 := h719.2.1.2.2.2' in new)
check('14 projection from actual D prefix', 'have hd14 : columnSum d D 2 = 14 := h7114.2.1.2.2.2' in new)
check('original history retains both actual D alternatives','Prefix (columnSum d1 L1) L1 7 1 9' in history and 'Prefix (columnSum d1 L1) L1 7 1 14' in history)
check('719 same seven rows and widths','g r f d c b a W R F D C B A' in new)
check('7114 same five rows and widths','(t-3) (by omega) g r f d c W R F D C' in new)
check('7114 output actual width order','(nextColumns (columnSum g W) W) C D F R W' in new)
check('original7114 output width parameters','(nextColumns (columnSum d4 L4) L4) L0 L1 L2 L3 L4' in caller)
check('all six imported example bodies retained',len(re.findall(r'^example',audit,re.M))==6)
check('four intended theorem axiom observations retained',len(re.findall(r'^#print axioms',audit,re.M))==4)
check('output explicit tagged alternatives','((columnSum d D 2 = 9 ∧' in new and '(columnSum d D 2 = 14 ∧' in new)
result={'status':'SOURCE_API_REVIEW_PASS','scope':'physical/time branch delta from reviewed568b to e403; no native verification','source_commit':'a94178ad08127a49a0ac5a8b994d3a3546ccf9c5','source_sha256':sha(new),'source_bytes':len(new.encode()),'audit_sha256':sha(audit),'audit_bytes':len(audit.encode()),'prior_source_sha256':sha(old),'original_history_sha256':sha(history),'original_7114_caller_sha256':sha(caller),'private_transport_sha256':sha(private(new)),'checks':checks,'check_count':len(checks),'native_invocations':0,'strict_compile_passed':False,'official_replay_passed':False,'imported_types_passed':False,'reviewer':'Serotine17 / GPT-6 Astra Pro','limitations':['The four new theorems remain uncompiled.','This review does not re-prove the imported classifiers or claim their native acceptance.','Original conditional719 source remains preserved.','No branch emptiness or P196 resolution is asserted.']}
(root/'review-r17-both-physical-delta.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
