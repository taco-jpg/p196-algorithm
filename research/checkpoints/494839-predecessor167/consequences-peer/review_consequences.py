import hashlib,json,pathlib,re,shutil

W=pathlib.Path('/workspace/scratch/494839441414')
O=W/'semantic_terminal79_consequences_review'
F=W/'semantic_terminal79_finite_preparation/generated_attempt01'
P=W/'semantic_terminal79_preparation'
L=pathlib.Path('/tmp/d64b-root-recovery3-20261223/lean419/lean-4.19.0-linux/src/lean')
O.mkdir(parents=True,exist_ok=True)
NS='W20ScalarT240.Terminal65FourPrefixThrough79'
MOD='P196.W20ScalarT240.Terminal65FourPrefixThrough79Consequences'
def pin_bytes(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def pin(p):return pin_bytes(p.read_bytes())
def textpin(t):return pin_bytes(t.encode())
def write(n,v):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return pin(p)
def copy(src,n):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p);return p
checks=[]
def check(label,value,evidence=None):
 checks.append({'label':label,'pass':bool(value),'evidence':evidence})
 if not value:raise AssertionError(label)
paths={}
paths['subject']=copy(W/'root_terminal79_consequences/source/P196/W20ScalarT240/Terminal65FourPrefixThrough79Consequences.lean.txt','source/P196/W20ScalarT240/Terminal65FourPrefixThrough79Consequences.lean.txt')
for n in ['Actual','Live65']:
 paths[n]=copy(F/f'source/P196/W20ScalarT240/Terminal65FourPrefixThrough79{n}.lean.txt',f'called/Terminal65FourPrefixThrough79{n}.lean.txt')
for n in ['Guards','CertificateConsumer']:
 paths[n]=copy(F/f'dependencies/source/P196/W20ScalarT240/Terminal65FourPrefixThrough79{n}.lean.txt',f'called/Terminal65FourPrefixThrough79{n}.lean.txt')
for n in ['Spec','PrefixTreeMembership']:
 paths[n]=copy(P/f'reference/{n}.lean.txt',f'called/{n}.lean.txt')
for n in ['Init/Prelude.lean','Init/Data/List/Basic.lean','Init/Data/List/Lemmas.lean','Init/Data/List/TakeDrop.lean']:
 paths[n]=copy(L/n,'standard/'+n+'.txt')
sources={k:p.read_text() for k,p in paths.items()}
check('exact_subject_blob',pin(paths['subject'])=={'git_blob':'f818e9392254360a5918846cd008dd84e3c6b2f7','bytes':2164,'sha256':'517715953595332b42db14a9ce82fc5be083a6f777a8f1b76992031fb29ddbc7'})
expected_sources={'Actual':'f2cd8ac3f316754d6d27d288944e0017496b431a','Live65':'2c1d852a28f8f20e142764555e90d48619147f4f','Guards':'ca721d979c9f6d5d52b8cedaed683dee903d76c2','CertificateConsumer':'3c79686fbc7de728803874fdb6c1df3dbc5311c1','Spec':'de7351243e4138128234e625253cd72c0a45e6e8','PrefixTreeMembership':'2f83223eb780074ee8cacee6047fb16f8db62dd2'}
for k,v in expected_sources.items():check('exact_import_source_'+k,pin(paths[k])['git_blob']==v,pin(paths[k]))

def declaration(key,kind,name,end_token=None):
 s=sources[key];m=re.search(r'(?m)^(?:@\[[^\n]*\]\s*)?'+kind+r' '+re.escape(name)+r'(?=[\s:(])',s)
 if not m:raise AssertionError('declaration '+key+' '+name)
 start=m.start()
 if end_token:
  end=s.index(end_token,m.end())
 else:
  stops=[x for x in [s.find('\n\n/--',m.end()),s.find('\n\ntheorem ',m.end()),s.find('\n\ndef ',m.end()),s.find('\n\n#print',m.end()),s.find('\nend ',m.end())] if x>=0]
  end=min(stops) if stops else len(s)
 full=s[start:end].rstrip()+'\n'
 if ':=' in full:
  off=full.index(':=');typ=full[:off].rstrip();body=full[off+2:].strip();delimiter=':='
 else:
  off=full.index('\n  |');typ=full[:off].rstrip();body=full[off:].strip();delimiter='equations'
 check('full_declaration_interval_'+key+'_'+name,s[start:start+len(full.rstrip())]==full.rstrip())
 return {'name':name,'source_key':key,'source_file':str(paths[key].relative_to(O)),'source':pin(paths[key]),'start_byte':len(s[:start].encode()),'end_byte':len(s[:start+len(full.rstrip())].encode()),'full':full,'type':typ,'body':body,'delimiter':delimiter,'full_pin':textpin(full),'type_pin':textpin(typ),'body_pin':textpin(body)}
names=['live65_second_coefficient','caps_phase65_second_coefficient','old_chosen_terminal_not_live65','caps_phase65_not_old_chosen_terminal']
own=[declaration('subject','theorem',n) for n in names]
called=[declaration('Actual','theorem','caps_phase65_retained_four_prefix'),declaration('Live65','def','liveTree65'),declaration('Live65','def','live65'),declaration('PrefixTreeMembership','def','members'),declaration('Spec','def','capsB'),declaration('Init/Data/List/Basic.lean','def','all','\n@[simp] theorem all_nil'),declaration('Init/Data/List/Lemmas.lean','theorem','all_eq_true','\n\n@[simp] theorem any_eq_false'),declaration('Init/Data/List/Lemmas.lean','theorem','getD_eq_getElem?_getD'),declaration('Init/Data/List/TakeDrop.lean','theorem','getElem?_take_of_lt'),declaration('Init/Prelude.lean','theorem','of_decide_eq_true')]
for r in own+called:check('single_complete_declaration_'+r['source_key']+'_'+r['name'],len(re.findall(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+',r['full']))==1)
check('four_only_own_declarations',re.findall(r'(?m)^theorem\s+(\w+)',sources['subject'])==names)
check('four_exact_prints',re.findall(r'(?m)^#print axioms (\S+)',sources['subject'])==names)
check('physical_module_single_import',re.findall(r'(?m)^import (\S+)',sources['subject'])==['P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual'])
check('shared_declaration_namespace','namespace '+NS+'\n' in sources['subject'] and sources['subject'].rstrip().endswith('end '+NS))
check('no_proof_escape',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',sources['subject']))

live=called[1]
rows=[json.loads(x.replace(' ','')) for x in re.findall(r'\[[0-9, ]+\]',live['body'])]
check('literal_list_count_45',len(rows)==45)
check('literal_rows_unique',len({tuple(x) for x in rows})==45)
check('members_equation_exact','members left ++ [value] ++ members right' in called[3]['body'])
check('live_list_exact_members','members liveTree65'==called[2]['body'])
for i,r in enumerate(rows):
 check('row_'+str(i)+'_full_four_prefix',len(r)==4 and r[0]==5 and all(0<=x<=18 for x in r),r)
 check('row_'+str(i)+'_second_restriction',r[1] in [13,15,17],r)
check('only_three_second_values',sorted({r[1] for r in rows})==[13,15,17])
check('old_chosen_absent',[5,18,9,7] not in rows)
check('closed_decision_is_exact_live_list','live65.all (fun r => decide' in own[0]['body'] and 'decide +kernel' in own[0]['body'])
check('all_boolean_projection_type','l.all p = true ↔ ∀ x, x ∈ l → p x' in called[6]['type'])
check('all_boolean_projection_use','of_decide_eq_true (List.all_eq_true.mp hall q hq)' in own[0]['body'])
check('decide_projection_exact','Eq (decide p) true → p' in called[9]['type'])
check('getD_bridge_type','getD l i a = (l[i]?).getD a' in called[7]['type'])
check('take_accessor_type','(h : i < j) : (l.take j)[i]? = l[i]?' in called[8]['type'])
check('same_actual_row_take_projection','List.getElem?_take_of_lt (by decide : 1 < 4)' in own[1]['body'])
check('same_actual_cap_dependency_call','caps_phase65_retained_four_prefix width rows hc b hb hw4' in own[1]['body'] and 'caps_phase65_retained_four_prefix width rows hc b hb hw4' in own[3]['body'])
norm=lambda x:re.sub(r'\s+','',x)
base_type=called[0]['type'];base_binders=base_type[base_type.index('(width'):base_type.index(' :\n')]
for r in [own[1],own[3]]:
 t=r['type'];bs=t[t.index('(width'):t.index(' :\n')]
 check('exact_original_cap_binders_'+r['name'],norm(bs)==norm(base_binders),bs)
check('same_row_second_statement',all('(rows.getD (b+65) []).getD 1 0 = '+str(x) in own[1]['type'] for x in [13,15,17]))
check('old_chosen_numeral_reduction','change (18 = 13 ∨ 18 = 15 ∨ 18 = 17) at hsecond' in own[2]['body'])
check('old_chosen_rewrite_keeps_actual_membership','rw [heq] at hmem' in own[3]['body'] and 'exact old_chosen_terminal_not_live65 hmem' in own[3]['body'])
check('no_later_or_original15_premise',all(x not in sources['subject'] for x in ['h27','h36','N12','seed_extension','Construction']))

api=write('COMPLETE_API.json',{'schema':'p196-terminal79-consequences-independent-full-api-v1','own':own,'called':called,'own_count':4,'called_count':10,'standard_source_qualification':'Exact local source files in the retained lean-4.19.0-linux source tree, copied and hashed without any version/compiler/toolchain invocation.','namespace':NS,'physical_module':MOD})
comparison=write('COMPARISON.json',{'schema':'p196-terminal79-consequences-independent-comparison-v1','checks':checks,'count':len(checks),'passed':sum(x['pass'] for x in checks),'literal_live_rows':rows,'subject_source':pin(paths['subject']),'complete_api':api,'query_replay':False,'Lean_invocations':0,'qualification':'Source/math/API review only; the forty-five-row projection is a literal-list check, not recurrence evaluation or finite proof execution.'})
report=write('REVIEW.json',{'schema':'p196-terminal79-consequences-independent-review-v1','status':'PASS_SOURCE_MATH_API_NATIVE_NOT_INVOKED','reviewer':'semantic_review','author':'root','source':pin(paths['subject']),'module':MOD,'namespace':NS,'comparison':comparison,'complete_api':api,'checks':len(checks),'own_declarations':4,'complete_called_apis':10,'prints':[NS+'.'+n for n in names],'findings':['The complete 45-member list has second coefficient exactly among 13, 15, 17. No sampled or visited-only subset is used.','The actual coefficient corollary uses the existing cap theorem with all original width, rows, caps, base and width4 arguments, then the index1 < take4 identity.','The old chosen terminal is excluded by its second coefficient18; the final theorem concerns that same actual four-prefix and does not exclude earlier parents with alternate paths.','All four whole statements and proof bodies, full called declarations, source module versus declaration namespace, explicit print names and imported definitions were inspected. No concrete mathematical or source elaboration blocker was identified.'],'dependencies':{'finite126_source_peer':'eeadeab083b34964fa4bacd4f2d94e33aed34e30','data_peer':'0c345584e7e24d25673ca7ea0c68c071ef3ac0c2','finite_packet_index':'067ce66fe49006f93ecca9d7858b96c463442246','finite_handoff':'6dac22e7a9128b0a4bbda0af4ff8ee605c1e12bf'},'native_qualification':'All new Lean declarations remain NOT_INVOKED; no compilation, query, recurrence, fixture or original payload was invoked. Existing LateForward Native103 UNKNOWN and separate Native65 unobserved outcome remain qualified.','reviewer_api_interval_correction':pin(O/'API_INTERVAL_CORRECTION.json'),'reviewer_read_correction':'One preliminary display tried to treat integer graph.nodes as a list; the exact imports dictionary was read instead. It did not alter any source, comparison or graph.'})
copy(__file__,'review_consequences.py') if pathlib.Path(__file__).resolve()!=(O/'review_consequences.py').resolve() else None
files=[{'path':str(p.relative_to(O)),**pin(p)} for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O)) not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','LOCAL_PINS.json']]
index=write('INDEX.json',{'schema':'p196-terminal79-consequences-independent-index-v1','files':files,'count':len(files)})
handoff=write('HANDOFF.json',{'schema':'p196-terminal79-consequences-independent-handoff-v1','status':'PASS_SOURCE_MATH_API_NATIVE_NOT_INVOKED','review':report,'comparison':comparison,'api':api,'index':index,'subject':pin(paths['subject']),'physical_module':MOD,'namespace':NS,'prints':[NS+'.'+n for n in names],'local_root':str(O),'qualification':'Exact whole-source peer; no source edits and no native/query action.'})
write('LOCAL_PINS.json',{'root':str(O),'files':files+[{'path':'INDEX.json',**index},{'path':'HANDOFF.json',**handoff}],'review':report,'comparison':comparison,'api':api,'index':index,'handoff':handoff})
print(json.dumps({'checks':len(checks),'report':report,'comparison':comparison,'api':api,'index':index,'handoff':handoff}))
