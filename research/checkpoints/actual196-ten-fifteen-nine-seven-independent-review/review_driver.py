import hashlib,json,pathlib,re
ROOT=pathlib.Path('/tmp/p196-root95-m217-review')
D=json.loads((ROOT/'INPUTS.json').read_text())
S,A,API,DEP=D['source'],D['audit'],D['api'],D['deps']
checks=[]
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def ck(n,v,d=None): checks.append(dict(name=n,passed=bool(v),details=d))
def typ(s,n):
 m=re.search(r'\btheorem\s+'+re.escape(n)+r'([\s\S]*?)\s*:=',s)
 if not m: raise ValueError('missing '+n)
 return m.group(1).rstrip()
def alpha(s,m): return re.sub(r'\b(?:'+'|'.join(map(re.escape,m))+r')\b',lambda x:m[x.group()],s)
ck('whole_source_pin',pin(S.encode())['git_blob']=='44fa3fd581c1723b50b01a650053fd45190c045d' and len(S.encode())==21348)
ck('whole_audit_pin',pin(A.encode())['git_blob']=='c4e9479c1bd8ce504f603bfa532122dbdba51b17' and len(A.encode())==6569)
public={n:typ(S,n.rsplit('.',1)[1]) for n in API['endpoints']}
examples=[s.rstrip() for s in re.findall(r'\bexample([\s\S]*?)\s*:=',A)]
ck('exactly_three_public_and_imported_types',len(public)==len(examples)==3 and len(re.findall(r'^theorem ',S,re.M))==3)
for i,(n,t) in enumerate(public.items()):
 ck('complete_public_type_'+str(i),t==API['raw_public_types'][n].rstrip())
 ck('complete_imported_type_'+str(i),t==examples[i])
 ck('six_original_callers_'+str(i),API['argument_order'][n]==['k','W','d','hW','hcanon','hprefix'] and API['calls'][n] in A)
 ck('complete_axiom_commands_'+str(i),'#print axioms '+n in S and '#print axioms '+n in A)
ck('original_width_guards',all(g in t for g,t in zip(['(hW : 7 ≤ W)','(hW : 8 ≤ W)','(hW : 4 ≤ W)'],public.values())))
ck('actual_canonical_entrances',all('(hcanon : Canonical (orbit 196 k) d W)' in t for t in public.values()))
ck('no_holes_or_new_axioms',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',re.sub(r'/\-[\s\S]*?\-/','',S)))
pool=json.loads(pathlib.Path('/workspace/scratch/02f47ca1bccf/p196-root93-custody-618/LOCAL_REUSE_INPUTS.json').read_text())
rows={r['module']:r for r in pool['rows']}
texts={k:pathlib.Path(v['source']['path']).read_text() for k,v in rows.items()}
for x in DEP['complete_imported_interfaces']:
 ck('complete_imported_interface_'+x['name'],typ(texts[x['module']],x['name'])==x['raw_type'].rstrip())
for name,body in API['complete_predicate_bodies'].items():
 hits=[k for k,s in texts.items() if body in s]
 ck('original_complete_predicate_'+name,bool(hits),hits)
middle=rows['P196.Actual196TwoFourteenOuterMiddleRows']
ck('accepted_middle_pair_physical_exact',middle['source']['git_blob']=='857e5ee638bda6634454cb8276769d4abd508307' and middle['object']['git_blob']=='9288b96e978e2ff805953ef5a9d27a5b439722bb' and all(pin(pathlib.Path(middle[k]['path']).read_bytes())[h]==middle[k][h] for k in ['source','object'] for h in ['bytes','sha256','git_blob']))
constructor=pathlib.Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux/src/lean/Lean/PrivateName.lean').read_text()
ck('official_constructor_two_name_arguments','def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=' in constructor and 'Lean.mkPrivateNameCore moduleName (declarationNamespace ++ n.getId)' in S)
ck('correct_distinct_private_namespace','let moduleName := `P196.Actual196TwoFourteenOuterMiddleRows' in S and 'let declarationNamespace := `Actual196TwoFourteenOuterAncestry' in S)
pd=pathlib.Path('/tmp/p196-root95-six-repair-run-1/p196-root95-evidence/targets/OneSevenFiveSeventeenIncoming')
parent=json.loads((pd/'RESULT.json').read_text());ps=(pd/'source.lean.txt').read_text()
pt=typ(ps,parent['endpoints'][0]['name'].rsplit('.',1)[1])
ck('accepted_repaired_parent',parent['accepted'] and parent['status']=='COMPILE_REPLAY_FULL_AUDIT_PASS' and len(parent['stages'])==3 and all(r['status']=='PASS' and r['returncode']==0 and r['only_permitted_axioms'] for r in parent['stages']))
ck('current_parent_source_exact',pin(ps.encode())==parent['source'] and parent['source']['git_blob']=='7ea98f6d27a2a596db5de6afa3a2f01ac55e3b7a')
ck('current_parent_same_original_object',all(r['object_after']['git_blob']=='f87482d96411cd8298f62dabc251d12500fab540' for r in parent['stages']))
ck('entire_parent_type_literal',pt==API['complete_parent_type'].rstrip()==parent['endpoints'][0]['raw_type'].rstrip())
third=list(public.values())[2]
ck('entire_parent_embedded',third.startswith(pt+' ∧'))
parts=API['complete_supplier_conclusions']
for i in [1,2]:
 ck('entire_supplier_conclusion_'+str(i),parts['raw'+str(i)] in list(public.values())[i-1])
 z=alpha(parts['raw'+str(i)],parts['map'+str(i)])
 ck('simultaneous_alpha_mapping_'+str(i),z==parts['alpha'+str(i)] and z in third)
ck('all_three_pointwise_joins',third.count('∀ i : Nat')==3)
ck('flattened_clocks_retained','Canonical (orbit 196 (k-2)) q J ∧ Canonical (orbit 196 (k-3)) r K' in third)
ck('final_width_drop_and_time','3 ≤ k ∧ K+2 = W' in third)
semantic=[
 ('accepted_mode_obstruction',['five_forward_nongrowing 10 15 9 7','(ten_fifteen_growing_impossible 9 7 (nextColumns q L 4))']),
 ('both_output7_inverse_arms',['nongrowing_inverse_unique 7 a3 0 1 z3','nongrowing_inverse_unique 7 a3 1 1 z3']),
 ('accepted_actual5714_exclusion',['actual_five_seven_fourteen_impossible\n        (k-1) L p']),
 ('same_center13_width7_exclusion',['have hL8 : 8 ≤ L','change q 3 = 13 at h3','hpa.2.2.2.2 3']),
 ('accepted_actual21314_exclusion',['actual_two_thirteen_even_large_impossible\n        (k-1) L 0 p']),
 ('new_fourth_offset6_balance',['growing_actual_interior_balance q K 3 7 6 z','[14,2+9*p,7+9*z,6+9*r]']),
 ('ports_not_consumed',['have hportsCopy := hports',':= hportsCopy']),
 ('same_actual_witness_calls',['(k-1) L p (by omega) hpcanon hsource','((k-1)-1) J q hJ8 hqcanon hqsource'])
]
for name,fragments in semantic: ck(name,all(x in S for x in fragments))
ck('three_original_generic_balances',S.count(':= growing_actual_interior_balance')==3)
ck('complete_physical_vectors',all(x in list(public.values())[0] for x in ['[0,0,0,0,1]','[0,0,1,1,1]']) and all(x in list(public.values())[1] for x in ['[0,1,a,b,c]','[1,a,b,c,n]']))
ck('width7_and8_correlations','(L = 7 → c = 0 ∧ n = b) ∧ (L = 8 → n = c)' in list(public.values())[1])
findings=[
 {'id':'actual101597','statement':'Under original width>=7 and actual canonical prefix101597, the accepted growing-mode obstruction forces the SAME predecessor nongrowing. Existing inverse uniqueness yields57913 or571413; accepted actual5714 impossibility removes the latter. Odd central13 removes width7. The retained actual predecessor has L=W>=8, full pointwise join and lower[0,0,0,0,1]/upper[0,0,1,1,1].'},
 {'id':'actual57913','statement':'Under original actual57913 and width>=8, its accepted nongrowing source21314 is impossible. Three accepted interior-balance calls give SAME growing family[14,2+9a,7+9b,6+9c], source width>=7, the entire original FiveTwelveGrowingPorts, both full physical vectors and width7/8 outlet correlations.'},
 {'id':'composition','statement':'The third endpoint retains all six original17517 arguments, the entire accepted1059B parent type, both whole new supplier conclusions under simultaneous variable renaming,58 inherited fields and all three pointwise joins. It derives k>=3 and final K+2=W, with both nested and flattened canonical clocks. No occurrence or closed recurrence is inferred.'},
 {'id':'dependency_revision','statement':'The author dependency file historically records uncompiled426c1b. This review supersedes that binding with accepted repaired7ea98f6d/objectf87482d9 from66a3695b. The whole parent type/audit is literal; its three original accepted stages are read, never repeated.'},
 {'id':'qualification','statement':'Finite source checks support the complete independent manual source/API review. The new module still requires strict native compilation, same-object official replay and complete imported type/axiom audit.'}]
report=dict(schema='p196-independent-source-api-review-v1',reviewer='Root95',source_author='Serotine659/M193',reviewed_commit='edfc1606e504ac58094d1facddda97d89b4c5551',source=pin(S.encode()),audit=pin(A.encode()),module=API['module'],endpoints=API['endpoints'],raw_public_types=public,raw_expanded_types=dict(zip(API['endpoints'],examples)),argument_order=API['argument_order'],calls=API['calls'],complete_parent_type=pt,complete_supplier_conclusions=parts,complete_predicate_bodies=API['complete_predicate_bodies'],complete_imported_interfaces=DEP['complete_imported_interfaces'],current_parent_source=parent['source'],current_parent_object=parent['stages'][-1]['object_after'],current_parent_custody='66a3695b72af241607cfdb5872834bddca390b46',observations=checks,findings=findings,full_source_read=True,full_audit_read=True,candidate_changed=False,audit_changed=False,native_attempts=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
report['checks_passed']=sum(x['passed'] for x in checks);report['checks_failed']=sum(not x['passed'] for x in checks)
report['status']='SOURCE_API_PASS_NATIVE_PENDING' if not report['checks_failed'] else 'SOURCE_REVIEW_BLOCKED'
(ROOT/'REVIEW.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks_passed','checks_failed']}|dict(failed=[x for x in checks if not x['passed']],report=pin((ROOT/'REVIEW.json').read_bytes()))))

