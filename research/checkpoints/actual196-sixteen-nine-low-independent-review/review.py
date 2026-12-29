from pathlib import Path
import json,re,hashlib,itertools
P=Path('/tmp/p196-root95-169-review');s=(P/'source.txt').read_text();a=(P/'audit.txt').read_text();typ=(P/'type.txt').read_text()
A=json.loads((P/'API_BINDINGS.json').read_text());D=json.loads((P/'DEPENDENCY_BINDINGS.json').read_text());Q=json.loads((P/'qualification.txt').read_text())
M=json.loads(Path('/tmp/p196-root95-selected-m220-inputs/MANIFEST.json').read_text());providers={p['module']:p for p in M['providers']}
CP=json.loads(Path('/tmp/p196-cp159-custody-root95/PROVIDER.json').read_text());providers[CP['module']]=CP
G=json.loads((P/'CP159_GATE.json').read_text());peer=json.loads(Path('/tmp/p196-cp159-custody-root95/ACCEPTED_PEER.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
checks=[]
def C(n,v,detail=''):checks.append(dict(id=n,passed=bool(v),detail=detail))
module='P196.Actual196NongrowthAdjacency.SixteenNineLowFourNongrowing';short='actual196_sixteen_nine_low_four_nongrowing_history';name=module+'.'+short
raw=re.search(r'^theorem '+short+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip();args=['k','W','u','d','hW','hu','hcanon','hprefix']
C('whole34794_source_pin',pin(s.encode())==A['source'] and pin(s.encode())['git_blob']=='80fb96f771327819afda073ff306251c30f1e5ca')
C('whole7888_audit_pin',pin(a.encode())==A['audit'] and pin(a.encode())['git_blob']=='91382fc5efc9db4ee88317a3e888f75f89fa0bd5')
C('one_complete7332_type',raw==typ and len(raw.encode())==7332 and A['raw_public_types'][name]==raw)
C('literal_full_imported_type','example'+raw+' := by' in a)
C('literal_eight_callers',name+' '+' '.join(args) in a and A['argument_order'][name]==args)
C('one_public_endpoint',re.findall(r'^theorem (\w+)',s,re.M)==[short])
C('literal_namespace','namespace '+module+'\n' in s)
C('strict_options',all('set_option '+x+' false' in s and 'set_option '+x+' false' in a for x in ['autoImplicit','Elab.async']))
C('no_holes_axioms_unsafe_or_native_decide',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s+a))
C('exact_imports',re.findall(r'^import (\S+)',s,re.M)==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn',CP['module']])
C('whole_endpoint_axiom_requests',s.count('#print axioms '+name)==1 and a.count('#print axioms '+name)==1)
C('original_entry_scope',raw.startswith('\n    (k W u : Nat) (d : Nat → Nat) (hW : 5≤W) (hu : u≤9)\n') and '(hprefix : wordPrefix (columnSum d W) 3=[16,9,u]) :' in raw)
C('no_fourth_entry_premise','columnSum d W 3' not in raw.split(' :\n    7≤k')[0] and 'columnSum d W 3' in raw,
  'The prefix length3 equality is an entrance assumption; no value at index3 is an entrance assumption.')
C('all_four_original_relations',raw.count('SevenColumn.NoOverflow ')==4)
C('all_four_complete_joins',raw.count('(∀ i, i<')==4)
C('all_eight_physical_vectors',raw.count('[DecimalDigits.carry (columnSum')==8)
C('all_sixteen_actual_cut_states',raw.count('actualState ')==16)
C('all_four_actual_predecessor_applications',s.count('    actual_nongrowing_four_relation ')==4)
C('all_four_same_rows_returned',all(x in raw for x in ['L=W ∧ 5≤L','M=L ∧ 5≤M','N=M ∧ 5≤N','R=N ∧ 5≤R']))
C('same_final_normalized_clock','Canonical (orbit 196 (k-4)) s R ∧ R=W' in raw and 'simpa only [Nat.sub_sub,Nat.reduceAdd] using canS' in s)
C('derived_clock_without_extra_assumption','actual_width_five_three ((((k-1)-1)-1)-1) R s roomS canS' in s and 'have entryClock : 7≤k := clock_four k lastClock' in s)
C('same_third_divisions',all(x in raw for x in ['w=v/2','z=w/2','wordPrefix (columnSum s R) 3=[1,0,11]']))
C('all_four_port_consumers',s.count('    retained_four_ports (columnSum ')==4)
C('ports_join_to_same_outputs',all(('simpa only [join'+r+' 2') in s and ('join'+r+' 3') in s for r in ['P','Q','R','S']))
C('two_strict_CP159_applications',s.count('exact low169CP159[growing_second_below_head_impossible]')==2 and '8 4 [v,columnSum p L 3]' in s and '4 2 [w,columnSum q M 3]' in s)
C('strict_growth_guards',4<8-1 and 2<4-1)
C('two_cell_equality_boundary',all(x in s for x in ['overflow_uncons h','overflow_uncons tail0','have hp0 : p=0','have hA9 : A=9','have hq0 : q=0','change z=(B+1)%10+9 at hv1']))
C('boundary_called_on_same_actual_tail','exact growing_two_one_small_impossible z (columnSum r N 3) zUpper xs relation' in s)
C('private_names_exact_two_name_constructor','Lean.mkPrivateNameCore supplier (space ++ n.getId)' in s and s.count('Lean.mkPrivateNameCore')==2)
C('zero_third_nine_case_retained','by_cases y9 : y=9' in s and 'low169Accepted[ng_zero_zero_nine_bit]' in s)
selection={
'P196.Direct196Overflow.BTenEighteenZeroNineReturn':['NgCell','ng_cell','ng_old_inverse','ng_zero_zero_nine_bit','nongrowing_next_cut'],
'P196.Actual196TwoFourteenPZeroAOneSixteenNine':['growing_second_below_head_impossible'],
'P196.Actual196FourteenSourceEighteenZeroReturnStructure':['overflow_uncons','actual_nongrowing_four_relation','short_forward_nongrowing','forward_head_gt_ten_nongrowing','prefix_four'],
'P196.Actual196FourteenSourceNineReturnSlice01':['prefix_three'],
'P196.Actual196FourteenSourceNineReturnSlice02':['actual_width_five_three']}
bindings={};whole_sources={}
for mod,names in selection.items():
 p=providers[mod];txt=Path(p['source']['path']).read_text();whole_sources[mod]=txt
 C(mod+'_whole_accepted_source_pin',all(pin(txt.encode())[k]==p['source'][k] for k in ['bytes','sha256','git_blob']))
 decls={}
 for n in names:
  z=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(n)+r'\b[\s\S]*?(?=^(?:(?:private )?(?:theorem|def) |end |namespace |#print)|\Z)',txt,re.M)
  C(mod+'.'+n+'_complete_declaration',z is not None)
  if z:decls[n]=z.group(0)
 bindings[mod]=dict(source=p['source'],object=p['object'],acceptance=p.get('acceptance'),complete_used_declarations=decls)
C('actual_public_overflow_supplier',Q['actual_declaration'] in whole_sources['P196.Actual196FourteenSourceEighteenZeroReturnStructure'] and Q['actual_public_name']=='Actual196FourteenSourceEighteenZeroReturn.overflow_uncons')
C('accepted_CP159_generic_literal',D['cp159']['complete_used_declaration'] in whole_sources[CP['module']])
C('CP159_original_gate_all_three_pass',G['status']=='PASSED_STRICT_REPLAY_IMPORTED16' and all(x['status']=='passed' and x['exit_code']==0 for x in G['stages']))
C('CP159_same_object_and_full16_axioms',G['same_object_replay_and_audit'] and len(G['strict_axioms'])==len(G['imported_axioms'])==16 and all(set(xs)<={'propext','Classical.choice','Quot.sound'} for k in ['strict_axioms','imported_axioms'] for xs in G[k].values()))
C('CP159_later_independent_peer',peer['status']=='COMPLETE_INDEPENDENT_PASS2312' and peer['counts']['failed']==0 and peer['current_source']['blob']==CP['source']['git_blob'] and peer['current_raw_object']['blob']==CP['object']['git_blob'])
C('CP159_historical_peer_label_retained',G['independent_source_peer_status']=='PENDING')
def ng(x,lo,hi,y,a,b):return x<=18 and a<=1 and b<=1 and a==(x+lo)//10 and hi==(x+b)//10 and y+10*(a+hi)==2*x+lo+b
z00=[(x,y,a,b) for x,y,a,b in itertools.product(range(19),range(1,18),range(2),range(2)) if ng(x,0,0,y,a,b)]
C('independent_zero_zero_inverse_all_declared_cells',all(x==y//2 and a==0 and b==y%2 for x,y,a,b in z00))
z01=[(x,y,a,b) for x,y,a,b in itertools.product(range(19),range(10),range(2),range(2)) if ng(x,0,1,y,a,b)]
C('independent_low_third_upper_one_range',all(9<=x<=14 for x,y,a,b in z01))
C('independent_two_halvings',all(4<=y//2<=7 and 2<=(y//2)//2<=3 for y in range(9,15)))
last=[(x,y,a,b) for x,y,a,b in itertools.product(range(19),[2,3],range(2),range(2)) if ng(x,0,1,y,a,b)]
C('independent_last_cell_third11',bool(last) and all(x==11 for x,y,a,b in last))
overflow=[]
for av,bv,pv,qv in itertools.product(range(19),range(19),range(2),range(2)):
 if (11+pv)//10==1 and 1==(av+1)%10+(11+pv)%10 and (av+qv)//10==pv:
  zv=(bv+(av+1)//10)%10+(av+qv)%10
  overflow.append(dict(A=av,B=bv,p=pv,q=qv,z=zv))
C('independent_two_coupled_overflow_cells',bool(overflow) and all(x['A']==9 and x['p']==x['q']==0 and x['z']>=9 for x in overflow))
C('no_two_cell_low_z_survivor',not any(x['z']<=3 for x in overflow))
findings=[
'The original entrance is a canonical actual orbit row with W>=5 and u<=9. There is no fourth-entry assumption or additional carry premise.',
'Head16 forces nongrowth. The exact zero/zero first two inverse cells give source[8,4] with upper cut2=1. The physical third cell permits precisely the stated source interval9..14.',
'The84 and42 mode obstructions use the already accepted generic CP159 result at strict inequalities4<7 and2<3. No fixed CP159 third/fourth theorem is promoted to an arbitrary-fourth claim.',
'At21, the second output is an equality boundary. Two actual OverflowTail cells force A9,p0,q0, then the third output is at least9. The small z2..3 branch is therefore nongrowing by the stated Lean argument.',
'The final inverse has upper cut2=1 and output2 or3, giving source third11. Every width, canonical clock, original four-cell relation and whole pointwise join is preserved.',
'All eight five-entry carry vectors, sixteen actual cut states and fourth balance equations refer to these same four predecessor functions. Independent scalar review does not replace their physical correlations.',
'The final existing width-five clock result gives final time>=3, hence original time>=7. Natural subtraction is normalized only on the SAME canonical final row.',
'The metadata correction binds the actual public Structure.overflow_uncons call. The older private analogue remains historical; neither source nor audit changed.',
'CP159 original strict/replay/imported16 acceptance is reused. Its later exact-source/object peer COMPLETE_INDEPENDENT_PASS2312 was read; the historical original gate peerPENDING label is not rewritten.']
R=dict(schema='p196-distinct-whole-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'REVIEW_HAS_BLOCKERS',reviewer='Root95/Serotine95',source_author='Receiver651',reviewed_commit='cdfe709886c938a285d976f7dc189ac22e5f4098',module=module,source=pin(s.encode()),audit=pin(a.encode()),endpoints=[name],raw_public_types={name:raw},argument_order={name:args},full_type_count=1,explicit_caller_argument_count=8,full_source_read=True,full_audit_read=True,checks_passed=sum(c['passed'] for c in checks),checks_failed=sum(not c['passed'] for c in checks),checks=checks,complete_imported_interfaces=bindings,independent_scalar_observations=dict(zero_zero=z00,low_third_upper_one=z01,last_cell=last,equality_boundary_overflow=overflow),findings=findings,source_changed=False,audit_changed=False,native_acceptance=False,observed_target_axioms=None,limitations='Source/API and mathematical review only. The first strict Lean4.19 target compile, same-object official replay and full imported audit remain pending. No accepted proof was repeated.',operations=dict(native_invocations=0,accepted_source_rebuilds=0,accepted_object_replays=0))
I=dict(source=s,audit=a,source_author_commit=R['reviewed_commit'],type=typ,original_API=A,qualification=Q,whole_used_supplier_sources=whole_sources,accepted_provider_bindings={k:bindings[k] for k in bindings},original_CP159_gate_pin=pin((P/'CP159_GATE.json').read_bytes()),later_CP159_peer_pin=pin(Path('/tmp/p196-cp159-custody-root95/ACCEPTED_PEER.json').read_bytes()))
(P/'INPUTS.json').write_text(json.dumps(I,indent=2,ensure_ascii=False)+'\n')
(P/'COMBINED_REVIEW.json').write_text(json.dumps(R,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=R['status'],checks_passed=R['checks_passed'],checks_failed=R['checks_failed'],failed=[c for c in checks if not c['passed']],report=pin((P/'COMBINED_REVIEW.json').read_bytes()),inputs=pin((P/'INPUTS.json').read_bytes()))))
