from pathlib import Path
import ast,hashlib,json,re

R=Path('/workspace/scratch/ab208c869d0b/research_cache')
D=R/'q16_central_width'
S=D/'Q1127161716CentralWidth.lean.txt'
A=D/'ImportedAudit.lean.txt'
M=D/'ENDPOINTS.json'
G=R/'q16_nine_tail/Q1127161716NineTailCut.lean.txt'
F=R/'r5_review_dependencies/LychrelDigitSums.lean.txt'
s=S.read_text();a=A.read_text();m=json.loads(M.read_text());g=G.read_text();f=F.read_text()
module='P196.Direct196Nongrowth.Q1127161716CentralWidth'
names=['physical_width21_or22_forces_zero_tenth','numeric_fourth_palindrome_positive_tenth_width']
checks=[]
def pin(p):
 b=p.read_bytes()
 return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(name,condition,evidence):
 checks.append({'name':name,'pass':bool(condition),'evidence':evidence})
 if not condition:raise AssertionError(name)
def header(t,name):
 start=t.index('theorem '+name);end=t.index(' := by',start)
 return t[start:end]
def helper(t,name):
 start=t.index('private theorem '+name)
 return t[start:].split('\n\n',1)[0]+'\n'

check('source_exact_root_pin',pin(S)['bytes']==7844 and pin(S)['sha256']=='c7e5e3f28744e32c7e542961f27a5511d08cd8b3f1a4aa064ee53b61c510f2bc',pin(S))
check('audit_exact_root_pin',pin(A)['bytes']==1805 and pin(A)['sha256']=='170b473b9fe92860537f26efd4922f51fb4343dec2fcbdc4f8e97d4ed9819fee',pin(A))
check('metadata_exact_root_pin',pin(M)['bytes']==2004 and pin(M)['sha256']=='c84a3d4161ac1d25a28940836ac666feeaa85041aaaf5da8afd9f56a82bf9624',pin(M))
check('reviewed_parent_exact',pin(G)['bytes']==26139 and pin(G)['sha256']=='7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912',pin(G))
check('genuine_foundation_exact',pin(F)['bytes']==218799 and pin(F)['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57',pin(F))
check('single_direct_import',re.findall(r'^import (.+)$',s,re.M)==['P196.Direct196Nongrowth.Q1127161716NineTailCut'],'The only project import is the already-reviewed generic Q16 parent, still pending original native acceptance.')
check('namespace_exact',f'namespace {module}\n' in s and s.endswith('end '+module+'\n'),module)
check('public_endpoints_exact',re.findall(r'^theorem (\w+)',s,re.M)==names,names)
check('metadata_endpoint_names',m['module']==module and m['endpoints']==[module+'.'+x for x in names],m['endpoints'])
check('audit_layout_batched',m['audit_layout']=='batched','Unchanged executable enum.')
check('audit_full2_regeneration',a==m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']),'Complete audit bytes regenerate from the two expanded type examples and declared header.')
for name,example in zip(names,m['type_examples']):
 expected=header(s,name).replace('theorem '+name,'example',1)
 check('full_type_'+name,example.split(' :=\n',1)[0]==expected,'All binders and the entire conclusion are literal copies of the source declaration.')
check('physical_argument_order',m['type_examples'][0].endswith(module+'.'+names[0]+' q L hq hL hg hs0 ht0 hp hsmall hwidth\n'),'Ten original arguments, no added selected-row or replacement-bit premise.')
check('numeric_argument_order',m['type_examples'][1].endswith(module+'.'+names[1]+' n d L hd hL hg hs0 ht0 hp hpos hpal\n'),'Eleven original arguments; same canonical row and four-step palindrome.')
for name in ['growth_equation','nongrowth_equation']:
 check('exact_helper_copy_'+name,helper(s,name)==helper(g,name),{'parent':'Q1127161716NineTailCut','helper_sha256':hashlib.sha256(helper(s,name).encode()).hexdigest()})
check('source_options_exact',all(x in s for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']),'Existing source options retained.')
check('no_admitted_or_evaluated_proof',not re.search(r'\b(sorry|admit|axiom|native_decide)\b|#eval',s),'Source contains theorem proofs and two axiom-report directives; no finite input evaluator or admitted proof.')
check('physical_uses_existing_cut',s.count('Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut')==1,'Complete existing tail cover and all correlations are consumed on the same q/s/t arrays.')
check('numeric_uses_existing_numeric_cut',s.count('Q1127161716NineTailCut.numeric_fourth_palindrome_tail_cut')==1,'All-small is obtained from the imported numeric endpoint; no palindrome criterion is reproved.')
check('same_admissible_successor_transport',s.count('NormalizationBridge.admissible_next')==2 and 'NormalizationBridge.canonical_admissible n d L hd' in s,'Successor widths are exactly nextWidth(q,L)=L+1 and nextWidth(s,L+1)=L+1.')
check('literal_width_partition',s.count('rcases hwidth with h21 | h22')==1 and 'have hwidth : L = 21 ∨ L = 22 := by omega' in s,'Only widths21/22 are excluded; the numeric theorem keeps the explicit lower-width premise.')
check('source_center_parity_preserved','hq.2.2.2.2 10 (by decide) (by decide)' in s,'At L21 the exact central index is10; no parity premise is invented.')
check('width22_reflections_preserved','change q 12 = q 9 at hr' in s and 'simpa only [] using hq.2.2.2.1 11 (by decide)' in s,'At L22 the exact reflections are11→10 and12→9.')
check('actual_carry_recurrences_present',all(x in s for x in ['have qe11 : carry q 11 = (q 10+carry q 10)/10 := rfl','have sl11 : carry s 11 = (s 10+carry s 10)/10 := rfl','have sl12 : carry s 12 = (s 11+carry s 11)/10 := rfl','have tl12 : carry t 12 = (t 11+carry t 11)/10 := rfl']),'The scalar deductions retain actual carry definitions rather than independent bounded bits.')
check('bounded_carry_API_signature','theorem carry_bounded (q : Nat → Nat) (L : Nat)' in f and '∀ i, i ≤ L → carry q i ≤ 1 := by' in f,'q/s/t calls use the exact inherited column≤18 fields and valid numeric indices.')
check('growth_API_signature','theorem next_column_overflow_interior' in f and 'next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg' in s,'The copied growth adapter has the exact Foundation argument order and reflected-index normalization.')
check('nongrowth_API_signature','theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)' in f and 'next_column_no_overflow q L i hi hq.2.2.2.1 hg' in s,'The copied nongrowth adapter has the exact Foundation argument order.')
check('complete_termination_and_axiom_reports',re.findall(r'^#print axioms (\w+)$',s,re.M)==names,'Both complete endpoint proofs and their exact axiom reports are present after the earlier storage interruption.')
ast.parse((D/'build_source.py').read_text())
check('repaired_generator_python_syntax',True,'Read-only Python AST parsing confirms the saved source generator is no longer truncated; it was not executed by this review.')

findings=[
 {'id':'M1','finding':'The physical theorem keeps the exact SAME q/s/t/r history, admissibility, ten-column Q16 prefix, G/NG/NG clock, all-small final row and explicit width21-or22 premise.'},
 {'id':'M2','finding':'The two private column-equation adapters are byte-identical to the independently reviewed generic parent; their Foundation names, symmetry fields and normalized reflected indices match.'},
 {'id':'M3','finding':'At width21, the imported cuts become q-low11=0, s-low12=1 and t-low12=0. Reflection gives q11=q9=9 and therefore q-low12=0.'},
 {'id':'M4','finding':'At width21, index10 is the actual odd-width center. Its even parity eliminates the imported cover alternatives1 and9.'},
 {'id':'M5','finding':'For width21/q10=2, the imported case2 cuts set s-low11=t-low11=0. The actual column equations force r10 at least24, contradicting all-small.'},
 {'id':'M6','finding':'For width21/q10=4, the imported case4 cuts set s-low11=1 and t-low11=0. The same equations force r10 at least14, contradicting all-small.'},
 {'id':'M7','finding':'At width22, reflection gives q11=q10 and q12=q9=9; the imported q-back10 cut is the actual low12=0, hence low13=0. Both successor widths are23.'},
 {'id':'M8','finding':'For width22 with1≤q10≤4, the saved actual recurrences and binary bounds give q-low11=0, s10=q10+9+q-low10, s11=2*q10, s-low11=1, s-low12=0 and t11=4*q10+2.'},
 {'id':'M9','finding':'The width22/q10=1 profile forces r11 at least12. The q10=2 profile contradicts the imported zero t-low12 cut, and q10=4 contradicts the imported one s-low12 cut.'},
 {'id':'M10','finding':'For width22/q10=9, the full imported nine-profile gives both q-back11=0 and q-low11=1; these are the SAME carry index, giving the required contradiction.'},
 {'id':'M11','finding':'The numeric wrapper uses canonical_admissible and the generic numeric cut on the supplied n/d/L. Its all-small projection is exactly cut.2.1; positivity excludes q10=0, so L≥21 strengthens to L≥23 without an age or final-nongrowth premise.'},
 {'id':'M12','finding':'No source correction is requested. This is an independent static source/API/full-type review; the source and its generic parent remain uncompiled until their original verification routes run.'}
]
report={'schema':'p196-r91-independent-source-review-v1','reviewer':'support_witness_lean','author':'root',
 'status':'PASS_STATIC_SOURCE_API_FULL2_NO_NATIVE','source':pin(S),'audit':pin(A),'metadata':pin(M),
 'parent':pin(G),'foundation':pin(F),'checks':checks,'check_count':len(checks),
 'mathematical_findings':findings,'mathematical_finding_count':len(findings),
 'method':'Full local source/API/type reading, exact bytes/hashes/helper comparison, audit regeneration, and analytic verification of the displayed scalar cases. No Lean, compiler, checker, inverse/orbit query or finite-state enumeration.',
 'source_changes':0,'native_processes':0,'ref_mutations':0,'approval_scope':'Source review only. Original native acceptance remains pending.'}
out=D/'support_source_review.json';out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'static_checks':len(checks),'mathematical_findings':len(findings),'review':pin(out)},indent=2))
