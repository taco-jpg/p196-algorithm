from pathlib import Path
import hashlib,json,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache')
D=R/'q_sixteen_minimum_width'
S=D/'ElevenSixFourteenQSixteenMinimumWidth.lean.txt';A=D/'ImportedAudit.lean.txt';M=D/'ENDPOINTS.json'
P=R/'q_sixteen_tail_attachment/ElevenSixFourteenQSixteenTailAttachment.lean.txt'
C=R/'q16_central_width/Q1127161716CentralWidth.lean.txt'
s=S.read_text();a=A.read_text();m=json.loads(M.read_text());p=P.read_text();c=C.read_text()
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenMinimumWidth'
name='actual196_q_sixteen_minimum_width';parent_name='actual196_q_sixteen_tail_attachment'
checks=[]
def pin(path):
 b=path.read_bytes();return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
 'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(name,ok,evidence):
 checks.append({'name':name,'pass':bool(ok),'evidence':evidence})
 if not ok:raise AssertionError(name)
def head(text,name):
 start=text.index('theorem '+name);end=text.index(' := by',start);return text[start:end]
ph=head(p,parent_name);sh=head(s,name)
delimiter=' :\n    let u :='
pp=ph.split(delimiter,1)[0][len('theorem '+parent_name):]
sp=sh.split(delimiter,1)[0][len('theorem '+name):]
mark='    let phi := carry R (L-11)\n'
parent_lets=ph[ph.index('    let u :='):ph.index(mark)+len(mark)]
parent_conclusion=ph[ph.index(mark)+len(mark):]
child_tail=sh[sh.index(mark)+len(mark):]
original_block=p[p.index('  have hhigh :'):p.index('  have hphysical :=')]
copied_block=s[s.index('    have hhigh :'):s.index('    have hsmall :=')]
normalized='\n'.join(line[2:] if line.startswith('  ') else line for line in copied_block.split('\n'))
check('source_exact_root_pin',pin(S)['bytes']==10092 and pin(S)['sha256']=='19c92a1179ad83d0b846d5f5342976cf57d683b7c4dc7c4180ce9ab3e1867344',pin(S))
check('audit_exact_root_pin',pin(A)['bytes']==4881 and pin(A)['sha256']=='41a0b04ac2fa8a1d283d695d10c72dcd5b4c98f401709d97588dba1dcd64097e',pin(A))
check('parent_source_exact',pin(P)['bytes']==14716 and pin(P)['sha256']=='17cc9aca239a3d9ebee385f8e2ac72213d3a17ce69577d118d040427d778f041',pin(P))
check('central_source_exact',pin(C)['bytes']==7844 and pin(C)['sha256']=='c7e5e3f28744e32c7e542961f27a5511d08cd8b3f1a4aa064ee53b61c510f2bc',pin(C))
check('all_public_binders_identical',pp==sp,'Every original supplied row, clock and palindrome binder is byte-identical.')
check('all_top_level_lets_identical',parent_lets==sh[sh.index('    let u :='):sh.index(mark)+len(mark)],'u/T/R/Q and eta/theta/phi are the same deterministic expressions.')
check('complete_parent_and_only_new_conclusion',child_tail=='    (\n'+parent_conclusion+'\n    ) ∧ (Q 5 = 16 → 23 ≤ L)','The entire parent conclusion is the first conjunct. Exactly one conditional width conclusion is appended.')
check('single_public_endpoint',re.findall(r'^theorem (\w+)',s,re.M)==[name],name)
check('exact_two_imports',re.findall(r'^import (.+)$',s,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment','P196.Direct196Nongrowth.Q1127161716CentralWidth'],'No additional dependency or proof assumption.')
check('metadata_module_endpoint',m['module']==module and m['endpoints']==[module+'.'+name],m['endpoints'])
check('full1_type_exact',m['type_examples'][0].split(' :=\n',1)[0]==sh.replace('theorem '+name,'example',1),'Entire fully expanded public type matches source.')
check('audit_regenerates_exactly',a==m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']),'Complete full1 audit bytes match the declared metadata recipe.')
check('batched_audit_enum',m['audit_layout']=='batched','Inherited executable layout preserved.')
check('full1_argument_order',m['type_examples'][0].endswith(module+'.'+name+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'),'Exact original public argument vector.')
check('copied_prefix_block_exact_after_indent',normalized==original_block,{'original_bytes':len(original_block.encode()),'child_bytes':len(copied_block.encode()),'per_line_indent_addition':2,'sha256':hashlib.sha256(original_block.encode()).hexdigest()})
check('copied_prefix_declared_pin_exact',len(original_block.encode())==4024 and hashlib.sha256(original_block.encode()).hexdigest()=='b653288383ba6a158f7b210180a019d217ffa1df8294340692dcc834cf29b6cc','The provenance copy pin is independently reconstructed from the reviewed parent.')
check('parent_called_once',s.count('ElevenSixFourteenQSixteenTailAttachment.actual196_q_sixteen_tail_attachment')==1,'New proof consumes the saved full parent once.')
check('parent_preserved_first','refine ⟨hsaved,?_⟩' in s,'No parent clauses are discarded or narrowed.')
check('exact_parent_projection_map',all(x in s for x in ['have hparent := hsaved.1','have hwidth := hsaved.2.1','have hattachment := hsaved.2.2 h16']),'P11, inherited width, and conditional full Q16 tail are projected from their original positions.')
check('all_small_projection_exact','have hsmall := hattachment.1.2.1' in s and 'change (∀ i, i < L+1 → W i ≤ 9) at hsmall' in s,'The generic tail first conjunct is W0=9 ∧ all-small ∧ remaining profile.')
check('positive_projection_exact','have hpositive := hattachment.2.1' in s and 'change 1 ≤ Q 10 at hpositive' in s,'The positive tenth coefficient follows immediately after the full generic tail conjunct.')
check('existing_lower_width_retained','have hL21 : 21 ≤ L := (hwidth hhigh).1' in s,'The assumed Q5=16 branch supplies the existing internal lower bound; no public width premise is added.')
check('central_API_argument_order','Q L hQ (by omega) hcQ hcS hcZ hprefix hsmall hcentral' in s,'Exact physical central-width endpoint arguments preserve the SAME Q,S,Z,W.')
check('central_partition_and_conflict','have hcentral : L = 21 ∨ L = 22 := by omega' in s and 'by_cases hwide : 23 ≤ L' in s,'Only the remaining two widths are ruled out using Q10=0 versus1≤Q10.')
check('only_one_central_call',s.count('Q1127161716CentralWidth.physical_width21_or22_forces_zero_tenth')==1,'No duplicate generic proof or new finite search.')
check('no_new_numeric_witness','iterPairs_representation' not in s and 'obtain ⟨e,' not in s,'Existing all-small is consumed directly; no replacement canonical witness is selected.')
check('no_admitted_or_native_proof',not re.search(r'\b(sorry|admit|axiom|native_decide)\b|#eval',s),'Source contains no admitted proof or finite evaluator.')
check('options_namespace_and_end',all(x in s for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']) and s.endswith('end '+module+'\n'),'Original source option limits and complete module ending retained.')
check('exact_single_axiom_directive',re.findall(r'^#print axioms (\w+)$',s,re.M)==[name],'Full1 axiom report is declared once.')
review_parent=R/'q_sixteen_tail_attachment/direct_source_review.json'
check('independent_parent_review_bound',pin(review_parent)['sha256']=='ec04ea1047d97996f032d09027808070fde4a5b5dd841022ecb4545a1fcedf30','Copied parent was independently reviewed by Direct42+12; this reviewer authored that parent but reviews root\'s new composition here.')
review_central=R/'q16_central_width/support_source_review.json'
check('central_review_bound',pin(review_central)['sha256']=='00c04ca40f9466283ffa87489168083a47e0fd9b527ae40af50af7219d20a02e','The separately root-authored physical endpoint was independently reviewed31+12.')
findings=[
 {'id':'M1','finding':'The new theorem has exactly the parent\'s public premises. Its first conjunct preserves the entire Q16 tail attachment, including every branch and the inherited width corollary.'},
 {'id':'M2','finding':'The 4024-byte SAME Q-prefix proof is copied exactly, with only two indentation spaces per line added. Its actual R carries, deterministic width transports and literal prefix are unchanged.'},
 {'id':'M3','finding':'Under Q5=16, hsaved.2.1 supplies L≥21. The conditional parent at hsaved.2.2 gives the full generic tail, all-small W and1≤Q10 at the stated projections.'},
 {'id':'M4','finding':'When L<23, the exact natural-number bounds leave L21 or22. The central-width endpoint uses the SAME Q,S,Z,W, actual clock and complete prefix to give Q10=0, contradicting the inherited positivity.'},
 {'id':'M5','finding':'The proof adds only the conditional L≥23 conclusion and does not strengthen any hypothesis or discard any parent conclusion. The wider case closes directly.'},
 {'id':'M6','finding':'No correction requested. The root composition and both source parents remain pending original native acceptance; this review is static source/API/full1 evidence only.'}
]
report={'schema':'p196-r91-independent-source-review-v1','reviewer':'support_witness_lean','author':'root',
 'status':'PASS_STATIC_ROOT_COMPOSITION_FULL1_NO_NATIVE','source':pin(S),'audit':pin(A),'metadata':pin(M),
 'parent_source':pin(P),'central_source':pin(C),'independence':'Reviewer authored the copied parent, whose independent review is Direct42+12. This review independently assesses root\'s new public wrapping, projections and composition, and verifies the copied bytes without claiming a second independent review of the reviewer\'s own proof.',
 'checks':checks,'check_count':len(checks),'mathematical_findings':findings,'mathematical_finding_count':len(findings),
 'source_changes':0,'native_processes':0,'inverse_orbit_queries':0,'ref_mutations':0,
 'method':'Full local source/type/API reading, exact hash and copy comparisons, full1 audit regeneration, and analytic assessment of the new composition. No Lean/compiler/checker or original-proof execution.'}
out=D/'support_source_review.json';out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'mathematical_findings':len(findings),'review':pin(out)},indent=2))
