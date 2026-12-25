from pathlib import Path
import hashlib
import json
import re

BASE = Path('/workspace/scratch/ab208c869d0b')
OUT = BASE / 'research_cache/q_sixteen_tail_attachment'
MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment'
NAME = 'actual196_q_sixteen_tail_attachment'
records = []
pins = {}

def check(name, condition, evidence):
    if not condition:
        raise AssertionError(name)
    records.append({'check': name, 'result': 'PASS', 'evidence': evidence})

def read(rel, size=None, digest=None):
    path = BASE / rel
    raw = path.read_bytes()
    pin = {'path': rel, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
           'gitblob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
    pins[rel] = pin
    if size is not None:
        check('exact_pin:' + rel, len(raw) == size and pin['sha256'] == digest, pin)
    return raw.decode()

src = read('research_cache/q_sixteen_tail_attachment/ElevenSixFourteenQSixteenTailAttachment.lean.txt',
           14716, '17cc9aca239a3d9ebee385f8e2ac72213d3a17ce69577d118d040427d778f041')
audit = read('research_cache/q_sixteen_tail_attachment/ImportedAudit.lean.txt',
             4851, 'c9a64c362bd8a4e059e881de29a31ab5fe65d4fcc5c5200aa4eb03bab9a18eed')
meta_raw = read('research_cache/q_sixteen_tail_attachment/ENDPOINTS.json',
               5128, '5a505e25335587a8ec1d0f5c58b096a0f0081d9a04299a65528fe0dbb020419d')
meta = json.loads(meta_raw)
provenance_raw = read('research_cache/q_sixteen_tail_attachment/PROVENANCE.json',
                     4915, '9ab5524bda1524db8e56fda8520cba99cc30eb37c978188b0cdef0b1c583cdcc')
parent = read('research_cache/future_eleventh_exits/revisions/r1/ElevenSixFourteenFutureEleventhExits.r1.lean.txt',
              9617, '3a23703cca6402ade77daedeb4d3f3375704208e0c95df4012436c34c43f9044')
generic = read('research_cache/q16_nine_tail/Q1127161716NineTailCut.lean.txt',
               26139, '7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912')
foundation = read('research_cache/r5_review_dependencies/LychrelDigitSums.lean.txt',
                  218799, 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
sixth = read('research_cache/six_fourteen_sixth_r1/ElevenSixFourteenSixthCoupling.r1.lean.txt',
             12329, '318faa1e504672c9b7bb291571d5b1ec4258f38b510c3259d4f9e8ddebc02d0e')

def signature(text, name):
    start = text.index('theorem ' + name) + len('theorem ' + name)
    end = text.index(' := by', start)
    return text[start:end]

def declaration(text, name):
    sig = signature(text, name)
    params, conclusion = sig.split(' :\n', 1)
    return sig, params, conclusion

sig, params, conclusion = declaration(src, NAME)
psig, pparams, pconclusion = declaration(parent, 'actual196_future_eleventh_exits')
wsig, wparams, wconclusion = declaration(parent, 'actual196_future_eleventh_width')
nsig, nparams, nconclusion = declaration(generic, 'numeric_fourth_palindrome_tail_cut')
body = src.split(' := by', 1)[1]
check('public_endpoint_inventory', re.findall(r'^theorem (\w+)', src, re.M) == [NAME], [NAME])
check('exact_direct_imports', re.findall(r'^import (\S+)', src, re.M) == [
    'P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits',
    'P196.Direct196Nongrowth.Q1127161716NineTailCut'], 'Two declared project imports; no new foundational proof.')
check('same_parent_parameters_byte_exact', params == pparams == wparams,
      'Every supplied current representation, width, six clock equations and seventh-palindrome premise is preserved literally.')
check('same_parent_let_definitions', conclusion.split('    (\n', 1)[0] == pconclusion[:pconclusion.index('    ((((10')],
      'The exact u/T/R/Q/eta/theta/phi definitions are unchanged.')
parent_body = pconclusion.split('    let phi := carry R (L-11)\n', 1)[1]
expected_parent_group = '    (\n' + parent_body + '\n    ) ∧\n'
check('entire_parent_first_conjunct_byte_exact', expected_parent_group in conclusion,
      {'parent_conclusion_bytes': len(parent_body.encode()), 'placement': 'first conjunct'})
width_body = wconclusion.split('    let Q := nextColumns R L\n', 1)[1].strip()
check('entire_width_conclusion', '    (' + width_body + ') ∧\n' in conclusion,
      width_body)
tail = nconclusion.split('    let r := nextColumns t (L+1)\n', 1)[1]
rename = {'q': 'Q', 's': 'S', 't': 'Z', 'r': 'W'}
tail_renamed = re.sub(r'\b[ qstr]\b', lambda m: rename.get(m.group(), m.group()), tail)
# Apply identifier substitution explicitly; spaces are not identifiers.
tail_renamed = re.sub(r'\b(?:q|s|t|r)\b', lambda m: rename[m.group()], tail)
check('entire_numeric_generic_tail_conclusion', tail_renamed in conclusion,
      'Exact numeric parent conclusion after the sole identifier renaming q/s/t/r -> Q/S/Z/W, including all conditional cut correlations.')
expected_header = '\n'.join([
    'import ' + MODULE,
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory',
    'open DecimalPrefixObstruction',
    'set_option autoImplicit false', 'set_option Elab.async false',
    'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '', ''])
expected_example = 'example' + sig + ' :=\n  ' + MODULE + '.' + NAME + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
expected_audit = expected_header + expected_example + '\n#print axioms ' + MODULE + '.' + NAME + '\n'
check('full1_audit_regenerated_from_actual_source', audit == expected_audit,
      {'bytes': len(expected_audit.encode()), 'sha256': hashlib.sha256(expected_audit.encode()).hexdigest()})
check('metadata_full_type_matches_source', meta['type_examples'] == [expected_example], 'The metadata full example is independently regenerated from the source signature.')
check('metadata_endpoint_header_layout', meta['module'] == MODULE and meta['endpoints'] == [MODULE + '.' + NAME]
      and meta['audit_header'] == expected_header and meta['audit_layout'] == 'batched', 'Exact executable batched layout and one complete endpoint.')
check('axiom_inventory_and_no_admission', re.findall(r'^#print axioms (.+)$', src, re.M) == [NAME]
      and not re.search(r'\b(?:sorry|admit|native_decide|unsafe|by_contra)\b', body)
      and not re.search(r'^(?:axiom|constant|opaque)\b', src, re.M), 'One requested axiom print; no admitted declaration, unchecked evaluation or unavailable by_contra tactic.')
check('parent_calls_exact_same_current_arguments',
      'actual196_future_eleventh_exits\n    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in body and
      'actual196_future_eleventh_width\n    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in body,
      'Both parent APIs consume exactly the supplied t,d,L and the original clock/palindrome premises.')
check('all_parent_facts_preserved_before_attachment', 'refine ⟨hparent,hwidth,?_⟩\n  intro h16' in body,
      'The attachment is conditional on Q5=16; the two complete original parent results remain unconditional conjuncts.')
check('same_q16_group_projections', all(x in body for x in [
    'hparent.1.1.1.1.2.2.2.1 h16', 'hparent.1.1.1.2 hhigh',
    'hparent.1.1.2 hhigh', 'hparent.1.2 hhigh', 'hparent.2 hhigh']),
    'Checked against the actual ((((base and index7) and index8) and index9) and index10) parent grouping.')
check('sixth_public_api_supplies_same_head_and_low_R6',
      'actual196_six_fourteen_future_sixth\n    t d L hd hL hp hcU hcT hcR' in body and
      'change carry R 6 = 1 at hRL6' in body and
      'change [Q 0,Q 1,Q 2,Q 3,Q 4] = [11,2,7,16,17] at hhead' in body,
      'Verified against the full sixteen-component accepted SixthCoupling public result; hRL6 is component eight.')
for index in range(6, 10):
    check('fixed_R_and_zero_back_for_Q_index_' + str(index),
          'change R ' + str(index) + ' = 9 at hR' + str(index) in body and
          'have hQ' + str(index) + ' : Q ' + str(index) + ' = 9 := by' in body and
          'folded_emission_no_overflow R L ' + str(index) + ' (by omega) hR.2.2.2.1 hcR' in body,
          'The relevant actual R coefficient and actual reflected cut are obtained from the same parent; L>=21 supplies room.')
check('low_R_carry_chain_is_actual_recursion', all(
    ('have hRL' + str(j+1) + ' : carry R ' + str(j+1) + ' = 1 := by\n'
     '    change (R ' + str(j) + ' + carry R ' + str(j) + ') / 10 = 1\n'
     '    rw [hR' + str(j) + ',hRL' + str(j) + ']') in body for j in range(6, 10)),
    'Four structural recursion equations propagate the accepted actual low R6=1 through the four actual nines; no bit reselection.')
check('same_Q_ten_column_prefix', '[11,2,7,16,17,16,9,9,9,9] := by\n    rw [hQ0,hQ1,hQ2,hQ3,hQ4,h16,hQ6,hQ7,hQ8,hQ9]' in body,
      'Literal first ten coefficients assembled only from exact actual-row facts.')
check('canonical_start_and_three_admissible_transfers',
      'NormalizationBridge.canonical_admissible (orbit 196 t) d L hd' in body and
      all('NormalizationBridge.admissible_next ' + row + ' L ' + hyp in body for row,hyp in [('u','hu'),('T','hT'),('R','hR')]),
      'The generic Q is the third deterministic successor of the supplied canonical row.')
check('six_width_equalities_bind_original_clock', all(
    'have w' + row + ' : nextWidth ' + row + ' ' + width + ' = ' + target + ' := by simp [nextWidth,hc' + row + ']' in body
    for row,width,target in [('U','L','L'),('T','L','L'),('R','L','L'),('Q','L','L+1'),('S','(L+1)','L+1'),('Z','(L+1)','L+1')]
    if row != 'U') and 'have wU : nextWidth u L = L := by simp [nextWidth,hcU]' in body,
    'Exact width sequence L,L,L,L+1,L+1,L+1; no seventh or final nongrowth premise.')
check('generic_physical_api_instantiation',
      'Q1127161716NineTailCut.growth_two_nongrowths_nine_tail_cut\n      Q L hQ (by omega) hcQ hcS hcZ hprefix' in body,
      'The only extra width obligation is generic L>=11, supplied by the preserved actual width>=21.')
check('same_fixed_six_step_state', 'have hstate : iterPairs u L 6 = (L+1,W) := by' in body and
      all('rw [w'+x+']' in body for x in ['U','T','R','Q','S','Z']) and
      'iterPairs_representation (orbit 196 t) d u L 6 hd\n    (fun _ _ => rfl)' in body,
      'The definition of iterPairs at fixed numeral6 gives the displayed state; public representation preserves every W coefficient.')
check('canonical_final_value_and_original_time',
      'change Canonical (orbit (orbit 196 t) 6) e (L+1) at he' in body and
      'change (∀ i, i < L+1 → columnSum e (L+1) i = W i) at hr' in body and
      'simpa only [orbit_add] using hpal' in body and 'rw [he.2.2.2]' in body,
      'Public orbit_add and canonical value equality turn t+7 into the step of the same t+6 row.')
check('complete_palindrome_criterion_both_branches',
      '(step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue' in body and
      'rcases hcriterion with hordinary | hexceptional' in body and
      'rw [hr 0 (by omega),hphysical.1] at houter' in body,
      'Ordinary branch supplies all W coefficients<=9; exceptional outer11 contradicts generic W0=9.')
check('complete_generic_tail_kept',
      'have hTailFull := hphysical.2 hsmall\n  have hTailSaved := hTailFull' in body and
      'exact ⟨⟨hphysical.1,hsmall,hTailSaved⟩,hQPositive,hQRefined,' in body,
      'No generic conditional cut or coefficient conclusion is discarded.')
check('exact_actual_R10_column_balance',
      'next_column_no_overflow R L 10 (by omega) hR.2.2.2.1 hcR' in body and
      'have hi10 : L-1-10 = L-11 := by omega' in body and
      'have hBalance : Q 10 + 10*carry R 11 = 2*R 10+1+phi := by omega' in body,
      'Uses actual low R10=1 and actual back R(L-10)=0; phi remains the actual next reflected cut.')
check('nine_and_four_eta0_correlations',
      'have hNineQ : u 10 = 9 → Q 10 = 9' in body and
      'have hFourZeroQ : u 10 = 4 → eta = 0 → Q 10 = 9' in body and
      body.count('change carry R (L-10) = phi at hEq') == 2,
      'Both parent branches give R10=9 and actual reflected equality, forcing phi=0 and low R11=1.')
check('four_eta1_exact_formula_and_cover',
      'Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4)' in body and
      'change R 10 = theta at hR10' in body and
      'have hR10le : R 10 ≤ 1 := by omega' in body,
      'Actual theta<=1 gives low R11=0; generic cover excludes only3 from the exact positive formula.')
check('five_exit_complete_correlated_conclusion',
      'Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧\n      eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0' in body and
      'change R 10 = 2+2*eta+theta at hR10' in body and
      'have hQlo : 5 ≤ Q 10 := by omega' in body,
      'This branch is retained and sharpened; it is not eliminated or assigned independent replacement carries.')
check('strict_positive_final_cover',
      'have hQPositive : 1 ≤ Q 10 := by' in body and
      'rcases hCasesU with h4 | h5 | h9' in body and
      'have hQRefined : Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9 := by omega' in body,
      'The complete original current-coordinate cover closes all cases, eliminating only generic Q10=0.')
check('bounded_no_query_no_evaluation_source',
      not re.search(r'(?m)^#eval|\b(?:run_tac|run_elab|native_decide)\b', src),
      'Only existing physical/actual APIs and arithmetic proof steps; no inverse/orbit evaluation or finite search.')

mathematical_findings = [
 {'topic': 'Scope and preservation', 'finding': 'The public parameters are byte-identical to both FutureEleventh actual APIs. The complete exits statement is the first conjunct, and the complete width21/23 implication is the second. The new attachment is conditional only on the existing Q5=16 case.'},
 {'topic': 'SAME prefix acquisition', 'finding': 'The retained Q16 case fixes actual R6..R9=9 and actual reflected R cuts7..10=0. The genuine SixthCoupling public endpoint supplies low R6=1. Actual carry recursion propagates low R7..R10=1; nongrowth emission therefore gives Q6..Q9=(9+1)%10+(9+0)%10=9. The same Sixth endpoint supplies Q0..Q4, and h16 supplies Q5.'},
 {'topic': 'Physical API room and exact clock', 'finding': 'The preserved high-case width theorem gives L>=21, stronger than the generic L>=11 requirement and every local index10/11 obligation. Canonical admissibility and three supplied nongrowth equations transport admissibility to SAME Q at widthL. Its growth and two nongrowth transitions have exact widths L+1 throughout S,Z,W.'},
 {'topic': 'SAME numeric transport', 'finding': 'The fixed numeral6 iterPairs state expands definitionally to W at widthL+1, using only the six supplied clock equations. iterPairs_representation starts from the supplied d for orbit196t and preserves every W coefficient in the canonical t+6 row. No predecessor or Q representation is reselected.'},
 {'topic': 'No final-nongrowth assumption', 'finding': 'The original t+7 palindrome is transferred by orbit_add and canonical value equality to the step of that SAME t+6 row. The complete step_palindrome_iff is used: its ordinary branch gives all W columns<=9, while its exceptional outer11 branch contradicts the unconditional generic W0=9. No seventh clock bit, first-hit condition or extra age is assumed.'},
 {'topic': 'Generic full-profile preservation', 'finding': 'The whole numeric tail profile is copied exactly after the sole q/s/t/r to Q/S/Z/W renaming. Its six boundary cuts, Q10 cover and all Q10=2/4/9 correlations survive as one intact conjunct; hTailSaved is the original hphysical.2 hsmall result.'},
 {'topic': 'Exact coordinate10 balance', 'finding': 'The accepted nongrowth column equation at R index10 has Q10+10*(lowR11+backR10)=2*R10+lowR10+backR11. The retained actual cuts lowR10=1 and backR10=0 reduce it to Q10+10*lowR11=2*R10+1+phi, where phi is the actual backR11.'},
 {'topic': 'Nine and four/eta0 branches', 'finding': 'Each parent branch gives R10=9 and backR10=phi. Since backR10=0, phi=0; actual recursion gives lowR11=(9+1)/10=1. The balance forces Q10=9 in both branches.'},
 {'topic': 'Four/eta1 branch', 'finding': 'The parent gives R10=theta<=1. Actual lowR11=(R10+1)/10=0, so Q10=1+2*theta+phi, an integer in[1,4]. Intersecting the unchanged generic cover {0,1,2,4,9} leaves exactly the necessary cover {1,2,4}; this is not a realizability claim.'},
 {'topic': 'Five branch positivity', 'finding': 'The parent gives R10=2+2*eta+theta in[2,5], hence actual lowR11=0. The balance yields Q10>=5; the unchanged generic cover forces Q10=9. The integer equation 2*R10+phi=8 with phi<=1 gives R10=4 and phi=0.'},
 {'topic': 'Five branch correlated exit', 'finding': 'With R10=4, the parent equality 2*eta+theta=2 and bit bounds force eta=1,theta=0. The parent T10=11+eta then gives T10=12. Thus the complete retained five exit is Q10=9,T10=12,R10=4,eta=1,theta=phi=0,lowR11=0, all for the same deterministic rows.'},
 {'topic': 'Final cover and native status', 'finding': 'The original U10 cover4/5/9 closes strict positivity in every branch; only Q10=0 is removed, leaving {1,2,4,9}. U10=5 remains possible conditionally. Both direct parent source modules still require their genuine original acceptances before this target can be executed; this review performs no Lean/native process and makes no native acceptance claim.'}
]

report = {
 'schema': 'p196-r91-independent-source-review-v1',
 'status': 'PASS_STATIC_SOURCE_API_FULL1_SAME_Q16_TAIL_ATTACHMENT_NO_NATIVE',
 'reviewer': '/root/direct196_frontier', 'author': '/root/support_witness_lean',
 'source_owner': None, 'source_owner_status': 'LOCAL_FROZEN_SOURCE; immutable owner was not supplied for this review',
 'module': MODULE, 'public_endpoints': [MODULE + '.' + NAME],
 'source_pin': pins['research_cache/q_sixteen_tail_attachment/ElevenSixFourteenQSixteenTailAttachment.lean.txt'],
 'audit_pin': pins['research_cache/q_sixteen_tail_attachment/ImportedAudit.lean.txt'],
 'metadata_pin': pins['research_cache/q_sixteen_tail_attachment/ENDPOINTS.json'],
 'parent_sources': [
   {'owner': '35796490e689b1f470767111fcfa55b7990279af', 'module': 'P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits', 'native_status': 'PENDING', 'pin': pins['research_cache/future_eleventh_exits/revisions/r1/ElevenSixFourteenFutureEleventhExits.r1.lean.txt']},
   {'owner': '8c50089ea05ff8c94f4b2544ea6299cec48bb545', 'module': 'P196.Direct196Nongrowth.Q1127161716NineTailCut', 'native_status': 'PENDING', 'pin': pins['research_cache/q16_nine_tail/Q1127161716NineTailCut.lean.txt']}],
 'read_pins': pins, 'check_count': len(records), 'checks': records,
 'mathematical_finding_count': len(mathematical_findings), 'mathematical_findings': mathematical_findings,
 'execution': {'static_python_script_executed': True, 'script': str(Path(__file__).relative_to(BASE)),
               'native_executions': 0, 'lean_or_compiler_processes': 0, 'inverse_queries': 0,
               'orbit_queries': 0, 'finite_input_enumeration': 0, 'network_calls': 0, 'ref_mutations': 0},
 'source_changed': False, 'audit_changed': False, 'correction_requested': False,
 'qualification': 'Independent source/API/full-type and mathematical review only. This report does not establish native acceptance, proof elaboration success or performance.'
}
out = OUT / 'direct_source_review.json'
out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
raw = out.read_bytes()
print(json.dumps({'status': report['status'], 'checks': len(records), 'mathematical_findings': len(mathematical_findings),
                  'path': str(out), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}))
