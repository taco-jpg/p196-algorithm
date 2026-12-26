#!/usr/bin/env python3
"""Independent static review of Support's new consumer; no Lean execution."""
import hashlib
import json
import pathlib
import re

ROOT = pathlib.Path('/workspace/scratch/ab208c869d0b')
HERE = ROOT / 'research_cache/verification_route/u4_no_two_source_review'
PACKET = ROOT / 'research_cache/u4_following_no_two/SOURCE_PACKET.json'

def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

checks = []
def ck(name, condition, evidence=None):
    if not condition:
        raise AssertionError(name)
    row = {'name': name, 'passed': True}
    if evidence is not None:
        row['evidence'] = evidence
    checks.append(row)

def declaration(text, name, kind='theorem'):
    start = text.index(kind + ' ' + name)
    stop = text.index(' := by', start)
    return text[start:stop]

def definition(text, name):
    start = text.index('def ' + name)
    m = re.search(r'^\s*(?:private theorem|theorem|def|#print|end)\b',
                  text[start + 4:], flags=re.M)
    stop = start + 4 + m.start() if m else len(text)
    return text[start:stop].rstrip() + '\n'

def top_split(text, symbol):
    pieces, level, start = [], 0, 0
    for i, c in enumerate(text):
        if c in '([{':
            level += 1
        elif c in ')]}':
            level -= 1
            if level < 0:
                raise AssertionError('unbalanced delimiters')
        elif c == symbol and level == 0:
            pieces.append(text[start:i].strip())
            start = i + 1
    if level:
        raise AssertionError('unbalanced delimiters')
    return pieces + [text[start:].strip()]

raw = PACKET.read_text()
p = json.loads(raw)
f = p['files']
ck('Complete immutable new-consumer packet identity', pin(raw) == {
    'bytes':193959, 'sha256':'916e632172d2bf12f172b9c5e9617c8bea88f597715ff4ab102568d5610fdd54',
    'git_blob':'a9d56cb82f89abfba7162b4b0bca28f01ed1944f'})
ck('Exactly seventeen complete file bodies', len(f) == p['file_count'] == 17)
ck('File-pin names equal complete body names', set(f) == set(p['file_pins']))
for name, body in f.items():
    for field, value in pin(body).items():
        ck('File ' + name + ': ' + field, p['file_pins'][name][field] == value)
ck('Source-only packet has no immutable owner claim', p['source_owner'] is None)
ck('Packet declares zero native executions', p['native_executions'] == 0)
ck('Packet declares zero ref mutations', p['ref_mutations'] == 0)
ck('Packet requests exactly one expanded type audit', p['full_type_audits'] == 1)

MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineNoTwo'
PARENT = 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing'
WRAPPER = 'P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion'
NAME = 'same_rows_swapped_r_four_nine_following_without_two'
OLD = 'same_rows_swapped_r_four_nine_following'
s = f['ElevenSixFourteenSwappedRFourNineNoTwo.lean.txt']
a = f['ImportedAudit.lean.txt']
parent = f['context/FourNineFollowing.r1.lean.txt']
old_audit = f['context/FourNineFollowing.ImportedAudit.lean.txt']
wrapper = f['context/OrdinaryTwoExitExclusion.lean.txt']
meta = json.loads(f['ENDPOINTS.json'])
construction = json.loads(f['CONSTRUCTION.json'])

for name, body, n, sha in [
    ('New source',s,6796,'45d8ac388f9b2b583dfb931a27a168efd72a3d576bed01e37665aa2672aa20ae'),
    ('Full expanded new audit',a,16966,'959cb3f38db19e33106dac3cd96100d54265da65aad003ab19d63cfa052f4975'),
    ('Exact supplied parent R1',parent,37220,'85a3466295514697a2f1f2a9a0c8547e4ca19afface219ac345e7b32830f1c4f'),
    ('Exact previously reviewed parent audit',old_audit,15726,'e82ed8ed3baffd462cb7954f0d41afd9e9a15ca13128b862b04cdebe206d9fcd'),
    ('Exact reusable ordinary wrapper',wrapper,4690,'90a821309b7089f317d3fc0a8d1e0e7fcb226d7ab40b4ae3afe9c3c626f2767f')]:
    ck(name + ' bytes', pin(body)['bytes'] == n)
    ck(name + ' SHA256', pin(body)['sha256'] == sha)

root_custody = json.loads((HERE/'ROOT_PARENT_REVIEW_CUSTODY.json').read_text())
root_raw = root_custody['content']
root_review = json.loads(root_raw)
ck('Independent Root parent review is exact immutable raw', pin(root_raw) == root_custody['pin'])
ck('Root parent review blob matches authoritative review', pin(root_raw)['git_blob'] == '6f5749c2ebc49f3eac615a09f4e14cb1c59ea47d')
ck('Root review preserves the same full parent audit', root_review['audit'] == pin(old_audit))
ck('Root independent parent review has seventeen mathematical findings', len(root_review['findings']) == 17)
delta_path = ROOT/'research_cache/verification_route/u4_r1_review/verification_source_r1_review.json'
delta_raw = delta_path.read_text()
delta = json.loads(delta_raw)
ck('Prior independent R1 delta review has exact immutable identity', pin(delta_raw)['git_blob'] == '6f40ef4801cb3fc8a1a3cc6076a8fb11698316b0')
ck('Prior delta review binds exact current parent source', delta['source'] == pin(parent))
ck('Prior delta review binds exact unchanged parent audit', delta['audit'] == pin(old_audit))
ck('Parent original authorship disclosed as this reviewer', delta['original_source_author'] == 'verification_route')
ck('Original full parent independent reviewer is Root', delta['original_full_source_reviewer'] == 'root')
ck('Parent R1 repair author is Root', delta['repair_author'] == 'root')
ck('Prior repair delta scope is fifty checks plus eight findings', delta['check_count'] == 50 and delta['finding_count'] == 8)
wrapper_packet = json.loads((ROOT/'research_cache/verification_route/u5_q4_source_review/ORDINARY_TWO_API_PACKET.json').read_text())
ck('Ordinary wrapper equals separately obtained existing API source',
   wrapper == wrapper_packet['files']['Q1127161716OrdinaryTwoExitExclusion.lean.txt']['content'])

old_header = declaration(parent, OLD)
header = declaration(s, NAME)
marker = '    ∃ r,'
ck('Old selected-witness marker is unique', old_header.count(marker) == 1)
params, old_result = old_header[len('theorem '+OLD):].split(marker)
ck('Entire original public parameter block is retained verbatim', header[len('theorem '+NAME):].split(marker)[0] == params)
ck('Embedded parameter construction body is exact', f['PARAMETERS.txt'] == params)
ck('Embedded selected-r parent result is exact', f['ORIGINAL_SELECTED_R_BODY.txt'] == old_result)
Q = 'nextColumns (nextColumns (nextColumns u L) L) L'
extra = ('      (u (i+r+1)=4 →\n'
         f'        {Q} (i+r+1)=9 →\n'
         '        let j := (i+r+1)+1\n'
         f'        let Q := {Q}\n'
         '        j+1<L ∧ Q j≠2 ∧ FourNineFollowingWithoutTwo u L j)')
expected_header = 'theorem '+NAME+params+marker+' ('+old_result+') ∧\n'+extra
ck('Exact full public statement retains parent inside the SAME r', header == expected_header)
ck('No second existential selected witness appears', header.count('∃ r,') == 1)
ck('Exactly original public premise count', len(re.findall(r'^    \(h\w+\s*:',params,re.M)) == len(re.findall(r'^    \(h\w+\s*:',header,re.M)))

old_def = definition(parent, 'FourNineFollowingTuples')
new_def = definition(s, 'FourNineFollowingWithoutTwo')
old_body = old_def.split(' : Prop :=\n',1)[1]
new_body = new_def.split(' : Prop :=\n',1)[1]
pos = old_body.index('  (u j=')
lets = old_body[:pos]
ck('New tuple definition has identical T/R/Q aliases', new_body.startswith(lets))
old_rows = top_split(old_body[pos:].strip(), '∨')
new_rows = top_split(new_body[len(lets):].strip(), '∨')
ck('Original tuple alternatives number six', len(old_rows) == 6)
ck('Retained tuple alternatives number five', len(new_rows) == 5)
kept = [0,1,3,4,5]
for n, old_index in enumerate(kept):
    ck('Retained complete tuple row '+str(n)+' is exact old row '+str(old_index),new_rows[n] == old_rows[old_index])
    terms = top_split(new_rows[n][1:-1], '∧')
    prior_terms = top_split(old_rows[old_index][1:-1], '∧')
    ck('Tuple row '+str(n)+' contains four values plus six actual carries',len(terms) == 10)
    for j, term in enumerate(terms):
        ck('Tuple row '+str(n)+' conjunct '+str(j)+' preserved',term == prior_terms[j])
ck('Removed row is exactly (5,10,0,2)',top_split(old_rows[2][1:-1],'∧')[:4] == ['u j=5','T j=10','R j=0','Q j=2'])
ck('Original removed tuple has exactly the specified six carry constraints',top_split(old_rows[2][1:-1],'∧')[4:] == [
    'carry u (L-(j+1))=0','carry T (L-(j+1))=0','carry R (L-(j+1))=1',
    'carry u (j+1)=0','carry T (j+1)=1','carry R (j+1)=0'])
ck('Exactly one Q_j=2 row existed',sum('Q j=2' in row for row in old_rows) == 1)
ck('No retained row asserts Q_j=2',all('Q j=2' not in row for row in new_rows))
ck('Odd-center Q_j=1 row is retained intact',new_rows[1] == old_rows[1] and 'u j=5 ∧ T j=10 ∧ R j=0 ∧ Q j=1' in new_rows[1])
ck('Old six-row body retained as documentary exact source',f['ORIGINAL_SIX_TUPLES.txt'] == old_def)
ck('New five-row documentary body is exact',f['RETAINED_FIVE_TUPLES.txt'] == new_def)
ck('Author row-index metadata agrees with independently parsed projection',construction['kept_row_indices_zero_based'] == kept and construction['removed_row_index_zero_based'] == 2)

call_args = 'f F a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hi0 hf hFA hfg hfa hBeforeCenter hframe'
proof_start = s.index(' := by',s.index('theorem '+NAME))+len(' := by\n')
proof_end = s.index('\n#print axioms ',proof_start)
proof = s[proof_start:proof_end].rstrip()+'\n'
ck('Documentary full public proof equals source',proof == f['PUBLIC_PROOF.txt'])
ck('Parent call passes every exact original row/width/premise',
   'ElevenSixFourteenSwappedRFourNineFollowing.'+OLD+'\n      '+call_args in proof)
ck('Same selected r and hParent used in output', 'refine ⟨r,hParent,?_⟩' in proof)
ck('Only the existing U4/Q9 conditional is consumed','intro hFour hNine' in proof and 'hFollowingAt hFour hNine' in proof)
ck('Following ordinary ports/profile/tuples come from the same parent',
   'obtain ⟨_hv,hjHalf,_hIncoming,hPorts,hPoint,hTuples,_hEProfile,_hCenter⟩ := hFollowing' in proof)
room_header = declaration(s, 'following_next_room', 'private theorem')
ck('Room lemma premises contain only two exact widths and weak half bound',
   room_header == 'private theorem following_next_room (A E L j : Nat)\n    (hAE : E=A+1) (hEL : L=E+1) (hj : j≤A/2) : j+1<L')
ck('Derived room is used at exact selected following index',
   'let j := (i+r+1)+1' in proof and 'following_next_room A E L j hAE hEL hjHalf' in proof)
ck('Lower index bound is internally derived',
   'have hj0 : 1≤j := Nat.succ_le_succ (Nat.zero_le (i+r+1))' in proof)
for row, name, width_clock, admissible in [
    ('u','U','hU0','hu'),('T','T','hT0','hTAdm'),('R','R','hR0','hRAdm')]:
    ck('Exact '+name+' nongrowth width identity',
       'have w'+name+' : nextWidth '+row+' L=L := by simp [nextWidth,'+width_clock+']' in proof)
    ck('Actual next-row admissibility from '+row,
       'simpa only [w'+name+'] using NormalizationBridge.admissible_next '+row+' L '+admissible in proof)
for change in [
    'change carry T L=0 at hT0','change carry R L=0 at hR0','change carry Q L=1 at hQg',
    'change carry (nextColumns Q L) (L+1)=0 at hS0',
    'change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0',
    'change OrdinaryNinePorts Q L j at hPorts','change OrdinaryNineStepProfile Q L j at hPoint',
    'change FourNineFollowingTuples u L j at hTuples']:
    ck('Exact local API normalization: '+change, change in proof)
ck('Clock aliases normalized before width simplifications',proof.index('change carry R L=0') < proof.index('have wU'))
wrapper_header = declaration(wrapper,'ordinary_two_exit_impossible')
wrapper_expected = '''theorem ordinary_two_exit_impossible
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : OrdinaryNinePorts q L j)
    (hpoint : OrdinaryNineStepProfile q L j)
    (htwo : q j=2) : False'''
ck('Existing ordinary wrapper complete public API matches expected use',wrapper_header == wrapper_expected)
exact_wrapper_call = '''Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible
      Q L j hQAdm hj0 hNext hQg hS0 hZ0
      (hSmall (j+1) (Nat.lt_trans hNext (Nat.lt_succ_self L))) hPorts hPoint hTwo'''
ck('Wrapper application has every same-row clock/port/full profile premise',exact_wrapper_call in proof)
ck('W-small bound specialized to the required j+1',
   '(hSmall (j+1) (Nat.lt_trans hNext (Nat.lt_succ_self L)))' in proof)
ck('Complete conclusion has derived room plus Q2 exclusion plus five cases',
   'exact ⟨hNext,hNoTwo,remove_two_tuple u L j hTuples hNoTwo⟩' in proof)
remove_start = s.index('private theorem remove_two_tuple')
remove_end = s.index('\ntheorem '+NAME,remove_start)
remove = s[remove_start:remove_end]
ck('Private projection splits exactly six original branches',
   'rcases hAll with h0 | h1 | h2 | h3 | h4 | h5' in remove)
ck('Removed branch contradicts exactly fourth conjunct Q_j=2',
   'exact False.elim (hNoTwo h2.2.2.2.1)' in remove)
for branch in ['Or.inl h0','Or.inr (Or.inl h1)','Or.inr (Or.inr (Or.inl h3))',
               'Or.inr (Or.inr (Or.inr (Or.inl h4)))','Or.inr (Or.inr (Or.inr (Or.inr h5)))']:
    ck('Retained branch injection '+branch,'exact '+branch in remove)

old_example_start = old_audit.index('example\n')
old_example_stop = old_audit.index(' := by',old_example_start)
old_example_header = old_audit[old_example_start:old_example_stop]
audit_params, expanded_parent = old_example_header[len('example'):].split(marker)
ck('Entire old expanded body identity is exact',pin(expanded_parent) == construction['original_expanded_parent_body'])
expanded_extra = extra.replace('FourNineFollowingWithoutTwo u L j','(\n'+new_body+')')
expected_example = ('example'+audit_params+marker+' ('+expanded_parent+') ∧\n'+expanded_extra+
                    ' := by\n  exact '+MODULE+'.'+NAME+' '+call_args+'\n')
expected_prefix = old_audit[:old_example_start].replace('import '+PARENT,'import '+MODULE,1)
expected_print = '#print axioms '+MODULE+'.'+NAME+'\n'
expected_audit = expected_prefix + expected_example + '\n' + expected_print
ck('Independent full audit reconstruction equals all 16966 bytes', a == expected_audit)
ck('Full expanded public parameter block retained', expected_example.startswith('example'+audit_params+marker))
ck('Full expanded selected-r parent retained literally', marker+' ('+expanded_parent+') ∧\n' in expected_example)
ck('Endpoint metadata includes complete generated example',meta['type_examples'] == [expected_example])
ck('Metadata exact audit header',meta['audit_header'] == expected_prefix)
ck('Native batched full1 renderer reproduces exact frozen audit',
   meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints']) == a)
ck('Canonical full1 renderer reproduces exact frozen audit',
   meta['audit_header']+'\n\n'.join(x.rstrip() for x in meta['type_examples'])+'\n\n'+expected_print == a)
ck('Metadata endpoint is exact new public theorem',meta['endpoints'] == [MODULE+'.'+NAME] == p['endpoints'])
for label,body in [('source',s),('audit',a)]:
    ck('Metadata '+label+' pin equals full bytes', {k:meta[label][k] for k in pin(body)} == pin(body))
    ck('Packet '+label+' pin equals full bytes', {k:p[label][k] for k in pin(body)} == pin(body))

families = definition(parent,'FourNineFCenterFamilies').split(' : Prop :=\n',1)[1].rstrip()
family_prefix, family_disj = families.split('  ((k=4',1)
family_disj = '((k=4'+family_disj
family_rows = top_split(family_disj[1:-1], '∨')
ck('All seven original F families are present',len(family_rows) == 7)
ck('Entire literal seven-family predicate body occurs in expanded parent',families in expanded_parent)
ck('Entire literal seven-family body occurs in new full audit',families in a)
for n,row in enumerate(family_rows):
    ck('F family '+str(n)+' exact text survives in complete new audit',row in a)
ck('Actual delta recurrence and bound survive',
   'carry f (j-2)≤1' in a and 'carry f (j-1)=(f (j-2)+carry f (j-2))/10' in a)
ck('Special phase5 family still fixes actual delta zero',
   'carry f (j-2)=0)' in family_rows[4])
odd = definition(parent,'FourNineOddCenterProfile').split(' : Prop :=\n',1)[1]
odd_prefix = odd[:odd.index('  FourNineFCenterFamilies')]
expanded_odd_prefix = '\n'.join(line+';' if line.startswith('  let ') else line for line in odd_prefix.split('\n'))
ck('Entire original odd-center prefix survives canonical let-semicolon expansion',expanded_odd_prefix in a)
ck('All odd-center value/carry clauses remain literal without normalization',odd_prefix[odd_prefix.index('  F='):].rstrip() in a)
ck('Odd-center dimensions are not strengthened',
   'F=2*j ∧ A=2*j+1 ∧ E=2*j+2 ∧ L=2*j+3' in a)
ck('Odd-center Q1 and following Q4 profiles remain together',
   'u j=5 ∧ T j=10 ∧ R j=0 ∧ Q j=1' in a and
   'u (j+1)=0 ∧ T (j+1)=0 ∧ R (j+1)=2 ∧ Q (j+1)=4' in a)

opaque = ['SwappedRFrame','SwappedRPoint','OddCenterExitProfile','FourIncomingProfile',
          'OrdinaryNinePorts','OrdinaryNineStepProfile','FourNineFollowingTuples',
          'FourNineEProfile','FourNineFCenterFamilies','FourNineOddCenterProfile',
          'FourNineFollowingProfile','FourNineFollowingWithoutTwo']
for name in opaque:
    ck('Expanded example has no opaque predicate '+name,not re.search(r'\b'+name+r'\b',expected_example))
ck('Exactly two declared source imports',re.findall(r'^import (\S+)$',s,re.M) == [PARENT,WRAPPER])
ck('Audit imports only the new consumer module',re.findall(r'^import (\S+)$',a,re.M) == [MODULE])
ck('Metadata import list matches source',meta['imports'] == [PARENT,WRAPPER])
ck('Exactly one public theorem',len(re.findall(r'^theorem ',s,re.M)) == 1)
ck('Exactly two private adapter theorems',len(re.findall(r'^private theorem ',s,re.M)) == 2)
ck('Exactly one new predicate definition',len(re.findall(r'^def ',s,re.M)) == 1)
ck('Exactly one expanded type example',len(re.findall(r'^example\b',a,re.M)) == 1)
for label,body in [('source',s),('audit',a)]:
    ck(label+' one exact public axioms directive',re.findall(r'^#print axioms (\S+)$',body,re.M) == [MODULE+'.'+NAME])
    ck(label+' no proof bypass',not re.search(r'\b(?:sorry|admit|unsafe|native_decide|run_tac|elab)\b|^\s*axiom\s|#eval\b|#reduce\b',body,re.M))
    ck(label+' no linter bypass','linter.' not in body)
    ck(label+' fixed standard proof options',re.findall(r'^set_option (.+)$',body,re.M) == [
        'autoImplicit false','Elab.async false','maxRecDepth 100000','maxHeartbeats 4000000'])
ck('Consumer adds no scalar case census or predecessor enumeration',
   not re.search(r'\b(?:interval_cases|fin_cases|native_decide|decide|by_cases)\b',s))
ck('Author construction was textual only',construction['generated_controller_executed'] is False and construction['lean_executed'] is False)

findings = [
 {'id':'roles','result':'PASS','explanation':'The new consumer is authored by support_witness_lean. This independent review is limited to that new consumer. The original U4 parent was authored by verification_route; its full independent source/API review is Root145+17. Root authored the two-site parent R1 repair, separately delta-reviewed here as50+8. No self-review of the original parent is claimed.'},
 {'id':'full_parent','result':'PASS','explanation':'The complete original public premise block, selected-r conclusion, SAME f/F/a/e/u/A/E/L/i/k rows, every earlier run clause, boundary alternative, conditional following profile remain byte-exact inside the same existential witness.'},
 {'id':'conditional_scope','result':'PASS','explanation':'The new assertion is guarded by U_(i+r+1)=4 followed by Q_(i+r+1)=9. It introduces no unconditional exclusion, new predecessor history, realizability assertion, or stronger public premise.'},
 {'id':'index_room','result':'PASS','explanation':'E=A+1 plus L=E+1 gives L=A+2. The inherited j≤floor(A/2) gives j≤A, hence j+1<L. This derivation remains valid at equality j=floor(A/2), so the odd-center survivor is preserved.'},
 {'id':'index_lower','result':'PASS','explanation':'j=(i+r+1)+1 yields1≤j by Nat.succ_le_succ. No new positivity assumption is supplied to the public theorem.'},
 {'id':'same_rows','result':'PASS','explanation':'T, R, Q are the three successive nextColumns rows of the same u at width L. Existing U/T/R nongrowth clocks give all three widths L; NormalizationBridge.admissible_next supplies each actual admissibility proof without rebuilding a dependency.'},
 {'id':'ordinary_api','result':'PASS','explanation':'The ordinary_two_exit_impossible API receives the same Q, L, j, admissibility, internal room/lower bounds, exact Q growth/S-Z nongrowth clocks, parent ports/profile, plus Q_j=2 only inside its contradiction proof.'},
 {'id':'small_index','result':'PASS','explanation':'The inherited W-small function is instantiated at j+1; hNext:j+1<L and L<L+1 prove its domain. This is exactly the third nextColumns row after Q required by the wrapper.'},
 {'id':'tuple_projection','result':'PASS','explanation':'The five retained branches are exact original indices0,1,3,4,5. Each retains four scalar values plus six correlated actual carry equations. No value or carry in a surviving branch changes.'},
 {'id':'only_removed_row','result':'PASS','explanation':'Only (U_j,T_j,R_j,Q_j)=(5,10,0,2) is removed. Its fourth conjunction is exactly Q_j=2, accessed as h2.2.2.2.1; hNoTwo closes that branch. The other five injections have the correct right-associated disjunction shape.'},
 {'id':'odd_center','result':'PASS','explanation':'The complete odd-center profile is preserved, including (5,10,0,1), its six following cuts, dimensions F=2j/A=2j+1/E=2j+2/L=2j+3, plus the next (0,0,2,4) profile. The new room lemma does not delete this boundary.'},
 {'id':'seven_families','result':'PASS','explanation':'All seven necessary F families remain inside the complete parent component. Their actual delta=carry f(j-2) bound/recurrence survives; the special phase5 m=0,y=9 family still requires delta=0. No completion or realization claim is added.'},
 {'id':'incoming_profile','result':'PASS','explanation':'The complete incoming FourIncomingProfile and FourNineEProfile are retained through the original parent and full expanded type. The new proof uses only the already established following ports, point profile, six tuples, and half bound.'},
 {'id':'no_parent_reproof','result':'PASS','explanation':'The consumer calls the exact original public theorem once and retains hParent directly. It does not reproduce the parent scalar proof, seven-family arithmetic, orbit computation, or old native work.'},
 {'id':'expanded_type','result':'PASS','explanation':'The entire12859-byte already expanded parent result is preserved literally. The sole new predicate is expanded to its five literal tuples. An independent reconstruction matches all16966 audit bytes, with no named profile left opaque.'},
 {'id':'renderers','result':'PASS','explanation':'Both the batched native audit renderer and the canonical full1 renderer reproduce the identical frozen audit. Exactly one full type example and its public axioms directive are present.'},
 {'id':'aliases','result':'PASS','explanation':'Existing clock hypotheses are changed to exact T/R/Q aliases before width simplification. This preserves actual widths and avoids the previously observed nested-state alias mismatch; no public interface or proof options change.'},
 {'id':'scope','result':'PASS','explanation':'The new source contains one predicate, two private adapters, one public theorem, exactly two imports, no linter bypass, no admitted axioms, no native decision escape, no assignment census, and no additional native execution.'},
 {'id':'limits','result':'PASS','explanation':'This is a static source/API/full-type review. The new consumer remains uncompiled in this review. Parent/wrapper local diagnostic claims remain provenance, not a new canonical acceptance; no compiler, checker, original-run collection, dependency rebuild, or ref mutation was performed.'}
]

report = {
 'schema':'serotine91-u4-nine-no-two-independent-consumer-review-v1',
 'status':'PASS_NEW_CONSUMER_SOURCE_API_FULL1_SAME_PARENT_NO_NATIVE',
 'reviewer':'verification_route','consumer_author':'support_witness_lean',
 'independence':{'new_consumer_review_independent':True,'original_parent_author':'verification_route',
    'original_parent_full_independent_reviewer':'root','parent_r1_repair_author':'root',
    'parent_r1_delta_reviewer':'verification_route','original_parent_self_review_claimed':False},
 'packet':pin(raw),'source':pin(s),'audit':pin(a),'metadata':pin(f['ENDPOINTS.json']),
 'module':MODULE,'endpoint':MODULE+'.'+NAME,'full_type_audits':1,
 'parent':{'source':pin(parent),'audit':pin(old_audit),'root_full_review':pin(root_raw),
    'root_full_review_scope':'145 static checks +17 findings','r1_delta_review':pin(delta_raw),
    'r1_delta_scope':'50 checks +8 findings'},
 'ordinary_wrapper':{'source':pin(wrapper),'public_api':wrapper_header},
 'public_parameter_block':{'pin':pin(params),'text':params},
 'whole_parent_selected_r_result':{'pin':pin(old_result),'text':old_result},
 'original_expanded_parent_result':pin(expanded_parent),
 'tuple_projection':{'old_count':6,'new_count':5,'kept_zero_based':kept,'removed_zero_based':2,
    'retained_rows':new_rows,'removed_row':old_rows[2],'seven_F_families':family_rows},
 'full_public_header':header,'full_expanded_type_example':expected_example,
 'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,
 'executions':{'static_program':True,'author_builder':False,'lean':False,'native_checker':False,
    'generated_controller':False,'old_native':0,'original_run_collections':0,'ref_mutations':0},
 'canonical_acceptance_claimed':False,'new_consumer_compilation_claimed':False,
 'program':pin(pathlib.Path(__file__).read_bytes())}
out = HERE/'verification_source_review.json'
out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),
                  'report':pin(out.read_bytes()),'program':report['program']},ensure_ascii=False))
