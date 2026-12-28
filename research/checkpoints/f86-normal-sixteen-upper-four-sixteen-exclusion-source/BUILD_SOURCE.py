from pathlib import Path
import re, json, hashlib

root = Path(__file__).resolve().parent
parent = Path('/workspace/scratch/cap-normal-sixteen-upper-four-ten-exclusion-0002/checked_packet')
old = (parent / 'NormalSixteenUpperFourTenExclusion.lean').read_text()
old_audit = (parent / 'NormalSixteenUpperFourTenExclusionAudit.lean').read_text()
module = 'NormalSixteenUpperFourSixteenExclusion'
endpoint = 'same_u26_nine_one_nine_upper_four_excludes_sixteen'
old_endpoint = 'same_u26_nine_one_nine_upper_four_excludes_ten'
generic_name = 'same_one_predecessor_reflected_one_zero_one_impossible'

def fp(s):
    b = s.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'mode': '100644'}

def declaration(s, name):
    m = re.search(r'(?m)^(?:private )?(?:theorem|def) ' + re.escape(name) + r'\b', s)
    assert m, name
    nxt = re.search(r'(?m)^(?:private )?(?:theorem|def) |^#print axioms ', s[m.end():])
    assert nxt
    return s[m.start():m.end() + nxt.start()]

prefix = old[:old.index('private theorem row_bit')]
prefix = prefix.replace('import NormalSixteenUpperFourSuccessor', 'import NormalSixteenUpperFourTenExclusion', 1)
prefix = prefix.replace('namespace P196.Research.NormalSixteenUpperFourTenExclusion', 'namespace P196.Research.' + module, 1)
prefix += 'open P196.Research.NormalSixteenUpperFourTenExclusion\n\n'
copy_names = ['row_bit', 'row_high', 'row_low', 'row_ng', 'row_grow', 'bit_cases', 'small_double_high_impossible']
copies = [{'name': n, 'text': declaration(old, n), 'fingerprint': fp(declaration(old, n))} for n in copy_names]
copytext = ''.join(c['text'] for c in copies)
helpers = (root / 'NEW_PROOFS.lean.txt').read_text()
start = old.index('theorem ' + old_endpoint)
end = old.index(':= by', start)
header = old[start:end]
k = header.index(' :\n')
binders = header[:k].replace(old_endpoint, endpoint, 1)
parent_result = header[k+3:]
appendix = '''Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      Q U L 39 ≠ 16 ∧
      (Q U L 39 = 9 ∨ Q U L 39 = 11 ∨ Q U L 39 = 14 ∨ Q U L 39 = 15) ∧
      UpperFourSixRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))'''
args = 'A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine'
generic_args = 'P U W L i hP hU hT hR hLW hi hGrowP hPU hcU hcT hPi hPl hUl hTl hUh hTh hRh'
assert len(args.split()) == 51
assert len(generic_args.split()) == 22
proof = '''  have current := same_u26_nine_one_nine_upper_four_excludes_ten
    ''' + args + '''
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  obtain ⟨_noTen,_noZeroP,_noTenQ,_valuesU,_valuesP,seven⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  obtain ⟨_rows,_oldU,_oldP,ul390,tl391,_rl391,_nine,other,v41,_l43,_bl391,_future39⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  clear current
  have roomW : 39 + 2 < W := by
    rw [hWV]
    exact Nat.lt_succ_of_le v41
  have noSixteen : Q U L 39 ≠ 16 := by
    intro sixteen
    obtain ⟨u11,t3,_r7,uh401,th400,rh401⟩ :=
      sixteen_row_cuts _ _ _ _ _ _ _ seven sixteen
    have notNine : U 39 ≠ 9 := by
      intro nineEq
      exact (by decide : (11 : Nat) ≠ 9) (u11.symm.trans nineEq)
    obtain ⟨_a39,p39,_match39,pl400⟩ := other notNine
    have p391 : P 39 = 1 :=
      Nat.add_right_cancel (show P 39 + 10 = 1 + 10 from p39.trans u11)
    have ul401 : carry U 40 = 1 := by rw [row_low U 39,u11,ul390]
    have tl400 : carry (T U L) 40 = 0 := by rw [row_low (T U L) 39,t3,tl391]
    exact same_one_predecessor_reflected_one_zero_one_impossible P U W L 39
      hP hU hT hR hLW roomW hGrowP hPU hcU hcT p391 pl400 ul401 tl400 uh401 th400 rh401
  obtain ⟨six,values⟩ := remove_sixteen_rows _ _ _ _ _ _ _ seven noSixteen
  exact ⟨noSixteen,values,six⟩
'''
source = prefix + copytext + helpers + '\n' + binders + ' :\n  (\n' + parent_result + '\n  ) ∧ (' + appendix + ') := by\n' + proof
source += '\n#print axioms ' + generic_name + '\n#print axioms ' + endpoint + '\nend P196.Research.' + module + '\n'

a = old_audit.index('theorem literal_' + old_endpoint)
b = old_audit.index(' :=\n', a)
literal = old_audit[a:b]
c = literal.index(' :\n')
literal_parent = literal[c+3:]
literal_binders = literal[:c].replace('literal_' + old_endpoint, 'literal_' + endpoint, 1)
rowdef = declaration(helpers, 'UpperFourSixRows')
rowbody = rowdef.split(':=\n', 1)[1].rstrip()
vals = {'u':'(U 39)', 't':'(T U L 39)', 'r':'(R U L 39)', 'q':'(Q U L 39)',
        'a':'(carry U (L - 40))', 'b':'(carry (T U L) (L - 40))', 'c':'(carry (R U L) (L - 40))'}
expanded_rows = re.sub(r'\b[u t r q a b c]\b', lambda m: vals[m.group()], rowbody)
call = 'UpperFourSixRows (U 39) (T U L 39) (R U L 39) (Q U L 39)\n        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40))'
assert appendix.count(call) == 1
expanded_appendix = appendix.replace(call, '(' + expanded_rows + ')')
gstart = helpers.index('theorem ' + generic_name)
gend = helpers.index(':= by', gstart)
generic_header = helpers[gstart:gend]
gaudit = generic_header.replace('theorem ' + generic_name, 'theorem literal_' + generic_name, 1)
gaudit += ' :=\n  P196.Research.' + module + '.' + generic_name + ' ' + generic_args + '\n\n'
audit_prefix = prefix.replace('import NormalSixteenUpperFourTenExclusion', 'import ' + module, 1)
audit_prefix = audit_prefix.replace('namespace P196.Research.' + module, 'namespace P196.Research.' + module + 'Audit', 1)
audit_prefix += 'open P196.Research.' + module + '\n\n'
audit = audit_prefix + gaudit + literal_binders + ' :\n  (\n' + literal_parent + '\n  ) ∧ (' + expanded_appendix + ') :=\n'
audit += '  P196.Research.' + module + '.' + endpoint + ' ' + args
audit += '\n\n#print axioms literal_' + generic_name + '\n#print axioms literal_' + endpoint + '\nend P196.Research.' + module + 'Audit\n'

checks = []
def check(name, value):
    checks.append({'name':name, 'pass':bool(value)})
    assert value, name

check('full parent source conclusion verbatim', parent_result in source)
check('full expanded parent literal conclusion verbatim', literal_parent in audit)
check('source actual51 telescope exact', binders.replace(endpoint,old_endpoint,1) == header[:k])
check('literal actual51 telescope exact', literal_binders.replace('literal_'+endpoint,'literal_'+old_endpoint,1) == literal[:c])
check('actual51 application exact', len(args.split()) == 51 and source.count(args) == 1 and audit.count(args) == 1)
check('generic22 application exact', len(generic_args.split()) == 22 and audit.count(generic_args) == 1)
check('source alias expanded only in new audit appendix', 'UpperFourSixRows' not in expanded_appendix)
check('new six-row predicate has six alternatives', rowbody.count(' ∨\n') == 5)
check('inherited51 adds no new premise', binders[binders.index('\n'):]==header[:k][header[:k].index('\n'):])
check('room39plus2W derives from parent41V', 'have roomW : 39 + 2 < W' in proof and 'Nat.lt_succ_of_le v41' in proof)
check('generic requires only stated strict second successor room', '(hi : i + 2 < W)' in generic_header)
check('explicit parent preservation pair', 'refine ⟨current, ?_⟩' in proof)
check('public actual application only checked immediate parent', 'have current := '+old_endpoint in proof)
check('no proof placeholders', not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source))
for copy in copies:
    check('exact private copy '+copy['name'], declaration(source,copy['name']) == copy['text'])
for name,text in [(module+'.lean',source),(module+'Audit.lean',audit)]:
    with (root/name).open('x') as f: f.write(text)

bindings = {'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','parent_commit':'2abdd342611d1cb378f8a813fa6f319811132a7b','parent_readback':'bc813d291d083a0e7008d5a7218e328acc6d61cc',
            'parent_source':fp(old),'parent_audit':fp(old_audit),'source':fp(source),'audit':fp(audit),
            'actual51_arguments':args.split(),'generic22_arguments':generic_args.split(),
            'parent_source_result_verbatim':parent_result,'parent_expanded_literal_result_verbatim':literal_parent,
            'appended_source':appendix,'appended_expanded_literal':expanded_appendix,
            'whole_parent_source_exact':True,'whole_parent_literal_exact':True,
            'new_actual_premises':0,'native_processes':0,'new_object':None,'parent_stage_reruns':0,
            'width_qualification':'Generic i+2<W. At i=39, inherited41<=V and W=V+1 derive41<W, without adding a premise.',
            'new_claim':'Q39!=16 and six correlated rows; this candidate is not yet compiler checked.',
            'lowQ_qualification':'The intermediate forced Q40=9 has lowQ40=1 and does not meet the lowQ0 Frame; no such supplier is applied.'}
files = {'PARENT_AND_INTERFACE_BINDINGS.json':bindings,
         'EXACT_PRIVATE_COPIES.json':{'schema':1,'count':len(copies),'source':fp(old),'copies':copies},
         'SOURCE_PREPARATION_CHECKS.json':{'schema':1,'status':'PASS_SOURCE_ONLY_DATA','checks':checks,'passed':len(checks),'failed':0,'native_executions':0,'finite_enumeration_runs':0},
         'SUPPLIER_LOOKUP.json':{'schema':1,'scope':'Retained interfaces only; not an exhaustive repository absence claim.',
             'current_parent_public_exclusion':'Requires P_i=0 and double reflected high; current candidate has P_i=1 and reflected101.',
             'Audit_retained_lookup':'No exact public P_i=1/lowPnext0/reflected101 actual-ancestor exclusion retained. Pending Return40FifteenAncestorScalars is source-only with distinct hypotheses.',
             'exact_reuse':'Seven private row/arithmetic helpers copied from the checked parent; no accepted stage or scalar suite rerun.'}}
for name,value in files.items():
    with (root/name).open('x') as f:f.write(json.dumps(value,indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'copies':len(copies),'checks':len(checks),'native':0,'root':str(root)}))
