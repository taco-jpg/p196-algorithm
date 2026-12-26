from pathlib import Path
import hashlib
import itertools
import json
import re

BASE = Path('/workspace/scratch/f86b97150128/root_eight_ninth42_review_0001/packet')
OUT = Path('/home/agent/uniform_eight31_source_0001/packet')
OLD_FILE = BASE / 'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt'
OLD_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightEighthContinuation'
OLD_ENDPOINT = 'actual196_0001000_ten_ninth_eight_eighth_continuation'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport'
ENDPOINT = 'actual196_0001000_ten_eighth_thirty_one_support'
PENDING_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility'
XS = [4, 6, 7, 8, 9, 10, 11]

def identity(data):
    if isinstance(data, str):
        data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def save(name, text):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)

def jsave(name, obj):
    save(name, json.dumps(obj, ensure_ascii=False, indent=2) + '\n')

old = OLD_FILE.read_text()
assert identity(old)['sha256'] == '5612054674b813763869b49a46601412195984aad1f3da7a0ae2b17200d37e9b'
changes = []
source = old

def replace_once(label, before, after):
    global source
    assert source.count(before) == 1, (label, source.count(before))
    source = source.replace(before, after, 1)
    changes.append({'label': label, 'before': before, 'after': after,
                    'before_identity': identity(before), 'after_identity': identity(after)})

old_header = old[:old.index('namespace ')]
new_header = f'''import {PENDING_MODULE}

/-! SOURCE_ONLY_UNCOMPILED.
The original 35-pair argument is retained inside this module, with its seven
universal finite implications replaced by 70 bounded closed Boolean rows.
The only imported new theorem is the still-pending Eight42 compatibility
theorem. Its four exclusions are applied to the SAME original t, d, and L.
All 17 original binders and 14 premises are unchanged. This source establishes
necessary support only; it asserts no finite-prefix or actual-word witness.
-/
'''
replace_once('import_and_status_comment', old_header, new_header)
replace_once('new_namespace', 'namespace ' + OLD_MODULE, 'namespace ' + MODULE)

bool_layer = '''private def smallNineTest (p : Nine) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) &&
  decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) &&
  decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9) && decide (p.c8 ≤ 9)

private def eighthSupportTest (x y : Nat) (q : Nine) : Bool :=
  (decide (x = 4) && decide (y = 9) &&
    ((decide (q.c6 = 9) && decide (q.c7 = 9) && decide (q.c8 = 9)) ||
     (decide (q.c6 = 10) && decide (q.c7 = 0) && decide (q.c8 = 0)))) ||
  (decide (x = 6) && (decide (y = 4) || decide (y = 5) || decide (y = 6) ||
    decide (y = 7) || decide (y = 9) || decide (y = 12) || decide (y = 13))) ||
  (decide (x = 7) && (decide (y = 5) || decide (y = 6) || decide (y = 7) ||
    decide (y = 8) || decide (y = 9) || decide (y = 10) || decide (y = 11))) ||
  (decide (x = 8) && (decide (y = 7) || decide (y = 8) || decide (y = 9) ||
    decide (y = 10) || decide (y = 11) || decide (y = 12) || decide (y = 13) || decide (y = 14))) ||
  (decide (x = 9) &&
    ((decide (y = 7) && decide (q.c6 = 10) && decide (q.c7 = 15) && decide (q.c8 = 9)) ||
     ((decide (y = 9) || decide (y = 14)) && decide (q.c6 = 14) &&
       decide (q.c7 = 0) && decide (q.c8 = 0)))) ||
  (decide (x = 10) && (decide (y = 8) || decide (y = 9) || decide (y = 10) || decide (y = 17))) ||
  (decide (x = 11) && (decide (y = 9) || decide (y = 10) || decide (y = 11) ||
    decide (y = 12) || decide (y = 13)))

private theorem smallNineTest_iff (p : Nine) :
    smallNineTest p = true ↔ SmallNine p := by
  simp only [smallNineTest, SmallNine, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem eighthSupportTest_iff (x y : Nat) (q : Nine) :
    eighthSupportTest x y q = true ↔ EightEighthSupport x y q := by
  simp only [eighthSupportTest, EightEighthSupport, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

private def qNineModel (x y a b c : Nat) : Nine :=
  ngNine (ngNine (ngNine (seedNine x y) a) b) c

private def terminalNineModel (x y a b c d e f : Nat) : Nine :=
  ngNine (ngNine (gNine (qNineModel x y a b c) d) e) f

private def eighthCheck (x y : Nat) (q terminal : Nine) : Bool :=
  !smallNineTest terminal || eighthSupportTest x y q

private theorem eighthCheck_sound (x y : Nat) (q terminal : Nine)
    (h : eighthCheck x y q terminal = true) (hs : SmallNine terminal) :
    EightEighthSupport x y q := by
  have hb : smallNineTest terminal = true := (smallNineTest_iff terminal).mpr hs
  apply (eighthSupportTest_iff x y q).mp
  simpa only [eighthCheck, hb, Bool.not_true, Bool.false_or] using h

'''

def check_expr(x, y):
    return (f'eighthCheck {x} ({y}) (qNineModel {x} ({y}) a.val b.val c.val)\n'
            f'        (terminalNineModel {x} ({y}) a.val b.val c.val d.val e.val f.val) = true')

row_texts = []
for x in XS:
    lo = x - 2
    for z in range(10):
        y = lo + z
        row_texts.append(f'''private theorem eighth_row_{x}_{z} :
    ∀ (a b c d e f : Fin 2),
      {check_expr(x, str(y))} := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

''')
    lines = [f'''private theorem finite_eighth_checked_{x} :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      {check_expr(x, f'z.val + {lo}')} := by
  exact ''']
    for z in range(10):
        lines.append(f'''(Fin.cases (motive := fun i : Fin {10-z} => ∀ (a b c d e f : Fin 2),
      {check_expr(x, f'i.val + {lo+z}')})
    eighth_row_{x}_{z}
    ''')
    lines.append('(fun i : Fin 0 => Fin.elim0 i)' + ')' * 10 + '\n\n')
    row_texts.append(''.join(lines))

replacement = bool_layer + ''.join(row_texts)
for x in XS:
    pat = rf'(private theorem finite_eighth_{x} :.*? := by)\n.*?(?=\nprivate theorem )'
    m = re.search(pat, old, re.S)
    assert m, x
    header = m.group(1)
    lo = x - 2
    replacement += header + f'''
  intro z a b c d e f hs
  have hy : z.val + {lo} = {lo} + z.val := Nat.add_comm _ _
  have hCheck : {check_expr(x, f'{lo} + z.val')} := by
    simpa only [hy] using finite_eighth_checked_{x} z a b c d e f
  exact eighthCheck_sound {x} ({lo} + z.val) _ _ hCheck hs

'''

finite_start = old.index('private theorem finite_eighth_4 :')
finite_end = old.index('private theorem finite_eighth_certificate ')
replace_once('bounded_boolean_finite_layer', old[finite_start:finite_end], replacement)
replace_once('internal_original_endpoint', 'theorem ' + OLD_ENDPOINT + '\n',
             'private theorem original_thirty_five_support\n')
replace_once('remove_old_endpoint_axiom_print', '#print axioms ' + OLD_ENDPOINT + '\n',
             '/- The preserved original35 result is private; the selected endpoint is audited below. -/\n')

support_old = old[old.index('private abbrev EightEighthSupport '):finite_start].rstrip()
support31 = support_old.replace('EightEighthSupport', 'ThirtyOneSupport', 1)
support31 = support31.replace('y = 6 ∨ y = 7 ∨ y = 9', 'y = 6 ∨ y = 9', 1)
support31 = support31.replace('(x = 7 ∧ (y = 5 ∨ y = 6', '(x = 7 ∧ (y = 6', 1)
support31 = support31.replace('(x = 10 ∧ (y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 17))',
                              '(x = 10 ∧ (y = 8 ∨ y = 9 ∨ y = 17))', 1)
support31 = support31.replace('(x = 11 ∧ (y = 9 ∨ y = 10', '(x = 11 ∧ (y = 10', 1)

remove_four = '''private theorem remove_four_pairs (x y : Nat) (q : Nine)
    (hs : EightEighthSupport x y q)
    (h67 : x = 6 → y ≠ 7) (h75 : x = 7 → y ≠ 5)
    (h1010 : x = 10 → y ≠ 10) (h119 : x = 11 → y ≠ 9) :
    ThirtyOneSupport x y q := by
  rcases hs with h4 | h6 | h7 | h8 | h9 | h10 | h11
  · exact Or.inl h4
  · obtain ⟨hx, hy⟩ := h6
    have hn : y ≠ 7 := h67 hx
    have hy' : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 9 ∨ y = 12 ∨ y = 13 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inl ⟨hx, hy'⟩)
  · obtain ⟨hx, hy⟩ := h7
    have hn : y ≠ 5 := h75 hx
    have hy' : y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inl ⟨hx, hy'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h8)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  · obtain ⟨hx, hy⟩ := h10
    have hn : y ≠ 10 := h1010 hx
    have hy' : y = 8 ∨ y = 9 ∨ y = 17 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy'⟩)))))
  · obtain ⟨hx, hy⟩ := h11
    have hn : y ≠ 9 := h119 hx
    have hy' : y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy'⟩)))))

'''

old_type = old[old.index('\n    (t : Nat)', old.index('theorem ' + OLD_ENDPOINT)):old.index(' := by', old.index('theorem ' + OLD_ENDPOINT))]
new_type = old_type
new_type = new_type.replace('columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 9',
                            'columnSum d L 8 = 6 ∨ columnSum d L 8 = 9', 1)
new_type = new_type.replace('(columnSum d L 7 = 7 ∧ (columnSum d L 8 = 5 ∨ columnSum d L 8 = 6',
                            '(columnSum d L 7 = 7 ∧ (columnSum d L 8 = 6', 1)
new_type = new_type.replace('(columnSum d L 7 = 10 ∧ (columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 17))',
                            '(columnSum d L 7 = 10 ∧ (columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 17))', 1)
new_type = new_type.replace('(columnSum d L 7 = 11 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 10',
                            '(columnSum d L 7 = 11 ∧ (columnSum d L 8 = 10', 1)
args = 't ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree'
new_endpoint = f'''/-- The original SAME-history support with four independently derived pairs removed. -/
theorem {ENDPOINT}
{new_type} := by
  intro hUfour hUfive
  obtain ⟨hWidth, hOld⟩ := original_thirty_five_support
    {args} hUfour hUfive
  have hNew :=
    OuterElevenTenEighthNinthCompatibility.actual196_0001000_ten_eighth_ninth_compatibility
      {args} hUfour hUfive
  have hOldModel : EightEighthSupport (columnSum d L 7) (columnSum d L 8)
      (readNine (Q (columnSum d L) L)) := by
    simpa only [EightEighthSupport, readNine] using hOld
  have hFinal := remove_four_pairs (columnSum d L 7) (columnSum d L 8)
    (readNine (Q (columnSum d L) L)) hOldModel
    hNew.1 hNew.2.1 hNew.2.2.1 hNew.2.2.2.1
  refine ⟨hWidth, ?_⟩
  simpa only [ThirtyOneSupport, readNine] using hFinal

#print axioms {ENDPOINT}

'''
replace_once('refined_predicate_and_same_history_composition',
             'end ' + OLD_MODULE, support31 + '\n\n' + remove_four + new_endpoint + 'end ' + MODULE)

assert 'all_goals decide' not in source
assert source.count('all_goals rfl') == 70
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source)
assert old_type.split(' :\n')[0] == new_type.split(' :\n')[0]
assert source.count('theorem ' + ENDPOINT + '\n') == 1

restored = source
for change in reversed(changes):
    assert restored.count(change['after']) == 1, change['label']
    restored = restored.replace(change['after'], change['before'], 1)
assert restored == old

audit = f'''import {MODULE}

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option pp.universes false
set_option pp.explicit false

example{new_type} := by
  exact {MODULE}.{ENDPOINT}
    {args}

#check {MODULE}.{ENDPOINT}
#print axioms {MODULE}.{ENDPOINT}
'''
save('draft/OuterElevenTenEighthThirtyOneSupport.lean.txt', source)
save('FullTypeAudit.lean.txt', audit)
save('prior/OuterElevenTenNinthEightEighthContinuation.lean.txt', old)
jsave('EXACT_SOURCE_DELTA.json', {'schema': 1, 'original': identity(old), 'current': identity(source),
    'replacement_count': len(changes), 'forward_and_inverse_exact': True, 'replacements': changes,
    'unchanged_mathematical_body': 'All old definitions, physical carry bridges, incoming bounds, canonical transports, and original endpoint proof body remain byte-identical. Only the finite proof layer is replaced, and the former public endpoint becomes a private local helper.'})
jsave('ENDPOINTS.json', {'schema': 1, 'module': MODULE, 'endpoint': MODULE + '.' + ENDPOINT,
    'binders': 17, 'premises': 14, 'literal_type': new_type, 'new_modules': 1, 'endpoints': 1,
    'accepted_dependencies': 42, 'pending_dependencies': 1,
    'asserts_reachability': False, 'source': identity(source), 'audit': identity(audit)})

def low(p):
    out = [0]
    for v in p[:-1]:
        out.append((v + out[-1]) // 10)
    return out

def high(p, a):
    out = [0] * len(p)
    for i in range(len(p)-1, -1, -1):
        a = (p[i] + a) // 10
        out[i] = a
    return out

def ng(p, a):
    l, h = low(p), high(p, a)
    return [(p[i] + l[i]) % 10 + (p[i] + (a if i == 8 else h[i+1])) % 10 for i in range(9)]

def grow(p, a):
    l, h = low(p), high(p, a)
    return [(p[i] + l[i]) % 10 + (1 if i == 0 else (p[i-1] + h[i]) % 10) for i in range(9)]

def support(x, y, q):
    if x == 4:
        return y == 9 and tuple(q[6:9]) in [(9,9,9),(10,0,0)]
    if x == 6:
        return y in [4,5,6,7,9,12,13]
    if x == 7:
        return y in [5,6,7,8,9,10,11]
    if x == 8:
        return y in [7,8,9,10,11,12,13,14]
    if x == 9:
        return (y == 7 and tuple(q[6:9]) == (10,15,9)) or (y in [9,14] and tuple(q[6:9]) == (14,0,0))
    if x == 10:
        return y in [8,9,10,17]
    if x == 11:
        return y in [9,10,11,12,13]
    return False

case_rows = []
survivors = []
for x in XS:
    for z in range(10):
        y = x-2+z
        passed_small = 0
        for bits in itertools.product(range(2), repeat=6):
            a,b,c,d,e,f = bits
            q = ng(ng(ng([1,7,15,10,9,8,3,x,y], a), b), c)
            terminal = ng(ng(grow(q,d),e),f)
            small = all(v <= 9 for v in terminal)
            assert (not small) or support(x,y,q), (x,y,bits,q,terminal)
            if small:
                passed_small += 1
                survivors.append({'x': x,'y':y,'bits':list(bits),'q':q,'terminal':terminal})
        case_rows.append({'x':x,'offset':z,'y':y,'assignments':64,'guard_passes':64,'terminal_small':passed_small})
pairs35 = sorted(set((r['x'],r['y']) for r in survivors))
removed = [(6,7),(7,5),(10,10),(11,9)]
pairs31 = [p for p in pairs35 if p not in removed]
assert len(pairs35) == 35 and len(pairs31) == 31
assert all(p in pairs35 for p in removed)
jsave('FINITE_CERTIFICATE_DATA_CHECK.json', {'schema':1, 'status':'AUTHOR_STATIC_DATA_CHECK_ONLY',
    'assignments':4480,'rows':case_rows,'survivor_count':len(survivors),'survivors':survivors,
    'old_pairs35':[list(p) for p in pairs35], 'removed_pairs':[list(p) for p in removed],
    'new_pairs31':[list(p) for p in pairs31], 'all_guards_true':True,
    'interpretation':'Exact arithmetic verification of the unchanged old finite certificate. No actual-word realization, Lean compilation, imported-object validation, or new native acceptance is inferred.'})
print(json.dumps({'source':identity(source),'audit':identity(audit),'replacement_groups':len(changes),
                  'certificate_rows':len(case_rows),'assignments':4480,'pairs35':len(pairs35),'pairs31':len(pairs31)},indent=2))
