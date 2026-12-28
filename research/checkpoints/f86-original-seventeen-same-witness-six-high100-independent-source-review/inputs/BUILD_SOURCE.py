from pathlib import Path
import hashlib, json, re

BASE = Path('/workspace/scratch/uniform-original17-same-witness-high100-source-0001')
PACKET = BASE / 'packet'
PARENT = Path('/workspace/scratch/uniform-original17-shared-types-native-preparation-0001/source')
SUPPLIER = Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-first-native-0001/checked_packet')
OLD_SHORT = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport'
NEW_SHORT = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support'
OLD_NS = 'P196.Actual196NongrowthAdjacency.' + OLD_SHORT
NEW_NS = 'P196.Actual196NongrowthAdjacency.' + NEW_SHORT
OLD_END = 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_upper_four_six_rows_support'
NEW_END = 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support'
SUP_END = 'P196.Research.SeventeenOneU26OneReturn40SixHigh100Exclusion.same_u26_one_return40_six_high100_excluded'

def pin(s):
    b = s.encode() if isinstance(s, str) else s
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(), git_blob_sha1=hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), mode='100644')

def write(name, body):
    p = PACKET / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body)

def writej(name, obj):
    write(name, json.dumps(obj, indent=2, ensure_ascii=False) + '\n')

def declaration(s, name):
    m = re.search(r'(?m)^(?:private )?(?:theorem|abbrev) ' + re.escape(name) + r'\b', s)
    assert m, name
    n = re.search(r'(?m)^(?:(?:private )?(?:theorem|abbrev) |#print |end )', s[m.end():])
    return s[m.start():m.end() + n.start() if n else len(s)]

def body_of(s, name):
    return declaration(s, name).split(':=', 1)[1].strip()

def strip_outer(s):
    s = s.strip()
    while s.startswith('('):
        depth = 0
        end = None
        for i, c in enumerate(s):
            if c == '(':
                depth += 1
            elif c == ')':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end != len(s) - 1:
            break
        s = s[1:-1].strip()
    return s

def split_top_and(s):
    s = strip_outer(s)
    depth = 0
    points = []
    for i, c in enumerate(s):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == '∧' and depth == 0: points.append(i)
    assert len(points) == 1, ('top-level conjunction count', len(points))
    i = points[0]
    return s[:i].strip(), s[i+1:].strip()

core = (PARENT / 'Original17CheckedExitWitnessPorts.lean').read_text()
parent = (PARENT / ('P196/Actual196NongrowthAdjacency/' + OLD_SHORT + '.lean')).read_text()
parent_audit = (PARENT / 'FullTypeAudit.lean').read_text()
supplier = (SUPPLIER / 'source/SeventeenOneU26OneReturn40SixHigh100Exclusion.lean').read_text()
supplier_audit = (SUPPLIER / 'source/SeventeenOneU26OneReturn40SixHigh100ExclusionAudit.lean').read_text()
types = json.loads((SUPPLIER / 'source_candidate/PUBLIC_TYPES.json').read_text())
separator = '(hU27nine : U 27 = 9) :\n'
actual_result = types['complete_source_header'].split(separator)[1].strip()
literal_result = types['complete_literal_audit_header'].split(separator)[1].strip()
assert re.sub(r'\s+', '', actual_result) == re.sub(r'\s+', '', literal_result)
assert types['actual_parameter_count'] == 50 and types['retained_conclusion_guards'] == 12
assert types['complete_source_header'] in supplier

copies = [declaration(core, n) for n in ['row_bit', 'seven_index', 'actual_growing_data']]
old_frame = declaration(core, 'same_original_witness_exit_ports')
frame = old_frame
ops = []
def change(before, after):
    global frame
    assert frame.count(before) == 1, before[:80]
    ops.append(dict(before=before, after=after))
    frame = frame.replace(before, after, 1)

change('theorem same_original_witness_exit_ports', 'private theorem same_original_witness_high100_port')
change('    : Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n      Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 9 →\n      StrongPorts (columnSum a V) (columnSum p W) (columnSum d L) V W L := by',
       '    : High100GuardedPort d a p L V W := by')
change('  intro hQ23one hQ24nine hQ25nine hU26nine', '  intro hQ23one hQ24nine hQ25nine hU26one hU27nine')
change('  exact same_checked_actual49_exit_ports\n', '  exact ' + SUP_END + '\n')
change('hUh26 hTh26 hRh26 hU26nine\n', 'hUh26 hTh26 hRh26 hU26one hU27nine\n')
inverse = frame
for op in reversed(ops):
    assert inverse.count(op['after']) == 1
    inverse = inverse.replace(op['after'], op['before'], 1)
assert inverse == old_frame

guarded_result = '''Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
  columnSum d L 27 = 9 →
  High100Result (columnSum a V) (columnSum p W) (columnSum d L) V W L'''
old_guarded = body_of(parent, 'GuardedExtendedWitnessConclusion')
assert old_guarded.count('ExtendedWitness t d a p L V W') == 1
new_guarded = old_guarded.replace('ExtendedWitness t d a p L V W', 'High100Witness t d a p L V W')
old_theorem = declaration(parent, OLD_END)
old_header = old_theorem.split(' := by', 1)[0]
new_header = old_header.replace(OLD_END, NEW_END, 1).replace('FullSixRowConclusion t d L', 'FullHigh100Conclusion t d L')
prefix = parent[parent.index('open P196.Actual196NongrowthAdjacency\n'):parent.index('private abbrev LiteralShare_Original151_001')]
source = ('import ' + OLD_NS + '\nimport SeventeenOneU26OneReturn40SixHigh100Exclusion\n\n'
          '/-! Source-only same-witness attachment. Both imported suppliers have saved native closures;\n'
          'this new original17 theorem has not been compiled. No additional caller premise. -/\n\n'
          'namespace ' + NEW_NS + '\n' + prefix + 'open ' + OLD_NS + '\n\n')
source += 'abbrev High100Result (A P U : Nat → Nat) (V W L : Nat) : Prop :=\n' + actual_result + '\n\n'
source += 'abbrev High100GuardedPort (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n  ' + guarded_result + '\n\n'
source += 'abbrev High100Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n  ExtendedWitness t d a p L V W ∧ High100GuardedPort d a p L V W\n\n'
source += 'abbrev GuardedHigh100WitnessConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n' + new_guarded + '\n\n'
source += 'abbrev FullHigh100Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  FullSixRowConclusion t d L ∧ GuardedHigh100WitnessConclusion t d L\n\n'
source += ''.join(copies) + frame
source += new_header + ''' := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious : FullSixRowConclusion t d L :=
    ''' + OLD_NS + '.' + OLD_END + '''
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting⟩ :=
    hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hParent : ParentWitness t d a p L V W := hExisting.1.1
  have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1
  refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting, ?_⟩
  exact same_original_witness_high100_port
    t d a p L V W hcan hcU hcT hcR hg h0 h1 h2 hpal hQ20twelve hQ21ten hQ22seventeen hForward

#print axioms ''' + NEW_END + '\nend ' + NEW_NS + '\n'

audit_prefix = parent_audit[:parent_audit.index('private abbrev LiteralFullConclusion')]
audit_prefix = audit_prefix.replace('import ' + OLD_NS, 'import ' + NEW_NS, 1)
audit_prefix = audit_prefix.replace('namespace P196.Research.Original17UpperFourSixRowsLiteralAudit',
    'open ' + NEW_NS + '\n\nnamespace P196.Research.Original17SameWitnessHigh100LiteralAudit', 1)
old_literal = body_of(parent_audit, 'LiteralFullConclusion')
_, guarded_literal = split_top_and(old_literal)
quantifier = '∃ (a p : Nat → Nat) (V W : Nat),'
g = strip_outer(guarded_literal)
assert quantifier in g
literal_extended = g.split(quantifier, 1)[1].strip()
literal_guarded = guarded_result.replace('High100Result', 'LiteralHigh100Result')
literal_outer = new_guarded.replace('High100Witness', 'LiteralHigh100Witness')
audit = audit_prefix
audit += 'private abbrev LiteralPriorConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n' + old_literal + '\n\n'
audit += 'private abbrev LiteralExtendedWitness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n' + literal_extended + '\n\n'
audit += 'private abbrev LiteralHigh100Result (A P U : Nat → Nat) (V W L : Nat) : Prop :=\n' + literal_result + '\n\n'
audit += 'private abbrev LiteralHigh100Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=\n  LiteralExtendedWitness t d a p L V W ∧\n  (' + literal_guarded + ')\n\n'
audit += 'private abbrev LiteralHigh100Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  LiteralPriorConclusion t d L ∧\n  ' + literal_outer + '\n\n'
audit += '''theorem full_quantified_high100_exact_iff
    (t : Nat) (d : Nat → Nat) (L : Nat)
    : FullHigh100Conclusion t d L ↔ LiteralHigh100Conclusion t d L := Iff.rfl

'''
audit_header = new_header.replace('theorem ' + NEW_END, 'example', 1).replace('FullHigh100Conclusion t d L', 'LiteralHigh100Conclusion t d L')
audit += audit_header + ''' := by
  intro hUfour hUfive hUseven hUeight hUnine
  exact (full_quantified_high100_exact_iff t d L).mp
    (''' + NEW_NS + '.' + NEW_END + '''
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine)

#print axioms full_quantified_high100_exact_iff
#print axioms ''' + NEW_NS + '.' + NEW_END + '\nend P196.Research.Original17SameWitnessHigh100LiteralAudit\n'

write('source/P196/Actual196NongrowthAdjacency/' + NEW_SHORT + '.lean', source)
write('audit/FullTypeAudit.lean', audit)
writej('SOURCE_AND_AUDIT_IDENTITIES.json', {'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','module':NEW_NS,'endpoint':NEW_NS+'.'+NEW_END,'source':pin(source),'audit':pin(audit),'original_binders':17,'original_premises':14,'outer_implications':5,'new_caller_premises':[],'entire_parent_result_retained':True,'same_actual_witnesses':True,'native_executions':0})
writej('FRAME_ADAPTATION.json', {'schema':1,'supplier_core':pin(core),'original_declaration':pin(old_frame),'current_declaration':pin(frame),'operations':ops,'whole_inverse_exact':inverse==old_frame,'mathematical_extraction_body_unchanged':True,'actual_supplier_arguments':50})
writej('LITERAL_PARENT_REUSE.json', {'schema':1,'prior_audit':pin(parent_audit),'literal_parent_body':pin(old_literal),'literal_extended_body':pin(literal_extended),'method':'Exact last guarded-witness body of the checked parent literal conclusion; all 65 transparent supporting aliases copied unchanged.','full_bridge':'Iff.rfl','opaque_axioms_added':0})
writej('PUBLIC_TYPES.json', {'schema':1,'public_source_header':new_header,'public_literal_header':audit_header,'complete_supplier_source_header':types['complete_source_header'],'complete_supplier_literal_header':types['complete_literal_audit_header'],'supplier_actual_parameters':types['actual_parameters'],'outer_telescope_unchanged':old_header.split(' :\n')[0].replace(OLD_END,NEW_END)==new_header.split(' :\n')[0]})
writej('EXACT_PRIVATE_COPIES.json', {'schema':1,'source_core':pin(core),'copies':[{'name':n,**pin(b)} for n,b in zip(['row_bit','seven_index','actual_growing_data'],copies)],'body_changes':0})
write('reference/PARENT_SOURCE.lean.txt', parent)
write('reference/PARENT_LITERAL_AUDIT.lean.txt', parent_audit)
write('reference/PARENT_CORE_SOURCE.lean.txt', core)
write('reference/HIGH100_SUPPLIER_SOURCE.lean.txt', supplier)
write('reference/HIGH100_SUPPLIER_LITERAL_AUDIT.lean.txt', supplier_audit)
write('reference/HIGH100_SUPPLIER_PUBLIC_TYPES.json', (SUPPLIER/'source_candidate/PUBLIC_TYPES.json').read_text())
print(json.dumps({'source':pin(source),'audit':pin(audit),'packet':str(PACKET),'native_executions':0},indent=2))
