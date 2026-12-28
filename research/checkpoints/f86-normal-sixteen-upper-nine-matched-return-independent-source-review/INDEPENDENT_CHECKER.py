from pathlib import Path
import hashlib, json, re, shutil

BASE = Path('/workspace/scratch/uniform-upper-nine-matched-return-independent-review-0001')
OUT = BASE / 'packet'
CAND = Path('/workspace/scratch/cap-normal-sixteen-upper-nine-matched-return-0001/packet')
SRC = 'source/NormalSixteenUpperNineMatchedReturn.lean'
AUD = 'audit/NormalSixteenUpperNineMatchedReturnAudit.lean'
PUBLIC = ['future_entry_nine_successor', 'same_upper_matched_arrival_returns',
          'same_upper_run_exit_returns', 'same_u26_nine_one_nine_upper_matched_returns']
PARENT = 'same_u26_nine_one_nine_upper_has_finite_matched_exit'
records = []

def fp(s):
    b = s.encode() if isinstance(s, str) else s
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'mode': '100644'}

def read(p):
    return p.read_text()

def jread(p):
    return json.loads(read(p))

def save(n, v):
    p = OUT / n
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(v, indent=2, ensure_ascii=False)+'\n')

def check(n, truth, evidence=None):
    item = {'name': n, 'passed': bool(truth)}
    if evidence is not None:
        item['evidence'] = evidence
    records.append(item)

def tokens(s):
    return re.findall(r'[A-Za-z_][A-Za-z0-9_\x27.]*|[0-9]+|:=|=>|<;>|\S', s)

def close_at(t, p):
    pairs = {'(': ')', '{': '}', '[': ']'}
    stack = [pairs[t[p]]]
    p += 1
    while stack:
        if p >= len(t):
            raise ValueError('Unclosed expression')
        if t[p] in pairs:
            stack.append(pairs[t[p]])
        elif t[p] == stack[-1]:
            stack.pop()
        p += 1
    return p

def strip_outer(t):
    while t and t[0] == '(' and close_at(t, 0) == len(t):
        t = t[1:-1]
    return t

def split_top(t, op):
    t = strip_outer(t)
    p = 0
    while p < len(t):
        if t[p] in ['(', '{', '[']:
            p = close_at(t, p)
        elif t[p] == op:
            return t[:p], t[p+1:]
        else:
            p += 1
    raise ValueError('No top-level '+op)

DECL = re.compile(r'(?m)^(?:(private|protected) )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_\x27.]*)')
def declarations(s):
    ms = list(DECL.finditer(s))
    out = {}
    for k, m in enumerate(ms):
        end = ms[k+1].start() if k+1 < len(ms) else len(s)
        region = s[m.start():end]
        tail = re.search(r'(?m)^(?:#print|end |open |namespace |set_option)', region)
        if tail:
            region = region[:tail.start()]
        text = region.rstrip()
        head, body = text.split(':=', 1)
        ht = tokens(head)
        name_idx = ht.index(m.group(3))
        p = name_idx+1
        args, groups = [], []
        while p < len(ht) and ht[p] in ['(', '{', '[']:
            end_group = close_at(ht, p)
            group = ht[p+1:end_group-1]
            names, typ = split_top(group, ':')
            args.extend(names)
            groups.extend((n, typ) for n in names)
            p = end_group
        result = ht[p+1:] if p < len(ht) and ht[p] == ':' else []
        out[m.group(3)] = {'name': m.group(3), 'kind': m.group(2), 'visibility': m.group(1),
            'text': text, 'header': head.rstrip(), 'body': body.strip(), 'args': args,
            'groups': groups, 'telescope': ht[name_idx+1:p], 'result': result,
            'offset': m.start()}
    return out

def subst_terms(t, name, params, body):
    out, p = [], 0
    while p < len(t):
        if t[p] != name:
            out.append(t[p]); p += 1; continue
        p += 1
        actual = []
        for _ in params:
            if p >= len(t):
                raise ValueError('Missing argument for '+name)
            end = close_at(t, p) if t[p] in ['(', '{', '['] else p+1
            actual.append(t[p:end]); p = end
        mapping = dict(zip(params, actual))
        replacement = []
        for tok in body:
            replacement.extend(['(']+mapping[tok]+[')'] if tok in mapping else [tok])
        out.extend(['(']+replacement+[')'])
    return out

files = {str(p.relative_to(CAND)): read(p) for p in sorted(CAND.rglob('*')) if p.is_file()}
desc = jread(OUT/'bindings/AUTHENTICATED_CANDIDATE.json')
tree = jread(OUT/'bindings/AUTHENTICATED_PACKET_TREE.json')
raw = jread(OUT/'bindings/AUTHENTICATED_RAW_COMMIT.json')
rbraw = jread(OUT/'bindings/AUTHENTICATED_READBACK_RAW_COMMIT.json')
rb = jread(OUT/'bindings/AUTHENTICATED_SOURCE_READBACK.json')
actual = {r['path']: r for r in tree['tree'] if r['type'] == 'blob'}
check('candidate.raw_tree_parent', raw['sha'] == desc['candidate']['commit'] and
      raw['tree']['sha'] == desc['candidate']['tree'] and
      [p['sha'] for p in raw['parents']] == [desc['candidate']['parent']])
check('readback.raw_parent', rbraw['sha'] == desc['readback']['commit'] and
      [p['sha'] for p in rbraw['parents']] == [desc['candidate']['commit']])
check('candidate.complete_34_paths', set(actual) == set(files) and len(files) == 34 and not tree['truncated'])
check('readback.candidate_identity', rb['candidate'] == desc['candidate'])
rbrows = {r['file']: r for r in rb['actual_files']}
for p, body in files.items():
    h = fp(body); a = actual[p]
    check('whole.'+p, h['git_blob_sha1'] == a['sha'] and h['bytes'] == a['size'] and h['mode'] == a['mode'])
    check('readback.'+p, all(rbrows[p][k] == v for k,v in h.items()))
    dest = OUT / 'candidate' / p
    dest.parent.mkdir(parents=True, exist_ok=True)
    if not dest.exists():
        dest.write_text(body)
    check('copy.'+p, dest.read_bytes() == body.encode())

src, aud = files[SRC], files[AUD]
sd, ad = declarations(src), declarations(aud)
parent = declarations(files['reference/UpperNineAncestorRun.lean.txt'])[PARENT]
parent_lit = declarations(files['reference/UpperNineAncestorRunAudit.lean.txt'])['literal_'+PARENT]
check('source.pinned', all(fp(src)[k] == desc['source'][k] for k in fp(src)))
check('audit.pinned', all(fp(aud)[k] == desc['audit'][k] for k in fp(aud)))
check('public.exact_names', [n for n,d in sd.items() if d['kind']=='theorem' and not d['visibility']] == PUBLIC)
check('public.arities', [len(sd[n]['args']) for n in PUBLIC] == [12,31,40,51])
check('actual51.telescope_exact_parent', sd[PUBLIC[-1]]['telescope'] == parent['telescope'])
check('actual51.args_exact_parent', sd[PUBLIC[-1]]['args'] == parent['args'])
check('actual51.literal_telescope_exact_parent', ad['literal_'+PUBLIC[-1]]['telescope'] == parent_lit['telescope'])
source_parent, source_extra = split_top(sd[PUBLIC[-1]]['result'], '∧')
literal_parent, literal_extra = split_top(ad['literal_'+PUBLIC[-1]]['result'], '∧')
check('actual51.entire_named_parent_result', strip_outer(source_parent) == strip_outer(parent['result']))
check('actual51.entire_expanded_literal_parent_result', strip_outer(literal_parent) == strip_outer(parent_lit['result']))

interfaces = json.loads(files['PUBLIC_INTERFACES.json'])
for row in interfaces['public_interfaces']:
    n = row['name']
    check('interface.source_header.'+n, tokens(row['source_header']) == tokens(sd[n]['header']))
    check('interface.literal_header.'+n, tokens(row['literal_header']) == tokens(ad['literal_'+n]['header']))
    check('interface.arguments.'+n, row['args'] == sd[n]['args'] and row['arity'] == len(sd[n]['args']))
    expected = tokens('by exact P196.Research.NormalSixteenUpperNineMatchedReturn.'+n+' '+' '.join(sd[n]['args']))
    check('audit.complete_application.'+n, tokens(ad['literal_'+n]['body']) == expected)
    check('audit.axiom_query.'+n, aud.count('#print axioms literal_'+n+'\n') == 1)
    check('source.axiom_query.'+n, src.count('#print axioms '+n+'\n') == 1)

copies = json.loads(files['EXACT_COPY_BINDINGS.json'])
check('copies.twelve', copies['count'] == len(copies['copies']) == 12)
for cp in copies['copies']:
    n = cp['name']; provider = files[cp['supplier']]; origin = declarations(provider)[n]
    check('copies.full_declaration.'+n, sd[n]['text'] == origin['text'])
    check('copies.offsets.'+n, sd[n]['offset'] == cp['source_character_offset'] and origin['offset'] == cp['supplier_character_offset'])
    # Exact recorded spans may include original trailing separator whitespace.
    span = provider[cp['supplier_character_offset']:]
    end = cp['exact_whole_declaration']['bytes']
    span = span.encode()[:end].decode()
    check('copies.raw_span.'+n, fp(span) == cp['exact_whole_declaration'] and
          src[cp['source_character_offset']:].encode()[:end] == span.encode())
    check('copies.visibility.'+n, sd[n]['visibility'] == origin['visibility'] == 'private' and cp['visibility_changed'] is False)

external_paths = {
  'NineMatchedAncestorPorts.lean': '/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean',
  'SeventeenOneHistory24.lean': '/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.lean',
  'UniformOneBoundary.lean': '/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.lean'}
external = {}
for n,p in external_paths.items():
    external[n] = read(Path(p))
    target = OUT/'reference'/n; target.parent.mkdir(parents=True, exist_ok=True); target.write_text(external[n])
save('EXTERNAL_DEFINITION_BINDINGS.json', {n:{'local_source':p, **fp(external[n])} for n,p in external_paths.items()})

template_file = json.loads(files['LITERAL_EXPANSION_TEMPLATES.json'])
templates = template_file['templates']
providers = {
 'MatchedArrival':sd, 'MatchedReturn':sd,
 'UpperNineState':declarations(files['reference/UpperNineAncestorRun.lean.txt']),
 'FutureEntry':declarations(files['reference/UpperNineAncestorRun.lean.txt']),
 'UpperFourSixRows':declarations(files['reference/UpperFourSixteenExclusion.lean.txt']),
 'P196.Research.NormalSixteenSixRowsFutureCut.Frame':declarations(files['reference/SixRowsFutureCut.lean.txt']),
 'Matched':declarations(external['NineMatchedAncestorPorts.lean']),
 'UpperMismatch':declarations(files['reference/ActualAncestorPhaseClosure.lean.txt']),
 'LowerMismatch':declarations(files['reference/ActualAncestorPhaseClosure.lean.txt'])}
for n, ds in providers.items():
    definition = ds[n.split('.')[-1]]
    check('template.actual_body.'+n, tokens(templates[n]['body']) == tokens(definition['body']))
    check('template.actual_parameters.'+n, templates[n]['args'] == definition['args'])
tri = declarations(external['SeventeenOneHistory24.lean'])
check('template.T.actual', tokens(tri['T']['body']) == tokens(templates['T']['body']))
check('template.R.recursive_actual', tokens(tri['R']['body']) == tokens('nextColumns (T U L) L') and
      tokens(templates['R']['body']) == tokens('nextColumns ('+tri['T']['body']+') L'))
check('template.Q.recursive_actual', tokens(tri['Q']['body']) == tokens('nextColumns (R U L) L') and
      tokens(templates['Q']['body']) == tokens('nextColumns ('+templates['R']['body']+') L'))
for n in ['T','R','Q']:
    check('template.parameters.'+n, templates[n]['args'] == tri[n]['args'] == ['U','L'])

def expand(t):
    for n, item in templates.items():
        t = subst_terms(t, n, item['args'], tokens(item['body']))
    return t

for n in PUBLIC[:3]:
    sh = tokens(sd[n]['header']); sh[sh.index(n)] = 'literal_'+n
    check('literal.full_expansion.'+n, expand(sh) == tokens(ad['literal_'+n]['header']))
check('literal.actual51_expanded_new_result', expand(source_extra) == literal_extra)
st = expand(sd[PUBLIC[-1]]['telescope'])
check('literal.actual51_expanded_telescope', st == expand(ad['literal_'+PUBLIC[-1]]['telescope']))
check('literal.actual_parent_frozen', interfaces['entire_checked_parent_literal_conclusion'].strip() ==
      parent_lit['header'].split(' :\n',1)[1].strip())
check('source.actual_parent_frozen', interfaces['entire_checked_parent_source_conclusion'].strip() ==
      parent['header'].split(' :\n',1)[1].strip())

# Proof-specific structural bindings supplement the separate complete mathematical reading.
future = sd[PUBLIC[0]]['body']
arrival = sd[PUBLIC[1]]['body']
run = sd[PUBLIC[2]]['body']
actual_body = sd[PUBLIC[3]]['body']
check('future.uses_explicit_lowC_one', 'nine ql qh bi9 bl cl' in future and
      'cuts.2.2.2.1.trans cl' in future and '= 1' in templates['FutureEntry']['body'])
check('future.five_field_frame_namespace', 'P196.Research.NormalSixteenSixRowsFutureCut.Frame' in future and
      'FutureNineFrame.Frame' not in future)
check('future.supplier_guards_no_replacement', 'q L i hq hB room hg hB0 hC0 hsmall nine ql qh bi9 bl cl' in future)
check('future.terminal_room_internal', 'frame_terminal_room\n    q L i hi hg frame' in future)
check('future.next_emission_same_q', 'row_grow q L i hq room hg' in future)
check('arrival.current_A_from_same_match', 'A i = base + 9 * carry A (V - i) := matched.1' in arrival)
check('arrival.removes_ten_actual_P', 'same_zero_predecessor_double_high_impossible P U W L i' in arrival)
check('arrival.removes_sixteen_actual_P', 'same_one_predecessor_reflected_one_zero_one_impossible P U W L i' in arrival)
check('arrival.lower_exclusion_same_A_P_U', 'same_six_rows_exclude_next_lower A P U V W L i' in arrival)
check('arrival.upper_exclusion_low_carry', 'upper.2.1.symm.trans nextLow' in arrival and 'row_low A (i + 1)' in arrival)
check('arrival.same_ancestor_phase', 'same_matched_ancestor_phase_step A P V i hA hi hGrowA hAP bounded matched' in arrival)
check('arrival.extra_room_derived', 'matched_terminal_room A V (i + 1) nextBase hi hHead hGrowA nextMatch' in arrival)
check('arrival.future_only_conditional', 'intro nine\n  exact future_entry_nine_successor' in arrival)
check('run.previous_actual_index', 'run (j - 1) (by omega) (by omega)' in run and '(j - 1) + 1 = j' in run)
check('run.reflected_ancestor_same_A', 'row_high A V (j - 1) hA' in run)
check('run.same_witness_arrival_application', 'same_upper_matched_arrival_returns A P U V W L j base' in run)
check('actual.retains_complete_parent', 'refine ⟨current, ?_⟩' in actual_body)
check('actual.all51_parent_arguments', tokens('A P U V W L '+' '.join(parent['args'][6:])) ==
      tokens(actual_body.split(PARENT+'\n',1)[1].split('\n  refine',1)[0]))
check('actual.same_existential_witnesses', 'current.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374 u39nine' in actual_body and
      'exact ⟨j,base,after,returns,run,later⟩' in actual_body)
check('actual.head_bound_internal', 'have head : A 0 ≤ 9 := by simpa only [hA0] using Nat.le_refl 9' in actual_body)
check('actual.no_new_caller_premises', interfaces['new_actual_public_premises'] == 0)

saved = json.loads(files['reference/PARENT_CHECKED_COMPONENT.json'])
saved_native = json.loads(files['reference/PARENT_LEAN_VERIFICATION.json'])
check('parent.checked_source_identity', fp(files['reference/UpperNineAncestorRun.lean.txt']) == saved['source'])
check('parent.checked_audit_identity', fp(files['reference/UpperNineAncestorRunAudit.lean.txt']) == saved['audit'])
check('parent.saved_report_identity', fp(files['reference/PARENT_LEAN_VERIFICATION.json']) == saved['native_report'])
check('parent.closed_three_stages', len(saved_native['stages']) == 3 and
      all(x['returncode']==0 and not x['timed_out'] for x in saved_native['stages']))
check('parent.same_checked_object', all(x['object'] == saved['object'] for x in saved_native['stages']))
check('parent.no_prior_failure_erasure', saved['previous_failed_attempt']['seconds']=='11.44127249' and
      saved['current_charge_seconds']=='35.447369973' and saved['cost_reset'] is False)
cone=json.loads(files['DECLARED_IMPORT_CONE.json'])
check('cone.declared_only_67', cone['count']==len(cone['objects'])==67 and
      cone['physical_restoration_for_new_attempt'] is False and cone['native_authority'] is None)
check('cone.checked_parent', any(x['module']=='NormalSixteenUpperNineAncestorRun' and x['binding']==saved['object'] for x in cone['objects']))
author=json.loads(files['AUTHOR_DATA_REPORT.json'])
check('author.saved111_not_rerun', author['passed']==111 and author['failed']==0 and author['Lean_executions']==0)
history=json.loads(files['AUTHOR_DATA_SELECTOR_CORRECTION.json'])
check('history.failed_author_report_retained', history['first_report']=={'passed':85,'failed':26} and 'history/INITIAL_AUTHOR_DATA_REPORT.json' in files)
ac=json.loads(files['DRAFT_AUDIT_SELECTOR_CORRECTION.json'])
check('history.audit_argument_inverse', files['history/UNEXECUTED_AUDIT_ARGUMENT_DRAFT.lean.txt'].replace(ac['before_application'],ac['after_application'],1)==aud)
before=files['history/SOURCE_BEFORE_LOCAL_CALC_NORMALIZATION.lean.txt']
check('history.calc_unique_type_preserving_change', before.replace('by rw [aBack]; rfl', 'by simp only [aBack,Nat.mul_one]',1)==src)
for n,s in [('source',src),('audit',aud)]:
    check(n+'.no_untrusted_proof_escape', re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s) is None)
    check(n+'.strict_options', 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s)

result={'schema':1,'status':'PASS_SOURCE_ONLY' if all(r['passed'] for r in records) else 'REVIEWER_CHECKS_NEED_INSPECTION',
        'candidate':desc['candidate'],'readback':desc['readback'],'check_count':len(records),
        'passed':sum(r['passed'] for r in records),'failed':sum(not r['passed'] for r in records),'records':records,
        'author_111_executions':0,'Lean_executions':0,'native_or_provider_original_calls':0,
        'historical_suites_repeated':0,'source_or_audit_changes':0}
save('INDEPENDENT_DATA_REPORT.json',result)
save('PARSED_CURRENT_INTERFACES.json',{n:{k:v for k,v in sd[n].items() if k in ['name','header','args','telescope','result']} for n in PUBLIC})
save('CURRENT_PROOF_SPANS.json',{n:{'header':sd[n]['header'],'body':sd[n]['body'],'binding':fp(sd[n]['text'])} for n in ['exit_value_bounds','six_matched_bases']+PUBLIC})
print(json.dumps({'checks':len(records),'passed':result['passed'],'failed':result['failed'],
                  'failed_names':[r['name'] for r in records if not r['passed']]}))
