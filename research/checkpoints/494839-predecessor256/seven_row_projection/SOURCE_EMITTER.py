"""Emit Lean literals from the selected saved paths only; never build arcs."""
from pathlib import Path
import json, hashlib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/seven_row_projection'
S = D / 'source/P196/W20ScalarT240'
S.mkdir(parents=True, exist_ok=True)
CAT = R / 'root_pending/checkpoint255/reused_incoming_catalogue/CATALOGUE.json'
SEL = R / 'root_pending/checkpoint255/research/saved_seven_row_loop_paths.json'
REV = R / 'root_pending/checkpoint256/research/seven_row_loop160_reverse_join_result.json'

def pin(b):
    if isinstance(b, str):
        b = b.encode()
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
                bytes=len(b), sha256=hashlib.sha256(b).hexdigest())

raw = CAT.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a'
cat = json.loads(raw)
selection = json.loads(SEL.read_text())
reverse = json.loads(REV.read_text())
assert selection['status'] == 'COMPLETE_SAVED_ARC_SELECTION'
assert selection['new_transition_expansions'] == 0
assert reverse['status'] == 'COMPLETE_TARGETED_REVERSE_JOIN'
states, edges = cat['states'], cat['transitions']
joined_states, joined_arcs, bindings = {}, {}, []

def state_name(ids):
    ids = tuple(ids)
    name = 'q' + '_'.join(map(str, ids))
    joined_states.setdefault(ids, name)
    return name

def record_arc(record, locator):
    ids = tuple(record['edges'])
    ss, rr = tuple(record['from']), tuple(record['to'])
    es = [edges[i] for i in ids]
    # These are identity joins between retained records, not transition checks.
    assert tuple(e[0] for e in es) == ss
    assert tuple(e[1] for e in es) == rr
    assert es[0][4] == es[1][2] and es[1][4] == es[2][2]
    labels = [es[0][2], es[0][3], es[0][4], es[1][3], es[1][4], es[2][3], es[2][4]]
    key = (ss, rr, ids)
    if key not in joined_arcs:
        joined_arcs[key] = dict(name='arc'+str(len(joined_arcs)), before=state_name(ss), after=state_name(rr),
                                labels=labels, edge_ids=list(ids))
    bindings.append(dict(selection_locator=locator, from_state_ids=list(ss), to_state_ids=list(rr),
                         edge_ids=list(ids), original_edges=es,
                         from_states=[states[i] for i in ss], to_states=[states[i] for i in rr],
                         labels=labels, declaration=joined_arcs[key]['name']))
    return joined_arcs[key]

paths = {}
for base in ['0', '80']:
    rec = selection['bases'][base]
    assert rec['self_loop_found']
    prefix = [record_arc(r, f'bases.{base}.prefix[{i}]') for i, r in enumerate(rec['prefix'])]
    suffix = [record_arc(r, f'bases.{base}.suffix[{i}]') for i, r in enumerate(rec['suffix'])]
    loop = record_arc(dict(**{'from':rec['loop_state'], 'to':rec['loop_state']}, edges=rec['loop_edges']), f'bases.{base}.loop_edges')
    paths[base] = dict(prefix=prefix, suffix=suffix, loop=loop, record=rec)
for i, rec in enumerate(selection['bases']['160']['saved_short_paths']):
    path = [record_arc(r, f'bases.160.saved_short_paths[{i}].path[{j}]') for j, r in enumerate(rec['path'])]
    paths['160_'+str(i)] = dict(path=path, record=rec)
rev = reverse['selected']
assert rev['loop_state'] == selection['bases']['0']['loop_state']
paths['160_loop'] = dict(prefix=paths['0']['prefix'], loop=paths['0']['loop'],
    suffix=[record_arc(r, f'reverse.selected.suffix[{j}]') for j,r in enumerate(rev['suffix'])],
    record=dict(entry=selection['bases']['0']['entry'], loop_state=rev['loop_state'],
                suffix=rev['suffix'], end=rev['end'], flush_edge=rev['flush_edge'],
                unpadded_length=len(selection['bases']['0']['prefix'])+len(rev['suffix'])))

def nat_tuple(xs):
    return '⟨'+','.join(map(str,xs))+'⟩'
def joint(ids):
    return '⟨'+','.join(nat_tuple(states[i]) for i in ids)+'⟩'

header = '''import P196.W20ScalarT240.Terminal73WholeIncomingDefs

/-! Certificates for selected saved seven-row projection paths only.
No caps witness or reachability exclusion is asserted. The first component
represents phases5/6/7 without a crop; the middle
component represents7/8/9 with phase8 moving; the last represents9/10/11 without
a crop. At a joint cut i the first two A/B cuts are i and the last A/B/C cuts
are i-1. Row7 coefficients/cuts coincide exactly; row9 is delayed one column.
The final predicate appends the phase8 scalar and consumes it in one last column.
All finite letters below are copied from saved selected catalogue rows.
-/
namespace W20ScalarT240.Terminal5SevenRowProjection
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure JointState where
  first : State
  middle : State
  last : State
deriving DecidableEq, Repr

structure Letter where
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
  x9 : Nat
  x10 : Nat
  x11 : Nat
deriving DecidableEq, Repr

def Compatible (s : JointState) : Prop :=
  s.first.loC=s.middle.loA ∧ s.first.hiC=s.middle.hiA ∧
  s.middle.loC=s.last.loA ∧ s.middle.hiC=s.last.hiA

def JoinedColumn (s r : JointState) (l : Letter) : Prop :=
  Compatible s ∧ Compatible r ∧
  Column s.first r.first l.x5 l.x6 l.x7 ∧
  Column s.middle r.middle l.x7 l.x8 l.x9 ∧
  Column s.last r.last l.x9 l.x10 l.x11

def entry (d f : Nat) : JointState :=
  ⟨⟨0,1,0,0,1,1,9⟩,⟨1,1,1,d,1,1,5+d⟩,⟨1,1,1,f,0,0,f⟩⟩

def Entry (s : JointState) : Prop :=
  s=entry 0 0 ∨ s=entry 0 1 ∨ s=entry 1 0 ∨ s=entry 1 1

/-- Exact scalar exits of a nonmoving odd/even pair t,t+1. -/
def NonmovingEnd (t : Nat) (s : State) : Prop :=
  s.loA=scalarCarry t ∧ s.hiA=scalarCarry t ∧
  s.loB=scalarCarry (t+1) ∧ s.hiB=scalarCarry (t+1) ∧
  s.loC=scalarCarry (t+2) ∧ s.hiC=scalarCarry (t+2) ∧
  2*scalarDigit t=scalar (t+1) ∧
  scalarDigit (t+1)+s.prevB=scalar (t+2)

/-- First and middle rows stop at width. The middle moving scalar coefficient
is normalized at its shared row9 cut and consumed by exactly one final9/10/11
column. The last scalar equations then close the same last triple. -/
def Finish (base : Nat) (s : JointState) (r : State) (y z : Nat) : Prop :=
  Compatible s ∧ NonmovingEnd (base+5) s.first ∧
  s.middle.loA=scalarCarry (base+7) ∧ s.middle.hiA=scalarCarry (base+7) ∧
  s.middle.loB=scalarCarry (base+8) ∧ s.middle.hiB=scalarCarry (base+8) ∧
  2*scalarDigit (base+7)=scalar (base+8) ∧
  (scalarDigit (base+8)+s.middle.prevB+s.middle.loC)/10=scalarCarry (base+9) ∧
  s.middle.hiC=(scalarDigit (base+8)+s.middle.prevB+scalarCarry (base+9))/10 ∧
  Column s.last r (scalarDigit (base+8)+s.middle.prevB) y z ∧
  NonmovingEnd (base+9) r

instance (s r : State) (x y z : Nat) : Decidable (Column s r x y z) := by
  unfold Column Bounded
  infer_instance
instance (s : JointState) : Decidable (Compatible s) := by
  unfold Compatible
  infer_instance
instance (s r : JointState) (l : Letter) : Decidable (JoinedColumn s r l) := by
  unfold JoinedColumn
  infer_instance
instance (s : JointState) : Decidable (Entry s) := by
  unfold Entry
  infer_instance
instance (t : Nat) (s : State) : Decidable (NonmovingEnd t s) := by
  unfold NonmovingEnd
  infer_instance
instance (base : Nat) (s : JointState) (r : State) (y z : Nat) : Decidable (Finish base s r y z) := by
  unfold Finish
  infer_instance

inductive Walk : Nat → JointState → JointState → Prop where
  | nil (s : JointState) : Walk 0 s s
  | cons {n : Nat} {s r z : JointState} (l : Letter)
      (edge : JoinedColumn s r l) (rest : Walk n r z) : Walk (n+1) s z

def ProjectionWitness (base n : Nat) : Prop :=
  ∃ s r : JointState, ∃ last : State, ∃ y z : Nat,
    Entry s ∧ Walk n s r ∧ Finish base r last y z

'''
out = [header]
for ids, name in joined_states.items():
    out.append(f'private def {name} : JointState := {joint(ids)}\n')
out.append('\n')
for arc in joined_arcs.values():
    out.append(f"/-- Saved transition indices {','.join(map(str,arc['edge_ids']))}. -/\n")
    out.append(f"private def {arc['name']} : Letter := {nat_tuple(arc['labels'])}\n")
    out.append(f"private theorem {arc['name']}_valid : JoinedColumn {arc['before']} {arc['after']} {arc['name']} := by decide\n\n")

common = paths['0']
assert [a['name'] for a in paths['80']['prefix']] == [a['name'] for a in common['prefix']]
assert paths['80']['loop']['name'] == common['loop']['name']
entry_name = state_name(common['record']['entry'])
loop_name = state_name(common['record']['loop_state'])
loop_arc = common['loop']['name']
out.append(f'theorem entry_common : Entry {entry_name} := by decide\n')
entry160 = state_name(paths['160_0']['record']['entry'])
out.append(f'theorem entry_one_sixty : Entry {entry160} := by decide\n\n')
out.append(f'theorem saved_loop : JoinedColumn {loop_name} {loop_name} {loop_arc} := {loop_arc}_valid\n\n')
out.append(f'''theorem pad_loop (n k : Nat) (z : JointState) (h : Walk n {loop_name} z) :
    Walk (n+k) {loop_name} z := by
  induction k with
  | zero => exact h
  | succ k ih => exact Walk.cons {loop_arc} saved_loop ih

''')
pa, pb = common['prefix']
out.append(f'''private theorem prepend_two (n : Nat) (z : JointState) (h : Walk n {loop_name} z) :
    Walk (n+2) {entry_name} z := by
  exact Walk.cons {pa['name']} {pa['name']}_valid (Walk.cons {pb['name']} {pb['name']}_valid h)

''')

def emit_walk(name, arcs, before, after):
    out.append(f'theorem {name} : Walk {len(arcs)} {before} {after} := by\n')
    for arc in arcs[:-1]:
        out.append(f"  apply Walk.cons {arc['name']} {arc['name']}_valid\n")
    arc = arcs[-1]
    out.append(f"  exact Walk.cons {arc['name']} {arc['name']}_valid (Walk.nil {after})\n\n")

flush_records = []
for key in ['0','80','160_loop']:
    base = '160' if key=='160_loop' else key
    rec = paths[key]['record']
    end = state_name(rec['end'])
    word = 'zero' if base == '0' else 'eighty' if base == '80' else 'one_sixty_pumped'
    emit_walk('suffix_'+word, paths[key]['suffix'], loop_name, end)
    fe = edges[rec['flush_edge']]
    assert fe[0] == rec['end'][2]
    final = nat_tuple(states[fe[1]])
    out.append(f'theorem finish_{word} : Finish {base} {end} {final} {fe[3]} {fe[4]} := by decide\n\n')
    out.append(f'''theorem padded_{word} (k : Nat) : ProjectionWitness {base} ({rec['unpadded_length']}+k) := by
  refine ⟨{entry_name},{end},{final},{fe[3]},{fe[4]},entry_common,?_,finish_{word}⟩
  have h := prepend_two ({len(paths[key]['suffix'])}+k) {end}
    (pad_loop {len(paths[key]['suffix'])} k {end} suffix_{word})
  have length : ({len(paths[key]['suffix'])}+k)+2={rec['unpadded_length']}+k := by omega
  simpa only [length] using h

theorem all_lengths_{word} (n : Nat) (hn : {rec['unpadded_length']}≤n) : ProjectionWitness {base} n := by
  have length : {rec['unpadded_length']}+(n-{rec['unpadded_length']})=n := by omega
  simpa only [length] using padded_{word} (n-{rec['unpadded_length']})

''')
    flush_records.append(dict(base=int(base),selection_locator='reverse.selected.flush_edge' if key=='160_loop' else f'bases.{base}.flush_edge',edge_id=rec['flush_edge'],
                              original_edge=fe,from_state=states[fe[0]],to_state=states[fe[1]],
                              finish_theorem='finish_'+word))

for i in range(len(selection['bases']['160']['saved_short_paths'])):
    rec = paths['160_'+str(i)]['record']
    end = state_name(rec['end'])
    emit_walk('saved_one_sixty_'+str(i), paths['160_'+str(i)]['path'], entry160, end)
    fe = edges[rec['flush_edge']]
    assert fe[0] == rec['end'][2]
    final = nat_tuple(states[fe[1]])
    out.append(f'theorem finish_one_sixty_{i} : Finish 160 {end} {final} {fe[3]} {fe[4]} := by decide\n\n')
    out.append(f'''theorem finite_one_sixty_{i} : ProjectionWitness 160 {len(rec['path'])} := by
  exact ⟨{entry160},{end},{final},{fe[3]},{fe[4]},entry_one_sixty,
    saved_one_sixty_{i},finish_one_sixty_{i}⟩

''')
    flush_records.append(dict(base=160,selection_locator=f'bases.160.saved_short_paths[{i}].flush_edge',edge_id=rec['flush_edge'],
                              original_edge=fe,from_state=states[fe[0]],to_state=states[fe[1]],
                              finish_theorem='finish_one_sixty_'+str(i)))

out.append('/-- Retained shortest selected finite lengths; pumping is provided separately. -/\n')
out.append('theorem selected_allowed_bases : ProjectionWitness 0 6 ∧ ProjectionWitness 80 7 ∧ ProjectionWitness 160 4 := by\n')
out.append('  exact ⟨padded_zero 0,padded_eighty 0,finite_one_sixty_0⟩\n\n')
out.append('''theorem all_allowed_bases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 7≤n) : ProjectionWitness base n := by
  rcases hb with rfl | rfl | rfl
  · exact all_lengths_zero n (by omega)
  · exact all_lengths_eighty n hn
  · exact all_lengths_one_sixty_pumped n hn

''')
audits = ['saved_loop','pad_loop','all_lengths_zero','all_lengths_eighty','all_lengths_one_sixty_pumped'] + ['finite_one_sixty_'+str(i) for i in range(4)] + ['selected_allowed_bases','all_allowed_bases']
for name in audits:
    out.append('#print axioms '+name+'\n')
out.append('end W20ScalarT240.Terminal5SevenRowProjection\n')
text = ''.join(out)
source = S / 'Terminal5SevenRowProjection.lean'
source.write_text(text)
binding = dict(schema='p196-seven-row-saved-projection-bindings-v1',status='LITERALS_EXTRACTED_ONLY',
               catalogue=pin(raw),selection=pin(SEL.read_bytes()),reverse_selection=pin(REV.read_bytes()),source=pin(text),
               joined_records=bindings,flush_records=flush_records,
               state_declarations=[dict(name=name,ids=list(ids),values=[states[i] for i in ids]) for ids,name in joined_states.items()],
               graph_expansions=0,endpoint_searches=0,arithmetic_evaluations=0,physical_replays=0,
               qualification='The emitter performs retained-index and literal identity checks only. Lean decides each selected local column and scalar finish independently; Runtime owns native invocation.')
(D/'SAVED_BINDINGS.json').write_text(json.dumps(binding,ensure_ascii=False,indent=2)+'\n')
(D/'EMITTER_RECEIPT.json').write_text(json.dumps(dict(source=pin(text),bindings=pin((D/'SAVED_BINDINGS.json').read_bytes()),
    source_path=str(source),selected_joined_records=len(bindings),unique_joined_arcs=len(joined_arcs),
    joined_states=len(joined_states),flush_records=len(flush_records),prints=len(audits),
    input_catalogue=pin(raw),input_selection=pin(SEL.read_bytes()),input_reverse_selection=pin(REV.read_bytes()),physical_calls=0,query_calls=0,native_calls=0),indent=2)+'\n')
print(json.dumps(dict(source=pin(text),path=str(source),joined_arcs=len(joined_arcs),states=len(joined_states),prints=len(audits)),indent=2))
