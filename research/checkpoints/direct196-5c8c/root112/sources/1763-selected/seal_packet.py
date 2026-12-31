from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,v):(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assessments=[
 ('SCOPE','Four public endpoints refine supplied histories or retain the original Canonical+head entrance. No entry width, time, later column or branch parameter is added.'),
 ('LITERAL_ONE','The full original1763 existential binder list and its entire body remain literal. The original body is one conjunct before the new bit and deeper-history fields.'),
 ('LOW','On the SAME r/R, a0 and retained b≤a force b0. The exact1060 family endpoint receives the original canonical witness, cbit and normalized full four-column head once, giving c0 and its entire predicate.'),
 ('HIGH','On the SAME r/R, a1/b0 yields exact10150 fourth3+9c. The existing pending10150 endpoint excludes it. Retained b≤c and cbit then force c1.'),
 ('BITS','Both a=b and b=c are explicit, together with the000/111 disjunction. The111 arm and all free final reflected-bit data remain live.'),
 ('PORTS','All original own widths/clocks, complete maps, mode, physical low/far carries, cut states, raw growing relation and width7/8 corner clauses remain in the unchanged body.'),
 ('ENTIRE_LOW_HISTORY','The appended field is the full TenSixZeroThreeEarlierAt(t-1)Rr predicate, not merely its head or existence projection. Its three NG rows and all derived fields remain available.'),
 ('SUPPLIED_HISTORY','The refinement endpoint destructures the supplied old tuple once and returns its saved complete body. The entrance wrapper calls the old actual theorem exactly once.'),
 ('LITERAL_OUTER','The full original214126 body, including its old nested1763 history, is one unchanged conjunct inside the SAME outer r/R existential.'),
 ('OUTER_SELECTION','The outer proof projects the already supplied inner history and applies the new refinement to it. It does not select a second1763 predecessor or invoke previous_columns.'),
 ('INTERFACE_LIMIT','The outer public type binds old and selected inner predicates to the SAME outer r/R. It does not add a separate equality between arbitrary independently unpacked nested existential witnesses.'),
 ('AUDIT','All four full theorem headers and both full expanded predicate RHS values are audited, with typed signatures and six axiom prints. Both parent-body inverses are exact text inverses.'),
 ('DEPENDENCIES','All140 accepted rows are literal to1060; original CP162 qualifications remain. Three direct source-only parents are explicit pending entries with complete original records. Exact graph144 has no unused provider.'),
 ('CREDIT','Root authored1763 and10150 and assigned the composition; this author authored1060 and this consumer. This author inspection is not an independent peer. No new scalar proof, native action, accepted replay or object restoration occurs.')]
dump('author_assessments.json',{'assessment_count':len(assessments),'assessments':[{'id':k,'assessment':v} for k,v in assessments],
 'author':'issue_frontier','independent':False,'native_verification':False})
checks=json.loads((W/'author_checks.json').read_text());p=json.loads((W/'dependency_plan.json').read_text())
dump('author_packet.json',{'schema':'p196.1763-selected-composition.author-packet.v1',
 'status':'SOURCE_ONLY_PENDING_THREE_PARENTS_INDEPENDENT_PEER_AND_NATIVE','module':p['target']['module'],
 'source':p['target']['source'],'audit':p['target']['audit'],'plan':pin(W/'dependency_plan.json'),
 'full_theorems':4,'full_predicates':2,'endpoints':6,'accepted_providers':140,'pending_parents':3,'nodes':144,
 'author_checks':{'passed':checks['passed'],'failed':checks['failed'],'report':pin(W/'author_checks.json')},
 'author_assessments':{'count':len(assessments),'report':pin(W/'author_assessments.json')},
 'coordination':{'issue':505,'owned_comment':8195182063,'root_ledger_changed':False},
 'native_actions':0,'accepted_proof_replays':0,'raw_object_reads':0,'restoration_actions':0,'original_transition_queries':0})
exclude={'path_map.json','publication_rows.json','publication_receipt.json'}
files={}
for f in sorted(W.rglob('*')):
 if not f.is_file() or f.name in exclude or '__pycache__' in f.parts:continue
 f.read_bytes().decode('utf8');files[f.relative_to(W).as_posix()]={'path':str(f),**pin(f)}
dump('path_map.json',{'schema':'p196.1763-selected-composition.source-map.v1','status':'SOURCE_ONLY_PENDING_THREE_PARENTS_INDEPENDENT_PEER_AND_NATIVE',
 'root':str(W),'payload_count':len(files),'source':p['target']['source'],'audit':p['target']['audit'],'plan':pin(W/'dependency_plan.json'),
 'files':files,'publication_status':'Computed Git identities; actual create/whole-readback evidence is separate.','native_actions':0})
rows=[{'relative_path':name,**row} for name,row in files.items()]
rows.append({'relative_path':'path_map.json','path':str(W/'path_map.json'),**pin(W/'path_map.json')})
dump('publication_rows.json',rows)
print(json.dumps({'payloads':len(files),'map':pin(W/'path_map.json'),'rows':len(rows)}))
