#!/usr/bin/env python3
"""Seal actual existing UTF-8 source/metadata artifacts; no remote/native action."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
 'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(p,v): (W/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assessments=[
 ('SCOPE','The only new public entry fields are actual canonicality, the stated fourth3/12 family and its binary parameter. No width/time guard is added.'),
 ('REUSE','Eight exact private aliases call already accepted declarations. Generic211 actual nongrowth and actual1514-large are direct public calls, not copied proofs.'),
 ('MODE1060','The growing outer10 branch is retained before contradiction: q0=9, low1=0, far1=1. Its second output6 forces q1=16 and then positive third delay contradicts0.'),
 ('MODE530','Accepted growing_output_bounds at A=5 gives at least4 in the second column, excluding output3.'),
 ('FIRST_NG','Old inverse and zero-cell APIs produce530(1+5c), low0000/far000(1-c), before c is selected.'),
 ('SECOND_NG','The SAME first actual predecessor produces2119(10+2c), low0111/far111c. The one-one zero cell is treated by its exact accepted helper.'),
 ('THIRD_MODE','CP162 generic211 predecessor theorem is called once on the SAME s. Its old actual1118 exclusion is reused; the raw local111809 branch is not mistaken for an actual row.'),
 ('NEUTRAL_NINE','Both159(15+c) and1514(14+c), including distinct low3/far4 bits, are retained explicitly before invoking the old large-fourteen exclusion.'),
 ('OLD_EXCLUSION','The old actual_one_five_fourteen_large_impossible receives the SAME u and own width≥5; fourth14+c satisfies its≥10 condition.'),
 ('NEW_BOUND_COMPOSITION','For actual15916, the accepted first-one wrapper and balance APIs(1,4),(4,5) lead to the accepted A=5 fourth bound≤15. This is the sole new finite obstruction used to select c=0.'),
 ('LIVE_BRANCH','Actual15915 remains in the conclusion. Neither its raw growing alternatives nor its actual existence is asserted away.'),
 ('WIDTH_INITIAL','Current reflection excludes n3,4,5,6. At n5 the second and fourth would be6 and3+9c, which cannot agree for a natural c.'),
 ('WIDTH7','After c0, the SAME current width7 central fourth is3, contradicting its actual admissible even-center condition.'),
 ('WIDTH8','The SAME first source width8 makes low4=0 and far4=1 coincide. This derives n≥9 without an entry assumption.'),
 ('CLOCK','Natural subtraction is normalized explicitly between selected rows. Own-width≥5 on u gives3≤t-3; the closed Nat lemma yields6≤t.'),
 ('HISTORY','All three canonical rows, equalities of own widths, all complete finite maps, source modes, twelve low/far pairs, twelve physical cuts and three NoOverflow relations appear in one existential tuple.'),
 ('AUDIT','All three full theorem headers are audited, and the complete predicate RHS is asserted by an exact rfl inverse with a typed signature and all four axiom prints.'),
 ('QUALIFICATION','Original CP162 Terminal/Survivor results have exactly three successful actions and1210 wall limits. Other reused original parent qualifications and all old124 rows are literal; no four-gate upgrade.'),
 ('EVIDENCE','The11/0 scalar comparisons are original-equation diagnostics only. They preserve raw non-admissible first-zero branches and perform no orbit query/certificate/Lean execution.'),
 ('BOUNDARY','Independent peer and native acceptance are pending. The graph has140 accepted providers/141nodes, with no pending supplier and no object access by this author.')]
dump('author_assessments.json',{'authored_by':'/root/issue_frontier','independent':False,
 'root_contribution':'Root supplied the initial1060→530→2119 hypothesis and the1763 caller. Author checked modes, selected exact old CP162 APIs, derived15916 and boundary conclusions, and authored source/audit.',
 'assessments':[{'id':k,'assessment':v,'finding':None} for k,v in assessments],
 'assessment_count':len(assessments),'new_native_verification':False})
plan=json.loads((W/'dependency_plan.json').read_text())
checks=json.loads((W/'author_checks.json').read_text())
dump('author_packet.json',{'schema':'p196.1060.author-packet.v1','status':'SOURCE_ONLY_PENDING_INDEPENDENT_PEER_AND_NATIVE',
 'module':plan['target']['module'],'source':pin(W/plan['target']['source_path']),
 'audit':pin(W/plan['target']['audit_path']),'plan':pin(W/'dependency_plan.json'),
 'full_theorems':3,'predicate_bodies':1,'endpoints':4,
 'author_checks':{'passed':checks['passed'],'failed':checks['failed'],'report':pin(W/'author_checks.json')},
 'author_assessments':{'count':len(assessments),'report':pin(W/'author_assessments.json')},
 'scalar_diagnostic':{'checks':11,'failed':0,'report':pin(W/'scalar_evidence.json'),'qualification':'Not a proof, occurrence assertion, original transition query or graph recomputation.'},
 'coordination':{'issue':505,'comment':8195182063,'root_ledger_modified':False},
 'accepted_proof_replays':0,'native_actions':0,'object_reads':0,'object_restorations':0})
excluded={'path_map.json','publication_rows.json','publication_receipt.json'}
files={}
for p in sorted(W.rglob('*')):
 if not p.is_file() or p.name in excluded or '__pycache__' in p.parts:continue
 b=p.read_bytes();b.decode('utf-8')
 rel=p.relative_to(W).as_posix();files[rel]={'path':str(p),**pin(p)}
dump('path_map.json',{'schema':'p196.1060.source-map.v1','status':'SOURCE_ONLY_PENDING_INDEPENDENT_PEER_AND_NATIVE',
 'root':str(W),'files':files,'payload_count':len(files),
 'publication_status':'Git identities computed here; physical create/readback recorded separately.',
 'native_actions':0,'accepted_proof_replays':0,'object_reads':0,'object_restorations':0})
rows=[{'relative_path':rel,**v} for rel,v in files.items()]
rows.append({'relative_path':'path_map.json','path':str(W/'path_map.json'),**pin(W/'path_map.json')})
dump('publication_rows.json',rows)
print(json.dumps({'payload_count':len(files),'map':pin(W/'path_map.json'),'rows':len(rows)}))
