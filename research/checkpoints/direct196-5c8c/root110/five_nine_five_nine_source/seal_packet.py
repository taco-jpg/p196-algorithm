#!/usr/bin/env python3
"""Hash a source-only author packet. This script performs no native action."""
from pathlib import Path
import json
from build_packet import pin

ROOT=Path(__file__).resolve().parent
def load(name): return json.loads((ROOT/name).read_text())
def save(name,data):
    (ROOT/name).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
def filepin(name):return {'relative_path':name,**pin((ROOT/name).read_bytes())}

assessments=[
 ('entry','Only the supplied actual canonical row and exact head4 enter the generic theorem; width and clock are conclusions.'),
 ('small_widths','Widths3,5,7 fail by the existing odd-center parity condition; widths4,6 fail by reflection, hence n>=8.'),
 ('same_predecessor','Exactly one previous_columns call selects r/R. Both modes keep its canonicality, nextWidth and whole finite map.'),
 ('own_room_and_clock','nextWidth<=R+1 gives R>=7; the accepted own-width clock theorem at t-1 gives 3<=t-1 and t>=4.'),
 ('ng_first','The accepted non-nine inverse gives first2 with low1=0/far1=1.'),
 ('ng_second','The accepted neutral-nine inverse keeps both second9/low2=0 and second14/low2=1, with far2=1.'),
 ('ng_third','Both branches have third12 and low3=1; the retained second low determines far3=1-a.'),
 ('ng_last_high','The ports1,1/output9 cell is embedded into the exact accepted raw579 theorem, giving source14/low4=1/far4=0 without reselecting any actual row.'),
 ('ng_last_low','The accepted349 cell keeps source4/low4=0 and source9/low4=1, both far4=0. NgCell declarations are literally identical.'),
 ('ng_R8','The coincident carry indices at R8 force a1/b0; no other-width branch is removed.'),
 ('growing_outer','The accepted growing frame fixes first14, low1=1 and the entire OverflowTail.'),
 ('growing_balance','Three successive public balance calls use (A,B,p)=(5,4,1),(4,1,a),(1,8,b), producing the stated same-row source and low ports.'),
 ('growing_back','The final reflected bit f is an actual carry and retains carry(8+9c,f)=c; no unsupported reflected-bit choice is made.'),
 ('physical_cuts','All eight mode-specific cut equalities use existing accepted cut APIs and the actual low/far carries, alongside complete raw relations.'),
 ('growing_R7','The actual central parity gives c0 at R7; physical index overlap gives f=b, retaining the width7 corner.'),
 ('growing_R8','Physical index overlap gives f=c at R8, retaining the width8 corner.'),
 ('all_time_selection','The accepted actual144-third18 API applies to the same growing predecessor at its own R>=7. Its third1+9b cannot equal18 for b<2, so a1 at all clocks.'),
 ('parent_preservation','The selected predicate retains the entire original same-r/R body as one conjunct; its projection restores the exact parent. No whole5959 exclusion is claimed.')]
save('author_assessments.json',{
 'schema':'P196.5959.AuthorMathematicalAssessments.v1',
 'status':'AUTHOR_SOURCE_ASSESSMENTS_PENDING_INDEPENDENT_PEER_AND_NATIVE',
 'author':'issue_frontier','independent':False,'count':len(assessments),
 'assessments':[{'id':k,'assessment':v} for k,v in assessments],
 'mathematical_argument':filepin('mathematical_argument.md'),
 'new_native_actions':0,'transition_queries':0})
checks=load('author_checks.json')
assert checks['failed_checks']==0 and checks['executed_checks']==1041
combined=load('dependency_plan.json')
save('author_packet.json',{
 'schema':'P196.5959.AuthorPacket.v1','status':'SOURCE_ONLY_UNCOMPILED',
 'author':'issue_frontier','independent_peer':'PENDING_ROOT_ASSIGNMENT',
 'native_acceptance':'NOT_ATTEMPTED',
 'source_scope':'Actual5959 complete one-step incoming history plus same-witness all-time growing first-reflected-bit selection using an existing144 theorem.',
 'targets':combined['targets'],
 'counts':{'theorems':4,'predicates':3,'endpoints':7,
           'core_accepted_providers':124,'core_nodes':125,
           'combined_accepted_providers':134,'combined_nodes':136},
 'executed_author_checks':1041,'failed_author_checks':0,'author_mathematical_assessments':18,
 'credits':{
   'root_contribution':'Initial NG/G incoming-family outline and central ownership reservation.',
   'author_contribution':'Complete physical classifier, own-width/clock derivations, reflected width corners, exact accepted144 dedup and same-witness selection consumer.',
   'accepted_helpers':'Eight direct official private aliases and public APIs; zero accepted helper proof copies and zero new helper-theorem credit.',
   'root95_supplier':'Existing all-time actual144-third18 theorem, source74c250a1, reused with its original three-stage RESULT74703ad5; zero new credit.'},
 'preservation':{
   'same_original_r_R':True,'complete_parent_body_as_one_conjunct':True,
   'all_three_ng_branches':True,'all_growing_fourth_bits':True,
   'R7_and_R8_corners':True,'full_public_audits':True,
   'original124_rows_literal':True,'original144_restoration_metadata_retained':True,
   'common_tables_comparison':'Exact source/object/import triples only; no false whole-row equality claim.'},
 'boundaries':{
   'public_width_guard':False,'public_clock_guard':False,'extra_fourth_guard':False,
   'whole5959_exclusion':False,'new_graph_certificate':False,
   'historical_gate_upgrade':False,'historical_raw_object_read':False},
 'dedup':{
   'issue':'https://github.com/taco-jpg/p196-algorithm/issues/505',
   'comments':['8112003308','8136809071'],
   'exact_code_query':'five_nine_five_nine','exact_code_results':0,
   'scope':'Bounded current-comment and exact-name lookup only; not exhaustive repository absence.',
   'central_ledger_not_edited':True},
 'observer_corrections':[
   'Exact predicate inverse matcher now retains the already-present appended parentheses.',
   'Issue supplier matcher recognizes the actual abbreviated source74c250a1 reference; full identity is bound by the separately retained RESULT.'
 ],
 'new_native_actions':0,'accepted_proof_replays':0,'accepted_provider_builds':0,
 'object_reads':0,'restoration_actions':0,'original_transition_queries':0,
 'native_order':['P196.Direct196Overflow.BFiveNineFiveNineReturn',
                 'P196.Direct196Overflow.BFiveNineFiveNineSelectedReturn']})
excluded={'path_map.json','publication_rows.json','publication_receipt.json'}
files=[]
for path in sorted(ROOT.rglob('*')):
 if not path.is_file() or '__pycache__' in path.parts:continue
 rel=path.relative_to(ROOT).as_posix()
 if rel in excluded or rel.startswith('publication_chunks/'):continue
 files.append(filepin(rel))
pathmap={
 'schema':'P196.SourceOnlyPacket.PathMap.v1','status':'SOURCE_ONLY_UNCOMPILED',
 'root':str(ROOT),'author':'issue_frontier',
 'theorem_count':4,'predicate_count':3,'endpoint_count':7,
 'accepted_provider_count':134,'new_target_count':2,'node_count':136,
 'author_check_count':1041,'author_check_failures':0,'author_assessment_count':18,
 'independent_peer':'PENDING','native':'NOT_ATTEMPTED',
 'transport_note':'These are exact content identities. Separate publication_receipt.json records actual create and whole-readback observations; the map itself makes no native claim.',
 'files':files,'file_count':len(files)}
save('path_map.json',pathmap)
rows=files+[filepin('path_map.json')]
save('publication_rows.json',{'schema':'P196.5959.PublicationRows.v1','root':str(ROOT),'files':rows})
print(json.dumps({'files':len(files),'total_bytes':sum(x['bytes'] for x in rows),
                  'map':filepin('path_map.json')},ensure_ascii=False))
