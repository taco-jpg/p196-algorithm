#!/usr/bin/env python3
"""Two focused reviewer-predicate corrections; reuses the 31 original successes."""
import ast,decimal,hashlib,json,pathlib,re
D=pathlib.Path('/workspace/shared/p196-244-failure-data242/review390')
S=D/'sanitized'
def load(n):return json.loads((S/n).read_text())
def identity(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
old=json.loads((D/'COMPARISONS.json').read_text())
r=load('LEAN_VERIFICATION.json');b=load('control/BOOTSTRAP.json');leaf=r['stages'][-1]
runner=(S/'control/HOSTED_RUNNER.py').read_text()
log=(S/leaf['log']['path']).read_text()
tree=ast.parse(runner);allowed=None
for n in tree.body:
    if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='ALLOWED_AXIOMS' for t in n.targets):
        allowed=ast.literal_eval(n.value)
names=['P196.Research.OneEightLow111FourBaseTwoLowerOne.same_lower_four_base_two_existing_exit','P196.Research.OneEightLow111FourBaseTwoLowerOne.same_small_low110_four_six_eleven_base_two_refinement']
reports=[(n,[q.strip() for q in a.split(',')]) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.S)]
assert sum(c['pass'] for c in old['checks'])==31
changes=[
{'name':'two_unaccepted_report_names_and_sorryAx_preserved','pass':[n for n,_ in reports]==names and all(a==['propext','sorryAx','Classical.choice','Quot.sound'] for _,a in reports) and allowed=={'propext','Classical.choice','Quot.sound'},'correction':'The original controller ALLOWED_AXIOMS is a set. The earlier reviewer compared source-order list to a sorted list; membership and all original report names/axioms are unchanged.','detail':{'reports':reports,'allowed_axioms_sorted':sorted(allowed),'sorryAx_rejected':True,'query_gate':'NOT_EVALUATED_AFTER_EXIT1'}},
{'name':'unique_original_whole_charge_exact_and_leaf_included','pass':r['current_runner_charge_ns']==35147068669 and decimal.Decimal(r['current_runner_charge_seconds'])==decimal.Decimal('35.147068669') and decimal.Decimal(r['current_runner_charge_ns'])/decimal.Decimal(10**9)==decimal.Decimal(r['current_runner_charge_seconds']) and leaf['stage_elapsed_ns']==4718312296 and sum(x['stage_elapsed_ns'] for x in r['stages'])<r['current_runner_charge_ns'] and 'self.start_ns = bootstrap["started_monotonic_ns"]' in runner and 'self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns' in runner and b['started_monotonic_ns']<r['stages'][0]['launch_monotonic_ns']<leaf['process_end_monotonic_ns']<b['started_monotonic_ns']+r['current_runner_charge_ns'] and b['started_unix_ns']<r['runner_started_unix_ns']<r['stages'][0]['launch_unix_ns'],'correction':'The historical runner construction timestamp is later than the bootstrap timestamp. The actual charge uses bootstrap monotonic origin, as the original pinned runner explicitly records. Equality of the two distinct Unix timestamps was an erroneous reviewer predicate.','detail':{'bootstrap_started_monotonic_ns':b['started_monotonic_ns'],'bootstrap_started_unix_ns':b['started_unix_ns'],'runner_constructed_unix_ns':r['runner_started_unix_ns'],'whole_charge_ns':r['current_runner_charge_ns'],'whole_charge_seconds':r['current_runner_charge_seconds'],'compile_leaf_included_seconds':leaf['stage_elapsed_seconds'],'charge_scope':r['charge_scope']}}
]
final={c['name']:c for c in old['checks']}
for c in changes:
    assert final[c['name']]['pass'] is False
    final[c['name']]=c
result={'schema':'p196-agent390-original244-focused-reviewer-predicate-corrections-v1','original_comparisons':identity((D/'COMPARISONS.json').read_bytes()),'original_33_retained':True,'reused_successes_without_rerun':31,'focused_corrections':changes,'effective_total':len(final),'effective_passed':sum(c['pass'] for c in final.values()),'all_effective_pass':all(c['pass'] for c in final.values()),'original_source_control_receipt_unchanged':True,'candidate_changes':0,'native_calls':0,'PREPARE_calls':0}
raw=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode();(D/'FOCUSED_CORRECTIONS.json').write_bytes(raw)
print(json.dumps({'report':identity(raw),'effective_passed':result['effective_passed'],'effective_total':result['effective_total'],'focused_passes':sum(c['pass'] for c in changes),'all_effective_pass':result['all_effective_pass']}))

