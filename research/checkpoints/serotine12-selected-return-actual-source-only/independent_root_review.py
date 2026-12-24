"""Independent source/API review; no Lean or native execution."""
from pathlib import Path
import hashlib, importlib.util, json, re
ROOT = Path('/workspace/scratch/a43c7950c7f3')
OUT = ROOT/'recovery-selected-return/pending'
SOURCE = OUT/'SelectedReturnActual.lean.txt'
EXPECTED = 'bc61be871b5ab9094cda2bdaee871c317ed27a51e84433250ff9e42ee473df12'
PARSER = ROOT/'hosted-positive-prep/recovered-historical-controls/95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764.lean_source.py'
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(SOURCE)==EXPECTED
assert digest(PARSER)=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec=importlib.util.spec_from_file_location('frozen_source_parser',PARSER)
rules=importlib.util.module_from_spec(spec)
spec.loader.exec_module(rules)
text=SOURCE.read_text(); clean=rules.strip(text)
assert not list(rules.banned_matches(clean)) and not list(rules.meta_matches(clean))
endpoints=re.findall(r'^theorem\s+(\w+)',clean,re.M)
assert endpoints==['actual_maximum_excludes_selected_previous','left20_trace_maximum_selected_restriction']
assert re.findall(r'^#print axioms\s+(\w+)',clean,re.M)==endpoints
assert clean.count('(hC :')==2
assert 'P (u%76)' not in clean and 'P (t.val%76)' not in clean
refs={
 'SelectedReturnScalar':('lean-work/evidence/SelectedReturnIndependentReview/sources/SelectedReturnScalar.lean.txt','PENDING'),
 'SelectedReturnPhysical':('lean-work/evidence/SelectedReturnIndependentReview/sources/SelectedReturnPhysical.lean.txt','PENDING'),
 'MaximalBoundary':('recovery-selected-return/dependencies/MaximalBoundary.lean.txt','PENDING'),
 'MaximalReturn':('recovery-math-from-checkpoint/additional-pending/MaximalReturn.lean.txt','PENDING'),
 'PositiveTargetRetained':('lean-work/lean/P196/NeutralNineBoundaryClock/PredecessorTrace/PositiveTargetRetained.lean','PENDING_ORIGINAL_FIVE_GATE'),
 'GainTwo':('lean-work/lean/P196/NeutralNineBoundaryClock/GainTwo.lean','PRIOR_ACCEPTED_SOURCE_REUSED'),
 'PredecessorData':('lean-work/lean/P196/NeutralNineBoundaryClock/PredecessorTrace/Data.lean','PRIOR_ACCEPTED_SOURCE_REUSED'),
 'BoundaryState':('lean-work/lean/P196/NeutralNineBoundaryClock/State.lean','PRIOR_ACCEPTED_SOURCE_REUSED'),
 'UnitGainState':('lean-work/lean/P196/NeutralNineBoundaryClock/UnitGainState.lean','PRIOR_ACCEPTED_SOURCE_REUSED'),
 'NineteenLiteralExclusion':('lean-work/lean/P196/NeutralNineBoundaryClock/NineteenLiteral/Exclusion.lean','PRIOR_ACCEPTED_SOURCE_REUSED'),
}
bindings={n:{'path':p,'sha256':digest(ROOT/p),'bytes':(ROOT/p).stat().st_size,'status':s} for n,(p,s) in refs.items()}
assert bindings['MaximalBoundary']['sha256']=='60ffe65200827eb6aa1262731c338b0aa5ba516cb0a9abf41221e334c8204a8d'
report={
 'schema':'p196-selected-return-actual-source-review-v1',
 'status':'SOURCE_AND_MATHEMATICAL_API_REVIEW_PASS_NOT_COMPILED',
 'reviewer':'GPT-6 Astra Pro / root12',
 'source':{'path':str(SOURCE),'sha256':EXPECTED,'bytes':SOURCE.stat().st_size},
 'endpoints':endpoints,'imports':rules.imports(text),'dependency_bindings':bindings,
 'reviewed_obligations':[
  'All four physical words and trace states use the same P,S,N. Modulo76 changes frame labels only.',
  'Modulo228 includes t=226 with j1=227,j2=0,j3=1,j4=2. Even t<228 implies j3-1=j2.',
  'The maximum inequality at j4 and the pending MaximalReturn interface supply four zero movement flags and exact gain two.',
  'The accepted nineteen-tail exclusion supplies target run<=18 without a stronger unproved tail bound.',
  'PositiveTargetRetained supplies the third row and its retained coefficient from the same fourth edge.',
  'The accepted GainTwo.left20_two_gain_previous_nine supplies the actual second-row prefix F and its exit.',
  'The three original Accept premises retain actual rows, original guards and crops. The original hC is explicit and used.',
  'The corrected physical obstruction derives its final actual prefix carry bit; no fresh unconstrained scalar replaces it.',
  'The existential endpoint reuses left20_predecessor_trace and attaches the restriction to that same trace.'
 ],
 'limitations':[
  'Pending imports and this module still require strict compile, same-object official replay and imported endpoint audits.',
  'No hC derivation, cap nonexistence, maximum-run lower bound, or original196 verdict is established.',
  'Lexical and source/API review is not Lean verification.'
 ],
 'native_invocations':0,'compiler_probes':0,'accepted_dependency_replays':0,'P196':'UNRESOLVED'
}
dest=OUT/'independent-root-review.json'
dest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'source_sha256':EXPECTED,'review_sha256':digest(dest),'dependency_bindings':len(bindings),'endpoints':len(endpoints),'native_invocations':0}))
