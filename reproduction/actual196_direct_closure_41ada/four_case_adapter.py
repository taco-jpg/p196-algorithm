"""Consume the Lean four-case theorem in the exact 21-state label convention.

The report and two source hashes must be supplied as already reviewed pins.
This module neither starts a solver nor asserts any invariant exists.
"""
import hashlib,json
PREFIXES=((6,13),(4,11),(13,),(6,10,4,4,6))
CASES=((19,16,17,20),(20,16,17,19),(19,20,17,16),(19,16,20,10))
LABELS=[[],[2,15,3],[2,15],[1,7,11],[1,7],[10,6],[10],[18],[9,3],[9],[18,7],[4],[6],[7],[15],[1],[10,6,14],[9,16],[5],[2,15,3,2]]
MODULES=('P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryDistinctness',
         'P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryAssignments')
NAMESPACE='Agent104.DFASafety.TwentyOneStateLowerBound.'
ENDPOINTS={NAMESPACE+x for x in (
 'state613_ne_state411','state613_ne_state13','state411_ne_state13',
 'time19_ne_state613','time19_ne_state411','time19_ne_state13',
 'four_numeric_assignments','four_labelled_query_assignments')}
STANDARD={'propext','Quot.sound','Classical.choice'}
def require(ok,message):
 if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def check_gate(report_raw,source_raw,expected):
 require(sha(report_raw)==expected['report_sha256'],'Four-case report bytes differ')
 r=json.loads(report_raw)
 require(r['status']=='passed' and not r['errors'],'Four-case gate did not pass')
 require(r['source_commit']==expected['source_commit'],'Four-case source commit differs')
 require(set(r['requested_build_modules'])==set(MODULES),'Four-case module set differs')
 require(all(v['status']=='passed' for v in r['phases'].values()),'Four-case gate phase incomplete')
 k=r['phases']['kernel_replay']
 require((k['module_count'],k['requested_replay_count'],k['accepted_unchanged_count'],k['incomplete_count'])==(2,2,0,0),'Four-case fresh replay counts differ')
 require(r['phases']['axioms']['endpoint_entries_checked']==8,'Four-case audit count differs')
 observed={};requested=[]
 for a in r['endpoint_audits'].values():
  for name,axioms in a['observed_axioms'].items():
   require(name not in observed,'Repeated audited endpoint');observed[name]=axioms
  requested.extend(a['requested'])
 require(set(requested)==ENDPOINTS and len(requested)==8 and set(observed)==ENDPOINTS,'Four-case endpoint set differs')
 require(all(set(v)<=STANDARD for v in observed.values()),'Unexpected four-case axiom')
 for mod in MODULES:
  h=expected['source_sha256'][mod]
  require(sha(source_raw[mod])==h==r['source_modules_sha256'][mod],'Four-case source bytes differ: '+mod)
 return dict(report_sha256=sha(report_raw),source_commit=r['source_commit'],sources=expected['source_sha256'],checked=True)
def apply_four_cases(learner,cfg,gate):
 require(gate.get('checked') is True,'Four-case proof gate absent')
 require(learner.k==cfg['states']==21 and cfg['prefix_labels']==LABELS,'Four-case state/label convention differs')
 require(not getattr(learner,'_four_case_applied',False),'Four-case constraints already applied')
 before=len(learner.cnf)
 for prefix in PREFIXES:learner.prefix(prefix)
 prefix_clauses=len(learner.cnf)-before
 selectors=[learner.v('actual196_four_case',i) for i in range(4)]
 learner.clause(selectors)
 for selector,case in zip(selectors,CASES):
  for prefix,state in zip(PREFIXES,case):learner.clause([-selector,learner.s(prefix,state)])
 excluded=0
 for i,prefix in enumerate(PREFIXES):
  domain={case[i] for case in CASES}
  for state in range(21):
   if state not in domain:learner.clause([-learner.s(prefix,state)]);excluded+=1
 require(excluded==74 and len(learner.cnf)-before-prefix_clauses==91,'Four-case clause count differs')
 learner._four_case_applied=True
 return dict(proof_gate=gate,selectors=4,case_clauses=17,domain_units=74,
             prefix_clauses=prefix_clauses,prefixes=PREFIXES,cases=CASES)
def validate_four_case_model(model):
 require(model['k']==21,'Four-case model has a different size')
 states=[]
 for prefix in PREFIXES:
  q=0
  for letter in prefix:q=model['delta'][q][letter]
  states.append(q)
 require(tuple(states) in CASES,'Candidate violates the verified four-case constraint')
 return states
