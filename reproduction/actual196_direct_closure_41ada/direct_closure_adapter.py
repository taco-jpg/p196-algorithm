"""Reuse the existing synth.Enc closure block with the original ICE variables.

The original source is pinned and executed unchanged. Its already present DFA
one-hot block is skipped; execution stops at the first safety-variable request.
The original complete safety/closure checkers remain mandatory for a model.
This adapter supplies no UNSAT or P196 theorem.
"""
from pathlib import Path
import hashlib,importlib.util,sys

SYNTH_SHA='71c850dadc462113ff38415276a8288ef30c8e927ac924c3e9e0b4d0212a8754'
FOLDED_SHA='5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'

def sha(b):return hashlib.sha256(b).hexdigest()
def require(ok,message):
 if not ok:raise ValueError(message)

def add_direct_closure(learner,vendor_dir):
 vendor_dir=Path(vendor_dir).resolve()
 require(not getattr(learner,'_direct_closure_applied',False),'Direct closure was already applied')
 for name,h in [('synth.py',SYNTH_SHA),('folded.py',FOLDED_SHA)]:
  require(sha((vendor_dir/name).read_bytes())==h,'Pinned closure source differs: '+name)
 folded=sys.modules.get('folded')
 require(folded is not None and Path(folded.__file__).resolve()==vendor_dir/'folded.py',
         'The pinned independent transducer must already be loaded')
 spec=importlib.util.spec_from_file_location('p196_original_direct_synth',vendor_dir/'synth.py')
 original=importlib.util.module_from_spec(spec);spec.loader.exec_module(original)
 require(original.FD is folded,'Direct encoder imported a different transducer')
 class EndClosure(Exception):pass
 counts={'closure_clauses':0,'existing_transition_clauses_skipped':0}
 class ClauseSink:
  def append(self,clause):
   keys=[learner.ids.obj(abs(x)) for x in clause]
   tags={key[0] for key in keys}
   if tags<={'d'}:
    counts['existing_transition_clauses_skipped']+=1;return
   require(bool(tags&{'Rc','X'}) and tags<={'d','e','Rc','X'},'Unexpected original closure clause family')
   learner.clause(clause);counts['closure_clauses']+=1
 class Bridge(original.Enc):
  def v(self,*key):
   if key[0]=='Rs':
    require(key==('Rs',0,folded.INIT,1),'Unexpected closure stopping point')
    raise EndClosure()
   require(key[0] in {'d','Rc','X'},'Unexpected direct encoder variable')
   return learner.ids.id(key)
  def f(self,q,z):
   require(z in self.Z,'Invalid original end symbol')
   return learner.e(q,0 if z==folded.E else z[1]+1)
 bridge=object.__new__(Bridge)
 bridge.b=10;bridge.k=learner.k;bridge.partial=False;bridge.R=19
 bridge.Z=folded.end_letters(10);bridge.S=[s for s in folded.states(10) if s!=folded.INVALID]
 bridge.pool=learner.ids;bridge.cl=ClauseSink()
 active=arcs=short=long=0
 for s in bridge.S:
  for a in range(19):
   rows=[x for x in folded.step(s,a,10) if x[0]!=folded.INVALID]
   active+=bool(rows);arcs+=len(rows)
  for z in bridge.Z:
   for t,eq in folded.finish(s,z,10):
    if t is not None:
     require(len(t) in (1,2),'Unexpected finish length')
     short+=len(t)==1;long+=len(t)==2
 n=learner.k;before=learner.ids.top;stopped=False
 try:bridge.build(False)
 except EndClosure:stopped=True
 require(stopped,'Original closure block did not reach its exact endpoint')
 require(counts['closure_clauses']==1+n**3*(active+arcs+long)+n*n*short,'Closure clause count differs')
 require(counts['existing_transition_clauses_skipped']==19*n*(1+n*(n-1)//2),'Skipped DFA block differs')
 learner._direct_closure_applied=True
 return dict(counts,states=n,transducer_states=len(bridge.S),active_state_letters=active,
  transducer_arcs=arcs,short_finishes=short,long_finishes=long,new_variables=learner.ids.top-before,
  source_sha256=SYNTH_SHA,transducer_sha256=FOLDED_SHA,partial=False,bfs_symmetry=False,
  original_full_closure_block_reused=True,independent_candidate_checks_required=True,lean_theorem=False)
