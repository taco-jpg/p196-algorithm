#!/usr/bin/env python3
"""Original controls for new transition-image clauses only; no solver or Lean."""
import gc, hashlib, importlib.util, itertools, json, os
from pathlib import Path
import sys, time, traceback
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
OUT=ROOT/"results/attempt_0001"
ADAPTER_SHA="47a5e27eaa5cfcc5c8dac3ec0f7278b874741581b21de4089aebcf9f10eba060"
TABLE_SHA="5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
TAG="P196TransitionImage"
INIT=("INIT",)
REP_INDICES=tuple(range(14))+tuple(range(23,36))
REP_STATES=(
 ("INIT",),(0,0,0,0),(1,0,0,0),(1,0,0,1),(1,0,0,2),(1,0,0,3),
 (1,0,0,4),(1,0,0,5),(1,0,0,6),(1,0,0,7),(1,0,0,8),(1,0,0,9),
 (0,0,1,0),(1,0,1,0),(0,1,0,0),(1,1,0,0),(1,1,0,1),(1,1,0,2),
 (1,1,0,3),(1,1,0,4),(1,1,0,5),(1,1,0,6),(1,1,0,7),(1,1,0,8),
 (1,1,0,9),(0,1,1,0),(1,1,1,0))
Y_ALIASES={(1,9):((0,1),18),(12,9):((12,),9),(23,9):((23,),9),(34,9):((34,),0)}
PARENT_FLAGS=("_direct_closure_applied","_inactive_profile_constraints_applied",
 "_inactive_collector_constraints_applied","_reverse_profile_collectors_applied",
 "_profile_rc_route_projection_applied","_profile_output_projection_applied")
MODULES={}
FORBIDDEN_CALLS=[]
COMPLETED=[]
CHECKS=ADAPTER_CALLS=0
class ControlFailure(RuntimeError): pass
class ForbiddenOperation(RuntimeError): pass
class InjectedFailure(RuntimeError): pass
def need(value,label):
 global CHECKS
 CHECKS+=1
 if not value: raise ControlFailure(label)
def digest(raw): return hashlib.sha256(raw).hexdigest()
def canonical(value):
 return json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=True,allow_nan=False)
def write_json(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("x") as stream:
  json.dump(value,stream,indent=2);stream.write("\n");stream.flush();os.fsync(stream.fileno())
def forbidden(label):
 def stop(*args,**kwargs):
  FORBIDDEN_CALLS.append(label);raise ForbiddenOperation(label)
 return stop
def audit(event,args):
 if event in {"subprocess.Popen","os.system","os.posix_spawn","os.posix_spawnp",
              "socket.__new__","socket.connect","socket.getaddrinfo","ctypes.dlopen"}:
  forbidden("audit:"+event)()
def input_snapshot(manifest):
 rows=[]
 for row in manifest["files"]:
  path=ROOT/row["path"]
  need(path.is_file() and not path.is_symlink(),"regular pinned input")
  raw=path.read_bytes()
  need(digest(raw)==row["sha256"] and len(raw)==row["bytes"],"exact input "+row["path"])
  rows.append(dict(row))
 return rows
def load_modules():
 names=("reachable_cutoff_adapter","inactive_tail_adapter","incoming_profile_adapter",
        "inactive_profile_adapter","folded","profile_rc_route_projection_adapter",
        "profile_transition_image_adapter")
 need(not any(name in sys.modules for name in names),"fresh module namespace")
 for name in names:
  spec=importlib.util.spec_from_file_location(name,ROOT/"sources"/(name+".py"))
  module=importlib.util.module_from_spec(spec);sys.modules[name]=module
  spec.loader.exec_module(module);MODULES[name]=module
 for name,functions in {
  "reachable_cutoff_adapter":["add_reachable_cutoff_order"],
  "inactive_tail_adapter":["add_inactive_tail_canonicalization"],
  "incoming_profile_adapter":["add_source_union_closure"],
  "inactive_profile_adapter":["add_inactive_profile_guards"],
  "profile_rc_route_projection_adapter":["add_profile_rc_route_projection"],
  "folded":["states","step","finish","end_letters","F_transducer","unsafe_word",
            "digits","from_digits","rev","fold","is_pal","C"]}.items():
  for function in functions: setattr(MODULES[name],function,forbidden(name+"."+function))
 return MODULES["profile_transition_image_adapter"]
class Domains:
 """Literal saved table only; no native states, step, finish or row census."""
 def __init__(self,raw):
  need(digest(raw)==TABLE_SHA,"exact saved quotient table")
  table=json.loads(raw)
  self.reps=tuple(table["representatives"]);self.native=dict(zip(REP_INDICES,REP_STATES))
  self.groups=tuple(tuple(xs) for xs in table["source_groups"])
  self.apps=tuple((tuple(xs),out) for xs,out in table["applications"])
  self.pairs=tuple(tuple(pair) for pair in table["target_inputs"]);self.routes={}
  for pair,app in table["routes"]:
   self.routes.setdefault(tuple(pair),[]).append((tuple(app[0]),app[1]))
  self.multi_groups=tuple(xs for xs in self.groups if len(xs)>1)
  self.multi_routes=tuple(pair for pair in self.pairs if len(self.routes[pair])>1)
  self.letters={t:tuple(sorted(l for target,l in self.pairs if target==t)) for t in self.reps}
  self.aliases={pair:apps[0] for pair,apps in self.routes.items() if len(apps)==1}
  need(self.reps==REP_INDICES and len(self.apps)==248 and len(self.pairs)==62
       and len(self.multi_groups)==12 and len(self.multi_routes)==58
       and self.aliases==Y_ALIASES and not self.letters[0],"literal finite domains and four aliases")
  need(sum(len(self.letters[t]) for t in self.reps if t!=0)==62,"input image incidence")
def map_hash(pool):
 result=hashlib.sha256()
 for key,value in pool.items(): result.update((canonical([key,value])+"\n").encode("ascii"))
 return result.hexdigest()
class Inventory:
 def __init__(self,n,domain):
  self.n,self.domain=n,domain;self.pool={}
  def add(key):
   need(key not in self.pool,"unique literal fixture key");self.pool[key]=len(self.pool)+1
  for a in range(n):
   for letter in range(19):
    for p in range(n): add(("d",a,letter,p))
  for target in domain.reps:
   for a in range(n):
    for b in range(n): add(("Rc",a,b,domain.native[target]))
  for xs in domain.multi_groups:
   for a in range(n):
    for b in range(n): add(("SuGroup",a,b,xs))
  for xs,out in domain.apps:
   for a in range(n):
    for p in range(n): add(("SuZ",a,p,xs,out))
  for target,letter in domain.multi_routes:
   for a in range(n):
    for p in range(n): add(("SuY",a,p,domain.native[target],letter))
  add(("UnrelatedExisting",0));add(("UnrelatedExisting",1))
  self.top=len(self.pool);need(self.top==364*n*n+2,"complete fixture ID domain")
  self.hash=map_hash(self.pool)
def new_clause_oracle(base):
 """Independent finite specification over existing IDs and new image meanings."""
 n,d,old=base.n,base.domain,base.pool
 image=lambda letter,p:base.top+letter*n+p+1
 for letter in range(19):
  for p in range(n):
   incoming=[old[("d",a,letter,p)] for a in range(n)]
   for old_id in incoming: yield "definition_forward",[-old_id,image(letter,p)]
   yield "definition_reverse",[-image(letter,p)]+incoming
 for target in d.reps:
  if target!=0:
   for p in range(n):
    selected=[image(letter,p) for letter in d.letters[target]]
    for p2 in range(n):
     yield "input_image_projection",[-old[("Rc",p,p2,d.native[target])]]+selected
 for xs,out in d.apps:
  for a in range(n):
   for p2 in range(n):
    yield "output_image_projection",[-old[("SuZ",a,p2,xs,out)],image(out,p2)]
class FreshPool:
 def __init__(self,learner,base,mode=None):
  self.learner,self.base,self.mode=learner,base,mode
  self.obj2id=dict(base.pool);self.top=base.top;self.new_reverse={}
  self.requests=self.allocated=self.reverse_lookups=0
 def id(self,key):
  self.requests+=1
  need(getattr(self.learner,"_profile_transition_image_started",False) is True,"started before allocation")
  need(type(key) is tuple and len(key)==3 and key[0]==TAG
       and all(type(v) is int for v in key[1:]) and 0<=key[1]<19 and 0<=key[2]<self.base.n
       and key not in self.obj2id,"only fresh image IDs allocated")
  offset=self.requests
  need(key==(TAG,(offset-1)//self.base.n,(offset-1)%self.base.n),"exact fresh image key order")
  if self.mode=="allocation_fail_before" and offset==5: raise InjectedFailure("before fifth allocation")
  self.top+=2 if self.mode=="allocation_noncontiguous" and offset==5 else 1
  self.obj2id[key]=self.top;self.new_reverse[self.top]=key;self.allocated+=1
  if self.mode=="allocation_wrong_reverse" and offset==5:self.new_reverse[self.top]=("WrongInverse",)
  if self.mode=="allocation_fail_after" and offset==5:raise InjectedFailure("after fifth allocation")
  if self.mode=="allocation_old_id_mutation" and offset==19*self.base.n:self.obj2id[("UnrelatedExisting",0)]=-1
  if self.mode=="allocation_extra_key" and offset==19*self.base.n:
   self.top+=1;self.obj2id[(TAG,19,0)]=self.top
  return self.obj2id[key]
 def obj(self,value):
  self.reverse_lookups+=1;need(value>self.base.top,"no old inverse ID requests")
  return self.new_reverse[value]
class NewClauseStream:
 OLD_LENGTH=7
 def __init__(self,learner,base,mode=None,forbid=False):
  self.learner,self.base,self.mode,self.forbid=learner,base,mode,forbid
  self.oracle=iter(new_clause_oracle(base));self.count=self.literals=self.longest=self.append_attempts=0
  self.families={k:0 for k in ("definition_forward","definition_reverse","input_image_projection","output_image_projection")}
  self.hash=hashlib.sha256();self.old_storage_token=("opaque-existing-CNF",7)
  self.first_by_family={};self.last_by_family={}
 def __len__(self):
  length=self.OLD_LENGTH+self.count
  if self.mode=="postcondition_count_mismatch" and self.count==293*self.base.n*self.base.n+19*self.base.n:return length-1
  return length
 def __iter__(self):return forbidden("old_CNF_iteration")()
 def __getitem__(self,key):return forbidden("old_CNF_index")()
 def append(self,clause):
  self.append_attempts+=1;need(not self.forbid,"preflight refused before clause mutation")
  need(getattr(self.learner,"_profile_transition_image_started",False) is True,"started before emission")
  if self.mode=="emission_fail_before" and self.append_attempts==7:raise InjectedFailure("before seventh append")
  try:family,expected=next(self.oracle)
  except StopIteration:raise ControlFailure("extra new clause")
  need(type(clause) is list and clause==expected,"exact new finite clause "+str(self.count))
  need(all(type(x) is int and x!=0 for x in clause),"typed new literals")
  need(len(set(clause))==len(clause) and not(set(clause)&{-x for x in clause}),"no duplicate or tautological literals")
  self.count+=1;self.literals+=len(clause);self.longest=max(self.longest,len(clause));self.families[family]+=1
  self.hash.update((canonical(clause)+"\n").encode("ascii"))
  self.first_by_family.setdefault(family,list(clause));self.last_by_family[family]=list(clause)
  if self.mode=="emission_fail_after" and self.append_attempts==7:raise InjectedFailure("after seventh append")
 def finish(self):
  try:next(self.oracle)
  except StopIteration:return
  raise ControlFailure("missing new finite clause")
 def summary(self):
  return {"clauses":self.count,"literal_occurrences":self.literals,"maximum_clause_length":self.longest,
   "families":self.families,"new_clause_stream_sha256":self.hash.hexdigest(),"append_attempts":self.append_attempts,
   "old_CNF_rescans":0,"first_clause_by_family":self.first_by_family,"last_clause_by_family":self.last_by_family}
class Fixture:
 def __init__(self,base,mode=None,forbid=False):
  self.base,self.k,self.seed=base,base.n,196
  for flag in PARENT_FLAGS:setattr(self,flag,True)
  self.ids=FreshPool(self,base,mode);self.cnf=NewClauseStream(self,base,mode,forbid)
  self.closure=MODULES["inactive_profile_adapter"].expected_profile_record(self.k)
 def clause(self,clause):self.cnf.append(clause)
 def v(self,*args):return forbidden("learner.v")(*args)
 def solve(self,*args):return forbidden("learner.solve")(*args)
def invoke(adapter,fixture,*,positional=False):
 global ADAPTER_CALLS
 ADAPTER_CALLS+=1
 if positional:return adapter.add_profile_transition_image(fixture,ROOT/"sources",ROOT/"data/quotient_table.json",fixture.closure)
 return adapter.add_profile_transition_image(fixture,ROOT/"sources",ROOT/"data/quotient_table.json",closure_record=fixture.closure)
def complete(name,record):
 need(not any(r["case"]==name for r in COMPLETED),"each control case once")
 record={"case":name,**record};write_json(OUT/"cases"/(name+".json"),record);COMPLETED.append(record)
 with (OUT/"progress.jsonl").open("a") as stream:
  stream.write(canonical({"case":name,"status":record["status"]})+"\n");stream.flush();os.fsync(stream.fileno())
 print(canonical({"case":name,"status":record["status"]}),flush=True)
def rename(pool,old,new):
 value=pool.pop(old);need(new not in pool,"unique fixture replacement");pool[new]=value
def preflight_cases(n):
 first=("d",0,0,0);last=("d",n-1,18,n-1);cases=[]
 cases.append(("d_missing_first",lambda f:f.ids.obj2id.pop(first),False))
 cases.append(("d_missing_last",lambda f:f.ids.obj2id.pop(last),False))
 cases.append(("d_short_key",lambda f:rename(f.ids.obj2id,first,("d",0,0)),False))
 cases.append(("d_long_key",lambda f:rename(f.ids.obj2id,first,("d",0,0,0,0)),False))
 for pos in range(1,4):
  for kind,value in (("bool",False),("float",0.0),("negative",-1),("outside",19 if pos==2 else n)):
   def mutation(f,pos=pos,value=value):
    key=list(first);key[pos]=value;rename(f.ids.obj2id,first,tuple(key))
   cases.append(("d_coordinate_"+str(pos)+"_"+kind,mutation,False))
 for name,value in (("zero",0),("negative",-1),("bool",True),("float",1.0),("duplicate",2),("outside",364*n*n+3)):
  cases.append(("d_id_"+name,lambda f,value=value:f.ids.obj2id.__setitem__(first,value),False))
 for name,key in (("existing_image",(TAG,0,0)),("existing_malformed_image",(TAG,))):
  def insert(f,key=key):f.ids.top+=1;f.ids.obj2id[key]=f.ids.top
  cases.append((name,insert,False))
 for flag in ("_profile_transition_image_applied","_profile_transition_image_started"):
  for name,value in (("true",True),("integer_zero",0),("none",None)):
   cases.append((flag.lstrip("_")+"_"+name,lambda f,flag=flag,value=value:setattr(f,flag,value),False))
 for flag in ("_profile_rc_route_projection_applied","_profile_output_projection_applied"):
  cases.append(("absent_"+flag.lstrip("_"),lambda f,flag=flag:setattr(f,flag,False),False))
 cases.append(("missing_full_closure_record",lambda f:setattr(f,"closure",None),False))
 cases.append(("altered_full_closure_record",lambda f:f.closure.__setitem__("unexpected_field",True),False))
 cases.append(("closure_record_positional",lambda f:None,True))
 cases.append(("Rc_domain_missing",lambda f:f.ids.obj2id.pop(("Rc",0,0,INIT)),False))
 cases.append(("Z_domain_missing",lambda f:f.ids.obj2id.pop(("SuZ",0,0,f.base.domain.apps[0][0],f.base.domain.apps[0][1])),False))
 return cases
def preflight(adapter,base):
 for name,mutation,positional in preflight_cases(base.n):
  f=Fixture(base,forbid=True);mutation(f);old=dict(f.ids.obj2id);old_top=f.ids.top
  old_markers={k:getattr(f,k,"ABSENT") for k in ("_profile_transition_image_started","_profile_transition_image_applied")}
  try:invoke(adapter,f,positional=positional)
  except (ValueError,TypeError) as error:
   need(type(error) is (TypeError if positional else ValueError),"expected refusal class "+name)
   kind,message=type(error).__name__,str(error)
  else:raise ControlFailure("invalid fixture accepted: "+name)
  need(f.ids.obj2id==old and f.ids.top==old_top and f.ids.requests==0 and f.cnf.append_attempts==0,"no preflight mutation "+name)
  need({k:getattr(f,k,"ABSENT") for k in old_markers}==old_markers,"markers unchanged "+name)
  complete(name,{"status":"PASS_REFUSED_BEFORE_MUTATION","exception":kind,"message":message,
    "allocation_requests":0,"clause_append_attempts":0,"old_IDs_unchanged":True})
  del f,old
 gc.collect()
def retry_must_refuse(adapter,f):
 old=dict(f.ids.obj2id);top=f.ids.top;requests=f.ids.requests;appends=f.cnf.append_attempts;clauses=f.cnf.count
 try:invoke(adapter,f)
 except ValueError as error:message=str(error)
 else:raise ControlFailure("repeat accepted")
 need(f.ids.obj2id==old and f.ids.top==top and f.ids.requests==requests
      and f.cnf.append_attempts==appends and f.cnf.count==clauses,"no mutation after retry")
 return {"exception":"ValueError","message":message,"additional_allocations":0,"additional_clauses":0}
FAILURE_MODES=("allocation_fail_before","allocation_fail_after","allocation_noncontiguous",
 "allocation_wrong_reverse","allocation_old_id_mutation","allocation_extra_key",
 "emission_fail_before","emission_fail_after","postcondition_count_mismatch")
def failures(adapter,base):
 for mode in FAILURE_MODES:
  f=Fixture(base,mode=mode)
  try:invoke(adapter,f)
  except (ValueError,InjectedFailure) as error:kind,message=type(error).__name__,str(error)
  else:raise ControlFailure("injected failure not observed: "+mode)
  need(getattr(f,"_profile_transition_image_started",False) is True and
       getattr(f,"_profile_transition_image_applied",False) is False,"failed learner stays poisoned")
  retry=retry_must_refuse(adapter,f)
  complete(mode,{"status":"PASS_FAILURE_AND_REPEAT_REFUSAL","exception":kind,"message":message,
   "allocation_requests":f.ids.requests,"allocated_image_ids":f.ids.allocated,
   "new_clause_prefix":f.cnf.summary(),"repeat":retry,"started":True,"applied":False})
  del f
 gc.collect()
def alias_check(pool,d,n):
 count=0
 for xs in d.groups:
  if len(xs)==1:
   for a in range(n):
    for b in range(n):
     need(("SuGroup",a,b,xs) not in pool and ("Rc",a,b,d.native[xs[0]]) in pool,"Group singleton Rc alias");count+=1
 for (target,letter),(xs,out) in Y_ALIASES.items():
  for a in range(n):
   for b in range(n):
    need(("SuY",a,b,d.native[target],letter) not in pool and ("SuZ",a,b,xs,out) in pool,"Y singleton Z alias");count+=1
 return count
def positive(adapter,base):
 f=Fixture(base);record=invoke(adapter,f);f.cnf.finish()
 n=base.n;expected_c=293*n*n+19*n;expected_l=641*n*n+19*n
 need(f.cnf.count==expected_c and f.cnf.literals==expected_l and f.cnf.longest==n+1,"independent measured counts")
 need(record["clauses"]==expected_c and record["literal_occurrences"]==expected_l and
      record["new_variables"]==record["new_variable_allocations"]==19*n,"subject accounting")
 need(f.ids.top==base.top+19*n and f.ids.allocated==f.ids.requests==19*n,"exact fresh domain size")
 need(all(f.ids.obj2id[k]==v for k,v in base.pool.items()),"all original IDs unchanged")
 added={k:v for k,v in f.ids.obj2id.items() if k not in base.pool}
 expected={(TAG,l,p):base.top+l*n+p+1 for l in range(19) for p in range(n)}
 need(added==expected,"all and only new contiguous image IDs")
 need(f.cnf.old_storage_token==("opaque-existing-CNF",7),"opaque original CNF retained")
 need(f._profile_transition_image_started is True and f._profile_transition_image_applied is True,"final success flags")
 aliases=alias_check(f.ids.obj2id,base.domain,n)
 need(record["existing_aliases_unchanged"] is True and
      record["original_clauses_reemitted"]==record["original_clause_rescans"]==
      record["old_native_row_census_calls"]==record["solver_calls"]==record["native_query_calls"]==0,"new-only record")
 retry=retry_must_refuse(adapter,f)
 complete("positive_N"+str(n),{"status":"PASS_COMPLETE_NEW_FAMILY_STREAM","states":n,
  "old_fixture_IDs":base.top,"old_fixture_ID_map_sha256":base.hash,"original_IDs_unchanged":True,
  "fresh_variables":19*n,"alias_checks":aliases,"new_clause_stream":f.cnf.summary(),
  "subject_record":record,"repeat":retry,"old_clause_accesses":0,"old_emitter_calls":0,"native_census_calls":0})
 del f;gc.collect()
def truth_tables(d):
 definition=[]
 for n in (2,3):
  for bits in itertools.product((False,True),repeat=n):
   for image in (False,True):
    clauses=all((not v) or image for v in bits) and ((not image) or any(bits))
    equivalent=image==any(bits);need(clauses==equivalent,"finite image iff truth table")
    definition.append([n,list(bits),image,clauses,equivalent])
 projections=[]
 for arity in (1,2,10):
  for bits in itertools.product((False,True),repeat=arity):
   for rc in (False,True):
    literals=[not rc,*bits];clause=any(literals)
    need(clause==((not rc) or any(bits)),"negative Rc/positive image finite clause")
    if rc and not any(bits):need(not clause,"reference falsifies input projection")
    projections.append([arity,list(bits),rc,clause])
 output=[]
 for z,image in itertools.product((False,True),repeat=2):
  clause=any([not z,image]);need(clause==((not z) or image),"output finite implication clause")
  output.append([z,image,clause])
 for target,letter in d.pairs:
  need(target!=0 and letter in d.letters[target],"each saved input witness contributes a positive image")
 complete("small_truth_tables",{"status":"PASS_EXHAUSTIVE_SMALL_BOOLEAN_TABLES",
  "definition_valuations":len(definition),"definition_sha256":digest(canonical(definition).encode()),
  "input_projection_valuations":len(projections),"input_projection_sha256":digest(canonical(projections).encode()),
  "output_projection_valuations":len(output),"output_projection_sha256":digest(canonical(output).encode()),
  "saved_target_input_witness_cases":len(d.pairs),
  "scope":"Boolean definitions and one-way projections only; no DFA witness search or solver."})
 write_json(OUT/"truth_tables.json",{"definition":definition,"input_projection":projections,"output_projection":output})
def main():
 need(not OUT.exists(),"first original new-family control run only");OUT.mkdir(parents=True);started=time.monotonic()
 plan=json.loads((ROOT/"control_plan.json").read_bytes())
 need(plan["status"]=="AUTHORIZED_NEW_FAMILY_CONTROLS_ONLY" and
      plan["program_sha256"]==digest(Path(__file__).read_bytes()),"frozen program and plan")
 review=json.loads((ROOT/"references/numeric_source_review.json").read_bytes())
 need(review["status"]=="PASS_PROFILE_TRANSITION_IMAGE_NUMERIC_SOURCE" and
      review["adapter_sha256"]==ADAPTER_SHA and review["actual_Lean_verification"] is None,"source-only review")
 need(digest((ROOT/"references/numeric_source_review.json").read_bytes())==plan["numeric_source_review_sha256"],"exact numeric source review bytes")
 need(digest((ROOT/"input_manifest.json").read_bytes())==plan["input_manifest_sha256"],"exact frozen input manifest")
 manifest=json.loads((ROOT/"input_manifest.json").read_bytes());before=input_snapshot(manifest)
 write_json(OUT/"started.json",{"status":"NEW_FAMILY_CONTROL_RUNNING","program_sha256":plan["program_sha256"],
  "plan_sha256":digest((ROOT/"control_plan.json").read_bytes()),"inputs_before":before,
  "actual_Lean_verification":None,"old_control_replays":0,"proof_calls":0,"solver_calls":0})
 sys.addaudithook(audit)
 try:
  adapter=load_modules();domain=Domains((ROOT/"data/quotient_table.json").read_bytes())
  truth_tables(domain);base20=Inventory(20,domain)
  preflight(adapter,base20);failures(adapter,base20);positive(adapter,base20)
  del base20;gc.collect();base36=Inventory(36,domain);positive(adapter,base36);del base36;gc.collect()
  after=input_snapshot(manifest)
  need(before==after and not FORBIDDEN_CALLS,"unchanged inputs and no forbidden operation")
  need([r["case"] for r in COMPLETED]==plan["ordered_cases"],"all and only frozen cases")
  need(ADAPTER_CALLS==plan["expected_adapter_calls"],"exact original new-family call count")
  result={"schema":"p196-transition-image-original-new-family-controls-v1","status":"PASS",
   "program_sha256":plan["program_sha256"],"plan_sha256":digest((ROOT/"control_plan.json").read_bytes()),
   "adapter_sha256":ADAPTER_SHA,"source_review_sha256":digest((ROOT/"references/numeric_source_review.json").read_bytes()),
   "inputs_before":before,"inputs_after":after,"checks":CHECKS,"adapter_calls":ADAPTER_CALLS,
   "cases":COMPLETED,"completed_cases":len(COMPLETED),"wall_seconds":time.monotonic()-started,
   "old_control_replays":0,"old_emitter_calls":0,"old_positive_repeats":0,"native_census_calls":0,
   "old_CNF_rescans":0,"network_calls":0,"Lean_calls":0,"proof_calls":0,"solver_calls":0,"native_queries":0,
   "actual_Lean_verification":None,"code_evidence_only":True,"full_numeric_CNF_equivalence":False,
   "P196":"UNRESOLVED","forbidden_calls":FORBIDDEN_CALLS}
  write_json(OUT/"result.json",result)
  print(canonical({k:v for k,v in result.items() if k not in {"cases","inputs_before","inputs_after"}}),flush=True)
 except BaseException as error:
  write_json(OUT/"failure.json",{"status":"INCOMPLETE_NEW_CONTROL_RUN","error_class":type(error).__name__,
   "message":str(error),"completed_cases":[r["case"] for r in COMPLETED],"adapter_calls":ADAPTER_CALLS,
   "checks":CHECKS,"forbidden_calls":FORBIDDEN_CALLS,"wall_seconds":time.monotonic()-started,
   "old_control_replays":0,"proof_calls":0,"solver_calls":0,"no_automatic_rerun":True})
  (OUT/"failure_traceback.txt").write_text(traceback.format_exc());raise
if __name__=="__main__":main()

