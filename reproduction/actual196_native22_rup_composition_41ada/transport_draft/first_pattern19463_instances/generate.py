from pathlib import Path
import gzip,json,hashlib
R=Path('/workspace/scratch/41adaf5a294f')
D=R/'post_v13_defect_delta';O=D/'first_pattern19463_instances';B=D/'local_lean/P196/FoldedDFAMonitor/Native22Refutation';P=B/'FirstPattern19463Instances'
P.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
src=D/'rup_shape_reuse_v2/signed_sorted_instances.json.gz';comp=src.read_bytes()
assert sha(comp)=='54a95f6ca21408c85393c02e25f8baebe672449670390f56bfafca4eaa0e7593'
raw=gzip.decompress(comp);assert sha(raw)=='bb87b692855ae839117302f5d1ff704fdde1daeff2838228a47b96b56da34a6c'
policy=json.loads((O/'ownership_snapshot.json').read_text())['policy']
allrows=json.loads(raw);h='87a4368ba193930f055c437d274d277a971ab8ebd1c156d8139ca9a1b6c28550'
family=[x for x in allrows if x['shape_sha256']==h];assert len(family)==1738
owned=[];excluded=[]
for x in family:
 sid=x['saved_id'];reasons=[]
 for c in policy['claims']:
  if c['start']<=sid<=c['end']:reasons.append(dict(reason='externally_owned_interval',**c))
 for a in policy['accepted_original_trace_bindings']:
  if a['saved_id']==sid:reasons.append(dict(reason='already_accepted_actual_trace_binding',**a))
 if reasons:excluded.append(dict(**x,learned_index=sid-19463,exclusion_reasons=reasons))
 else:owned.append(x)
assert len(excluded)==55 and len(owned)==1683 and len({x['saved_id']for x in family})==1738
assert sorted(x['saved_id']for x in family)==sorted([x['saved_id']for x in owned]+[x['saved_id']for x in excluded])
for x in owned:assert len(x['signed_dense_to_saved'])==3 and all(isinstance(v,int)and v!=0 for v in x['signed_dense_to_saved'])
(O/'excluded_indices.json').write_text(json.dumps({'schema':'p196-first-pattern-excluded-existing-obligations-v1','shape_sha256':h,'family_count':1738,'excluded_count':55,'rows':excluded},indent=2)+'\n')
(O/'owned_instances.json').write_text(json.dumps({'schema':'p196-first-pattern-unowned-exact-instance-selection-v1','shape_sha256':h,'count':1683,'rows':owned},indent=2)+'\n')
core="""import P196.FoldedDFAMonitor.Native22Refutation.FirstPatternReuse
import P196.FoldedDFAMonitor.Native22Refutation.Pattern24507Instances.Core

/-! Reuses the accepted first-pattern proof and the existing saved-instance
record. Every selected action still needs its own actual-formula binding. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances
open Std.Sat
open RupComposition SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceRename instanceFlip instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def checkInstance (x : SavedInstance) : Bool :=
  checkClausewisePerm
    (signedCNF (instanceRename x) (instanceFlip x) firstPatternFormula)
    (localFormula x.index)

theorem checked_instance_unsat (x : SavedInstance)
    (hc : checkInstance x = true) : CNF.Unsat (localFormula x.index) :=
  checked_clausewise_perm_unsat hc
    (first_pattern_signed_instance (instanceRename x) (instanceFlip x))

def checkInstances (xs : List SavedInstance) : Bool := xs.all checkInstance

theorem checked_instances_unsat (xs : List SavedInstance)
    (hc : checkInstances xs = true) :
    ∀ x ∈ xs, CNF.Unsat (localFormula x.index) := by
  intro x hx
  exact checked_instance_unsat x (List.all_eq_true.mp hc x hx)

theorem checked_indices_unsat (xs : List SavedInstance)
    (hc : checkInstances xs = true) :
    ∀ j ∈ instanceIndices xs, CNF.Unsat (localFormula j) := by
  intro j hj
  rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
  exact checked_instances_unsat xs hc x hx

#print axioms checked_instance_unsat
#print axioms checked_instances_unsat
#print axioms checked_indices_unsat
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances
"""
def write(n,t):
 p=P/(n+'.lean')
 if p.exists()and p.read_text()!=t:raise RuntimeError('existing source changed '+str(p))
 p.write_text(t);return {'module':'P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.'+n,'path':str(p),'sha256':sha(t.encode()),'bytes':len(t.encode())}
rows=[];m=write('Core',core);m['endpoints']=['Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.'+n for n in ['checked_instance_unsat','checked_instances_unsat','checked_indices_unsat']];m['saved_ids']=[];rows.append(m)
for k in range(0,len(owned),8):
 batch=owned[k:k+8];n=f'Part{k//8:03d}';clauses=[]
 for x in batch:
  vs=x['signed_dense_to_saved'];variables=', '.join(str(abs(v)-1)for v in vs);flips=', '.join('true'if v<0 else'false'for v in vs)
  clauses.append(f"  ⟨⟨{x['saved_id']-19463}, by decide⟩, [{variables}], [{flips}]⟩")
 text=f"""import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: {', '.join(str(x['saved_id'])for x in batch)}.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.{n}
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
"""+',\n'.join(clauses)+"""]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances."""+n+'\n'
 m=write(n,text);m['saved_ids']=[x['saved_id']for x in batch];m['endpoints']=['Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.'+n+'.'+e for e in ['bindings_checked','local_claims']];rows.append(m)
manifest={'schema':'p196-first-pattern19463-existing-instance-bindings-v1','status':'UNCOMPILED_SOURCE_ONLY_NATIVE_LANE_WITH_ENVIRONMENT','input_compressed_sha256':sha(comp),'input_raw_sha256':sha(raw),'shape_sha256':h,'family_total':1738,'excluded_count':55,'owned_count':1683,'batch_size':8,'batch_modules':len(rows)-1,'total_modules':len(rows),'total_endpoints':sum(len(m['endpoints'])for m in rows),'dependency_source_pins':{n:sha((B/Path(n.replace('.','/')+'.lean')).read_bytes())for n in ['FirstPatternReuse','Pattern24507Instances.Core','FiniteClauseBinding','SavedLocalBindings']},'ownership_snapshot_sha256':sha((O/'ownership_snapshot.json').read_bytes()),'excluded_indices_sha256':sha((O/'excluded_indices.json').read_bytes()),'owned_instances_sha256':sha((O/'owned_instances.json').read_bytes()),'modules':rows,'new_census':False,'new_solver':False,'new_RUP_check':False,'full_refutation_claim':False}
(O/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'owned':1683,'excluded':55,'modules':len(rows),'endpoints':manifest['total_endpoints'],'manifest_sha256':sha((O/'manifest.json').read_bytes()),'core_sha256':rows[0]['sha256'],'first_batch_sha256':rows[1]['sha256']}))
