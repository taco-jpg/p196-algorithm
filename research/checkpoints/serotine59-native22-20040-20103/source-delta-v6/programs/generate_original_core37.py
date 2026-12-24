"""Extract37 historical Core64 cases; reuse the accepted original111 bindings."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
PREFIX='Agent104.DFASafety.Native22Refutation'
NS=PREFIX+'.SavedRup20040_20103OriginalCore37'
CORE64='c61314bebee78901438f83235ff2f64b73507634e3c2a8a1ce5a9aec40bcfc83'
BINDINGS='63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3'
ACCEPTANCE='f55cdea091da451c6fdf259d36d1e738af005f567a0151f13a21fb4b1cdc9c97'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def require(value,message):
 if not value:raise ValueError(message)
def main():
 oldpath=ROOT/'drafts/SavedRup20040_20103OriginalCore64.lean.txt';old=oldpath.read_bytes()
 require(sha(old)==CORE64,'Historical Core64 changed')
 meta_raw=(ROOT/'provenance/original_bindings_source.json').read_bytes()
 require(sha(meta_raw)=='1379a00767867a4a5bf7e37acadc3d683874a5234cb80be3464bc1a406a825ff','Bindings manifest changed')
 meta=json.loads(meta_raw);ids=meta['action_ids']
 require(len(ids)==len(set(ids))==37 and ids==sorted(ids),'Expected37 ordered accepted actions')
 accepted_raw=(ROOT/'accepted_originalbindings37_recovery/accepted_originalbindings37_result.json').read_bytes()
 require(sha(accepted_raw)==ACCEPTANCE,'Actual111 acceptance record changed')
 accepted=json.loads(accepted_raw)
 require(accepted['source_sha256']==BINDINGS and accepted['status'].startswith('PASS_ACTUAL_'),'Exact bindings lack acceptance')
 pat=re.compile(r'  refine Fin\.cases \?_ \?_\n  · change \(savedHintIndices\n      \(⟨(?P<index>\d+), by decide⟩ : Fin 11649\)\)\.all \(fun k => decide \(k < 19462\)\) = true\n    simp only \[savedHintIndices, learnedHints, (?P<binding>SavedRup20040_20103OriginalBindings(?:37|Remaining27))\.action_(?P<sid>\d+)_exact\] <;>\n      decide \+kernel\n')
 blocks=list(pat.finditer(old.decode()))
 require([int(m['sid']) for m in blocks]==list(range(20040,20104)),'Incomplete historical case extraction')
 selected=[m for m in blocks if int(m['sid']) in ids]
 require([int(m['sid']) for m in selected]==ids,'Selected cases differ from accepted37')
 for m in selected:require(m['binding']=='SavedRup20040_20103OriginalBindings37' and int(m['index'])==int(m['sid'])-19463,'Case binding differs')
 indices=[int(m['index']) for m in selected]
 text='''import P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBindings37
import Init.Data.Fin.Lemmas

/-! Direct original compactCore consequences for exactly the37 accepted cases.
Initial-hint cases are extracted from historical Core64; local UNSAT proofs
are reused from the accepted original111 bindings. -/
namespace '''+NS+'''
open Std.Sat
open '''+PREFIX+'''
open SavedTraceAccess SavedTraceAssembly RupComposition InitialClauseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

/-- The37 accepted original learned indices, in increasing saved-action order. -/
def originalIndex : Fin 37 → Fin 11649 :=
'''
 text+=''.join(f'  Fin.cases (⟨{n}, by decide⟩ : Fin 11649) <|\n' for n in indices)
 text+='''  Fin.elim0

private theorem hints_initial_checked :
    ∀ j : Fin 37, (savedHintIndices (originalIndex j)).all
      (fun k => decide (k < 19462)) = true := by
'''
 text+=''.join(m.group(0) for m in selected)
 text+='''  intro j
  exact Fin.elim0 j

/-- Every original hint in these37 cases belongs to the19462-clause compactCore. -/
theorem original_hints_initial (j : Fin 37) :
    ∀ k ∈ savedHintIndices (originalIndex j), k < 19462 := by
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp (hints_initial_checked j) k hk)

/-- Every original complete local formula is unsatisfiable, by accepted bindings. -/
theorem original_local_unsat_all :
    ∀ j : Fin 37, CNF.Unsat
      ((savedHintIndices (originalIndex j)).map savedClause ++
        negUnits (learnedClause (originalIndex j))) := by
'''
 text+=''.join('  refine Fin.cases ?_ ?_\n'+f'  · exact SavedRup20040_20103OriginalBindings37.original_local_unsat_{sid}\n' for sid in ids)
 text+='''  intro j
  exact Fin.elim0 j

/-- The original learned clauses follow directly from compactCore itself. -/
theorem original_core_entails_all (j : Fin 37) :
    EntailsClause compactCore (learnedClause (originalIndex j)) := by
  refine entails_of_local_unsat
    (hints := (savedHintIndices (originalIndex j)).map savedClause) ?_ ?_
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact savedClause_initial_entailed ⟨k, original_hints_initial j k hk⟩
  · exact original_local_unsat_all j

#print axioms original_hints_initial
#print axioms original_local_unsat_all
#print axioms original_core_entails_all
end '''+NS+'\n'
 raw=text.encode();out=ROOT/'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalCore37.lean.txt'
 require(not out.exists() or out.read_bytes()==raw,'Refusing to replace a different Core37 source');out.write_bytes(raw)
 names=['original_hints_initial','original_local_unsat_all','original_core_entails_all']
 mapping=[]
 for slot,(sid,index,block) in enumerate(zip(ids,indices,selected,strict=True)):
  mapping.append({'core37_index':slot,'saved_action':sid,'original_learned_index':index,'core64_index':sid-20040,'historical_hint_case_sha256':sha(block.group(0).encode()),'future_core64_reuse':{n:f'SavedRup20040_20103OriginalCore37.{n} ⟨{slot}, by decide⟩' for n in names}})
 record={'schema':'p196-r59-original-core37-source-v1','status':'GENERATED_UNCOMPILED_SOURCE_ONLY','module':'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore37','source':{'path':str(out.relative_to(ROOT)),'bytes':len(raw),'sha256':sha(raw)},'generator_sha256':sha(Path(__file__).read_bytes()),'historical_core64_source_sha256':CORE64,'historical_core64_unchanged':sha(oldpath.read_bytes())==CORE64,'accepted_bindings_source_sha256':BINDINGS,'accepted_bindings_object_sha256':accepted['object_sha256'],'accepted_bindings_receipt_sha256':accepted['receipt_sha256'],'accepted_bindings_run_id':accepted['run_id'],'accepted_bindings_artifact_id':accepted['artifact_id'],'accepted_bindings_result_sha256':ACCEPTANCE,'action_ids':ids,'original_learned_indices':indices,'endpoints':[NS+'.'+n for n in names],'existing_generic_lemmas':['SavedTraceAssembly.savedClause_initial_entailed','RupComposition.entails_of_local_unsat'],'mapping_and_future_core64_reuse':mapping,'initial_hint_cases_extracted_unchanged':37,'local_unsat_proofs_reused':37,'no_remaining27_dependency':True,'native_runs':0,'publications':0,'scope':'Exactly37 original compactCore consequences; no complete native22 refutation or P196 verdict.'}
 (ROOT/'provenance/original_core37_source.json').write_text(json.dumps(record,indent=2)+'\n')
 print(json.dumps({'source':record['source'],'endpoints':record['endpoints'],'historical_core64_unchanged':record['historical_core64_unchanged'],'initial_hint_cases_extracted_unchanged':37,'local_unsat_proofs_reused':37,'native_runs':0},indent=2))
if __name__=='__main__':main()
