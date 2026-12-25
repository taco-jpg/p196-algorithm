#!/usr/bin/env python3
"""Prepare exact original20289 source only; no proof, solver, propagation or census."""
from pathlib import Path
import ast,csv,hashlib,json,re
R=Path('/workspace/scratch/41adaf5a294f')
HERE=Path(__file__).resolve().parent
I=R/'post_v13_defect_delta/saved20168_binding/inputs'
T=R/'post_v13_defect_delta/saved20283_20288_binding'
A=T/'packet/accepted/saved20282_literal'
MOD='P196.FoldedDFAMonitor.Native22Refutation.'
NS='Agent104.DFASafety.Native22Refutation.'
PIN={'rebased_core.cnf':'39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529','rebased_core.lrat':'9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1','saved_shape_representatives.csv':'84e14cf4d181e4ae55d773d689b470546e31d0714177b2a07752d84cd4fd5422'}
DONOR_SOURCE='33b6cc2e02d711734f496897712877430096e58838f920405f06ec53e9b4482a'
DONOR_OBJECT='82d86ab9bba55e44a92ae58b27b267d2263e76269ba3bcb95805713b0e6cdc4d'
PEER='d32b0b1c9e6d859cdd623daa023cc73c9cfae41cdeec70ce704563e879f3bf45'
PENDING={}
def need(v,m):
 if not v:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(d):return (json.dumps(d,indent=2,sort_keys=True)+'\n').encode()
def bound(p,h):
 need(p.is_file() and not p.is_symlink(),'Regular retained input required')
 b=p.read_bytes();need(sha(b)==h,'Retained input differs: '+str(p));return b
def put(n,b):
 need(n not in PENDING and not (HERE/n).exists(),'Preserve existing output '+n)
 PENDING[n]=b if isinstance(b,bytes) else b.encode()
def formula(s):
 a=s.index('def literalFormula : CNF Nat :=')+len('def literalFormula : CNF Nat :=')
 b=s.index('\nprivate def donorRename',a)
 return ast.literal_eval(re.sub(r'\bfalse\b','False',re.sub(r'\btrue\b','True',s[a:b].strip())))
def lean_formula(cs):return '[['+'],\n   ['.join(', '.join('('+str(v)+', '+str(b).lower()+')' for v,b in c) for c in cs)+']]'
class Edit:
 def __init__(self,s):self.old=s;self.text=s;self.edits=[]
 def replace(self,before,after,count=1):
  need(before!=after and self.text.count(before)==count,'Exact edit count: '+before[:90])
  for at in reversed([m.start() for m in re.finditer(re.escape(before),self.text)]):
   self.edits.append({'offset':at,'before':before,'after':after})
   self.text=self.text[:at]+after+self.text[at+len(before):]
 def report(self):
  s=self.text
  for e in reversed(self.edits):
   a=e['offset'];need(s[a:a+len(e['after'])]==e['after'],'Inverse offset')
   s=s[:a]+e['before']+s[a+len(e['after']):]
  need(s==self.old,'Exact source inverse')
  return {'before_sha256':sha(self.old.encode()),'after_sha256':sha(self.text.encode()),'edits':self.edits,'inverse':'EXACT'}
def main():
 need(not (HERE/'source_manifest.json').exists() and not (HERE/'lean').exists(),'Fresh source preparation required')
 own=json.loads((HERE/'ownership_intake.json').read_text())
 need(own['scope']['saved_action_ids']==[20289] and own['scope']['learned_indices']==[826],'Sole owned action')
 peer=json.loads(bound(HERE/'peer_original_relation.json',PEER))
 raw={n:bound(I/n,h) for n,h in PIN.items()}
 core=[]
 for line in raw['rebased_core.cnf'].decode().splitlines():
  line=line.strip()
  if not line or line.startswith('c'):continue
  if line.startswith('p '):need(line=='p cnf 12063 19462','Original header');continue
  vals=list(map(int,line.split()));need(vals[-1]==0 and 0 not in vals[:-1],'Original clause line');core.append(vals[:-1])
 need(len(core)==19462,'Original core count')
 records=[l.strip() for l in raw['rebased_core.lrat'].decode().splitlines() if l.split() and l.split()[0]=='20289']
 need(len(records)==2 and records[1]=='20289 d 18219 0','Original addition/deletion')
 vals=list(map(int,records[0].split()));z=vals.index(0,1);learned=vals[1:z];hints=vals[z+1:-1]
 need(vals[-1]==0 and learned==[-5773,-3844] and len(hints)==185 and all(0<h<=19462 for h in hints),'Exact learned clause and initial hints')
 selected=[{'id':h,'clause':core[h-1],'initial':True} for h in hints]
 need(peer['original']['records']==records and peer['original']['learned']==learned and peer['original']['hints']==hints and peer['original']['clauses']==selected,'Independent original-record comparison')
 rows=[r for r in csv.DictReader(raw['saved_shape_representatives.csv'].decode().splitlines()) if int(r['saved_action_id'])==20289]
 need(len(rows)==1 and rows[0]['signed_sorted_representative_id']=='20289','Existing projection row only')
 local=[[(abs(v)-1,v>0) for v in core[h-1]] for h in hints]+[[(abs(v)-1,v<0)] for v in learned]
 donor_source=bound(A/'source.lean',DONOR_SOURCE)
 need(len(bound(A/'module.olean',DONOR_OBJECT))==972568,'Accepted object size')
 donor=formula(donor_source.decode());rename=lambda v:3843 if v==3836 else 5026 if v==5019 else v
 mapped=[[(rename(v),b) for v,b in c] for c in donor]
 missing=[{'index':i,'clause':c} for i,c in enumerate(mapped) if c not in local]
 need(len(local)==187 and len(donor)==186 and missing==[{'index':185,'clause':[(5026,False)]}],'Exact missing unit only')
 consequence={5301:[-5302,7781,-5027],5302:[-7781],9583:[5302]}
 need(all(h in hints and core[h-1]==c for h,c in consequence.items()),'Three exact original consequence rows')
 official_raw=bound(A/'official/receipt.json','69dd66ea9d77dd4c1c5d2242c734e090908799ab2b8e37119412a5c3c0845e9e')
 primary_raw=bound(A/'primary_receipt.json','157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c')
 official=json.loads(official_raw);primary=json.loads(primary_raw)
 need(official['status']=='PASS' and official['before']==official['after'] and official['before'][MOD+'SavedRup20282Literal']=={'source':DONOR_SOURCE,'object':DONOR_OBJECT},'Accepted donor receipt')
 need(primary['github_run_id']=='51711968200' and primary['source_commit']=='89b580ee60a0edba0cf4f66d0bb48f3a79fee2a1','Original accepted run')
 lt=bound(T/'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20283Literal.lean','01048a23ac372a90fb6c249372ce09a17160abd81b014cec9c9124688feb4bcb').decode()
 ot=bound(T/'packet/history/SavedRup20281Original.lean.txt','033b0675e9d9e4ad307ccbdb52a9ea1fee4af7811f3cec23e02f51f23bc9f512').decode()
 a=Edit(lt);b=Edit(ot)
 start=a.text.index('/-!');end=a.text.index('-/',start)+2
 a.replace(a.text[start:end],'''/-! The exact original saved20289 local formula:185 ordered initial hints
and two negated learned literals. The accepted20282 theorem is reused
through one fixed variable map. The missing donor unit follows directly
from original clauses5301,5302,9583; all other donor clauses are retained.
No SAT/RUP checker or repeated accepted literal proof is used. -/''')
 a.replace('SavedRup20283Literal','SavedRup20289Literal',a.text.count('SavedRup20283Literal'))
 start=a.text.index('def literalFormula : CNF Nat :=');end=a.text.index('\nprivate def donorRename',start)
 a.replace(a.text[start:end],'def literalFormula : CNF Nat :=\n  '+lean_formula(local)+'\n')
 a.replace('if v = 3836 then 3837 else if v = 5019 then 5020 else v','if v = 3836 then 3843 else if v = 5019 then 5026 else v')
 a.replace('private def missingUnit : CNF.Clause Nat := [(5020, false)]','private def missingUnit : CNF.Clause Nat := [(5026, false)]')
 start=a.text.index('theorem literal_unsat :');end=a.text.index('\n#print axioms literal_unsat',start)
 before=a.text[start:end];after=before
 for x,y in [('n8059','n7781'),('u5385','u5302'),('n5021','n5027'),('8058','7780'),('5384','5301'),('5020','5026')]:
  after=re.sub(r'\b'+re.escape(x)+r'\b',y,after)
 a.replace(before,after)
 b.replace('SavedRup20279Literal','SavedRup20289Literal',b.text.count('SavedRup20279Literal'))
 b.replace('SavedRup20281Original','SavedRup20289Original',b.text.count('SavedRup20281Original'))
 start=b.text.index('/-!');end=b.text.index('-/',start)+2
 b.replace(b.text[start:end],'''/-! Exact binding for original saved action20289, learned index826.
The original saved formula is bound to the separately named literal theorem.
All185 ordered hints are original compactCore clauses. -/''')
 b.replace('if v = 3770 then 3791 else if v = 5019 then 5040 else v','v')
 b.replace('def savedIndex : Fin 11649 := ⟨818, by decide⟩','def savedIndex : Fin 11649 := ⟨826, by decide⟩')
 m=re.search(r'(savedHintIndices savedIndex = )\[[^\]]*\]( := by)',b.text)
 need(m is not None,'Original exact hint-list location')
 b.replace(m.group(0),m.group(1)+'['+', '.join(str(h-1) for h in hints)+']'+m.group(2))
 need(a.text.splitlines()[0]=='import '+MOD+'SavedRup20282Literal' and 'SavedRup20283' not in a.text+b.text,'No pending theorem imported')
 need(formula(a.text)==local,'Exact newly written literal formula')
 derivation={'schema':'p196-saved20289-exact-source-derivation-v1','literal_source_parent':{'sha256':sha(lt.encode()),'status':'REVIEWED_SOURCE_ONLY_NOT_A_DEPENDENCY','review_git_blob':'0f63a2fc9adb876f96c7612fdfeff8a38384992d'},'original_source_parent':{'sha256':sha(ot.encode()),'status':'ACCEPTED20281_SOURCE'},'literal_edits':a.report(),'original_edits':b.report(),'only_mathematical_literal_donor':MOD+'SavedRup20282Literal','proof_calls':0,'solver_calls':0,'RUP_checks':0,'shape_census_runs':0}
 modules=[{'module':MOD+'SavedRup20289Literal','source':'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20289Literal.lean','endpoints':[NS+'SavedRup20289Literal.literal_unsat']},{'module':MOD+'SavedRup20289Original','source':'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20289Original.lean','endpoints':[NS+'SavedRup20289Original.'+e for e in ['formula_exact','local_unsat','hint_indices_exact','hint_indices_initial','compactCore_entails']]}]
 for row,text in zip(modules,[a.text,b.text]):
  row.update(bytes=len(text.encode()),sha256=sha(text.encode()),status='UNCOMPILED');put(row['source'],text)
 put('history/reviewed20283Literal_source_only.lean.txt',lt)
 put('history/accepted20281Original.lean.txt',ot)
 put('accepted/SavedRup20282Literal.lean.txt',donor_source)
 put('accepted/SavedRup20282Literal.original_official_receipt.json',official_raw)
 put('accepted/SavedRup20282Literal.original_primary_receipt.json',primary_raw)
 intake={'schema':'p196-original-saved20289-exact-input-intake-v1','status':'FIXED_ORIGINAL_DATA_ONLY','saved_id':20289,'learned_index':826,'records':records,'learned_clause':learned,'ordered_hints':hints,'ordered_initial_clauses':selected,'local_clause_count':187,'initial_clause_count':19462,'variable_count':12063,'saved_projection_row':rows[0],'original_inputs':[{'path':str(I/n),'bytes':len(v),'sha256':sha(v)} for n,v in raw.items()],'peer_relation_sha256':PEER,'truth_evaluations':0,'propagation_runs':0,'RUP_checks':0,'shape_census_runs':0,'proof_calls':0}
 put('original_intake.json',enc(intake))
 correspondence={'schema':'p196-saved20289-fixed-donor-correspondence-v1','status':'SOURCE_ONLY_PENDING_LEAN','accepted_donor_module':MOD+'SavedRup20282Literal','accepted_result_commit':'e73f55440d818fac54275b892fe8a405002344eb','accepted_source_sha256':DONOR_SOURCE,'accepted_object_sha256':DONOR_OBJECT,'accepted_object_bytes':972568,'official_receipt_sha256':sha(official_raw),'primary_receipt_sha256':sha(primary_raw),'original_run_id':51711968200,'original_artifact_id':17820046109,'rename_zero_based':{'3836':3843,'5019':5026},'donor_clause_count':186,'retained_mapped_donor_clause_count':185,'missing_donor_clauses':missing,'explicit_original_consequence_rows':[{'id':h,'clause':c} for h,c in consequence.items()],'new_unit_negative_one_based_variable':5027,'target_saved_id':20289,'target_formula_clauses':187,'pending20283_theorem_used':False,'generic_algorithm_or_new_refutation':False,'truth_evaluations':0,'propagation_runs':0,'RUP_checks':0}
 put('donor_correspondence.json',enc(correspondence))
 put('source_derivation.json',enc(derivation))
 put('README.md',"""# Exact original saved action 20289

This source-only packet owns action 20289 and learned index 826 only. It contains two new Lean
modules and six intended endpoints. No new source has been compiled or officially replayed.

The literal formula retains all 185 original ordered initial hints and the two negated learned
literals. Accepted SavedRup20282Literal is transported by the fixed zero-based map 3836→3843,
5019→5026. Exactly one donor unit is absent. Original clauses 5301, 5302 and 9583 give that unit
directly; every other mapped donor clause occurs in the exact new literal formula. The original
binding checks the saved formula and hint list with kernel reduction and derives compactCore
entailment through the existing accepted semantic interface.

The reviewed 20283 text is an authoring template only; its pending theorem is never imported.
The mathematical literal donor is the already accepted 20282 object. No RUP checker, new solver,
shape census, generic algorithm, truth evaluation or prior proof execution is part of this source
preparation. Independent source review and first strict verification remain pending.
P196 and the full saved22 refutation remain unresolved.
""")
 manifest={'schema':'p196-saved20289-two-module-source-manifest-v1','status':'UNCOMPILED_PENDING_INDEPENDENT_SOURCE_REVIEW','saved_action_ids':[20289],'learned_indices':[826],'modules':modules,'module_count':2,'endpoint_count':6,'accepted_literal_dependency':{'module':MOD+'SavedRup20282Literal','source_sha256':DONOR_SOURCE,'object_sha256':DONOR_OBJECT,'official_receipt_sha256':sha(official_raw)},'additional_original_interface':MOD+'SavedLocalBindings','generator_sha256':sha(Path(__file__).read_bytes()),'ownership_intake_sha256':sha((HERE/'ownership_intake.json').read_bytes()),'peer_relation_sha256':PEER,'original_intake_sha256':sha(PENDING['original_intake.json']),'donor_correspondence_sha256':sha(PENDING['donor_correspondence.json']),'source_derivation_sha256':sha(PENDING['source_derivation.json']),'old_proof_replays':0,'Lean_calls':0,'solver_calls':0,'RUP_checks':0,'shape_census_runs':0,'p196_status':'UNRESOLVED','full_saved_refutation':'UNPROVED'}
 put('source_manifest.json',enc(manifest))
 for name,value in PENDING.items():
  f=HERE/name;f.parent.mkdir(parents=True,exist_ok=True)
  with f.open('xb') as handle:handle.write(value)
 need(all((HERE/name).read_bytes()==value for name,value in PENDING.items()),'Exact final source readback')
 print(json.dumps({'status':manifest['status'],'modules':modules,'module_count':2,'endpoint_count':6,'source_manifest_sha256':sha(PENDING['source_manifest.json']),'written_files':len(PENDING),'old_proof_replays':0,'Lean_calls':0,'RUP_checks':0,'solver_calls':0},sort_keys=True))
if __name__=='__main__':main()
