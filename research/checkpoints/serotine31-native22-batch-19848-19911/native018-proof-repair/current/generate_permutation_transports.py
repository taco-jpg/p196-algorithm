#!/usr/bin/env python3
"""Exact clause-permutation reuse of19853; no compiler or solver invocation."""
from pathlib import Path
import json
import generate_sources as gen
import generate_transports as tr
import generate_split_transports as split
ROOT,PREFIX,M=gen.ROOT,gen.PREFIX,gen.MODROOT

def roles(s):
 h=s['hint_clauses'];bs=[c for c in h if len(c)==2];ts=[c for c in h[:-1] if len(c)==3];big=max(h,key=len)
 b=set.intersection(*[{abs(v) for v in c} for c in bs]);a=set.intersection(*[{abs(v) for v in c if v<0} for c in ts])
 assert len(a)==len(b)==1
 a,b=next(iter(a)),next(iter(b))
 pairs={next(abs(v) for v in c if v<0 and abs(v)!=a):next(v for v in c if v>0) for c in ts}
 selected=set(big)-set(pairs)
 assert len(big)==22 and len(pairs)==21 and len(selected)==1
 return a,b,pairs,selected.pop(),big

def renaming(s,t):
 a,b,p,c,w=roles(s);aa,bb,pp,cc,ww=roles(t);m={a:aa,b:bb,c:cc}
 for u,v in zip(s['learned_clause'],t['learned_clause']):
  assert (u>0)==(v>0);m[abs(u)]=abs(v)
 for u,v in zip([i for i in w if i!=c],[i for i in ww if i!=cc]):m[u]=v;m[p[u]]=pp[v]
 assert len(m)==len(set(m.values()))==47
 f=s['hint_clauses']+[[-v] for v in s['learned_clause']];g=t['hint_clauses']+[[-v] for v in t['learned_clause']]
 mapped=[tuple(sorted((1 if v>0 else -1)*m[abs(v)] for v in c)) for c in f]
 assert sorted(mapped)==sorted(tuple(sorted(c)) for c in g)
 return sorted(m.items())

def permutation_proof_lines(step, representative):
 # Expose concrete lists, then use the sort equations before kernel decision.
 names=['sortedFormula','sortedClause','CNF.relabel','CNF.Clause.relabel',
        'negUnits','rename','localFormula','savedHints','savedLearned']
 names += [f'hint{i:03d}' for i in range(len(step['hint_clauses']))]
 rep='SavedStep19853Direct.'
 names += [rep+x for x in ['localFormula','savedHints','savedLearned']]
 names += [rep+f'hint{i:03d}' for i in range(len(representative['hint_clauses']))]
 names += ['List.mergeSort','List.merge']
 groups=[names[i:i+3] for i in range(0,len(names),3)]
 return [('  simp [' if i==0 else '    ')+', '.join(group)+
         ('] <;> decide +kernel' if i==len(groups)-1 else ',')
         for i,group in enumerate(groups)]

def main():
 audit,steps,rep_of,_=gen.load_inputs()
 helpermod=M+'.SavedRupClausePermutationTransport';helperpath='lean/'+helpermod.replace('.','/')+'.lean';raw=(ROOT/helperpath).read_bytes()
 he=[PREFIX+'.ClausePermutationTransport.'+e for e in ['clause_eval_of_perm','formula_eval_of_perm','sortedFormula_eval','eval_eq_of_sorted_perm','unsat_of_sorted_perm']]
 helper={'module':helpermod,'path':helperpath,'source_sha256':gen.sha(raw),'source_bytes':len(raw),'kind':'permutation_helper','saved_actions':[],'representative_saved_ids':[],'endpoints':he,'imports':[M+'.RupComposition',M+'.SignedRenaming','Std.Sat.CNF.Relabel','Init.Data.List.Sort.Lemmas'],'steps':[],'status':'GENERATED_UNCOMPILED'}
 modules=[helper]
 for sid in range(19898,19910):
  assert rep_of[sid]==19515
  mapping=renaming(steps[19853],steps[sid]);repns=PREFIX+'.SavedStep19853Direct'
  lines,rec=tr.body(steps[sid],19853,mapping,{'local_formula':repns+'.localFormula','unsat_endpoint':repns+'.saved_local_unsat'})
  idx=lines.index('open '+PREFIX)+1;lines[idx:idx]=['open ClausePermutationTransport']
  lines=lines[:lines.index('theorem localFormula_relabel :')];f=f'(CNF.relabel rename {repns}.localFormula)'
  lines+=['theorem localFormula_relabel_perm :',f'    (sortedFormula {f}).Perm (sortedFormula localFormula) := by',*permutation_proof_lines(steps[sid],steps[19853]),'','theorem localFormula_eval_eq (a : Nat → Bool) :',f'    CNF.eval a {f} = CNF.eval a localFormula :=',f'  eval_eq_of_sorted_perm a {f} localFormula localFormula_relabel_perm','','theorem saved_local_unsat : CNF.Unsat localFormula :=',f'  unsat_of_sorted_perm {f} localFormula localFormula_relabel_perm',f'    (CNF.unsat_relabel rename {repns}.saved_local_unsat)','','theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=','  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat','']
  es=['localFormula_relabel_perm','localFormula_eval_eq','saved_local_unsat','saved_clause_entailment'];lines+=['#print axioms '+e for e in es]+[f'end {PREFIX}.SavedStep{sid}Direct','']
  rec.update({'proof_method':'Accepted19853 pure renaming plus literal/clause List.Perm','former_ordered_shape_representative':19515,'new_direct_unit_proof':False,'endpoints':[f'{PREFIX}.SavedStep{sid}Direct.'+e for e in es]})
  modules.append(split.emit_module(sid,lines,rec,[M+'.SavedRupDirect19853',helpermod],'Permutation'))
 report={'schema':'p196-saved-rup-clause-permutation-reuse-v1','status':'GENERATED_UNCOMPILED','generator_sha256':gen.sha(Path(__file__).read_bytes()),'independent_audit_sha256':gen.AUDIT_HASH,'input_sha256':audit['input_sha256'],'modules':modules,'summary':{'actions':12,'helper_modules':1,'transport_modules':12,'endpoints':sum(len(m['endpoints']) for m in modules)},'scope':'Owned targets19898..19909 reuse accepted19853; no peer19515 source or new unit proof.'}
 gen.save(ROOT/'data/generation_permutation.json',report)
 gen.save(ROOT/'data/generation_permutation_helper.json',{'modules':[helper],'status':'GENERATED_UNCOMPILED'})
 print(json.dumps(report['summary'],indent=2))
if __name__=='__main__':main()
