#!/usr/bin/env python3
"""Render the thirteen already recorded examples without new search."""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parent
data_path=ROOT.parent/'q18r-review/FORWARD_COMPLETIONS.json'
data=json.loads(data_path.read_text())
assert data['case_count']==13 and len(data['rows'])==13
ns='P196.Direct196Nongrowth.QPrefixLocalCompletions'
def lit(xs): return '['+','.join(map(str,xs))+']'
def digits(n): return list(map(int,str(n)[::-1]))
records=[]
coverage=[]
for row in data['rows']:
    z=row['p_prefix'][4]
    rec=[str(row['r_seed']),str(row['q_step']),str(row['p_step']),str(z),
         lit(digits(row['r_seed'])),lit(digits(row['q_step'])),lit(digits(row['p_step'])),
         lit(row['r_prefix']),lit(row['q_prefix'])]
    records.append('  ⟨'+', '.join(rec)+'⟩')
    coverage.append('  ('+lit(row['r_prefix'])+', '+lit(row['q_prefix'])+')')
coverage_literal='[\n'+',\n'.join(coverage)+'\n]'
facts='''0 < (sample i).rSeed ∧
    step (sample i).rSeed = (sample i).qStep ∧
    step (sample i).qStep = (sample i).pStep ∧
    ((sample i).z=7 ∨ (sample i).z=8 ∨ (sample i).z=9) ∧
    ((sample i).qPrefix=[18,1,9,0,(sample i).z] ∨
      (sample i).qPrefix=[18,1,9,0,(sample i).z+9]) ∧
    (List.range 5).map (columnSum (rDigits i) 12) = (sample i).rPrefix ∧
    (List.range 5).map (columnSum (qDigits i) 12) = (sample i).qPrefix ∧
    (List.range 5).map (columnSum (pDigits i) 13) = [9,10,10,9,(sample i).z] ∧
    nextWidth (columnSum (rDigits i) 12) 12 = 12 ∧
    nextWidth (columnSum (qDigits i) 12) 12 = 13 ∧
    (List.range 12).map (nextColumns (columnSum (rDigits i) 12) 12) =
      (List.range 12).map (columnSum (qDigits i) 12) ∧
    (List.range 13).map (nextColumns (columnSum (qDigits i) 12) 12) =
      (List.range 13).map (columnSum (pDigits i) 13) ∧
    PNineTenTenNineQSurvivors.GrowingSurvivorProfile
      (columnSum (qDigits i) 12) 12 (sample i).z'''
canonical='''Canonical (sample i).rSeed (rDigits i) 12 ∧
    Canonical (sample i).qStep (qDigits i) 12 ∧
    Canonical (sample i).pStep (pDigits i) 13 ∧
    '''
source='''import P196.Direct196Nongrowth.PNineTenTenNineQSurvivors

/-!
All thirteen saved Q-to-R prefix alternatives admit explicit local
R-to-Q-to-P completions with the retained entire Q growing-survivor profile.
These are arbitrary positive seeds: R is at time zero, Q at time one, and
P at time two. No older ancestry or occurrence on the orbit of 196 is claimed.

The literal examples were constructed from the thirteen already saved
edges using a symmetric middle pair of zeros or eighteens, then checked
only in the forward direction. This file performs no inverse enumeration.
The accepted classifier, rank cuts and growing-survivor profile are imported
unchanged. Every displayed number, digit, transition and carry is kernel checked.
-/
namespace P196.Direct196Nongrowth.QPrefixLocalCompletions
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure Sample where
  rSeed : Nat
  qStep : Nat
  pStep : Nat
  z : Nat
  rDigits : List Nat
  qDigits : List Nat
  pDigits : List Nat
  rPrefix : List Nat
  qPrefix : List Nat
  deriving Inhabited

def samples : List Sample := [
'''+',\n'.join(records)+'''
]

def sample (i : Fin 13) : Sample := samples.getD i.val default
def rDigits (i : Fin 13) (j : Nat) : Nat := (sample i).rDigits.getD j 0
def qDigits (i : Fin 13) (j : Nat) : Nat := (sample i).qDigits.getD j 0
def pDigits (i : Fin 13) (j : Nat) : Nat := (sample i).pDigits.getD j 0

/-- The indexed table covers exactly the thirteen saved prefix edges. -/
theorem exact_prefix_coverage : samples.length=13 ∧
    samples.map (fun s => (s.rPrefix,s.qPrefix)) = '''+coverage_literal+''' := by
  decide +kernel

private theorem canonical_r_checks : ∀ i : Fin 13,
    (∀ j : Fin 12, rDigits i j.val ≤ 9) ∧
    0 < rDigits i 11 ∧ value (rDigits i) 12 = (sample i).rSeed := by
  decide +kernel

private theorem canonical_q_checks : ∀ i : Fin 13,
    (∀ j : Fin 12, qDigits i j.val ≤ 9) ∧
    0 < qDigits i 11 ∧ value (qDigits i) 12 = (sample i).qStep := by
  decide +kernel

private theorem canonical_p_checks : ∀ i : Fin 13,
    (∀ j : Fin 13, pDigits i j.val ≤ 9) ∧
    0 < pDigits i 12 ∧ value (pDigits i) 13 = (sample i).pStep := by
  decide +kernel

private theorem r_canonical (i : Fin 13) :
    Canonical (sample i).rSeed (rDigits i) 12 := by
  have h := canonical_r_checks i
  refine ⟨by decide, ?_, h.2.1, h.2.2⟩
  intro j hj
  exact h.1 ⟨j,hj⟩

private theorem q_canonical (i : Fin 13) :
    Canonical (sample i).qStep (qDigits i) 12 := by
  have h := canonical_q_checks i
  refine ⟨by decide, ?_, h.2.1, h.2.2⟩
  intro j hj
  exact h.1 ⟨j,hj⟩

private theorem p_canonical (i : Fin 13) :
    Canonical (sample i).pStep (pDigits i) 13 := by
  have h := canonical_p_checks i
  refine ⟨by decide, ?_, h.2.1, h.2.2⟩
  intro j hj
  exact h.1 ⟨j,hj⟩

private def FiniteFacts (i : Fin 13) : Prop :=
    '''+facts+'''

private theorem finite_checks : ∀ i : Fin 13, FiniteFacts i := by
  unfold FiniteFacts PNineTenTenNineQSurvivors.GrowingSurvivorProfile
  decide +kernel

/-- Each listed arbitrary positive seed has the stated two actual steps,
the same canonical Q in every map and carry clause, and the full retained
Q growing-survivor profile. All thirteen alternatives remain locally compatible. -/
theorem local_completions (i : Fin 13) :
    '''+canonical+facts+''' := by
  exact ⟨r_canonical i, q_canonical i, p_canonical i, finite_checks i⟩

/-- The examples are exactly at ages zero, one and two of their own seeds. -/
theorem orbit_ages (i : Fin 13) :
    orbit (sample i).rSeed 0 = (sample i).rSeed ∧
    orbit (sample i).rSeed 1 = (sample i).qStep ∧
    orbit (sample i).rSeed 2 = (sample i).pStep := by
  have h := finite_checks i
  change (sample i).rSeed = (sample i).rSeed ∧
    step (sample i).rSeed = (sample i).qStep ∧
    step (step (sample i).rSeed) = (sample i).pStep
  exact ⟨rfl, h.2.1, by rw [h.2.1]; exact h.2.2.1⟩

#print axioms exact_prefix_coverage
#print axioms local_completions
#print axioms orbit_ages
end P196.Direct196Nongrowth.QPrefixLocalCompletions
'''
original=ROOT/'original';original.mkdir(exist_ok=True)
path=original/'QPrefixLocalCompletions.lean';assert not path.exists();path.write_text(source)
audit=f'''import {ns}

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth
open {ns}
set_option autoImplicit false
set_option Elab.async false

example : samples.length=13 ∧
    samples.map (fun s => (s.rPrefix,s.qPrefix)) = {coverage_literal} :=
  exact_prefix_coverage

example (i : Fin 13) :
    {canonical+facts} := local_completions i

example (i : Fin 13) :
    orbit (sample i).rSeed 0 = (sample i).rSeed ∧
    orbit (sample i).rSeed 1 = (sample i).qStep ∧
    orbit (sample i).rSeed 2 = (sample i).pStep := orbit_ages i

#print axioms {ns}.exact_prefix_coverage
#print axioms {ns}.local_completions
#print axioms {ns}.orbit_ages
'''
auditpath=original/'QPrefixLocalCompletionsAudit.lean';auditpath.write_text(audit)
(ROOT/'FORWARD_COMPLETIONS.json').write_bytes(data_path.read_bytes())
def ident(p):
    b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
manifest={'source':ident(path),'audit':ident(auditpath),'recorded_examples':ident(ROOT/'FORWARD_COMPLETIONS.json'),
          'rows':13,'new_inverse_enumerations':0,'new_witness_searches':0}
(ROOT/'GENERATION.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest,indent=2))
