from pathlib import Path
import ast
import hashlib
import json
import re

ROOT=Path('/workspace/scratch/a43c7950c7f3/lean-work')
OUT=ROOT/'lean/P196/NeutralNineBoundaryClock/EighteenCharged'
ARCH=ROOT/'evidence/EighteenCharged/source-only'
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'Cases').mkdir(exist_ok=True)
ARCH.mkdir(parents=True,exist_ok=True)
MOD='P196.NeutralNineBoundaryClock.EighteenCharged'
NS='NeutralNineBoundaryClock.EighteenCharged'
HEAD='''set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
'''
inventory=[]
endpoints=[]

def save(name,text,names):
    p=OUT/name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(text)
    q=ARCH/(name+'.txt')
    q.parent.mkdir(parents=True,exist_ok=True)
    q.write_bytes(p.read_bytes())
    item={'path':str(p.relative_to(ROOT)),
          'module':MOD+'.'+name[:-5].replace('/','.'),
          'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
          'bytes':p.stat().st_size,'endpoints':[NS+'.'+n for n in names]}
    inventory.append(item)
    endpoints.extend(item['endpoints'])

domain='''import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain
import P196.NeutralNineLeftCharge.Main

/-! Source-only smaller finite obligation for the SAME physical closed
cap theorem. The charge premise below is supplied by the already proved
left20_charge_rows theorem in Actual; no new physical hypothesis is added.
First coefficients0..3 and second coefficient9 reuse earlier certificates.
The original228-edge predicate, guards, crop and phases remain unchanged.
-/
namespace '''+NS+'\nopen Agent2Exterior NeutralNineLeftCharge\n\n'+HEAD+'''
def RemainingAt (t : Nat) : Prop :=
  ∀ a : Fin 15, ∀ b : Fin 19,
    b.val≠9 →
    (((a.val+4 : Nat) : Int)-(b.val : Int))%11=rho t →
    NineteenLiteral.originalFollows 228 t
      ([a.val+4,b.val]++List.replicate 18 9)=false

instance (t : Nat) : Decidable (RemainingAt t) := by
  unfold RemainingAt
  infer_instance

/-- Exact charge of the original two-coefficient/eighteen-nine word. -/
theorem literal_charge (a b : Nat) :
    alternatingSum ([a,b]++List.replicate 18 9)=(a : Int)-(b : Int) := by
  have hz : alternatingSum (List.replicate 18 9)=0 := by decide +kernel
  change (a : Int)-((b : Int)-alternatingSum (List.replicate 18 9))=_
  rw [hz,Int.sub_zero]

#print axioms literal_charge
end '''+NS+'\n'
save('Domain.lean',domain,['literal_charge'])

for q in range(38):
    n=2*q
    name=f'phase_pair_{q:02d}_rejects'
    text=f'''import {MOD}.Domain

/-! Pending exact phases{n} and{n+1}, coefficients4..18, second
coefficient0..18 except9. Only the charge of the original returning cap
filters inputs; the complete original228-edge predicate is unchanged.
No native acceptance has yet occurred for this source. -/
namespace {NS}

{HEAD}
theorem {name} : ∀ j : Fin 2, RemainingAt ({n}+j.val) := by
  decide +kernel

#print axioms {name}
end {NS}
'''
    save(f'Cases/Pair{q:02d}.lean',text,[name])

imports='\n'.join(f'import {MOD}.Cases.Pair{q:02d}' for q in range(38))
imports+='\n'+ '\n'.join(f'import P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A{a:02d}' for a in range(4))
imports+='\nimport P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate\n'
branches=' | '.join('rfl' for _ in range(38))
cert=imports+f'''
/-! Symbolic assembly only. Existing first-coefficient0..3 rows and the
existing nineteen-tail theorem are imported unchanged, with no repeated
trajectory decision. The finite charge premise remains explicit here. -/
namespace {NS}
open NeutralNineLeftCharge

{HEAD}
private theorem all_phase_pairs (q j : Nat) (hq : q<38) (hj : j<2) :
    RemainingAt (2*q+j) := by
  have hcases : '''+' ∨ '.join(f'q={q}' for q in range(38))+''' := by omega
  rcases hcases with '''+branches+'\n'+''.join(f'  · simpa only [Nat.mul_zero,Nat.mul_one] using phase_pair_{q:02d}_rejects ⟨j,hj⟩\n' for q in range(38))+'''
private theorem remaining_rejects (t : Nat) (ht : t<76) : RemainingAt t := by
  have h := all_phase_pairs (t/2) (t%2) (by omega) (Nat.mod_lt _ (by decide))
  have he : 2*(t/2)+t%2=t := by omega
  simpa only [he] using h

/-- Necessary original rejection under the charge already forced by
the SAME228-row physical cap. This does not assert free-domain emptiness. -/
theorem charged_follows_eq_false (a b t : Nat)
    (ha : a<19) (hb : b<19) (ht : t<76)
    (hcharge : ((a : Int)-(b : Int))%11=rho t) :
    NineteenLiteral.originalFollows 228 t
      ([a,b]++List.replicate 18 9)=false := by
  by_cases hnine : b=9
  · subst b
    have hword : [a,9]++List.replicate 18 9=a::List.replicate 19 9 := by
      simp only [List.cons_append,List.nil_append,List.replicate_succ]
    rw [hword]
    exact NineteenLiteral.follows_228_eq_false a t ha ht
  · by_cases hsmall : a<4
    · have hc : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
'''+''.join(f'      · exact EighteenLiteral.fresh_row{a:02d}_rejects b t hb hnine ht\n' for a in range(4))+'''
    · have hrem := remaining_rejects t ht ⟨a-4,by omega⟩ ⟨b,hb⟩ hnine
      have he : a-4+4=a := by omega
      simpa only [he] using hrem (by simpa only [he] using hcharge)

#print axioms charged_follows_eq_false
end '''+NS+'\n'
save('Certificate.lean',cert,['charged_follows_eq_false'])

actual=f'''import {MOD}.Certificate
import P196.NeutralNineBoundaryClock.NineteenLiteral.Exclusion

/-! The physical hypotheses are exactly the original LEFT20 width and
closed228-edge acceptance. The charge is DERIVED from those hypotheses.
No odd carry-clock premise or projected-cycle converse is inserted.
Source-only until strict compile, official replay and imported audit. -/
namespace {NS}
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget Agent2Exterior

{HEAD}
private theorem physical_follows :
    ∀ (P : Nat → List Nat)
      (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
      (n t : Nat),
      NineteenLiteral.originalFollows n (t%76) (P (t%228))=true := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NineteenLiteral.Actual
      `NeutralNineBoundaryClock.NineteenLiteral.physical_follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem no_literal_row (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (a b : Nat) :
    P t≠[a,b]++List.replicate 18 9 := by
  intro hrow
  have ha : a≤18 := (hL t ht).1 a (by rw [hrow]; simp)
  have hb : b≤18 := (hL t ht).1 b (by rw [hrow]; simp)
  have hc := left20_charge_rows P hw hL t ht
  rw [hrow,literal_charge] at hc
  have hc' : ((a : Int)-(b : Int))%11=rho (t%76) := by
    simpa only [rho,Nat.mod_mod] using hc
  have hactual := physical_follows P hw hL 228 t
  rw [Nat.mod_eq_of_lt ht,hrow] at hactual
  have hreject := charged_follows_eq_false a b (t%76)
    (by omega) (by omega) (Nat.mod_lt _ (by decide)) hc'
  rw [hactual] at hreject
  cases hreject

theorem tail_at_most_seventeen (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) : tailNines (P t)≤17 := by
  have hb := NineteenLiteral.tail_at_most_eighteen P hw hL t ht
  by_cases he : tailNines (P t)=18
  · rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hrow⟩
    · have hl := congrArg List.length hall
      simp only [hw t ht,he,List.length_replicate] at hl
      omega
    · have hl := congrArg List.length hrow
      simp only [hw t ht,he,List.length_append,List.length_cons,
        List.length_nil,List.length_replicate] at hl
      have hlen : A.length=1 := by omega
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
      have hword : P t=[a,x]++List.replicate 18 9 := by
        simpa only [ha,he,List.append_assoc,List.cons_append,
          List.nil_append] using hrow
      exact False.elim (no_literal_row P hw hL t ht a x hword)
  · omega

#print axioms no_literal_row
#print axioms tail_at_most_seventeen
end {NS}
'''
save('Actual.lean',actual,['no_literal_row','tail_at_most_seventeen'])

data=ROOT/'lean/P196/NeutralNineLeftCharge/Data.lean'
residues=ast.literal_eval(re.search(r'def residues : List Int :=\s*(\[[^]]+\])',data.read_text()).group(1))
counts=[sum((a-b)%11==residues[t] for a in range(4,19) for b in range(19) if b!=9 for t in range(2*q,2*q+2)) for q in range(38)]
manifest={'status':'SOURCE_ONLY_NO_NATIVE_EXECUTION',
          'new_module_count':len(inventory),'new_endpoint_count':len(endpoints),
          'physical_hypotheses_unchanged':True,'odd_carry_clock_added':False,
          'new_trajectory_evaluations':0,'native_invocations':0,
          'accepted_charge_source_sha256':hashlib.sha256(data.read_bytes()).hexdigest(),
          'charge_compatible_input_count':sum(counts),'per_phase_pair_counts':counts,
          'inputs_excluded_as_existing':{'first_coefficients':[0,1,2,3],'second_coefficient':9},
          'batch1_acceptance_required':{'source':'0b2a6804ae2c8bd0a36319e38d5cb6f87a56266f','run':51658487019,'status':'PENDING'},
          'all_source_bindings':inventory,'registered_endpoints':endpoints}
(ARCH/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'modules':len(inventory),'endpoints':len(endpoints),'charged_inputs':sum(counts),'shard_range':[min(counts),max(counts)],'manifest_sha256':hashlib.sha256((ARCH/'manifest.json').read_bytes()).hexdigest()}))
