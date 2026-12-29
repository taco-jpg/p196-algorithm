import json
from pathlib import Path
D=json.loads(Path('head3-d2.json').read_text())
def ary(rows):return '#[\n'+',\n'.join('#['+','.join(('true' if x else 'false') if isinstance(x,bool) else str(x) for x in r)+']' for r in rows)+'\n]'
def rowary(rows):return '#[\n'+',\n'.join('['+','.join(f'({i},{m})' for i,m in s)+']' for s in rows)+'\n]'
out='''import SelectorQuotient
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def head3 : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if q=3 then 1 else 2 else a
  final a _ := decide (a.val ≠ 1)
'''
P='head3';K=3;n=0
for lay in D['layers']:
 n+=1;R=len(lay['rows']);L=len(lay['trans']);e=lay['rows'].index([]);m=lay['map'][e]
 out+=f'''
def rows{n}Data : Array (List (PreCell {K})) := {rowary(lay['rows'])}
def rawTr{n} : Array (Array Nat) := {ary(lay['raw_trans'])}
def rawRows{n} (a : Fin {R}) : List (PreCell {K}) := rows{n}Data[a.val]!
def rawStep{n} : Fin {R} → Nat → Fin {R} := arrStep (by decide) rawTr{n} {e}
theorem init{n} : rawRows{n} 0 = [init {P}] := by decide +kernel
theorem empty{n} : rawRows{n} {e} = [] := by decide +kernel
theorem exact{n} : ∀ (i : Fin {R}) (q : Fin 19),
    rawRows{n} (rawStep{n} i q.val) = nextSet {P} (rawRows{n} i) q.val := by decide +kernel
def cert{n} : TableCert {P} {R} := tableOfArrays {P} (by decide) rawRows{n} rawStep{n} {e}
  init{n} empty{n} exact{n} (fun i q h => by simp [rawStep{n},arrStep,h])
def raw{n} : DFA {R} := filter {P} cert{n}
def minTr{n} : Array (Array Nat) := {ary(lay['trans'])}
def minFinal{n} : Array (Array Bool) := {ary(lay['final'])}
def min{n} : DFA {L} := arrDFA (by decide) minTr{n} minFinal{n} {m}
def map{n}Data : Array Nat := #[{','.join(map(str,lay['map']))}]
def map{n} : Fin {R} → Fin {L} := arrMap (by decide) map{n}Data
theorem map{n}_init : map{n} raw{n}.start = min{n}.start := by decide +kernel
theorem map{n}_empty : map{n} {e} = ({m} : Fin {L}) := by decide +kernel
theorem map{n}_step : ∀ (a : Fin {R}) (q : Fin 19),
    map{n} (raw{n}.step a q.val) = min{n}.step (map{n} a) q.val := by decide +kernel
theorem map{n}_final : ∀ (a : Fin {R}) (z : Fin 11),
    raw{n}.final a (slotCenter z.val) = min{n}.final (map{n} a) (slotCenter z.val) := by decide +kernel
def quotient{n} : SelectorQuotient raw{n} min{n} :=
  quotientOfTables {P} cert{n} min{n} map{n} map{n}_init map{n}_step
    (fun a q h => by
      change map{n} (rawStep{n} a q) = arrStep (by decide : 0<{L}) minTr{n} {m} (map{n} a) q
      simp [rawStep{n},arrStep,h,map{n}_empty]) map{n}_final
    (fun a c h => by change arrFinal minFinal{n} a c = true; simp [arrFinal,h])
theorem selector{n}_exact (w : Word) : min{n}.accepts w ↔ ∀ v, Link w v → {P}.accepts v :=
  quotient_filter_exact {P} cert{n} min{n} quotient{n} w
#print axioms init{n}
#print axioms empty{n}
#print axioms exact{n}
#print axioms map{n}_init
#print axioms map{n}_empty
#print axioms map{n}_step
#print axioms map{n}_final
#print axioms selector{n}_exact
'''
 P=f'min{n}';K=L
out+='''theorem second_selector_exact (w : Word) :
    min2.accepts w ↔ ∀ v, Link w v → ∀ z, Link v z → head3.accepts z := by
  rw [selector2_exact]
  constructor
  · intro h v hv
    exact (selector1_exact v).1 (h v hv)
  · intro h v hv
    exact (selector1_exact v).2 (h v hv)
#print axioms second_selector_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
'''
Path('Head3Monolithic.lean.txt').write_text(out)
