"""Restore exact ComparisonsData.lean from the hash-verified compact certificate."""
from pathlib import Path
import argparse
import hashlib
import json

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--certificate',type=Path,required=True)
    ap.add_argument('--outdir',type=Path,required=True)
    a=ap.parse_args()
    assert hashlib.sha256(a.certificate.read_bytes()).hexdigest()=='171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12'
    c=json.loads(a.certificate.read_text())
    nl=lambda x:'['+', '.join(map(str,x))+']'
    oc=lambda x:'none'if x is None else'some '+str(2*x)
    lines=['import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.Negatives','import P196.FoldedDFAMonitor.ActualPositiveSamples.ShortExtension19','','/-! Saved76 comparison rows; certificate SHA256 '+hashlib.sha256(a.certificate.read_bytes()).hexdigest()+'. Ordinary centers doubled exactly once. -/','namespace Agent104.DFASafety.TwentyOneStateLowerBound','open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate','set_option Elab.async false','','structure SelectedComparison where','  positivePrefix : List Nat','  negativePrefix : List Nat','  suffix : List Nat','  center : Option Nat','  negativeIndex : Fin 74','','def evidencePositiveWords : List Word :=','  positiveWords TwentyStateLowerBound.certificate ++','    ActualPositiveSamples.ShortExtension19.newWords','','def savedComparisons : List SelectedComparison := [']
    for i,x in enumerate(c['comparisons']):
        lines.append('  ⟨'+', '.join([nl(x['positive_prefix']),nl(x['negative_prefix']),nl(x['suffix_pairs']),oc(x['ordinary_center']),'⟨'+str(x['negative_index'])+', by decide⟩'])+'⟩'+(','if i<75 else''))
    lines+=[']','','def comparison (i : Fin 76) : SelectedComparison :=','  savedComparisons.getD i.val ⟨[], [], [], none, ⟨0, by decide⟩⟩','','def positiveCompletion (r : SelectedComparison) : Word :=','  ⟨r.positivePrefix ++ r.suffix, r.center⟩','','def negativeCompletion (r : SelectedComparison) : Word :=','  ⟨r.negativePrefix ++ r.suffix, r.center⟩','','def queryPrefix (q : Fin 4) : List Nat :=','  [[6, 13], [4, 11], [13], [6, 10, 4, 4, 6]].getD q.val []','','def forcedAnchor (q : Fin 4) : Fin 20 :=','  ([⟨19, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨10, by decide⟩] : List (Fin 20)).getD q.val ⟨0, by decide⟩','','def comparisonOtherPrefix (q : Fin 4) (i : Fin 20) : List Nat :=','  if q.val = 3 ∧ i.val = 16 then [4, 11]','  else if q.val = 3 ∧ i.val = 19 then [6, 13]','  else TwentyStateLowerBound.certificate.«prefix» i','','def selectedRows : List (List (Fin 76)) := [']
    for k,q in enumerate(c['queries']):
        m={x['excluded_anchor']:x['comparison_row']for x in q['requirements']}
        lines.append('  ['+', '.join('⟨'+str(m.get(i,0))+', by decide⟩'for i in range(20))+']'+(','if k<3 else''))
    lines+=[']','','def selectedRow (q : Fin 4) (i : Fin 20) : Fin 76 :=','  (selectedRows.getD q.val []).getD i.val ⟨0, by decide⟩','','#print axioms comparison','#print axioms selectedRow','end Agent104.DFASafety.TwentyOneStateLowerBound','']
    b='\n'.join(lines).encode()
    expected='4b45acc2035e3cb3de78613131b06ae40f493fcac4d1ff73247fbd8db86996f7'
    assert hashlib.sha256(b).hexdigest()==expected
    a.outdir.mkdir(parents=True,exist_ok=True)
    with (a.outdir/'ComparisonsData.lean').open('xb')as f:f.write(b)
    print(json.dumps({'source':'ComparisonsData.lean','sha256':expected,'restored_exactly':True}))

if __name__=='__main__':main()
