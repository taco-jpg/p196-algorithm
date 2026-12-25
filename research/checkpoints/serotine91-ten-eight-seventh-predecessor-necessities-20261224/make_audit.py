from pathlib import Path
import hashlib, json, re

p=Path(__file__).resolve().parent
source=(p/'TenEightSeventhPredecessorNecessities.lean.txt').read_text()
module='P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities'
names=['checked_rules','numeric_predecessor_seventh','numeric_three_row_width']
args=['',' n e d W L he hd hW hL p q v allowed hcase hp hq hv',
      ' n j k d J K L hj hk hd hJ hK hL hwidth hpj hpk hpd hthree']
rules=source.split('def rules : List (List Nat × List Nat × Nat × List Nat) :=\n',1)[1].split('\n\ntheorem',1)[0].strip()
expanded_rules='('+rules+' : List (List Nat × List Nat × Nat × List Nat))'
examples=[]
for name,argument in zip(names,args):
    head=source.split('theorem '+name,1)[1].split(' := by',1)[0]
    head=re.sub(r'\brules\b',expanded_rules,head)
    head=re.sub(r'wordPrefix \(columnSum (\w+) (\w+)\) 6',
        lambda m:'['+','.join('columnSum '+m[1]+' '+m[2]+' '+str(i) for i in range(6))+']',head)
    examples.append('example'+head+' :=\n  '+module+'.'+name+argument+'\n')
header='import '+module+'\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen DecimalPrefixObstruction SevenColumnProjection\nopen P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n\n'
metadata={'module':module,'endpoints':[module+'.'+x for x in names],
          'type_examples':examples,'audit_header':header,'audit_layout':'header+join(newline,examples)+newline+axioms'}
audit=header+'\n'.join(examples)+'\n'+''.join('#print axioms '+e+'\n' for e in metadata['endpoints'])
(p/'ImportedAudit.lean.txt').write_text(audit)
(p/'endpoints.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+'\n')
pins={f:{'bytes':len((p/f).read_bytes()),'sha256':hashlib.sha256((p/f).read_bytes()).hexdigest()}
      for f in ['TenEightSeventhPredecessorNecessities.lean.txt','ImportedAudit.lean.txt','endpoints.json']}
print(json.dumps(pins,indent=2))
