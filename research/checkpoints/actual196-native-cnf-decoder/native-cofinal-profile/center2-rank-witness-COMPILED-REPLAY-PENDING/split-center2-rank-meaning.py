"""Split pending final source into concrete positive witness interpreter
(first seven endpoints) and final universal rank consumer (remaining four).
No mathematical statement or proof body changed. This lets the unique
full+mixed fallback be verified before large universal rank gates.
"""
from pathlib import Path
p=Path(__file__).resolve().parent;orig=p/'Center2CofinalResult.lean';s=orig.read_text();i=s.index('theorem center2_free_unique_proof');j=s.index('/-- Unlike the preceding hybrid certificate');k=s.index('#print axioms center2_free_unique_proof');l=s.index('#print axioms center2_cofinal_bad');end=s[s.rindex('\nend '):];head=s[:i];(p/'Center2GroupWitnessMeaning.lean').write_text(head.replace('import Center2GroupRankExact','import Center2GroupRankData')+s[i:j]+s[k:l]+end);orig.write_text(head.replace('import Center2GroupRankExact','import Center2GroupRankExact\nimport Center2GroupWitnessMeaning')+s[j:k]+s[l:]);f=p/'center2-group-rank-modules.txt';fs=f.read_text().split();i=fs.index('Center2GroupRankData');fs.insert(i+1,'Center2GroupWitnessMeaning');f.write_text('\n'.join(fs)+'\n')
