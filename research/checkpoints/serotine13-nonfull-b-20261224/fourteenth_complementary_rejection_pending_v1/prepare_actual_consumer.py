"""Prepare the exact original-row consumer; no Lean or numerical execution."""
from pathlib import Path
import hashlib, json, re

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = Path(__file__).resolve().parent
BASE = ROOT / 'p196_fourteenth_growth_actual/BDeltaOneFourteenthNongrowth.lean.txt'
HISTORY = ROOT / 'p196_fourteenth_original_history/BDeltaOneFourteenthHistory.lean.txt'
old = BASE.read_text()
history = HISTORY.read_text()
helper = old[old.index('private theorem canonical_successor_columns'):old.index('theorem actual_twelfth_growth_fourteenth_nongrowth')]
body = old[old.index('    obtain ⟨e10,e11,he10,hc10'):old.index('\n#print axioms actual_twelfth_growth_fourteenth_nongrowth')]
body = '\n'.join(line[2:] if line.startswith('  ') else line for line in body.split('\n'))
body = body.replace('BFourteenthGrowthPrefix','BFourteenthComplementaryRejectedPrefix')
replacements = {
    '(2 * m + 5) (2 * m + 5) e13 e12': '(2 * m + 5) (2 * m + 6) e13 e12',
    '(2 * m + 5) (2 * m + 6) e12 e11': '(2 * m + 6) (2 * m + 6) e12 e11',
    '| 2 => 2 * m + 5': '| 2 => 2 * m + 6',
    '| 2 => columnSum e12 (2 * m + 5)': '| 2 => columnSum e12 (2 * m + 6)',
    '    · change 8 ≤ 2 * m + 5\n      omega\n    · change 8 ≤ 2 * m + 5':
    '    · change 8 ≤ 2 * m + 5\n      omega\n    · change 8 ≤ 2 * m + 6',
    'simpa only [rows,BFourteenthComplementaryRejectedPrefix.source14Prefixes,List.mem_singleton] using hp14':
    'simpa only [rows] using hp14',
}
for before, after in replacements.items():
    assert body.count(before) == 1, (before,body.count(before))
    body = body.replace(before,after)

intro = '''import P196Research13.BDeltaOneFourteenthHistory
import P196Research13.BFourteenthComplementaryRejectedPrefixActual

/-! Remove four complementary growing-fourteenth prefixes from the SAME
original sharp B history. The supplied earliest canonical row is preserved.
The finite obstruction uses all fourteen actual successor joins and the
original clock 11000100011000. No centre, residue or new time premise enters.
The full-history endpoint retains all previous correlations and three joins.
Source complete; native compilation, official replay and audits pending. -/
namespace P196Research13.BDeltaOneFourteenthGrowthRefined
open Direct196Overflow Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def retainedGrowthPrefixes : List (List Nat) :=
  [[9,14,7],[9,14,16],[9,14,9],[9,14,8],[9,14,17],[9,15,7],[9,15,16]]

'''
private_header = '''private theorem same_growth_history_not_rejected
    (t m : Nat) (d e12 e13 e14 : Nat → Nat) (ht : 113 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (he12 : Canonical (orbit 196 (t - 12)) e12 (2 * m + 6))
    (hc12 : carry (columnSum e12 (2 * m + 6)) (2 * m + 6) = 0)
    (he13 : Canonical (orbit 196 (t - 13)) e13 (2 * m + 5))
    (hc13 : carry (columnSum e13 (2 * m + 5)) (2 * m + 5) = 1)
    (he14 : Canonical (orbit 196 (t - 14)) e14 (2 * m + 4))
    (hc14 : carry (columnSum e14 (2 * m + 4)) (2 * m + 4) = 1)
    (hp14 : wordPrefix (columnSum e14 (2 * m + 4)) 3 ∈
      BFourteenthComplementaryRejectedPrefix.source14Prefixes) : False := by
'''
path = OUT / 'BDeltaOneFourteenthGrowthRefined.lean.txt'
start = history.index('theorem actual_delta_one_fourteenth_history')
end = history.index(' := by',start)
header = history[start:end]
header = header.replace('actual_delta_one_fourteenth_history','actual_delta_one_fourteenth_refined_history',1)
header = header.replace('BDeltaOneFourteenthGrowthProfiles.growthSources','retainedGrowthPrefixes')
header = header.replace('∈ retainedThirteenthPrefixes','∈ BDeltaOneFourteenthHistory.retainedThirteenthPrefixes')
header = header.replace('∈ refinedSourceImagePairs','∈ BDeltaOneFourteenthHistory.refinedSourceImagePairs')
proof = ''' := by
  obtain ⟨e11,e12,e13,e14,K,J,he11,hc11,hp11,he12,he13,he14,hcases,
      hcols12,hcols13,hcols14⟩ :=
    BDeltaOneFourteenthHistory.actual_delta_one_fourteenth_history
      t m d ht hm hcan hp hc hpal
  refine ⟨e11,e12,e13,e14,K,J,he11,hc11,hp11,he12,he13,he14,?_,
    hcols12,hcols13,hcols14⟩
  rcases hcases with hleft | hright
  · rcases hleft with ⟨hK,hc12,hp12,hc13,hp13,h14,hpair⟩
    refine Or.inl ⟨hK,hc12,hp12,hc13,hp13,?_,hpair⟩
    rcases h14 with hnogrowth | hgrowth
    · exact Or.inl hnogrowth
    · rcases hgrowth with ⟨hJ,hc14,hp14,hlo,hhi⟩
      have hJ' : J = 2 * m + 4 := by omega
      have hret : wordPrefix (columnSum e14 J) 3 ∈ retainedGrowthPrefixes := by
        subst J
        exact actual_fourteenth_growth_prefix_retained
          t m d e14 ht hm hcan hp hc hpal he14
      exact Or.inr ⟨hJ,hc14,hret,hlo,hhi⟩
  · exact Or.inr hright

#print axioms actual_fourteenth_growth_prefix_retained
#print axioms actual_delta_one_fourteenth_refined_history
end P196Research13.BDeltaOneFourteenthGrowthRefined
'''
source = intro + helper + private_header + body + '\n' + (OUT/'consumer_tail.lean.part.txt').read_text() + header + proof
path.write_text(source)
audit = '''import P196Research13.BDeltaOneFourteenthGrowthRefined
namespace P196Research13.BDeltaOneFourteenthGrowthRefined.ImportedAudit
open Direct196Overflow Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

'''
for name,args in [
    ('actual_fourteenth_growth_prefix_retained','t m d e14 ht hm hcan hp hc hpal he14'),
    ('actual_delta_one_fourteenth_refined_history','t m d ht hm hcan hp hc hpal'),
]:
    h = re.search(r'theorem '+name+r'\n(.*?) := by',source,re.S).group(1)
    audit += 'example\n' + h + ' :=\n  '+name+' '+args+'\n\n'
    audit += '#print axioms P196Research13.BDeltaOneFourteenthGrowthRefined.'+name+'\n\n'
audit += 'end P196Research13.BDeltaOneFourteenthGrowthRefined.ImportedAudit\n'
ap = OUT/'BDeltaOneFourteenthGrowthRefined.ImportedAudit.lean.txt'
ap.write_text(audit)
receipt={'status':'SOURCE_COMPLETE_NATIVE_PENDING','new_module':'P196Research13.BDeltaOneFourteenthGrowthRefined',
    'public_endpoints':2,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
    'source_bytes':path.stat().st_size,'audit_sha256':hashlib.sha256(ap.read_bytes()).hexdigest(),
    'audit_bytes':ap.stat().st_size,'native_processes':0,'new_inverse_queries':0,
    'new_physical_transitions':0,'same_original_rows_retained':True,
    'full_history_public_statement_delta':'Only growing e14 source family11 is replaced by retained7; all other original premises, witnesses, ordered pairs, bounds and full joins remain.'}
(OUT/'actual_consumer_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
