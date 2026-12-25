from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
parent_text=(root.parent/'q16_nine_tail/Q1127161716NineTailCut.lean.txt').read_text()
module='P196.Direct196Nongrowth.Q1127161716CentralWidth'
helpers=parent_text[parent_text.index('private theorem growth_equation'):parent_text.index('private theorem nine_back_same')]
physical='''    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 11 ≤ L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9] =
      [11,2,7,16,17,16,9,9,9,9])
    (hsmall : let s := nextColumns q L
      let t := nextColumns s (L+1)
      let r := nextColumns t (L+1)
      ∀ i, i < L+1 → r i ≤ 9)
    (hwidth : L = 21 ∨ L = 22) :
    q 10 = 0'''
numeric='''    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 21 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (hs0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8,columnSum d L 9] =
      [11,2,7,16,17,16,9,9,9,9])
    (hpos : 0 < columnSum d L 10)
    (hpal : Palindrome (orbit n 4)) :
    23 ≤ L'''
numeric_body='''  by_cases hwide : 23 ≤ L
  · exact hwide
  · have hwidth : L = 21 ∨ L = 22 := by omega
    have hq : Admissible L (columnSum d L) :=
      NormalizationBridge.canonical_admissible n d L hd
    have cut := Q1127161716NineTailCut.numeric_fourth_palindrome_tail_cut
      n d L hd (by omega) hg hs0 ht0 hp hpal
    have hz := physical_width21_or22_forces_zero_tenth
      (columnSum d L) L hq (by omega) hg hs0 ht0 hp cut.2.1 hwidth
    omega
'''
decls=[('physical_width21_or22_forces_zero_tenth',physical,(root/'physical_body.lean.txt').read_text(),'q L hq hL hg hs0 ht0 hp hsmall hwidth'),('numeric_fourth_palindrome_positive_tenth_width',numeric,numeric_body,'n d L hd hL hg hs0 ht0 hp hpos hpal')]
options='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source='import P196.Direct196Nongrowth.Q1127161716NineTailCut\n\n/-! SAME-row central width restriction; source-only until original verification. -/\nnamespace '+module+'\n'+options+'\n'+helpers
for name,header,body,args in decls:source+='theorem '+name+'\n'+header+' := by\n'+body+'\n'
source+='\n'.join('#print axioms '+x[0] for x in decls)+'\nend '+module+'\n'
audit_header='import '+module+'\n'+options+'\n'
examples=['example\n'+header+' :=\n  '+module+'.'+name+' '+args+'\n' for name,header,body,args in decls]
endpoints=[module+'.'+x[0] for x in decls]
audit=audit_header+'\n\n'.join(x.rstrip() for x in examples)+'\n\n'+'\n'.join('#print axioms '+x for x in endpoints)+'\n'
meta={'module':module,'endpoints':endpoints,'type_examples':examples,'audit_header':audit_header,'audit_layout':'batched'}
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks={'two_complete_public_endpoints':len(decls)==2,'exact_reviewed_parent':pin(parent_text)['sha256']=='7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912','no_holes':not re.search(r'\b(sorry|admit|axiom)\b',source),'exact_two_foundation_balance_helper_copies':helpers==parent_text[parent_text.index('private theorem growth_equation'):parent_text.index('private theorem nine_back_same')],'one_parent_import':source.count('\nimport ')==0,'complete_numeric_parent_not_reproved':'Q1127161716NineTailCut.numeric_fourth_palindrome_tail_cut' in source,'actual_width_restricted_not_all_width_claim':'(hwidth : L = 21 ∨ L = 22)' in source,'numeric_positive_tenth_retained':'(hpos : 0 < columnSum d L 10)' in source}
assert all(checks.values())
provenance={'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_ORIGINAL_NATIVE','module':module,'source':pin(source),'audit':pin(audit),'parent':{'commit':'8c50089ea05ff8c94f4b2544ea6299cec48bb545','path':'research/checkpoints/serotine91-q1127161716-nine-tail-cut-20261224/Q1127161716NineTailCut.lean.txt',**pin(parent_text),'status':'INDEPENDENTLY_SOURCE_REVIEWED_NOT_YET_NATIVE_ACCEPTED'},'source_author':'root','native_executions':0,'new_inverse_orbit_enumerations':0,'meaning':'The exact central joins for widths21/22 force q10=0. The supplied positive tenth coefficient excludes these widths, giving L>=23 under an existing L>=21 premise. No wider exclusion or original196 occurrence is asserted.'}
files={'Q1127161716CentralWidth.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,indent=2,ensure_ascii=False)+'\n','STATIC_CHECKS.json':json.dumps({'status':'AUTHOR_STRUCTURAL_ONLY_NOT_LEAN_EXECUTED','checks':checks},indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,indent=2)+'\n'}
for n,s in files.items():(root/n).write_text(s)
print(json.dumps({n:pin(s) for n,s in files.items()},indent=2))
