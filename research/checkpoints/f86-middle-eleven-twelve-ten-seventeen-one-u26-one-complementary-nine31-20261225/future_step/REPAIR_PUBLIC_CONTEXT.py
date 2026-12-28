from pathlib import Path
import json,shutil,hashlib
P=Path(__file__).resolve().parent;module='ComplementaryFutureNineStep'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1 and r['stages'][0]['timed_out']
diagnostic=json.loads((P/'diagnostic_scalar_prefix/DIAGNOSTIC_RECEIPT.json').read_text());assert diagnostic['returncode']==0
before=(P/(module+'.lean')).read_text();audit=(P/(module+'Audit.lean')).read_bytes()
extra='''private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem nine_high_same (b n : Nat) (hn : n≤1) (he : b=(9+n)/10) : n=b := by omega
private theorem zero_quotient_upper (q a : Nat) (he : 0=(q+a)/10) : q≤9 := by omega
private theorem one_quotient_lower (q a : Nat) (ha : a≤1) (he : 1=(q+a)/10) : 9≤q := by omega
private theorem two_bits_small (x y : Nat) (hx : x≤1) (hy : y≤1) : x+y<10 := by omega
private theorem small_excludes_large (q : Nat) (hq : q≤9) : q≠12 ∧ q≠17 := by omega
private theorem large_excludes_small (q : Nat) (hq : 9≤q) : q≠3 ∧ q≠8 := by omega

'''
ops=[('theorem future_nine_step_with_polarity',extra+'theorem future_nine_step_with_polarity'),
('''  have qnb := row_bit q L (L-(i+1)) hq (Nat.sub_le L (i+1))
  have qhe := row_high q L i hq (by omega)''','''  have hi0 : i<L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hiC : i+1<L+1 := Nat.lt.step hi
  have hi0C : i<L+1 := Nat.lt.step hi0
  have qnb := row_bit q L (L-(i+1)) hq (Nat.sub_le L (i+1))
  have qhe := row_high q L i hq hi0'''),
('''  have qhn : carry q (L-(i+1))=b := by omega''','''  have qhn : carry q (L-(i+1))=b := nine_high_same b _ qnb qhe'''),
('row_ng B (L+1) i hB (by omega) hB0','row_ng B (L+1) i hB hi0C hB0'),
('row_ng C (L+1) i hC (by omega) hC0','row_ng C (L+1) i hC hi0C hC0'),
('hsmall i (by omega)','hsmall i hi0C'),
('''    have bs : b=0 ∨ b=1 := by omega''','''    have bs : b=0 ∨ b=1 := bit_cases b hb'''),
('''    · have cib : C i≤1 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using ci.le.trans
          (Nat.mod_le (carry B ((L+1)-(i+1))) 10) |>.trans bb
      have clb := row_bit C (L+1) i hC (by omega)
      refine ⟨by intro h; omega,?_⟩
      rw [row_low C i]
      exact Nat.div_eq_of_lt (by omega)''','''    · have cib : C i≤1 := by
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at ci
        calc
          C i = carry B ((L+1)-(i+1))%10 := ci
          _ ≤ carry B ((L+1)-(i+1)) := Nat.mod_le _ _
          _ ≤ 1 := bb
      have clb := row_bit C (L+1) i hC (Nat.le_of_lt hi0C)
      refine ⟨by intro h; cases h,?_⟩
      rw [row_low C i]
      exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)'''),
('row_ng B (L+1) (i+1) hB (by omega) hB0','row_ng B (L+1) (i+1) hB hiC hB0'),
('row_ng C (L+1) (i+1) hC (by omega) hC0','row_ng C (L+1) (i+1) hC hiC hC0'),
('hsmall (i+1) (by omega)','hsmall (i+1) hiC'),
('''    · have small : q (i+1)≤9 := by omega''','''    · have small : q (i+1)≤9 := zero_quotient_upper _ _ qhigh'''),
('row_high B (L+1) (i+1) hB (by omega)','row_high B (L+1) (i+1) hB hiC'),
('''      exact ⟨z.1,z.2,by omega,by omega⟩
    · have lower : 9≤q (i+1) := by omega''','''      have other := small_excludes_large _ small
      exact ⟨z.1,z.2,other.1,other.2⟩
    · have lower : 9≤q (i+1) := one_quotient_lower _ _ qbb qhigh'''),
('''      exact ⟨by omega,by omega,z.1,z.2⟩''','''      have other := large_excludes_small _ lower
      exact ⟨other.1,other.2,z.1,z.2⟩''')]
after=before;changes=[]
for a,b in ops:
 count=after.count(a);assert count>=1,(a,count)
 after=after.replace(a,b);changes.append({'before':a,'after':b,'count':count})
inv=after
for x in reversed(changes):inv=inv.replace(x['after'],x['before'])
assert inv==before
head=lambda s:s[s.index('theorem future_nine_step_with_polarity'):s.index(' := by',s.index('theorem future_nine_step_with_polarity'))]
assert head(before)==head(after)
f=P/'failed_attempt1';f.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','build_source.py','SOURCE_SCOPE.json']:shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).rename(f/n)
P.joinpath(module+'.lean').write_text(after);assert (P/(module+'Audit.lean')).read_bytes()==audit
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'operations':changes,'whole_inverse_exact':True,'public_type_and_literal_audit_unchanged':True,'failed_compile_seconds':r['stages'][0]['seconds'],'diagnosis':'The exact private scalar prefix completed in the retained isolated diagnostic. The whole first compilation timed out with empty log. This repair isolates public arithmetic in seven small private helpers, uses explicit index bounds and replaces the composed current-column inequality term with a direct calc. No within-tactic hotspot is claimed.','scalar_prefix_diagnostic':diagnostic},indent=2)+'\n')
print(json.dumps({'source_bytes':len(after.encode()),'source_sha256':hashlib.sha256(after.encode()).hexdigest(),'operations':len(ops)}))
