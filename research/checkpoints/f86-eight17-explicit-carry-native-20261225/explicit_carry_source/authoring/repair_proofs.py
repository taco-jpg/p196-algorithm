from pathlib import Path
import json,hashlib,re
O=Path('/home/agent/root_eight_explicit_carry_repairs');O.mkdir(exist_ok=True)
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def make(label,old,audit,name,next_name,after,expected,origin):
 original=old.read_text();raw=old.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected
 start=original.index('private theorem '+name);end=original.index('private theorem '+next_name,start);before=original[start:end];assert original.count(before)==1
 new=original[:start]+after+original[end:];assert new.count(after)==1 and new.replace(after,before,1)==original
 headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',s)
 assert headers(new)==headers(original)
 assert re.findall(r'(?m)^(?:import|set_option) .+$',new)==re.findall(r'(?m)^(?:import|set_option) .+$',original)
 marker='theorem actual196_';suffix=original[original.index(marker):];assert new[new.index(marker):]==suffix
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',new+audit.read_text())
 d=O/label;d.mkdir(exist_ok=True);(d/'Source.lean.txt').write_bytes(new.encode());(d/'ImportedAudit.lean.txt').write_bytes(audit.read_bytes())
 delta={'schema':1,'status':'UNCOMPILED_EXPLICIT_CARRY_CASE_REPAIR','origin':origin,'original_source':sp(raw),'source':sp(new.encode()),'audit':sp(audit.read_bytes()),'private_proof':name,'before':before,'after':after,'complete_inverse':True,'theorem_headers_unchanged':len(headers(new)),'full_public_suffix':sp(suffix.encode()),'imports_options_all_other_proofs_unchanged':True,'mathematical_change':'Bound the reflected nested quotient by one using the unchanged digit/carry bounds. Split its exact0/1 values, rewrite that quotient into the fixed6/15 row equation, then use Presburger arithmetic on the remaining unnested remainders.','Lean_processes':0,'model_evaluations':0,'provider_acquisitions':0}
 (d/'PROOF_DELTA.json').write_text(json.dumps(delta,indent=2,ensure_ascii=False)+'\n');print(label,json.dumps({k:v for k,v in delta.items() if k not in ['before','after']},ensure_ascii=False))

p18=Path('/home/agent/root_eight18_repair1_original_51884678468/original/r64-eight18-native/lean')
after18='''private theorem a9_cases (x y l h : Nat)
    (hx : x ≤ 18) (hy : y = 6 ∨ y = 15) (hl : l ≤ 1) (hh : h ≤ 1)
    (he : 9 = (x + (y + l) / 10) % 10 + (y + (x + h) / 10) % 10) :
    x = 3 ∨ x = 12 := by
  have hcarry : (x + h) / 10 = 0 ∨ (x + h) / 10 = 1 := by omega
  rcases hy with rfl | rfl
  · have hy0 : (6 + l) / 10 = 0 := by omega
    rw [hy0, Nat.add_zero] at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega
  · have hy1 : (15 + l) / 10 = 1 := by omega
    rw [hy1] at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega

'''
make('eight18',p18/'P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.lean',p18/'Audits/OuterElevenTenEightFourNineEighteen.lean','a9_cases','a9_delay_bound',after18,'7a96feb3ea46ea6ef4126844148af058d49dfbb087b16f26dc44a1a0594e6191',{'actual_run':51884678468,'actual_job':160411962012,'actual_head':'50ee43c49b01f792bf5ba383e0e1e799233c77e3','compile_rc':1,'compile_seconds':4.627966810999993,'remaining_error_lines':[83,86],'log_sha256':'5c2402c2c3db5093f0016283742025d16fa29653ff46d5316265c3473c95fa8f'})

p17=Path('/home/agent/root_eight17_simp_repair_source/packet/draft')
after17='''private theorem grand_ninth_from_nine (x z b : Nat)
    (hx : x = 6 ∨ x = 15) (hz : z ≤ 18) (hb : b ≤ 1)
    (he : 9 = (z + (x + 1) / 10) % 10 + (x + (z + b) / 10) % 10) :
    z = 3 ∨ z = 12 := by
  have hcarry : (z + b) / 10 = 0 ∨ (z + b) / 10 = 1 := by omega
  rcases hx with rfl | rfl
  · change 9 = z % 10 + (6 + (z + b) / 10) % 10 at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega
  · change 9 = (z + 1) % 10 + (15 + (z + b) / 10) % 10 at he
    rcases hcarry with hcarry | hcarry
    all_goals rw [hcarry] at he
    all_goals omega

'''
s=(p17/'OuterElevenTenEightFourNineSeventeen.lean.txt').read_text();start=s.index('private theorem grand_ninth_from_nine');m=re.search(r'(?m)^private theorem (\w+)',s[start+len('private theorem grand_ninth_from_nine'):]);assert m;next17=m.group(1)
make('eight17',p17/'OuterElevenTenEightFourNineSeventeen.lean.txt',p17/'ImportedAudit.lean.txt','grand_ninth_from_nine',next17,after17,'1cbe783b07c1f6a3d104896aa257cb76fa8c797d2ff1a70140535d7e8ccc5eee',{'pending_source':'a0e55c4d0d3a4702abfe59e67b542e9ccc3d1dfc','pending_source_review':'68f516d8fad37c41f60541f28af0666409071bdd','bypassed_disabled_controls':'15636ea579a6ebc97d65eb3c93e455f9346140e3','native_attempts_of_pending_source':0,'reason':'The same normalized nested-carry formula failed in actual Eight18 repair1. Make the carry split explicit before the first native attempt of this pending17 source.'})
