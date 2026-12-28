from pathlib import Path
import json,shutil,hashlib
r=Path(__file__).resolve().parent;h=r/'history/attempt1';h.mkdir(parents=True,exist_ok=False)
for n in ['UpperTenRefinements.lean','UpperTenRefinementsAudit.lean','compile.log','LEAN_VERIFICATION.json','verify_three_stages.py','LITERAL_TYPE_EXPANSION.json','PUBLIC_INTERFACES.json','PARENT_CONCLUSION_PRESERVATION.json','ACTUAL_PROOF.lean.txt','prepare_source.py']:
 shutil.copyfile(r/n,h/n)
p=r/'ACTUAL_PROOF.lean.txt';s=p.read_text();ops=[
('      omega\n    · exact ⟨upper.1,upper.2.2.1⟩','      exact False.elim ((by decide : ¬ (10 ≤ 7)) (pTen ▸ bound))\n    · exact ⟨upper.1,upper.2.2.1⟩'),
('U L 30 hU hT hR (by omega) hcU hcT hcR','U L 30 hU hT hR (Nat.lt_of_lt_of_le (by decide : 31 < 35) width.2) hcU hcT hcR'),
('        omega\n    exact ⟨uSmall','        exact False.elim ((by decide : ¬ (10 ≤ 9)) (aNine ▸ aTen))\n    exact ⟨uSmall'),
('      omega\n    · obtain','      exact False.elim ((by decide : ¬ (9 ≤ 1)) (uNine ▸ bound))\n    · obtain'),
('      have aEighteen : A 31 = 18 := by omega\n      have pEight : P 31 = 8 := by omega','      have aEighteen : A 31 = 18 := by\n        rw [uNine] at uRelation\n        exact uRelation.symm\n      have pEight : P 31 = 8 := Nat.add_right_cancel (show P 31 + 10 = 8 + 10 from pRelation.trans aEighteen)')]
for a,b in ops:
 assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b)
p.write_text(s)
(r/'ACTUAL_CONTEXT_REPAIR.json').write_text(json.dumps({'schema':1,'reason':'The first complete compile reached the strict60-second cap with an empty diagnostic log. No declaration hotspot is claimed. Replace only five actual-wrapper arithmetic tactic spans with direct bounded equality/order terms so the large retained parent proposition is not fed to omega.','operations':[{'before':a,'after':b}for a,b in ops],'source_before_sha256':hashlib.sha256((h/'UpperTenRefinements.lean').read_bytes()).hexdigest(),'compile_seconds':60.03201169100066,'failed_attempt':'history/attempt1','public_types_unchanged':True,'native_limits_unchanged':True},indent=2)+'\n')
for n in ['compile.log','LEAN_VERIFICATION.json']:(r/n).unlink()
