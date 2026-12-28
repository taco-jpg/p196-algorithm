"use strict";
function checkClockRepair(T,E,H){
 const checks=[],check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail}),eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
 for(const r of E.references){eq("whole-file "+r.id,H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});check("actual Git path "+r.id,r.path_binding.leaf.sha===r.git_blob&&r.path_binding.leaf.size===r.bytes);}
 check("actual source core",E.core_metadata.sha===E.core_commit&&E.core_metadata.tree.sha===E.core_tree);
 const s=T["sources/NineFourteenTenTwelveReturnFrontier.lean.txt"],a=T["sources/ImportedAudit.lean.txt"],old=T.baseline_source,frames=JSON.parse(T["REPAIR_FRAMES.json"]).frames;
 check("six measured frames",frames.length===6);
 let rebuilt=old;
 for(const f of frames){check("unique forward "+f.label,rebuilt.split(f.before).length===2);rebuilt=rebuilt.replace(f.before,f.after);}
 eq("whole forward reconstruction",rebuilt,s);
 for(const f of [...frames].reverse()){check("unique inverse "+f.label,rebuilt.split(f.after).length===2);rebuilt=rebuilt.replace(f.after,f.before);}
 eq("whole inverse restoration",rebuilt,old);
 eq("literal complete imported audit",a,T.baseline_audit);
 const publicTypes=q=>[...q.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[1],raw:q.slice(m.index+m[0].length,q.indexOf(":=",m.index))}));
 const before=publicTypes(old),after=publicTypes(s),examples=[...a.matchAll(/^example\b/gm)].map(m=>a.slice(m.index+m[0].length,a.indexOf(":=",m.index)).trim());
 eq("both complete raw public statements retained",after,before);check("exact2 endpoints",after.length===2);eq("complete imported example types",after.map(x=>x.raw.trim()),examples);
 const baseline=JSON.parse(T.baseline_review);
 for(const q of after){const n=baseline.module+"."+q.name;eq("baseline reviewed raw type "+q.name,q.raw,baseline.raw_public_types[n]);check("one current axiom print "+q.name,s.split("#print axioms "+n).length===2&&a.split("#print axioms "+n).length===2);}
 const cut=old.indexOf("theorem actual196_nine_fourteen_ten_twelve_return_frontier");
 eq("all37 earlier private declarations literal",s.slice(0,cut),old.slice(0,cut));
 check("two new private closed Nat lemmas",s.includes("private theorem frontier_clock_rewrites (k : Nat) :\n    (k-1)-1 = k-2 ∧ (k-2)-1 = k-3 := by\n  omega")&&s.includes("private theorem frontier_clock_bounds (k : Nat) (hk : 0 < k-2) :\n    3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2) := by\n  omega"));
 check("Nat additions and direct equality transport",s.includes("exact hMW ▸ (Nat.le_trans (by decide : 8 ≤ 9) hM9)")&&s.includes("have hb : 8 ≤ M+1 := Nat.add_le_add_right hM7 1")&&s.includes("have hb : 8 ≤ L+1 := Nat.add_le_add_right hL7 1"));
 const large=s.slice(s.indexOf("theorem actual196_nine_fourteen_ten_twelve_return_frontier"));
 check("no broad Omega in repaired public proof",!/\bomega\b/.test(large));
 check("no admitted proofs or new axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
 eq("same sole import",s.match(/^import .+$/gm),old.match(/^import .+$/gm));
 const p=JSON.parse(T["PROVENANCE.json"]);eq("current source identity",p.source,{path:"sources/NineFourteenTenTwelveReturnFrontier.lean.txt",...H(s)});eq("current audit identity",p.audit,{path:"sources/ImportedAudit.lean.txt",...H(a)});
 check("failure remains no accepted modules",E.diagnostic_result.accepted_modules===0&&E.diagnostic_result.checks_failed===0);
 check("source-only status",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_acceptance===false&&E.native_acceptance===false&&p.original196_status==="UNDECIDED");
 return {schema:"p196-clock-repair-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(s),audit:H(a),native_acceptance:false};
}module.exports={checkClockRepair};