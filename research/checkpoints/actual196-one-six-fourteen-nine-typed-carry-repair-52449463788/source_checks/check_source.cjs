"use strict";
function check(I,H){
const r=[],c=(id,p)=>r.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.source,a=I.audit,o=I.old_source,R=I.old_review,F=I.frame;
c("one measured frame",o.split(F.old).length===2&&s===o.replace(F.old,F.new)&&s.replace(F.new,F.old)===o);
c("exact28-byte addition",H(s).bytes===H(o).bytes+28);
c("literal imported audit",a===I.old_audit);
c("same exact imports",eq(s.match(/^import .+$/gm),o.match(/^import .+$/gm)));
c("only typed hypothesis rewrite",F.old==="    simp only [hg,ha0,hb0,hc0]"&&F.new==="    simp only [show carry q (W-1) = 1 from hg,ha0,hb0,hc0]");
const decl=[...s.matchAll(/^theorem (\w+)\b/gm)],old=[...o.matchAll(/^theorem (\w+)\b/gm)],examples=[...a.matchAll(/^example\b/gm)];
c("seven public declarations",decl.length===7&&eq(decl.map(m=>R.module+"."+m[1]),R.endpoints));c("seven expanded examples",examples.length===7);
for(let i=0;i<decl.length;i++){const d=decl[i],e=examples[i],p=old[i],n=R.endpoints[i];const raw=s.slice(d.index+d[0].length,s.indexOf(":=",d.index+d[0].length)),oldraw=o.slice(p.index+p[0].length,o.indexOf(":=",p.index+p[0].length)),audit=a.slice(e.index+e[0].length,a.indexOf(":=",e.index+e[0].length));
c(n+"/same complete raw public type",raw===oldraw&&raw===R.raw_public_types[n]);
c(n+"/same complete expanded type",audit===R.raw_expanded_types[n]&&raw.trim()===audit.trim());
c(n+"/complete trimmed declared API",raw.trim()===R.full_public_types[n]&&audit.trim()===R.full_expanded_types[n]);
c(n+"/caller arity unchanged",R.argument_order[n].length===R.explicit_argument_counts[n]);
}
c("all axiom commands unchanged",eq(s.match(/^#print axioms .+$/gm),o.match(/^#print axioms .+$/gm)));
c("observed failed residual bound",I.diagnostic.includes("OneSixFourteenNineReturnFrontier.lean:680:2: error: unsolved goals")&&I.diagnostic.includes("⊢ [carry q (W - 1), 0, 0, 0, t] = [1, 0, 0, 0, t]"));
c("same local abbreviation retained",s.includes("let q := columnSum p (W-1)")||s.includes("let q : Nat → Nat := columnSum p (W-1)"));
c("no added caller premise",s.slice(0,s.indexOf(F.new))===o.slice(0,o.indexOf(F.old)));
c("no forbidden proof term",!/\b(sorry|admit|axiom)\b/.test(s.replace(/--[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
return{schema:"p196-one-six-fourteen-nine-measured-typed-carry-repair-checks-v1",checks_passed:r.filter(x=>x.pass).length,checks_failed:r.filter(x=>!x.pass).length,checks:r,native_acceptance:false,scope:"Exact actual failure repair only. No Lean execution, old theorem replay, original/parser/archive request."};}
module.exports={check};