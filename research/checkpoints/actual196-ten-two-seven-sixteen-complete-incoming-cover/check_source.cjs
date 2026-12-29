"use strict";
function checkTenTwoIncomingCover(input,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=input.source,a=input.audit,inv=input.inventory;
 ck("two exact accepted imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.FiveSmallIncoming"]));
 ck("audit exact new module import",a.startsWith("import "+inv.module+"\n"));
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/.test(s)));
 ck("strict elaboration source and audit",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)];
 ck("complete20 declarations",ds.length===20);
 ck("complete2 public endpoints",ds.filter(d=>d[0].startsWith("theorem ")).length===2);
 ck("exact17 inherited bodies",input.inherited.length===17);
 for(const h of input.inherited) {const literal=input.donor.slice(h.start,h.end);ck("literal inherited declaration "+h.name,s.includes(literal)&&["bytes","sha256","git_blob"].every(k=>H(literal)[k]===h[k]));}
 ck("generic four Nat arguments preserved",["ng_zero_zero (p 0) 10 _ _ c0","ng_zero_zero (p 1) 2 _ _ c1","ng_zero_zero (p 0) 5 _ _ c0"].every(x=>s.includes(x)));
 const examples=[...a.matchAll(/^example\b/gm)],raw={};ck("two expanded examples",examples.length===2);
 inv.endpoints.forEach((e,i)=>{
   const n=e.slice(e.lastIndexOf(".")+1),p=s.indexOf("theorem "+n)+"theorem ".length+n.length,q=s.indexOf(":= by",p),t=s.slice(p,q);raw[e]=t;
   const p2=examples[i].index+examples[i][0].length,q2=a.indexOf(":=",p2),t2=a.slice(p2,q2);
   ck("exact raw imported type "+n,t===t2);
   for(const [k,w]of[["raw_public_types",t],["raw_expanded_types",t2],["full_public_types",t.trim()],["full_expanded_types",t2.trim()]])ck(k+" "+n,inv[k][e]===w);
   ck("explicit ordered callers "+n,a.includes("exact "+e+" "+inv.argument_order[e].join(" "))&&inv.explicit_argument_counts[e]===inv.argument_order[e].length);
   ck("source and audit axiom commands "+n,s.includes("#print axioms "+e)&&a.includes("#print axioms "+e));
 });
 const first=raw[inv.endpoints[0]],second=raw[inv.endpoints[1]];
 ck("old guarded raw type fully preserved",second===input.old_raw_type);
 ck("new main has no guard hypothesis",!first.includes("hbranch")&&inv.explicit_argument_counts[inv.endpoints[0]]===10);
 ck("guarded corollary keeps eleven callers",inv.explicit_argument_counts[inv.endpoints[1]]===11);
 ck("actual common predecessor clock",first.includes("Canonical (orbit 196 (k-1)) p L"));
 ck("actual second NG predecessor clock",first.includes("Canonical (orbit 196 ((k-1)-1)) q L"));
 ck("complete current and NG joins",first.includes("nextColumns (columnSum p L) L i = columnSum d W i")&&first.includes("nextColumns (columnSum q L) L i = columnSum p L i"));
 ck("both width modes retained",first.includes("carry (columnSum p L) L = 0 ∧ L = W")&&first.includes("carry (columnSum p L) L = 1 ∧ b = 0"));
 ck("two NG prefixes retained",first.includes("[5,1,3+5*b]")&&first.includes("[2,10,11+2*b]"));
 ck("full growth prefix",first.includes("[9,12,13]"));
 ck("all correlated carry values retained",["[0,0,0,0]","[0,0,0,1-b]","[0,0,1,1]","[0,1,1,b]","[1,1,1,v]"].every(x=>first.includes(x)));
 ck("growth current fourth and width6 equality",first.includes("3 ≤ columnSum d W 3")&&first.includes("(L = 6 → v = 1 ∧ columnSum d W 3 = 8)"));
 ck("growth exact width and clock",first.includes("6 ≤ L ∧ 6 ≤ k")&&first.includes("L+1 = W ∧ L = W-1 ∧ L < W"));
 ck("new second high carry forced",s.includes("have hu1 : u = 1 := by omega")&&s.includes("have hh2 : carry p (L-2) = 1 := hu1"));
 ck("new third prefix forced",s.includes("have hb0 : b = 0 := by omega")&&s.includes("have hp2 : p 2 = 13 := by omega"));
 ck("width4 reflection and width5 even center explicit",s.includes("change p 1 = p 2 at hs")&&s.includes("ha.2.2.2.2 2 (by decide) (by decide)"));
 ck("width6 shared carry explicit",s.includes("simpa only [v,h6,Nat.reduceSub] using hl3"));
 ck("fourth output joined to supplied row",s.includes("rw [← hpjoin 3 (by omega)]"));
 ck("corollary invokes complete cover",s.includes("actual196_ten_two_seven_sixteen_incoming_cover k W d b hcanon hW hb h0 h1 h2"));
 ck("guarded growth contradiction",s.includes("rcases hbranch with hb1 | hsmall <;> omega"));
 ck("accepted FiveSmall cover reused",input.five_source.includes("theorem five_small_incoming_cover")&&s.includes("Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover"));
 return {schema:"p196-ten-two-complete-cover-author-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Source author checks only. No Lean run, accepted-proof replay, old scalar replay or lookup closure computation."};
}
module.exports={checkTenTwoIncomingCover};
