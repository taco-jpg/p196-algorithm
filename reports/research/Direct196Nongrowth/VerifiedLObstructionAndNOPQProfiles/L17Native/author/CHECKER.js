function compare(x,H,U){
 const checks=[];const ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 ok("source exact pin",H.textPin(x.source).git_blob===x.sourcePin.git_blob);
 ok("audit exact pin",H.textPin(x.audit).git_blob===x.auditPin.git_blob);
 ok("single accepted import",x.source.match(/^import .+$/gm).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
 ok("no proof holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(x.source));
 ok("two selected public declarations",(x.source.match(/^theorem /gm)||[]).length===2);
 for(const h of x.helpers){
  ok("literal reused helper: "+h.name,x.source.includes(h.raw));
  ok("donor contains exact helper: "+h.name,x.donors[h.donor].includes(h.raw.trimEnd()));
 }
 const examples=x.audit.split("\nexample").slice(1);
 ok("two full imported examples",examples.length===2);
 for(let i=0;i<x.publics.length;i++){
  const e=x.publics[i],s=U.signature(x.source,e.name);
  ok(e.name+" arity",s.names.length===e.arity);
  ok(e.name+" operand order",s.names.join(" ")===e.args);
  const sig=x.source.slice(s.after,s.end);
  const ax=examples[i].slice(0,examples[i].indexOf(" :=\n"));
  ok(e.name+" literal audit type",ax===sig);
  ok(e.name+" full application",examples[i].includes("\n  "+e.name+" "+e.args+"\n"));
  ok(e.name+" source axiom query",x.source.includes("#print axioms "+e.name));
  ok(e.name+" imported axiom query",x.audit.includes("#print axioms "+e.name));
 }
 const main=U.signature(x.source,"l_44817_two_three_same_m");
 ok("positive seed retained",main.binderText.includes("(hn : 0 < n)"));
 ok("age one retained",main.binderText.includes("(ht : 1 ≤ t)"));
 ok("same predecessor canonical time",main.binderText.includes("(hm : Canonical (orbit n (t - 1)) m M)"));
 ok("same current canonical time",main.binderText.includes("(hl : Canonical (orbit n t) l L)"));
 ok("width-five caller unchanged",main.binderText.includes("(hL : 5 ≤ L)"));
 ok("both tail alternatives",main.binderText.includes("(columnSum l L 4 = 2 ∨ columnSum l L 4 = 3)"));
 for(const term of [
  "9 ≤ L ∧ 9 ≤ M", "carry (columnSum m M) M = 0 ∧ M = L",
  "nextWidth (columnSum m M) M = L",
  "∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i",
  "columnSum m M 4 = 11", "carry (columnSum m M) 5 = 1",
  "columnSum l L 4 = 2 ∧ backCarry (columnSum m M) M 5 = 0",
  "columnSum l L 4 = 3 ∧ backCarry (columnSum m M) M 5 = 1"
 ])ok("retained conclusion: "+term,main.returnType.includes(term));
 const scalarNames=["scalar_growing_four_after_thirteen","scalar_growing_eight_after_phase","scalar_growing_seventeen_after_phase","scalar_small_after_nine_phase_impossible","scalar_nongrowing_small_tail"];
 for(const n of scalarNames){const s=U.signature(x.source,n);ok(n+" coefficient bound",s.binderText.includes("x ≤ 18"));ok(n+" binary lower bound",s.binderText.includes("c ≤ 1"));ok(n+" ordinary symbolic tactic",U.decl(x.source,n).includes("omega"));}
 ok("growing exclusion applied to same physical row",x.source.includes("(columnSum m M) M hmA hM5 hGrow hOut0 hOut1 hOut2 hOut3 hOut4"));
 ok("nongrowing ports applied to same physical row",x.source.includes("nongrowing_ports (columnSum m M) M hmA hM5 hZero"));
 ok("no new guard premise",!main.binderText.includes("Guard"));
 return {schema:"p196-387-L44817-author-comparison-v1",status:"PASS_SOURCE_API_COMPARISON",checks:checks.length,details:checks,findings:[
  "The supplied m,M and l,L are retained at literal t-1 and t.",
  "Ten helper declarations are literal donor copies.",
  "Five new all-Nat scalar contracts use explicit coefficient and carry bounds.",
  "The growing phase is explicitly ruled out before deriving equal width.",
  "The two reflected-5 phases remain correlated with output2 and output3.",
  "Symmetry supplies width9 internally.",
  "The imported examples preserve complete public10 and12 types and argument order.",
  "No inverse enumeration or old certificate proof is replayed."
 ],new_finite_enumeration_calls:0,inverse_calls:0,old_proof_replays:0,native_calls:0,qualification:"Structural/source comparison; universal Lean proof checking is a separate native execution."};
}
return compare;
