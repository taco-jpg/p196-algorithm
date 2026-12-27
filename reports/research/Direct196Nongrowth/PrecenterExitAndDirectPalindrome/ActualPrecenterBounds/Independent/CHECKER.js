"use strict";
function review(input){
const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.parser_code+";return {decl,compact,trimComments,topAt};")(),C=P.compact;
const checks=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);},same=(a,b)=>C(a)===C(b),B=input.bodies;
for(const[n,d]of Object.entries(B)){const p=pin(d.raw);for(const k of["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);}
const S=B.current_source.raw,O=B.original_source.raw,A=B.audit.raw,leaf=B.precenter_leaf.raw,port=B.actual_port.raw;
const oldSpan="  by_contra hNot\n",newSpan="  apply Classical.byContradiction\n  intro hNot\n";
check("exact_two_repairs",O.split(oldSpan).length===3&&S===O.replaceAll(oldSpan,newSpan),"Two explicit theorem-based introductions.");
check("whole_inverse",S.replaceAll(newSpan,oldSpan)===O,"Whole original source.");
check("audit_unchanged",B.audit.pin.git_blob==="d652188d4095098d8c94218ff38611d1542972b3","Literal full19/19 audit.");
const configs=[
{ep:"actual_precenter_six_exit_lt_fifteen",supplier:"precenter_six_large_exit",fifth:6,bound:15,index:6,value:13},
{ep:"actual_precenter_fifteen_exit_lt_ten",supplier:"precenter_fifteen_high_exit",fifth:15,bound:10,index:8,value:8}];
let afrom=0;
for(const q of configs){
 const d=P.decl(S,"theorem "+q.ep),old=P.decl(O,"theorem "+q.ep),a=P.decl(A,"example",afrom);afrom=a.start+7;
 const pre=q.ep+"_";
 const dom="(t W L cut : Nat) (f d s : Nat → Nat) (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W) (hRun : FullProfiledRun (t+6) L 3 d s) (hCut : 13≤cut) (hRoom : 2*cut<W) (h0 : columnSum f W 0=18) (h1 : columnSum f W 1=16) (h2 : columnSum f W 2=13) (h3 : columnSum f W 3=5) (h4 : columnSum f W 4=8 ∨ columnSum f W 4=17) (h5 : columnSum f W 5="+q.fifth+") (hNine : ∀i,6≤i→i<cut→columnSum f W i=9)";
 check(pre+"full19",d.names.length===19&&same(d.domain,dom),d.names);
 check(pre+"header_unchanged",d.header===old.header,"Literal complete header.");
 check(pre+"bound",same(d.result,"columnSum f W cut<"+q.bound),d.result);
 check(pre+"audit_domain",same(d.domain,a.domain),"All19 binders.");
 check(pre+"audit_result",same(d.result,a.result),"Exact upper bound.");
 const fq="P196.Direct196Nongrowth.ActualPrecenterFirstHitBounds."+q.ep;
 check(pre+"audit_application",same(a.body,"by exact "+fq+" "+d.names.join(" ")),a.body);

 const l=P.decl(leaf,"theorem "+q.supplier);
 const ldom="(f : Nat → Nat) (L cut : Nat) (hf : Admissible L f) (hCut : 13≤cut) (hRoom : 2*cut<L) (h0 : f 0=18) (h1 : f 1=16) (h2 : f 2=13) (h3 : f 3=5) (h4 : f 4=8 ∨ f 4=17) (h5 : f 5="+q.fifth+") (hNine : ∀i,6≤i→i<cut→f i=9) (hExit : "+q.bound+"≤f cut)";
 check(pre+"supplier14",l.names.length===14&&same(l.domain,ldom),l.names);
 check(pre+"supplier_result",same(l.result,"(iterPairs f L 7).1=L+4 ∧ (iterPairs f L 7).2 "+q.index+"="+q.value),l.result);
 const terms=[
 ["contradiction","apply Classical.byContradiction intro hNot"],
 ["order_complement","have hExit : "+q.bound+" ≤ columnSum f W cut := by omega"],
 ["admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf"],
 ["supplier14_call","GroupThreePrecenterFuture."+q.supplier+" (columnSum f W) W cut hAdm hCut hRoom h0 h1 h2 h3 h4 h5 hNine hExit"],
 ["valid_index","have hIndex : "+q.index+" < (iterPairs (columnSum f W) W 7).1 := by rw [hNext.1] omega"],
 ["port11_call","FirstHitSeventhPortExclusion.actual_seventh_iterate_avoids_three t W L "+q.index+" f d s ht hf hRun hIndex"],
 ["coefficient","rw [hNext.2] at hAvoid"],
 ["closure","exact hAvoid (by decide)"]];
 for(const[n,v]of terms)check(pre+n,C(d.body).includes(C(v)),v);
 check(pre+"room_arithmetic",2*13+1+4>q.index,"For every cut≥13 and W>2cut, W+4≥31.");
 check(pre+"residue",q.value%5===3,{index:q.index,coefficient:q.value,residue:q.value%5});
 check(pre+"no_high_domain",!d.names.includes("hExit"),"High exit derived only under contradiction.");
 check(pre+"axiom_audits",S.includes("#print axioms "+q.ep)&&A.includes("#print axioms "+fq),"Both suffixes.");
}
const pd=P.decl(port,"theorem actual_seventh_iterate_avoids_three");
check("port11_exact",pd.names.length===11&&same(pd.result,"(iterPairs (columnSum f W) W 7).2 i %5 ≠3"),pd.header);
check("port_current_binding",B.actual_port.pin.git_blob==="9ef72e5b54abfc45843496c408430081e73ca446","Unchanged independently reviewed port11.");
check("precenter_repaired_binding",B.precenter_leaf.pin.git_blob==="066e8fe4d6baf01518d0b9e0a78f5439351d70e7"&&leaf.startsWith("import P196.Foundations.LychrelDigitSums\n"),"Corrected literal Foundation import.");
check("admissible_api",B.foundation.raw.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by"),"Public Foundation exact signature.");
for(const[n,r]of[["source",S],["audit",A]]){
 const z=P.trimComments(r);
 check(n+"_balanced",P.topAt(z,"\u0000")===-1,"Complete delimiters.");
 check(n+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(z),"No holes.");
 check(n+"_no_axioms",!/(^|\n)\s*(?:axiom|opaque|unsafe|partial)\b/.test(z),"No new axiom.");
 check(n+"_fullprofiled_scope",r.includes("open Direct196Nongrowth.FullProfiledFrontier"),"Explicit scope.");
}
check("unsupported_tactic_removed",!/\bby_contra\b/.test(P.trimComments(S)),"Both exact replacements current.");
check("two_endpoints",(S.match(/^theorem /gm)||[]).length===2,"Exactly19/19.");
check("two_audits",(A.match(/^example\b/gm)||[]).length===2,"Two expanded examples.");
check("literal_imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.FirstHitSeventhPortExclusion","import P196.Direct196Nongrowth.GroupThreePrecenterFuture"]),"Two unchanged dependencies.");
check("options_unchanged",JSON.stringify(S.match(/^set_option .+$/gm))===JSON.stringify(O.match(/^set_option .+$/gm)),"No caller resource change.");
const findings=input.findings;
return {schema:"p196.actual-precenter-first-hit-bounds-independent-review.v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",source:B.current_source.pin,audit:B.audit.pin,endpoint_arguments:[19,19],checks_count:checks.length,checks,findings_count:findings.length,findings,original_blocker:input.original_blocker,reused_reviews:input.reused_reviews,input_pins:Object.fromEntries(Object.entries(B).map(([k,d])=>[k,d.pin])),native_runs:0,author_builder_runs:0,supplier_proof_replays:0,old_census_runs:0};
}
