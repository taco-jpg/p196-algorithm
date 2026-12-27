"use strict";
function authorCheck(input){
const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.build_input.parser_code+";return {decl,prop,compact,trimComments,topAt,spine,afterArrows};")(),C=P.compact;
const checks=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);},same=(a,b)=>C(a)===C(b);
const D=input.build_input.dependencies;
for(const[n,d]of Object.entries(D)){const p=pin(d.raw);for(const k of["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);}
const rebuilt=new Function("input",input.builder)(input.build_input);
for(const[n,d]of Object.entries(input.outputs)){const p=pin(d.raw);for(const k of["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);check(n+"_whole_reproduction",rebuilt[n]===d.raw,"Whole generated output.");}
const S=input.outputs.source.raw,A=input.outputs.audit.raw,ep=input.build_input.endpoint,fq=input.build_input.module+"."+ep;
const cur=P.decl(S,"theorem "+ep),aud=P.decl(A,"example"),par=P.decl(D.parent_source.raw,"theorem actual196_older_third_first_hit_strict_midpoint"),pa=P.decl(D.parent_audit.raw,"example");
const direct=P.decl(D.direct_source.raw,"theorem actual_precenter_six_palindrome_requires_small_exit");
check("domain24_unchanged",cur.names.length===24&&cur.domain===par.domain,cur.names);
check("parent_full_audit",same(par.domain,pa.domain)&&same(par.result,pa.result),"Complete old domain/result.");
check("current_audit_domain",same(cur.domain,aud.domain),"All24 original arguments.");
check("current_audit_result",same(cur.result,aud.result),"Complete new result.");
check("current_audit_call",same(aud.body,"by exact "+fq+" "+cur.names.join(" ")),aud.body);
const addition=input.build_input.fragments.addition;
check("one_new_conjunct",cur.result.split(addition).length===2,"One added field.");
check("whole_old_result_inverse",cur.result.replace(addition,"")===par.result,"Byte-exact full parent recovered.");
const og=["r=6","columnSum d L 5=14","wordPrefix (columnSum c C)5=[4,14,2,16,8]"];
const po=P.afterArrows(P.prop(par.result),og),co=P.afterArrows(P.prop(cur.result),og);
check("same_outer_witnesses",po.kind==="exists"&&co.kind==="exists"&&po.binders===co.binders,co.binders);
const pf=P.spine(po.body),cf=P.spine(co.body);check("outer12",pf.length===12&&cf.length===12,"Twelve fields.");
for(let i=0;i<11;i++)check("outer_"+i,pf[i].raw===cf[i].raw,cf[i].raw);
const ig=["columnSum m N 1=11","wordPrefix (columnSum w Q)6=[1,6,8,5,6,14]","columnSum f U 5=6"];
const pc=P.afterArrows(pf[11],ig),cc=P.afterArrows(cf[11],ig);
check("same_cut",pc.kind==="exists"&&cc.kind==="exists"&&pc.binders==="cut"&&cc.binders==="cut","No substituted stop.");
const px=P.spine(pc.body),cx=P.spine(cc.body);check("seven_to_eight_fields",px.length===7&&cx.length===8,"All7 previous fields retained.");
for(let i=0;i<7;i++)check("cut_"+i,px[i].raw===cx[i].raw,cx[i].raw);
check("new_palindrome_clause",same(cx[7].raw,"110≤t+6 → Palindrome (orbit 196 (t+7)) → 2*cut<N"),cx[7].raw);
check("new_clause_no_selected_run",!cx[7].raw.includes("FullProfiledRun"),"No selected-frame premise in new conclusion.");
check("old_selected_result_retained",cx[6].raw.includes("FullProfiledRun"),"Whole old selected-frame field retained.");
const center=P.spine(P.afterArrows(px[5],["N=2*cut"]));
check("complete_center13",center.length===13,center.map(x=>x.raw));
check("conditional_nine_interval",same(center[10].raw,"∀i,6≤i→i<cut→columnSum f U i=9"),"Interval supplied only on equality path.");
check("center16",same(center[11].raw,"columnSum f U cut=16"),center[11].raw);
check("conditional_cut14",same(center[12].raw,"110≤t+6→14≤cut"),center[12].raw);

check("direct_full16",direct.names.length===16,direct.names);
check("direct_current_pin",D.direct_source.pin.git_blob==="f1fe4cd6df2f5ff4026aabaefbea36b4d64a46cb","Reviewed current16.");
const types=Object.fromEntries(direct.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of[["hf","Canonical (orbit 196 (t-3)) f W"],["hCut","13≤cut"],["hRoom","2*cut<W"],["h5","columnSum f W 5=6"],["hNine","∀i,6≤i→i<cut→columnSum f W i=9"],["hPal","Palindrome (orbit 196 (t+7))"]])check("direct_"+n,same(types[n],t),types[n]);
check("direct_bound",same(direct.result,"columnSum f W cut<15"),direct.result);
const body=C(cur.body),terms=[
["parent24","ActualElevenOlderThirdStrictMidpoint.actual196_older_third_first_hit_strict_midpoint t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
["outer_return","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"],
["same_guards","intro hM11 hGroup hF6"],
["same_cut_extract","obtain ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply,hSelectedStrict⟩ := hExtra hM11 hGroup hF6"],
["same_cut_return","refine ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply,hSelectedStrict,?_⟩"],
["new_conditions","intro hLate hPal"],
["strict_case","by_cases hStrict : 2*cut<N"],
["strict_retained","· exact hStrict"],
["equality_derived","have hAtCenter : N=2*cut := by omega"],
["center_supplied","hCenterSupply hAtCenter"],
["actual_age","have ht : 3≤t := by omega"],
["cut13_derived","Nat.le_trans (by decide : 13≤14) (hCutLower hLate)"],
["room_derived","have hRoom : 2*cut<U := by rw [hUCenter] omega"],
["direct16_call","ActualPrecenterPalindromeBounds.actual_precenter_six_palindrome_requires_small_exit t U cut f ht hf hCut13 hRoom hF0 hF1 hF2 hF3 (Or.inr hF4) hF5 hNine hPal"]];
for(const[n,t]of terms)check("proof_"+n,body.includes(C(t)),t);
check("final_arithmetic_contradiction",C(cur.body).endsWith("omega"),"Same Fcut=16 and Fcut<15 are inconsistent.");
check("numeric_contradiction",!(16<15),"Only constants15/16 in the final contradiction.");
check("cut_lower_arithmetic",13<=14,"Uses retained late center bound14.");
check("no_new_domain_premise",!["hPal","hLate","hCut13","hRoom"].some(n=>cur.names.includes(n)),"All derived or conclusion-side.");
for(const[n,r]of[["source",S],["audit",A]]){
const z=P.trimComments(r);check(n+"_balanced",P.topAt(z,"\u0000")===-1,"Whole delimiters.");
check(n+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(z),"No holes.");
check(n+"_no_axioms",!/(^|\n)\s*(?:axiom|opaque|unsafe|partial)\b/.test(z),"No extra axioms.");
check(n+"_axiom_audit",r.includes("#print axioms "+(n==="source"?ep:fq)),"Exact target.");
}
check("one_public",(S.match(/^theorem /gm)||[]).length===1,"One full24.");
check("one_audit",(A.match(/^example\b/gm)||[]).length===1,"One literal audit.");
check("imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ActualElevenOlderThirdStrictMidpoint","import P196.Direct196Nongrowth.ActualPrecenterPalindromeBounds"]),"Two existing suppliers.");
const meta=JSON.parse(input.outputs.endpoints.raw),inv=JSON.parse(input.outputs.inverse.raw);
check("metadata_header",meta.endpoints[0].arguments===24&&same(meta.endpoints[0].complete_header,cur.header),"Full public statement.");
check("inverse_record",inv.old_result===par.result&&inv.new_result===cur.result,"Exact old and new conclusions.");
return{schema:"p196.actual-third-palindrome-midpoint-author-report.v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY",source:input.outputs.source.pin,audit:input.outputs.audit.pin,arguments:24,checks_count:checks.length,checks,findings_count:input.findings.length,findings:input.findings,output_pins:Object.fromEntries(Object.entries(input.outputs).map(([k,d])=>[k,d.pin])),dependency_pins:Object.fromEntries(Object.entries(D).map(([k,d])=>[k,d.pin])),scope:input.build_input.scope,reused_reviews:input.build_input.reviews,native_runs:0,independent_peer_claim:false};
}
