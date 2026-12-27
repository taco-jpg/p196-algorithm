"use strict";
function authorCheck(input){
const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.build_input.parser_code+";return {decl,prop,compact,trimComments,topAt,afterArrows,spine};")();
const C=P.compact,checks=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
const same=(a,b)=>C(a)===C(b),deps=input.build_input.dependencies;
for(const [n,d]of Object.entries(deps)){const p=pin(d.raw);for(const k of ["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);}
const rebuilt=new Function("input",input.builder)(input.build_input);
for(const [n,d]of Object.entries(input.outputs)){const p=pin(d.raw);for(const k of ["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);check(n+"_reproduced",rebuilt[n]===d.raw,"Whole output exact.");}
const S=input.outputs.source.raw,A=input.outputs.audit.raw,ep=input.build_input.endpoint,fq=input.build_input.module+"."+ep;
const cur=P.decl(S,"theorem "+ep),audit=P.decl(A,"example"),old=P.decl(deps.shape_source.raw,"theorem actual196_older_third_centered_f_shape");
const con=P.decl(deps.consumer_source.raw,"theorem actual_centered_first_hit_impossible");
check("domain24_literal",cur.names.length===24&&cur.domain===old.domain,cur.names);
check("audit_domain",same(cur.domain,audit.domain),"All24 arguments.");
check("audit_result",same(cur.result,audit.result),"Complete expanded result.");
check("audit_call",same(audit.body,"by exact "+fq+" "+cur.names.join(" ")),audit.body);
check("consumer17",con.names.length===17&&C(con.result)==="False",con.names);
check("current_consumer",deps.consumer_source.pin.git_blob==="e32813bd5c57f6135566199f23527dee68cf25a5","Corrected namespace source.");
const add=input.build_input.fragments.conclusion_addition;
check("whole_inverse",cur.result.split(add).length===2&&cur.result.replace(add,"")===old.result,"One new conjunct; complete old result recovered.");
const gs=["r=6","columnSum d L 5=14","wordPrefix (columnSum c C)5=[4,14,2,16,8]"];
const oa=P.afterArrows(P.prop(old.result),gs),na=P.afterArrows(P.prop(cur.result),gs);
check("same_rows",oa.kind==="exists"&&na.kind==="exists"&&same(oa.binders,na.binders),na.binders);
const of=P.spine(oa.body),nf=P.spine(na.body);check("outer_count",of.length===12&&nf.length===12,"12 fields.");
for(let i=0;i<11;i++)check("outer_"+i,of[i].raw===nf[i].raw,nf[i].raw);
const ins=["columnSum m N 1=11","wordPrefix (columnSum w Q)6=[1,6,8,5,6,14]","columnSum f U 5=6"];
const oc=P.afterArrows(of[11],ins),nc=P.afterArrows(nf[11],ins);
check("same_stop",oc.kind==="exists"&&nc.kind==="exists"&&oc.binders==="cut"&&nc.binders==="cut","SAME cut.");
const ox=P.spine(oc.body),nx=P.spine(nc.body);check("stop_count",ox.length===6&&nx.length===7,"All six old fields plus one.");
for(let i=0;i<6;i++)check("stop_"+i,ox[i].raw===nx[i].raw,nx[i].raw);
check("exact_new_condition",same(nx[6].raw,"110≤t+6 → ∀ (terminal s : Nat → Nat) (Z : Nat), FullProfiledRun (t+6) Z 3 terminal s → 2*cut<N"),nx[6].raw);
const cf=P.spine(P.afterArrows(ox[5],["N=2*cut"]));
check("all_center_fields",cf.length===13,cf.map(x=>x.raw));

const body=C(cur.body),terms=[
["parent24","ActualElevenOlderThirdCenteredShape.actual196_older_third_centered_f_shape t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
["rows_return","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"],
["same_guards","intro hM11 hGroup hF6"],
["same_stop_extract","obtain ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply⟩ := hExtra hM11 hGroup hF6"],
["same_stop_return","refine ⟨cut,hCut7,hCutRight,hKNotNine,hKNine,hMid,hCenterSupply,?_⟩"],
["conditional_intro","intro hLate terminal s Z hRun"],
["strict_split","by_cases hStrict : 2*cut<N"],
["strict_return","· exact hStrict"],
["equality","have hAtCenter : N=2*cut := by omega"],
["center_supply","hCenterSupply hAtCenter"],
["f4_right","exact Or.inr (by simpa only [hUCenter] using hF4)"],
["f5_left","exact Or.inl (by simpa only [hUCenter] using hF5)"],
["consumer17","CenteredFirstHitExclusion.actual_centered_first_hit_impossible t cut Z f terminal s hLate hfCenter hRun h0 h1 h2 h3 h4 h5 hNineCenter hCenterValue"]];
for(const[n,v]of terms)check("proof_"+n,body.includes(C(v)),v);
for(const n of ["hF0","hF1","hF2","hF3","hNine","hCenter"])check("width_"+n,body.includes(C("simpa only [hUCenter] using "+n)),n);
check("new_conditions_not_domain",!["hLate","terminal","s","Z","hRun"].some(n=>cur.names.includes(n)),"Conclusion-side only.");
for(const[n,raw]of[["source",S],["audit",A]]){
 const z=P.trimComments(raw);check(n+"_balanced",P.topAt(z,"\u0000")===-1,"Complete delimiters.");
 check(n+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(z),"No holes.");
 check(n+"_no_axioms",!/(^|\n)\s*(?:axiom|opaque|unsafe|partial)\b/.test(z),"No extra axiom.");
 check(n+"_scope",raw.includes("open Direct196Nongrowth.FullProfiledFrontier"),"Selected-frame namespace explicit.");
 check(n+"_axioms",raw.includes("#print axioms "+(n==="source"?ep:fq)),"Exact declaration audited.");
}
check("one_public",(S.match(/^theorem /gm)||[]).length===1,"One endpoint.");
check("one_example",(A.match(/^example\b/gm)||[]).length===1,"One full24 audit.");
check("imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ActualElevenOlderThirdCenteredShape","import P196.Direct196Nongrowth.CenteredFirstHitExclusion"]),"Exact two suppliers.");
const meta=JSON.parse(input.outputs.endpoints.raw),inv=JSON.parse(input.outputs.inverse.raw);
check("metadata",meta.endpoints[0].arguments===24&&same(meta.endpoints[0].complete_header,cur.header),"Literal whole header.");
check("inverse_record",inv.old_result===old.result&&inv.new_result===cur.result,"Whole old and new results.");
const findings=input.findings;
return {schema:"p196.actual-third-strict-midpoint-author-report.v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY",source:input.outputs.source.pin,audit:input.outputs.audit.pin,arguments:24,checks_count:checks.length,checks,findings_count:findings.length,findings,output_pins:Object.fromEntries(Object.entries(input.outputs).map(([k,d])=>[k,d.pin])),dependency_pins:Object.fromEntries(Object.entries(deps).map(([k,d])=>[k,d.pin])),later_peer_binding:input.later_peer_binding,scope:input.build_input.scope,native_runs:0,independent_peer_claim:false};
}
