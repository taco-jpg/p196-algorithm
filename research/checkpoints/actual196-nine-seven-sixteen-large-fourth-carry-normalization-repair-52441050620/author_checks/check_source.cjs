"use strict";
const {H}=require("./hash_runtime.cjs");
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function raw(s,ep){const mark="theorem "+ep.split(".").pop(),at=s.indexOf(mark);if(at<0)throw Error("missing theorem "+ep);return s.slice(at+mark.length,s.indexOf(":=",at+mark.length));}
function declarations(s){const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;const text=s.slice(m.index,end),cut=text.indexOf(":=");return{name:m[1],text,header:text.slice(0,cut)};});}
function checkSource(I){
 const Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,same(a,b)),A=JSON.parse(I.api),D=JSON.parse(I.delta),P=JSON.parse(I.result),G=JSON.parse(I.genuine);
 const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 c("before-source-pin",pin(I.before,A.source));c("after-source-pin",pin(I.after,D.after));c("original-audit-pin",pin(I.audit,A.audit));eq("exact-byte-delta",H(I.after).bytes-H(I.before).bytes,71);
 eq("one-insertion-frame",D.frames.length,1);const f=D.frames[0];eq("empty-removed-text",f.before,"");eq("exact-forward",I.before.slice(0,f.at)+f.after+I.before.slice(f.at),I.after);eq("exact-inverse",I.after.slice(0,f.at)+I.after.slice(f.at+f.after.length),I.before);
 eq("two-definitional-normalizations",f.after,"  change carry p 4 = 0 at hl4\n  change carry p (L-4) = (17+w)%2 at hh4\n");
 const b=declarations(I.before),a=declarations(I.after);eq("declaration-count",a.length,30);eq("declaration-order",a.map(x=>x.name),b.map(x=>x.name));
 let changed=0;for(let i=0;i<a.length;i++){eq("literal-header/"+a[i].name,a[i].header,b[i].header);if(a[i].text!==b[i].text){changed++;eq("only-measured-private-body",a[i].name,"two_six_eighteen_profile");}else c("literal-body/"+a[i].name,true);}
 eq("one-private-body-changed",changed,1);
 const beforePublic=b.filter(x=>x.text.startsWith("theorem ")),afterPublic=a.filter(x=>x.text.startsWith("theorem "));eq("two-public-declarations",afterPublic.length,2);for(let i=0;i<2;i++)eq("whole-public-proof/"+afterPublic[i].name,afterPublic[i].text,beforePublic[i].text);
 const examples=[...I.audit.matchAll(/^example\b/gm)];eq("two-expanded-audits",examples.length,2);
 for(let i=0;i<A.endpoints.length;i++){const e=A.endpoints[i],r=raw(I.after,e),ar=I.audit.slice(examples[i].index+7,I.audit.indexOf(":=",examples[i].index));eq("literal-public-type/"+e,r,raw(I.before,e));eq("raw-public-map/"+e,r,A.raw_public_types[e]);eq("raw-imported-map/"+e,ar,A.raw_expanded_types[e]);eq("byte-literal-source-audit/"+e,r,ar);eq("trimmed-public/"+e,r.trim(),A.full_public_types[e]);eq("trimmed-imported/"+e,ar.trim(),A.full_expanded_types[e]);eq("explicit-callers/"+e,A.explicit_argument_counts[e],11);eq("caller-order/"+e,A.argument_order[e],["k","W","d","w","hcanon","hW","hw","h0","h1","h2","h3"]);eq("historical-genuine-raw/"+e,G.raw_public_types[e],r);}
 const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);eq("source-prints",prints(I.after),A.endpoints);eq("audit-prints",prints(I.audit),A.endpoints);eq("literal-imports",I.after.match(/^import .+$/gm),I.before.match(/^import .+$/gm));eq("numeric-imported-count",A.explicit_imported_types,2);
 c("no-added-proof-gap",! /\b(?:sorry|admit|native_decide)\b/.test(I.after));eq("source-bytes",H(I.after).bytes,30560);eq("audit-bytes",H(I.audit).bytes,6004);
 const body=a.find(x=>x.name==="two_six_eighteen_profile").text,old=b.find(x=>x.name==="two_six_eighteen_profile").text;eq("private-body-inverse",body.replace(f.after,""),old);c("existing-index-conclusion",body.includes("have hh4' : carry p (L-4) = 1-w"));c("width-eight-tail-literal",body.includes("have hidx : L-4 = 4 := by omega\n    rw [hidx] at hh4'\n    omega"));
 eq("measured-source-core",P.source_core,"3522995eb1e6e83402eb7e692ba7d050cfd4e673");eq("measured-identity",[P.identity.run_id,P.identity.job_id,P.identity.run_attempt],[52441050620,162223920662,1]);eq("measured-parser-checks",[P.checks_passed,P.checks_failed],[408,0]);eq("measured-accepted-prefix",[P.accepted_module_count,P.accepted_endpoint_count],[3,5]);eq("measured-failed-module",P.partition.failed,[A.module]);eq("measured-failed-stage",P.failed_stages,["04-compile"]);eq("measured-unattempted-count",P.partition.unattempted.length,2);eq("failed-module-not-accepted",P.verified_accepted_modules.includes(A.module),false);
 for(const line of [409,411,418])c("saved-diagnostic-line/"+line,I.diagnostic.includes(".lean:"+line+":"));
 c("saved-Omega-diagnostic",I.diagnostic.includes("omega could not prove the goal"));c("sorryAx-diagnostic-qualified",P.acceptance_assurance.includes("Failure-stage sorryAx is diagnostic only"));eq("failed-axiom-diagnostic-unaccepted",P.failed_stage_axiom_diagnostics[0].accepted,false);
 const F=JSON.parse(I.failure);c("result-pin",pin(I.result,F.result_origin));c("diagnostic-pin",pin(I.diagnostic,F.diagnostic_origin));eq("failure-diagnostic-full",F.diagnostic_text,I.diagnostic);eq("failure-partition",F.partition,P.partition);
 return Q;
}
module.exports={checkSource,raw,declarations};
