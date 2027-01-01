return function(H,sourceRaw,external){
"use strict";
const S=JSON.parse(sourceRaw),C=[];function need(v,n){C.push({id:n,pass:!!v});if(!v)throw Error(n);}
const eq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const P=S.pair,B=P.complete_before_utf8,A=P.complete_after_utf8,x=P.spans[0];
need(S.schema==="p196.catalog21.accounting-pin.source.v1","schema");
need(P.path==="tools/maintenance_history_accounting.py"&&P.operation==="M","single-path");
need(eq(H.pin(B),P.before)&&eq(H.pin(A),P.after),"whole-identities");
need(P.before.git_blob==="c3830bcb78adc892f0579a94112754f64f857f1d"&&P.after.git_blob==="b9e1773766476faae3b8a11c02050ca33ce9977b","exact-pair");
need(P.spans.length===1&&x.offset===1940&&x.before.length===64&&x.after.length===64,"one-token");
need(B.slice(x.offset,x.offset+64)===x.before,"preimage");
need(B.slice(0,x.offset)+x.after+B.slice(x.offset+64)===A,"whole-forward");
need(A.slice(0,x.offset)+x.before+A.slice(x.offset+64)===B,"whole-inverse");
need(B.split(x.before).length===2&&A.split(x.after).length===2,"unique-token");
need(H.pin(B).bytes===50482&&H.pin(A).bytes===50482,"same-size");
need(Object.keys(S.maintenance_source_pins).length===15,"15-sources");
const all=[];
for(const [path,pin]of Object.entries(S.maintenance_source_pins)){
 const raw=external[path];need(typeof raw==="string","whole:"+path);need(eq(H.pin(raw),pin),"identity:"+path);
 const observed=S.pin_search_tokens.map(t=>({token:t,count:raw.split(t).length-1}));
 const expected=S.direct_dependency_observations.find(x=>x.path===path);
 need(expected&&JSON.stringify(observed)===JSON.stringify(expected.token_occurrences),"scan:"+path);
 all.push({path,identity:pin,token_occurrences:observed});
}
const catalogPin=H.pin(external["tools/research_catalog.py"]);
need(catalogPin.sha256===x.after&&catalogPin.git_blob==="497a3c67661447e0249086468b7595fde5771f9d","catalog-binding");
need(x.before==="32ce94e3e335c396ee5c0edd98c8dd95574969296ff2d9e586f55ea1cb41972b"&&x.before!==catalogPin.sha256,"old-mismatch");
need(external[P.path]===B,"before-body");
need(A.includes('"tools/research_catalog.py":\n        "'+x.after+'"'),"literal-new-pin-location");
need(B.includes('"tools/research_catalog.py":\n        "'+x.before+'"'),"literal-old-pin-location");
for(const token of ['L.ident(raw)["sha256"] == digest','"Reviewed accounting dependency changed: " + name','controls, fields = dependencies(repo)'])need(A.includes(token)&&B.includes(token),"literal-guard:"+token);
for(const row of all){need(row.token_occurrences[0].count===0&&row.token_occurrences[1].count===0,"no-accounting-dependent:"+row.path);need(row.token_occurrences[2].count===(row.path===P.path?1:0),"catalog-pin-owner:"+row.path);}
need(eq(H.pin(S.tests.complete_utf8),S.tests.identity)&&S.tests.identity.git_blob==="f731f23fbf8366cff47f1b8e6144829a31e54181","unchanged-tests");
need(S.tests.complete_utf8.includes("for name in accounting.CONTROL_PINS")&&S.tests.complete_utf8.includes("state = accounting.capture_catalog("),"actual-fixture-call-path");
need(S.base.commit==="9a8641eb29c5819cd74dc89dde0bb21bff67d683"&&S.base.tree==="508f24fca893959cb51979c4f470ed3ee0b956a2","exact-parent");
need(S.actual_successor===null&&S.python_execution===false&&S.ref_writes===0,"source-only");
return {schema:"p196.catalog21.accounting-pin.source-result.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),conditions:C.length,checks:C,operation:{path:P.path,before:P.before,after:P.after,span:x},dependency_domain:all,scope:"One exact digest replacement. No other selected maintenance source embeds the old accounting digest or blob. Root must update plan/config source pins, physical extension, target and CI authentication. Existing real Python suites remain required and unexecuted here.",actual_successor:null,python_execution:false,native_acceptance:false,ref_writes:0};
};