"use strict";
const U=require("./review_utils.cjs");
function checkReceived(I){
 const Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b));
 const D=JSON.parse(I.received.descriptor),A=JSON.parse(I.received.admission_final_alias),C=JSON.parse(I.received.received_case);
 for(const [key,o]of Object.entries(D.carrier.members)){
   if(key.endsWith("/object"))continue;
   c("ordinary-member-pin/"+key,U.pin(I.received[key],o));
 }
 for(const p of C.providers){
   const accepted=JSON.parse(I.received[p.module+"/accepted_record"]);
   eq("accepted-record/"+p.module,accepted,p.accepted_record);
   for(let n=0;n<3;n++){
    const kind=["compile","replay","audit"][n],r=JSON.parse(I.received[p.module+"/"+kind+"_receipt"]);
    eq("complete-receipt/"+p.module+"/"+kind,r,p.saved_stage_records[n]);
    eq("receipt-stage/"+p.module+"/"+kind,[r.module,r.kind,r.status,r.returncode,r.failure,r.timed_out,r.interrupted],[p.module,kind,"PASS",0,null,false,false]);
    eq("receipt-object/"+p.module+"/"+kind,r.object_hashes_after[p.module],{bytes:p.object.bytes,sha256:p.object.sha256});
   }
   eq("received-source-pin/"+p.module,U.H(I.received[p.module+"/source"]).sha256,p.source.sha256);
   eq("received-audit-pin/"+p.module,U.H(I.received[p.module+"/audit"]).sha256,p.audit.sha256);
   const base=JSON.parse(I.files["PROVIDER_UNION139.json"]).providers;
   for(const [name,pin]of Object.entries(p.direct_dependency_pins)){
    const row=base.find(x=>x.module===name);eq("direct-source-object-pair/"+p.module+"/"+name,pin,{source:{bytes:row.source.bytes,sha256:row.source.sha256},object:{bytes:row.object.bytes,sha256:row.object.sha256}});
   }
 }
 const deps=JSON.parse(I.received.dependency_context).dependencies;
 eq("received-context-map",Object.fromEntries(Object.entries(deps).map(([m,p])=>[m,p.object])),C.expected_old_objects);
 eq("received-context-source-object-pairs",Object.fromEntries(Object.entries(deps).map(([m,p])=>[m,{source:p.source,object:p.object}])),Object.fromEntries(JSON.parse(I.files["PROVIDER_UNION139.json"]).providers.map(p=>[p.module,{source:{bytes:p.source.bytes,sha256:p.source.sha256},object:{bytes:p.object.bytes,sha256:p.object.sha256}}])));
 eq("accepted-pair-attribution",[A.checks_passed,A.checks_failed],[237,0]);
 return Q;
}
module.exports={checkReceived};
