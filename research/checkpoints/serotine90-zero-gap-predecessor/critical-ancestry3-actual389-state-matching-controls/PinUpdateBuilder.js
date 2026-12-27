function buildAncestry389StateControlPins(input,U){
"use strict";
const req=(b,m)=>{if(!b)throw Error(m);};
const ident=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const auth=(file,label)=>{req(file&&typeof file.body==="string",label+" body");req(eq(ident(file.body),file.record),label+" byte identity");return file;};
const b=input.baseline,p=input.producer_after,q=input.producer_before;
for(const [name,f] of Object.entries(b))auth(f,"baseline "+name);
for(const [name,f] of Object.entries(p))auth(f,"producer after "+name);
for(const [name,f] of Object.entries(q))auth(f,"producer before "+name);
const required="ROOT_BOUND_FAILED385_PRIMARY_FOR_ANCESTRY3_RETRY";
req(JSON.parse(p.spec.body).state===required,"Corrected literal state");
req(p.host.body.includes('require(spec["state"] == "'+required+'"'),"Host literal require_parent");
req(b.outer_reader.body.includes('spec.state==="'+required+'"'),"Existing outer state predicate");
const mappings={host_source:"host",host_spec:"spec",host_workflow:"workflow",inactive_activation:"inactive"};
const files={},derivations=[];
function begin(name){return {name,body:b[name].body,stages:[]};}
function change(f,body,label,details){
req(body!==f.body,"Empty mutation "+label);
let start=0;while(start<f.body.length&&start<body.length&&f.body[start]===body[start])start++;
let end=0;while(end<f.body.length-start&&end<body.length-start&&f.body[f.body.length-1-end]===body[body.length-1-end])end++;
const removed=f.body.slice(start,f.body.length-end),inserted=body.slice(start,body.length-end);
const before=ident(f.body),after=ident(body);
req(f.body.slice(0,start)+inserted+f.body.slice(start+removed.length)===body,"Forward mutation");
f.stages.push({label,coordinate_units:"UTF16_CODE_UNITS",start,removed,inserted,before,after,...details});f.body=body;
}
function literal(f,oldText,newText,label){
let ps=[],i=-1;while((i=f.body.indexOf(oldText,i+1))!==-1)ps.push(i);
req(ps.length===1,label+" exactly one literal occurrence");const at=ps[0];
change(f,f.body.slice(0,at)+newText+f.body.slice(at+oldText.length),label,{kind:"EXACT_LITERAL",old_literal:oldText,new_literal:newText});
}
function jsonSet(f,path,value,label){
const o=JSON.parse(f.body);req(JSON.stringify(o,null,2)+"\n"===f.body,"Existing JSON serialization "+f.name);
let t=o;for(let i=0;i<path.length-1;i++){req(t&&Object.prototype.hasOwnProperty.call(t,path[i]),label+" path");t=t[path[i]];}
const key=path[path.length-1];req(Object.prototype.hasOwnProperty.call(t,key),label+" leaf");
const oldValue=t[key];t[key]=value;
change(f,JSON.stringify(o,null,2)+"\n",label,{kind:"JSON_PATH",path,old_value_record:ident(JSON.stringify(oldValue)),new_value_record:ident(JSON.stringify(value))});
}
function finish(f){const result={body:f.body,record:ident(f.body)};files[f.name]=result;derivations.push({role:f.name,before:b[f.name],after:result,stages:f.stages});return result;}
let f=begin("native_reader");
for(const role of ["spec","host"])literal(f,JSON.stringify(q[role].record),JSON.stringify(p[role].record),"Native exact "+role+" identity");
const nr=finish(f);
f=begin("native_template");
jsonSet(f,["fixed_recovery385_host_spec"],p.spec,"Native fixed current host spec");
jsonSet(f,["source_verifier"],nr.record,"Native template selected verifier");
const nt=finish(f);
f=begin("native_contract");
for(const [path,value] of [[["verifier"],nr.record],[["input_template"],nt.record],[["recovery_outer_producer"],p.host.record],[["recovery_host_spec"],p.spec.record]])jsonSet(f,path,value,"Native contract "+path.join("."));
const nc=finish(f);
f=begin("native_recipe");
for(const [path,value] of [[["input_template"],nt.record],[["verifier"],nr.record],[["fixed_outer_custody",0],p.spec.record]])jsonSet(f,path,value,"Native recipe "+path.join("."));
finish(f);
f=begin("outer_reader");
for(const role of ["host","spec","workflow","inactive"])literal(f,JSON.stringify(q[role].record),JSON.stringify(p[role].record),"Outer exact "+role+" identity");
literal(f,b.native_reader.record.computed_git_blob,nr.record.computed_git_blob,"Outer selected native reader identity");
const or=finish(f);
f=begin("outer_template");
for(const [role,name] of Object.entries(mappings)){
jsonSet(f,["fixed",role],p[name],"Outer fixed "+role);
jsonSet(f,[role],p[name],"Outer alias "+role);
}
jsonSet(f,["source_verifier"],or.record,"Outer template selected reader");
const ot=finish(f);
f=begin("outer_contract");
for(const [path,value] of [[["reader"],or.record],[["template"],ot.record],[["source_host"],{host:p.host.record,spec:p.spec.record,workflow:p.workflow.record,inactive:p.inactive.record}],[["native_reader"],nr.record],[["native_template"],nt.record]])jsonSet(f,path,value,"Outer contract "+path.join("."));
finish(f);
f=begin("outer_recipe");
for(const role of ["host","spec","workflow","inactive"])literal(f,q[role].record.computed_git_blob,p[role].record.computed_git_blob,"Outer recipe "+role+" pin");
for(const role of ["outer_template","outer_reader","native_template","native_reader"])literal(f,b[role].record.computed_git_blob,files[role].record.computed_git_blob,"Outer recipe "+role+" pin");
finish(f);
req(Object.keys(files).length===8,"Eight changed source files");
return {schema:"p196-ancestry3-actual389-control-pin-construction-v1",status:"SOURCE_ONLY_PIN_UPDATES_NO_ACTUAL_INVOCATION",files,inverse:{schema:"p196-ancestry3-actual389-control-pin-full-inverse-v1",coordinate_units:"UTF16_CODE_UNITS",pairs:derivations.length,stages:derivations.reduce((n,d)=>n+d.stages.length,0),positions:derivations.reduce((n,d)=>n+d.stages.length,0),derivations},semantics:{reader_algorithms_unchanged:true,required_parent_state:required,current_native_prior:{attempts:2,wall_seconds:171,cpu_seconds:144},native_originals:67,separate_originals:2,copy_fields:43,current_actual_reader_invocations:0,fixture_invocations:0,native_invocations:0,decoder_invocations:0,provider_original_requests:0,ref_mutations:0}};
}
