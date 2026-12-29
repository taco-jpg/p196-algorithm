"use strict";
return function reproduceCurrentInitialIntake(SOURCE,predecessor_utf8,H){
 const checks=[],need=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const enc=v=>JSON.stringify(v,null,2)+"\n";
 need(same(H.pin(predecessor_utf8),SOURCE.predecessor_SOURCE),"complete selected predecessor SOURCE");
 const old=JSON.parse(predecessor_utf8),before={};
 for(const r of old.records){need(same(H.pin(r.complete_utf8),r.identity),"whole predecessor "+r.path);before[r.path]={identity:r.identity,text:r.complete_utf8};}
 const records={};for(const r of SOURCE.records){need(same(H.pin(r.complete_utf8),r.identity),"whole current "+r.path);records[r.path]={identity:r.identity,text:r.complete_utf8};}
 const spec=JSON.parse(records["author/exact-source-changes.json"].text);
 const e=new Function(records["author/build-executables.js"].text)()(before,spec,H);
 const m=new Function(records["author/build-metadata.js"].text)()(before,e.outputs,spec,H);
 const after={...e.outputs,...m.outputs};
 for(const [p,r] of Object.entries(after))need(records[p].text===r.text&&same(records[p].identity,r.identity),"complete literal generated afterimage "+p);
 need(enc(e.checks)===records["author/executable-build-checks.json"].text,"exact executable builder check reproduction");
 const prior={};for(const p of ["provenance/current-producer-Root-SOURCE.json","provenance/current-producer-independent-SOURCE.json","provenance/current-controller-Root-ACTUAL.json"]){const r=records[p];prior[r.identity.git_blob]=r;}
 const X={before,after,spec,correspondence:JSON.parse(records["correspondence/complete-pairs.json"].text),prior_records:prior,current_producer_actual:JSON.parse(records["provenance/current-controller-Root-ACTUAL.json"].text)};
 const result=new Function(records["author/check-source.js"].text)()(X,H);
 need(enc(result)===records["author/source-checks.json"].text,"exact whole author checker result reproduction");
 return {schema:"p196.current-native-initial-intake.reproduction.v1",status:"PASS_PURE_JS_ONLY",checks,
  executable_builder_conditions:e.checks.length,source_checker_conditions:result.summary.conditions,qualified_JS_models:result.summary.qualified_models,
  generated_afterimages:Object.fromEntries(Object.entries(after).map(([p,r])=>[p,r.identity])),
  actual_Python22:null,actual_terminal_metadata:null,actual_authority:null,actual_controller:null,original_requests:0,ref_mutations:0};
};