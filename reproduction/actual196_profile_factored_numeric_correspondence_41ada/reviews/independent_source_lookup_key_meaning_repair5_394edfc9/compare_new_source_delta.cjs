"use strict";
// New repair5 text/API metadata comparisons only. No Lean parser or proof process.
const fs=require("fs"),path=require("path"),crypto=require("crypto"),dir=__dirname;
const read=n=>fs.readFileSync(path.join(dir,n)),j=n=>JSON.parse(read(n));
const pin=b=>({bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")});
const write=(n,x)=>fs.writeFileSync(path.join(dir,n),JSON.stringify(x,null,2)+"\n");
if(fs.existsSync(path.join(dir,"comparison_invocation.json")))throw Error("New delta comparison already reserved; no replay");
write("comparison_invocation.json",{invocations:1,status:"RESERVED",source:pin(read("compare_new_source_delta.cjs")),compiler_calls:0,old_validator_replays:0});
const records=[];
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
const eq=(id,actual,expected)=>records.push({id,pass:stable(actual)===stable(expected),actual,expected});
try{
const req=j("inputs/review_request.json"),prep=j("inputs/source_preparation.json"),der=j("inputs/source_derivation.json"),cm=j("inputs/subject_commit.json"),inv=j("inputs/import_inventory.json"),oldApi=j("inputs/accepted_parent_source_API_review.json");
const current=read("inputs/ProfileFactoredNumericCorrespondence.lean.txt").toString("utf8"),old=read("inputs/previous_failure/source.lean.txt").toString("utf8");
const dirs=[...j("inputs/subject_directory_metadata.json").filter(x=>x.type==="file").map(x=>({...x,relative:x.name})),...j("inputs/previous_failure_directory_metadata.json").map(x=>({...x,relative:"previous_failure/"+x.name}))];
eq("subject.files_count",dirs.length,10);
for(const row of dirs){const p=pin(read("inputs/"+row.relative));eq("subject.path_blob."+row.relative,p.git_blob,row.sha);eq("subject.path_size."+row.relative,p.bytes,row.size);}
eq("subject.commit",cm.sha,"394edfc9973684d8f4f7120af590a9fcb8cc383d");eq("subject.tree",cm.tree.sha,"27e4fac4d667767bd6bec25af71a0f8a1f7b2451");eq("subject.parent",cm.parents.map(x=>x.sha),["76fe1350b579cb7e34221d827d46eb30d79b1209"]);
const currentPin=pin(Buffer.from(current)),oldPin=pin(Buffer.from(old));
eq("current.pin",currentPin,{bytes:24193,sha256:"29c6e9728aed2394a9d934021616ae6e721f78288b6cac589f8e06600f89e5eb",git_blob:"1784a455caeda9b9f6c4b801dcd80058d82155b4"});
eq("old.pin",oldPin,{bytes:23590,sha256:"275bc87be69fd091421e3e8476c2e0cbbc1f2c9517814642b47bb8d80fbe219c",git_blob:"fe18fc611ff88fe380ce0b4ef674766e6b4e9e0e"});
eq("request.current_pin",req.source,currentPin);eq("request.failed_pin",req.failed_source,oldPin);eq("preparation.current_pin",prep.source,currentPin);eq("derivation.current_pin",der.current_source,currentPin);eq("derivation.parent_pin",der.parent_source,oldPin);
eq("derivation.two_operations",der.operations.length,2);eq("derivation.kinds",der.operations.map(x=>x.kind),["insert_before","replace_exact"]);
const count=(s,t)=>{if(!t)throw Error("Empty literal is forbidden");return s.split(t).length-1;};
let forward=old;for(let i=0;i<der.operations.length;i++){const op=der.operations[i],needle=op.kind==="insert_before"?op.anchor:op.before;eq("forward.occurrences."+i,count(forward,needle),1);forward=forward.replace(needle,op.kind==="insert_before"?op.text+op.anchor:op.after);}
eq("forward.exact_raw",forward===current,true);eq("forward.pin",pin(Buffer.from(forward)),currentPin);
let inverse=current;for(let i=der.operations.length-1;i>=0;i--){const op=der.operations[i],needle=op.kind==="insert_before"?op.text+op.anchor:op.after;eq("inverse.occurrences."+i,count(inverse,needle),1);inverse=inverse.replace(needle,op.kind==="insert_before"?op.anchor:op.before);}
eq("inverse.exact_raw",inverse===old,true);eq("inverse.pin",pin(Buffer.from(inverse)),oldPin);eq("byte_delta",currentPin.bytes-oldPin.bytes,603);
const marker='factored_decl_progress "04_before_nativeKey"';eq("downstream.marker_occurrences",[count(old,marker),count(current,marker)],[1,1]);eq("downstream.entire_suffix_exact",current.slice(current.indexOf(marker))===old.slice(old.indexOf(marker)),true);
const insertion=der.operations[0];eq("prefix_before_new_private_helper",current.slice(0,current.indexOf(insertion.text)),old.slice(0,old.indexOf(insertion.anchor)));
const meaningStart='factored_decl_progress "02_before_Meaning"',meaningEnd='factored_decl_progress "03_before_lookup_key_meaning"';
eq("Meaning.definition_exact",current.slice(current.indexOf(meaningStart),current.indexOf(meaningEnd)),old.slice(old.indexOf(meaningStart),old.indexOf(meaningEnd)));
const statements=j("inputs/public_endpoint_statements.json");eq("statements.count",Object.keys(statements).length,4);
for(const[name,statement]of Object.entries(statements)){const extract=s=>{const start=s.indexOf("theorem "+name+" ");return s.slice(start,s.indexOf(":= by",start));};eq("endpoint.old_exact."+name,extract(old),statement);eq("endpoint.new_exact."+name,extract(current),statement);}
eq("endpoints.ordered",req.ordered_endpoints,prep.ordered_endpoints);eq("endpoints.parent_exact",req.ordered_endpoints,oldApi.qualified_endpoints);
eq("imports.two_exact",current.split("\n").filter(x=>x.startsWith("import ")),old.split("\n").filter(x=>x.startsWith("import ")));
eq("inventory.entire_raw_identity",pin(read("inputs/import_inventory.json")),{bytes:74740,sha256:"230adb0ab1ea5426da88f7cd1c0b7afe7741bb31a12a80a216fd6e765586c268",git_blob:"c0b80bc5f383bd67831173b46cbd42ec4bc99107"});
eq("inventory.accepted_counts",[inv.modules.length,inv.accepted_dependency_modules,inv.prospective_total_module_closure],[87,87,88]);eq("inventory.unique_modules",new Set(inv.modules.map(x=>x.module)).size,87);
eq("inventory.historical_source_header_retained",[inv.source_sha256,inv.source_bytes],[oldPin.sha256,oldPin.bytes]);eq("inventory.historical_role_explicit",prep.import_inventory.role,"CURRENT_REPAIR4_SOURCE_PREPARATION");
eq("preparation.unchanged_limits",prep.compile_limits,{seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,fatal_warnings:true});
for(const line of ["set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])eq("source.option."+line,[count(current,line),count(old,line)],[1,1]);
const markers=s=>[...s.matchAll(/^factored_decl_progress "([^"]+)"$/gm)].map(x=>x[1]);eq("markers.ordered_exact",markers(current),markers(old));eq("markers.count",markers(current).length,24);
const helper=insertion.text;eq("new_helper.private",helper.includes("private theorem lookupKey_route_alias {N : Nat}"),true);
eq("new_helper.unfold_then_generalize",helper.includes("  unfold lookupKey\n  generalize IncomingProfile.Quotient.Table.targetApplications (target, letter) = entries\n  cases entries with"),true);
eq("new_helper.list_tail_pair_cases",helper.includes("  | nil => rfl\n  | cons entry rest =>\n      cases rest with\n      | nil =>\n          cases entry with\n          | mk sources out => rfl\n      | cons next rest => rfl"),true);
eq("route.new_rewrite_only",der.operations[1].after,"      rw [lookupKey_route_alias]\n");eq("new_helper.no_extra_premise",helper.slice(helper.indexOf("private theorem"),helper.indexOf(":= by")),"private theorem lookupKey_route_alias {N : Nat}\n    (target letter : Nat) (a b : Fin N) :\n    lookupKey (Key.route target letter a b) =\n      singleton_pair_alias (Key.route target letter a b)\n        (fun sources out => Key.z sources out a b)\n        (IncomingProfile.Quotient.Table.targetApplications (target, letter)) ");
eq("new_delta.no_admit_axiom_native_decide",/\b(sorry|admit|axiom|native_decide)\b/.test(helper+der.operations[1].after),false);
const api=read("inputs/api/IncomingProfileQuotientTable.lean.txt").toString("utf8"),apiPin=pin(Buffer.from(api)),apiRow=inv.modules.find(x=>x.module==="P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotientTable");
eq("accepted_route_API.identity",apiPin,{bytes:apiRow.source_bytes,sha256:apiRow.source_sha256,git_blob:apiRow.source_git_blob});
const apiStart=api.indexOf("theorem route_singleton_eq"),apiEnd=api.indexOf("\ntheorem rep_retraction",apiStart),apiStatement=api.slice(apiStart,apiEnd);
eq("accepted_route_API.exact_statement_and_body",apiStatement,"theorem route_singleton_eq {N : Nat} (z : List Nat → Nat → Fin N → Fin N → Prop)\n    (target letter out : Nat) (sources : List Nat)\n    (h : targetApplications (target, letter) = [(sources, out)]) (a b : Fin N) :\n    routesFromZ rep z target letter a b ↔ z sources out a b := by\n  rw [← collectedRoute_iff]\n  simp [collectedRoute, h]\n");
eq("route_API.application_unchanged",current.includes("(fun sources out h =>\n          (IncomingProfile.Quotient.Table.route_singleton_eq\n            z target letter out sources h a b).symm)"),true);
const oldHelperStart=old.indexOf("private theorem singleton_pair_alias_meaning"),oldHelperEnd=old.indexOf('factored_decl_progress "00_before_Key"',oldHelperStart),newHelperStart=current.indexOf("private theorem singleton_pair_alias_meaning"),newHelperEnd=current.indexOf('factored_decl_progress "00_before_Key"',newHelperStart);eq("abstract_meaning_helper.unchanged",current.slice(newHelperStart,newHelperEnd),old.slice(oldHelperStart,oldHelperEnd));
const failure=j("inputs/independent_actual_failure_review.json");eq("failure.current_source",failure.source.sha256,oldPin.sha256);eq("failure.actual_tuple",failure.actual,req.actual_failure.actual);eq("failure.error_kind",failure.observed_error.kind,"CHANGE_PATTERN_NOT_DEFINITIONALLY_EQUAL");eq("failure.no_object",failure.actual_object,null);eq("failure.closed",[failure.original_requests,failure.decoder_invocations,failure.archive_requests],[1,1,0]);
eq("preparation.uncompiled",prep.status,"UNCOMPILED_MATERIAL_SOURCE_REPAIR");for(const k of ["compiler_calls","original_calls","decoder_calls"])eq("preparation.zero."+k,prep[k],0);eq("preparation.no_object",prep.actual_object,null);eq("preparation.no_resource_observation",prep.resource_benefit_of_repair5_observed,false);eq("preparation.not_full",prep.full_kernel_acceptance,false);
const failed=records.filter(x=>!x.pass),summary={checks:records.length,passed:records.length-failed.length,failed:failed.length};
write("new_source_comparison_result.json",{schema:"p196-independent-repair5-new-source-comparisons-v1",status:failed.length?"FAIL_CURRENT_SOURCE_COMPARISONS":"PASS_CURRENT_SOURCE_COMPARISONS",summary,records,public_definitions_retained_by_exact_diff_and_spans:true,comparison_scope:"Only new repair5 source delta and current immutable consumer bindings; no old validator replay",compiler_calls:0,proof_calls:0,original_calls:0,decoder_calls:0});
write("api_evidence.json",{schema:"p196-independent-repair5-accepted-route-api-evidence-v1",accepted_source:apiPin,accepted_import_row:apiRow,route_singleton_eq_exact_source:apiStatement,parent_abstract_helper_exact_source:old.slice(oldHelperStart,oldHelperEnd),new_private_helper_exact_source:helper,application_direction:"Symmetric route-to-z iff supplies z-to-route meaning iff for the same target, letter, sources, out, a, b and z",concrete_table_enumeration_performed:false,Lean_source_invocations:0});
write("comparison_invocation.json",{invocations:1,status:"COMPLETED",source:pin(read("compare_new_source_delta.cjs")),result:pin(read("new_source_comparison_result.json")),summary,compiler_calls:0,proof_calls:0,original_calls:0,decoder_calls:0,old_validator_replays:0});console.log(JSON.stringify({summary,failed}));
}catch(e){write("comparison_execution_failure.json",{message:String(e.message),records,automatic_retry:false});throw e;}
