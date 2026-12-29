
function check238r2Custody(ctx,fingerprint) {
 const {D,J,C,R,oldReadback,oldIndex,sourceIndex,files,earlyFiles,refs}=ctx,checks=[];
 const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const index=J.data,readback=R.data,byPath=new Map(index.members.map(x=>[x.path,x])),readByPath=new Map(readback.index_members.map(x=>[x.path,x])),currentRead=new Map(readback.current_bodies.map(x=>[x.path,x]));
 add("descriptor.index_pin",pinEq(D.data.complete_member_index,J.pin),J.pin);
 add("descriptor.carrier_pin",pinEq(D.data.complete_current_body_carrier,C.pin),C.pin);
 add("descriptor.readback_pin",pinEq(D.data.whole_readback,R.pin),R.pin);
 add("index.unique_safe513",index.member_count===513&&index.members.length===513&&byPath.size===513&&index.members.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")),513);
 add("carrier.current32",C.data.current_body_count===32&&Object.keys(files).length===32,32);
 for(const [path,body]of Object.entries(files)){
  const p=fingerprint(body);add("body."+path,pinEq(p,byPath.get(path))&&pinEq(p,currentRead.get(path)),p);
 }
 add("carrier.early_frozen_exact",Object.entries(earlyFiles).every(([p,t])=>files[p]===t),Object.keys(earlyFiles).length);
 const retained=index.members.filter(x=>x.retained_exact_prior_member);
 const byOriginal=new Map(retained.map(x=>[x.retained_original_path,x]));
 const historical=oldIndex.data.members.map(o=>{const now=byOriginal.get(o.path);return{old_path:o.path,current_path:now?.path,git_blob_sha1:o.git_blob_sha1,pass:pinEq(o,now)&&eq(o.origin,now.origin)};});
 add("history.all437_origins_preserved",retained.length===437&&historical.length===437&&historical.every(x=>x.pass),{count:437,moved:historical.filter(x=>x.old_path!==x.current_path).length});
 const sourceRows=index.members.filter(x=>x.retained_exact_source_member),sourceMap=new Map(sourceRows.map(x=>[x.source_prior_path,x]));
 const sourceBindings=sourceIndex.data.members.map(o=>{const now=sourceMap.get(o.path);return{old_path:o.path,current_path:now?.path,git_blob_sha1:o.git_blob_sha1,pass:pinEq(o,now)&&eq(o.origin,now.origin)};});
 add("history.all22_source_origins_preserved",sourceRows.length===22&&sourceBindings.length===22&&sourceBindings.every(x=>x.pass),22);
 add("readback.all513_pin_origin_bindings",readback.index_members.length===513&&index.members.every(o=>pinEq(o,readByPath.get(o.path))&&eq(o.origin,readByPath.get(o.path).origin)),513);
 add("readback.current_flags_exact32",readback.index_members.every(o=>o.current_standalone_whole_readback===Object.hasOwn(files,o.path)&&o.retained_custody===!Object.hasOwn(files,o.path)),32);
 const priorReadMap=new Map(oldReadback.data.index_members.map(x=>[x.path,x]));
 add("readback.prefreeze_all_identities_exact",readback.index_members.every(o=>pinEq(o,priorReadMap.get(o.path))&&eq(o.origin,priorReadMap.get(o.path).origin)),513);
 add("readback.prefreeze_retained",pinEq(readback.sidecar_selector_correction.prior_whole_readback,oldReadback.pin)&&readback.sidecar_selector_correction.current_candidate_body_changes===0,oldReadback.pin);
 const I=JSON.parse(files["INPUT_BINDINGS.json"]);
 for(const [name,path]of Object.entries(I.pin_paths))add("input."+name,pinEq(I.pins[name],byPath.get(path)),{path,pin:I.pins[name]});
 add("input.complete_pin_domain",eq(Object.keys(I.pins).sort(),Object.keys(I.pin_paths).sort()),Object.keys(I.pins).length);
 const known=[
  ["source/OneEightLow111TwelveMiddleSuccessor.lean.txt","source"],
  ["source/OneEightLow111TwelveMiddleSuccessorAudit.lean.txt","audit"]
 ];
 for(const [path,key]of known)add("reference."+key,files[path]===refs[key].text&&pinEq(byPath.get(path),refs[key].pin),refs[key].pin);
 const canon=JSON.parse(refs.canonical_accounting.text),A=JSON.parse(files["CURRENT_PREPARATION_ACCOUNTING.json"]);
 add("accounting.canonical_pin",pinEq(A.whole_canonical_accounting,refs.canonical_accounting.pin),refs.canonical_accounting.pin);
 add("accounting.canonical_value",canon.all_column50_known_lower_bound_seconds===A.known_lower_bound_seconds&&canon.all_column50_seconds===null&&canon.old70705_status==="INTERRUPTED_UNKNOWN"&&canon.unknown_historical_remainder==="UNQUANTIFIED",A.known_lower_bound_seconds);
 const routing=JSON.parse(files["REVIEWER_ROUTING_DELTA.json"]);
 const preReq=files["history/PRE_REVIEWER_ROUTING/CURRENT_CONTROL_REVIEW.REQUIRED.json"],req=files["CURRENT_CONTROL_REVIEW.REQUIRED.json"];
 const preObj=JSON.parse(preReq),nowObj=JSON.parse(req);const previousReviewer=preObj.designated_independent_reviewer;
 preObj.designated_independent_reviewer="/root/audit_existing";
 add("routing.only_reviewer_field",JSON.stringify(preObj,null,2)+"\n"===req&&previousReviewer==="/root",previousReviewer);
 add("routing.current_preimage_pins",pinEq(fingerprint(preReq),routing.before.required)&&pinEq(fingerprint(req),routing.after.required),true);
 const oldMD=JSON.parse(files["history/PRE_REVIEWER_ROUTING/EXACT_METADATA_DELTA.json"]),newMD=JSON.parse(files["EXACT_METADATA_DELTA.json"]);
 add("routing.unchanged_other_metadata_groups",oldMD.groups.length===newMD.groups.length&&oldMD.groups.every((g,j)=>g.path==="CURRENT_CONTROL_REVIEW.REQUIRED.json"||eq(g,newMD.groups[j])),11);
 add("routing.initial204_retained",routing.retained_current_checks.passed===204&&routing.retained_current_checks.rerun===false&&routing.passed===10,true);
 const obs=JSON.parse(files["AUTHOR_OBSERVATIONS.json"]);
 add("observations.failed_save_preserved",obs.observations.some(x=>x.kind==="BUILDER_SAVE_REFERENCE_ERROR"&&x.error.includes("GITHUB_RUN_ID")),true);
 add("observations.readback_only_correction",readback.sidecar_selector_correction.index_member_identities_changed===0&&readback.sidecar_selector_correction.old_checks_repeated===0,true);
 add("disabled.no_actual_activation",!Object.hasOwn(files,"ACTIVATION.json")&&D.data.fresh_native_authority===null&&D.data.current_control_peer===null,true);
 return{schema:"p196-238repair02-independent-current-custody-review-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),historical437_bindings:historical,source22_bindings:sourceBindings,old_author_suite_rerun:false,old1125_suite_rerun:false,provider_decodes:0};
}
