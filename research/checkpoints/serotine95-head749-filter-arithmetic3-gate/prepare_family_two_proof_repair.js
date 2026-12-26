function canonicalJson(value){const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}

function diffJson(before,after,path=[]){if(JSON.stringify(before)===JSON.stringify(after))return[];if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){const keys=[...new Set([...Object.keys(before),...Object.keys(after)])];return keys.flatMap(k=>diffJson(before[k],after[k],path.concat(k)));}if(Array.isArray(before)&&Array.isArray(after)&&before.length===after.length)return before.flatMap((x,i)=>diffJson(x,after[i],path.concat(i)));return[{path,before,after}];}

function applyJsonDelta(original,changes,inverse=false){const value=JSON.parse(JSON.stringify(original));for(const change of changes){let at=value;for(const key of change.path.slice(0,-1))at=at[key];at[change.path.at(-1)]=JSON.parse(JSON.stringify(inverse?change.before:change.after));}return value;}

function prepareFiniteCopyGateRetry(input,pin,canonicalJson){
 const {prefix,baselineScope,baselineController,baselineContract,baselineReadiness,source,sourceOrigin,reviewText,reviewOrigin}=input;
 const clone=x=>JSON.parse(JSON.stringify(x));
 const scope=clone(baselineScope),target=scope.targets[0],reviewPin=pin(reviewText),sourcePin=pin(source);
 Object.assign(scope,{status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null});
 Object.assign(target,{source_origin_commit:sourceOrigin.commit,source_origin_path:sourceOrigin.path,source_bytes:sourcePin.bytes,source_sha256:sourcePin.sha256,source_git_blob:sourcePin.git_blob});
 Object.assign(target.original_source_review,{commit:reviewOrigin.commit,path:reviewOrigin.path,bytes:reviewPin.bytes,sha256:reviewPin.sha256,git_blob:reviewPin.git_blob});
 const descriptor=pin(canonicalJson(scope.targets)).sha256;
 const oldDescriptor=pin(canonicalJson(baselineScope.targets)).sha256;
 const beforeConstant='TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',afterConstant='TARGET_DESCRIPTOR_SHA="'+descriptor+'"';
 if(baselineController.split(beforeConstant).length!==2)throw Error("Nonunique original target descriptor constant");
 const controller=baselineController.replace(beforeConstant,afterConstant);
 const contract=clone(baselineContract);
 Object.assign(contract,{reviewed_commit:null,source_snapshot:null,target_descriptor_sha256:descriptor});
 contract.roles.controller={path:prefix+"/prepare_head749_filter_arithmetic_gate.py",...pin(controller)};
 const readiness=clone(baselineReadiness);
 Object.assign(readiness,{status:"INACTIVE_REPAIRED_COPY_SOURCE_AND_ORIGINAL_CONTEXT_BOUND",source_snapshot:null,scope_status:"UNFROZEN",new_native_acceptance:false,root_control_review:null,independent_control_review:null,activation_base:null,authored_source_metadata_readbacks:0});
 readiness.remaining=["Independent current-control delta review","Root current-control delta review and exact inactive-parent integration","Root-owned activation and complete two-module native verification"];
 const checkpoint="# Inactive two-proof finite-copy repair and unchanged unbounded-family gate\n\nThe first family attempt failed at two private FiniteSeparatedCopy proof sites; no object was produced and the family module was not attempted. This successor binds the separately published and independently reviewed two-site repair. The full finite_history_copy public type and body, its audit origin/bytes, and the complete family source/audit/review remain unchanged.\n\nOnly the repaired copy source origin/pins and its genuine root source-review pin change inside the target descriptor. Scope is reset to UNFROZEN with null activation and control-review fields. The controller changes only its target-descriptor digest constant; all 27 executable regions, both original-object restorations, strict compiler/checker/imported-audit mechanics, and 1 CPU / 8 GiB / 1200 second limits remain byte-identical.\n\nThe fixed cohort remains two new modules, two complete public endpoints and six native stages, reusing only original Foundation and SevenAncestor objects. The completed original byte intake and all stored chunks are inherited exactly; no original payload, original terminal, native call or accepted-proof replay occurs in preparation.\n\nThe active workflow remains absent. The inactive workflow template is byte-identical. FAMILY_TWO_PROOF_REPAIR_PREPARATION_MANIFEST.json and its exact reversible delta/readback records supersede earlier preparation metadata for this successor. Historical inherited control reports retain their own immutable review targets. Current independent/root control reviews and root-owned activation remain pending.\n\nP196 remains unresolved.\n";
 const files=[
 {path:prefix+"/prepare_head749_filter_arithmetic_gate.py",content:controller},
 {path:prefix+"/scope.json",content:JSON.stringify(scope,null,2)+"\n"},
 {path:target.source_path,content:source},
 {path:prefix+"/"+target.original_source_review.local_file,content:reviewText},
 {path:prefix+"/CONTROL_REVIEW_CONTRACT.json",content:JSON.stringify(contract,null,2)+"\n"},
 {path:prefix+"/READINESS.json",content:JSON.stringify(readiness,null,2)+"\n"},
 {path:prefix+"/CHECKPOINT.md",content:checkpoint}
 ];
 return{scope,controller,contract,readiness,checkpoint,descriptor,oldDescriptor,controllerEdit:{before:beforeConstant,after:afterConstant},files};
}
