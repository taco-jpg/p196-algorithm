(function derivePreparation02(){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),clone=x=>JSON.parse(JSON.stringify(x));
 const baseDriver=load("prep3r02_Base_Driver").text,starts=[...baseDriver.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)];
 const spans=starts.map((m,i)=>({name:m[1],start:m.index,end:starts[i+1]?.index??baseDriver.indexOf("def need(")})),oldv={};
 for(const s of spans){
  const raw=baseDriver.slice(s.start,s.end).trim(),rhs=raw.slice(raw.indexOf("=")+1).trim();let lex="",quote=null,escape=false;
  for(let i=0;i<rhs.length;i++){const c=rhs[i];if(quote){lex+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==='"'){quote=c;lex+=c;continue;}const m=rhs.slice(i).match(/^(True|False|None)\b/);if(m){lex+=m[1]==="True"?"true":m[1]==="False"?"false":"null";i+=m[1].length-1;}else lex+=c;}
  try{oldv[s.name]=JSON.parse(lex);}catch{}
 }
 const functionStarts=[...baseDriver.matchAll(/^def (\w+)\(/gm)];
 const funcs=Object.fromEntries(functionStarts.map((m,i)=>[m[1],baseDriver.slice(m.index,functionStarts[i+1]?.index??baseDriver.length)]));
 const names={checkpoint:"research/checkpoints/e8-seven-fifteen-three-crop623-source-prepare02",controls:"research/ci/e8_seven_fifteen_three_crop623_source_prepare02_v1",branch:"research/e8-seven-fifteen-three-crop623-source-prepare02",workflow:".github/workflows/research-e8-seven-fifteen-three-crop623-source-prepare02.yml",source_branch:"e8-native-source/e8-seven-fifteen-three-crop623-02",cohort:"seven_fifteen_three_crop62302",source_plan:"research/ci/e8_prefix_certificate_recovery/seven_fifteen_three_crop62302_source_pins.json",evidence_prefix:"research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302"};
 const pairs=[["e8-seven-fifteen-three-crop623-source-prepare01","e8-seven-fifteen-three-crop623-source-prepare02"],["e8_seven_fifteen_three_crop623_source_prepare01_v1","e8_seven_fifteen_three_crop623_source_prepare02_v1"],["seven_fifteen_three_crop62301","seven_fifteen_three_crop62302"],["e8-native-source/e8-seven-fifteen-three-crop623-01","e8-native-source/e8-seven-fifteen-three-crop623-02"]];
 function renameText(s){for(const[a,b]of pairs)s=s.split(a).join(b);return s;}
 function remap(x){return typeof x==="string"?renameText(x):Array.isArray(x)?x.map(remap):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,remap(v)])):x;}
 const bundle=clone(load("prep3r02_BaseBundle")),repairs=load("repair235_Saved_NewAPI").value.targets;
 const extras=[["repair/CURRENT_SOURCE_PACKET.json","repair235_Saved_Packet"],["repair/CURRENT_SOURCE_API.json","repair235_Saved_NewAPI"],["repair/COMPLETE_DEPENDENCIES.json","repair235_Saved_NewDependencies"],["repair/AUTHOR_CUSTODY.json","repair235_Saved_Custody"],["repair/ROOT_INTERFACE_REVIEW.json","prep3r02_Base_RepairRoot"],["repair/ROOT_INTERFACE_CHECKS.json","prep3r02_Base_RepairChecks"],["repair/OBSERVED_NATIVE_FAILURE.json","prep3r02_Base_RepairFailure"],["repair/inverse/FOUNDATION.json","repair235_Saved_Inverse"],["repair/inverse/POST_SEVEN.json","repair235_Saved_PostSeven_inverse"],["repair/inverse/FIFTEEN.json","repair235_Saved_Fifteen_inverse"],["repair/baseline/EightBulkSevenEightPrefixExclusion.lean","repair235_SevenEight"],["repair/baseline/EightBulkPostSevenPrefixRestrictions.lean","repair235_PostSeven"],["repair/baseline/EightBulkFifteenPrefixExclusion.lean","repair235_Fifteen"]];
 for(const[path,key]of extras){const r=load(key);if(!r?.text)throw Error(key);bundle[path]={text:r.text,pin:r.pin??G.textPin(r.text),value:r.value??r.object};}
 const currentKeys=["Current","Current_PostSeven","Current_Fifteen"];
 for(let i=0;i<3;i++)bundle["source/"+repairs[i].module.replaceAll(".","/")+".lean"]=load("repair235_"+currentKeys[i]);
 const bind=path=>({path,...bundle[path].pin});
 const repairBinding={schema:"e8-three-source-normalization-repair-fixed-binding-v1",status:"EXACT_CURRENT_THREE_REPAIR_SOURCES_REVIEWED_UNCOMPILED",source_packet:bind("repair/CURRENT_SOURCE_PACKET.json"),source_api:bind("repair/CURRENT_SOURCE_API.json"),dependencies:bind("repair/COMPLETE_DEPENDENCIES.json"),author_custody:bind("repair/AUTHOR_CUSTODY.json"),root_review:bind("repair/ROOT_INTERFACE_REVIEW.json"),root_checks:bind("repair/ROOT_INTERFACE_CHECKS.json"),observed_native_failure:bind("repair/OBSERVED_NATIVE_FAILURE.json"),root_expected_fields:load("prep3r02_Base_RepairRoot").value,root_checks_schema:load("prep3r02_Base_RepairChecks").value.schema,root_checks_status:load("prep3r02_Base_RepairChecks").value.status,targets:repairs.map((t,i)=>({module:t.module,current_source:{path:"source/"+t.module.replaceAll(".","/")+".lean",...t.source},historical_source:bind(extras[10+i][0]),exact_inverse:bind(extras[7+i][0]),group_count:[7,13,21][i],declaration_count:[8,13,15][i],public_endpoint_count:[1,2,2][i]})),historical_source_review_qualification:"The inherited current_mathematical_reviews fields retain the exact historical source review interfaces and are checked against each historical_source. This current joint normalization authority and exact inverse bind the only three staged source texts.",no_accepted_recompilation:true};
 const descriptor=clone(load("prep3r02_BaseBundle")["specification/THREE_SOURCE_TARGET_DESCRIPTOR.json"].value);
 for(let i=0;i<3;i++){descriptor.targets[i].historical_source=clone(repairs[i].baseline_source);Object.assign(descriptor.targets[i],repairs[i].source);}
 descriptor.source_revision="EXACT_THREE_NORMALIZATION_REPAIR02_SOURCES_WITH_HISTORICAL_SOURCE_REVIEWS_AND_CURRENT_ROOT_INTERFACE";
 descriptor.source_change_count=3;descriptor.normalization_repair=repairBinding;descriptor.current_source_reviews_role="Historical exact source mathematics/API/custody; current source identity is supplied solely by normalization_repair.";
 function record(v){const text=JSON.stringify(v,null,2)+"\n";return{value:v,text,pin:G.textPin(text)};}
 bundle["specification/THREE_SOURCE_TARGET_DESCRIPTOR.json"]=record(descriptor);
 const staging=remap(clone(oldv.STAGING));staging.normalization_repair=repairBinding;staging.closed_source_descriptor={...staging.closed_source_descriptor,...bundle["specification/THREE_SOURCE_TARGET_DESCRIPTOR.json"].pin};
 staging.original_bundle_members=55;staging.fresh_data_write_count=58;staging.fresh_write_count=65;
 for(const e of staging.evidence_copies){const item=bundle[e.bundle_path];if(!item)throw Error(e.bundle_path);e.sha256=item.pin.sha256;e.bytes=item.pin.bytes;}
 for(const[path]of extras){const p=bundle[path].pin;staging.evidence_copies.push({bundle_path:path,path:names.evidence_prefix+"/"+path.replaceAll("/","__"),sha256:p.sha256,bytes:p.bytes});}
 const oldProof=load("prep3r02_BaseBundle")["proof_plan.json"].value,proof=remap(clone(oldProof));
 for(const t of descriptor.targets){proof.modules[t.module].sha256=t.sha256;proof.modules[t.module].bytes=t.bytes;}
 proof.seven_fifteen_three_crop623_staging.normalization_repair=repairBinding;
 proof.evidence=[...clone(oldProof.evidence.slice(0,465)),...staging.evidence_copies.concat(staging.actual_metadata).map(e=>({path:e.path,sha256:e.sha256,bytes:e.bytes}))];
 bundle["proof_plan.json"]=record(proof);
 staging.proof_plan={...staging.proof_plan,sha256:bundle["proof_plan.json"].pin.sha256,bytes:bundle["proof_plan.json"].pin.bytes};
 const sf=remap(clone(load("prep3r02_Base_StaticFiles").value));sf.bundle_files=Object.entries(bundle).map(([path,r])=>({path:"bundle/"+path,sha256:r.pin.sha256,bytes:r.pin.bytes}));sf.bundle_file_count=sf.bundle_files.length;sf.bundle_bytes=sf.bundle_files.reduce((n,p)=>n+p.bytes,0);
 const staticRecord=record(sf);staging.static_inputs={path:names.controls+"/STATIC_FILES.json",sha256:staticRecord.pin.sha256,bytes:staticRecord.pin.bytes};
 const constants=remap(clone(oldv));constants.STAGING=staging;constants.STATIC_INPUTS=staging.static_inputs;constants.BUNDLE_BINDINGS=sf.bundle_files;constants.TARGET_BINDINGS=proof.modules;constants.EXPECTED_SCOPE=proof.scope;
 if(Object.keys(bundle).length!==55||proof.evidence.length!==519||proof.support_files.length!==28||staging.evidence_copies.length!==51)throw Error("fixed inventory differs");
 return{names,pairs,base_constants:oldv,constant_spans:spans,base_functions:funcs,repair_binding:repairBinding,descriptor:bundle["specification/THREE_SOURCE_TARGET_DESCRIPTOR.json"],proof_plan:bundle["proof_plan.json"],static_files:staticRecord,current_constants:constants,bundle};
})
