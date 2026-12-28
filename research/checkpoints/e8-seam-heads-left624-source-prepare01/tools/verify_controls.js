function verifySeamPreparation(X,H,G,U,parse){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),short=x=>{const s=JSON.stringify(x);return s&&s.length>700?{serialized_sha256:H.sha256(s),serialized_bytes:H.utf8(s).length}:x;};
 function eq(id,a,b){checks.push({id,pass:canon(a)===canon(b),actual:short(a),expected:short(b)});}
 function ok(id,value,evidence=null){checks.push({id,pass:!!value,evidence});}
 const c=X.config.json,C=parse(X.driver.text).values,D=X.descriptor.json,A=X.source_api.json,P=X.source_packet.json,R=X.source_review.json,
 dep=X.source_dependencies.json,M=X.actual_input_map.json,oldMap=X.parent623_map.json,req=X.required101.json,
 admission=X.actual_left_admission.json,leftRoot=X.accepted_left_root.json,plan=X.proof_plan.json,basePlan=X.original_source_plan.json;
 for(const [key,a]of Object.entries(X))if(a?.pin&&typeof a.text==="string")eq("complete ordinary identity "+key,G.textPin(a.text),a.pin);
 eq("fixed parent",c.parent,"e46bcbb9418d402b3a57fd15c2abf9d7b1104299");eq("fixed tree",c.parent_tree,"2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601");
 eq("exact pair order",c.target_order,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]);
 eq("exact source pins",A.sources.map(x=>x.source.git_blob),["04b80472fd8a95540750b402ee73b41d583caea2","9ceeae862f59d13a8aea80efc489b30e59c794f4"]);
 eq("current sources equal source genuine",A.sources,R.sources.map(({module,source})=>({module,source})));
 eq("root source review",X.source_review.pin.git_blob,"104e721e08f7571506f5324fba500cc56ea9c606");
 eq("source-only source review",[R.total_checks,R.failures,R.compiled,R.newly_accepted_endpoints],[1220,0,false,0]);
 eq("current review typed failure array",X.source_review_checks.json.failures,[]);
 eq("source review interface count",X.source_review_checks.json.check_count,693);
 for(const [i,row]of X.source_review_checks.json.checks.entries())ok("reused source review result "+i,row.pass===true,{id:row.name,reused:true,not_new_mathematical_review:true});
 eq("historical packet target scope",[P.target_count,P.endpoint_count,P.endpoint_counts],[2,6,[3,3]]);
 eq("historical required records count",dep.accepted_required_original_count,100);
 eq("historical LEFT remains pending",[P.current_LEFT_reuse.accepted_object,P.current_LEFT_reuse.root_native_acceptance,P.current_LEFT_reuse.complete_accepted_record],[null,null,null]);
 eq("current actual input source authority",admission.actual.source_pair_review,X.source_review.pin);
 eq("actual old/new counts",[Object.keys(oldMap).length,Object.keys(M).length],[623,624]);
 eq("sole input addition",Object.keys(M).filter(k=>!Object.hasOwn(oldMap,k)),[c.accepted_left]);
 for(const [name,row]of Object.entries(oldMap))eq("complete original623 record "+name,M[name],row);
 eq("required101 exact cardinality",[req.record_count,Object.keys(req.records).length],[101,101]);
 eq("required101 authority",req.actual_map,admission.actual.map);
 eq("required101 binding",admission.actual.required101,X.required101.pin);
 eq("root admission selected map",admission.actual.map,X.actual_input_map.pin);
 eq("root admission selected receipt",admission.actual.receipt,X.actual_input_receipt.pin);
 eq("root admission selected plan",admission.actual.plan,X.actual_input_plan.pin);
 eq("root accepted LEFT",admission.actual.accepted_theorem_root,X.accepted_left_root.pin);
 eq("root admission verification",admission.verification.failed,0);
 eq("excluded target pair",admission.verification.excluded_modules,c.target_order);
 eq("exact LEFT record",M[c.accepted_left],admission.actual.added_record);
 eq("accepted LEFT source",leftRoot.source,P.current_LEFT_reuse.source);
 eq("accepted LEFT source digest",M[c.accepted_left].source_sha256,leftRoot.source.sha256);
 eq("accepted LEFT object digest",M[c.accepted_left].object_sha256,leftRoot.object.sha256);
 eq("accepted LEFT endpoint list",M[c.accepted_left].endpoints,leftRoot.endpoints);
 eq("accepted LEFT five endpoints",[leftRoot.accepted_module_count,leftRoot.accepted_endpoint_count,leftRoot.endpoints.length],[1,5,5]);
 eq("accepted LEFT import record",M[c.accepted_left].imports,P.current_LEFT_reuse.imports);
 for(const [name,row]of Object.entries(req.records))eq("complete required101 record "+name,M[name],row);
 for(const [name,row]of Object.entries(dep.complete_accepted_original_records))eq("historical100 exact "+name,req.records[name],row);
 eq("required record set",Object.keys(req.records).sort(),[...Object.keys(dep.complete_accepted_original_records),c.accepted_left].sort());
 ok("Crop preserved full map context only",Object.hasOwn(M,c.context_only_crop)&&!Object.hasOwn(req.records,c.context_only_crop));
 for(const name of c.target_order)ok("new target absent accepted input "+name,!Object.hasOwn(M,name));
 const originalsByHash=Object.fromEntries(Object.values(X).filter(a=>a?.pin&&typeof a.text==="string").map(a=>[a.pin.git_blob,a]));
 const sourceTexts={};let declarationCount=0,publicCount=0,supplierCount=0,aliasCount=0;
 for(let i=0;i<2;i++){
  const api=A.modules[i],target=D.targets[i],src=originalsByHash[api.source.git_blob],text=src.text;
  sourceTexts[api.module]=text;
  eq("source module at position "+i,api.module,c.target_order[i]);eq("source matches current descriptor "+i,api.source,{git_blob:target.git_blob,sha256:target.sha256,bytes:target.bytes});
  eq("source exact imports "+i,[...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),target.imports);
  eq("source exact options "+i,[...text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),target.options);
  eq("source sole namespace "+i,[...text.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[target.namespace]);
  eq("source print selectors "+i,[...text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:target.namespace+"."+m[1]),target.endpoints);
  ok("prints remain inside sole namespace "+i,text.lastIndexOf("#print axioms ")<text.lastIndexOf("\nend "+target.namespace));
  ok("unchanged strict source token scan "+i,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(text));
  eq("full public type signature "+i,api.public_types.map(x=>({name:x.name,type:x.type,type_pin:x.type_pin})),R.sources[i].endpoints);
  eq("descriptor intended types "+i,target.intended_types.map(x=>({name:x.endpoint,type:x.statement,type_pin:x.statement_pin})),R.sources[i].endpoints);
  eq("source dependency target identity "+i,dep.targets[i].source,api.source);
  const historical=X.source_descriptor.json.targets[i];
  for(const key of new Set([...Object.keys(target),...Object.keys(historical)]))if(!["required_project_dependency_names","required_project_dependency_count"].includes(key))eq("unchanged descriptor "+i+" "+key,target[key],historical[key]);
  for(const d of api.declarations){declarationCount++;
   ok("own header containment "+i+" "+d.name,0<=d.start_utf16&&d.start_utf16<=d.type_end_utf16&&d.type_end_utf16<=d.end_utf16&&d.end_utf16<=text.length);
   eq("complete own body "+i+" "+d.name,text.slice(d.start_utf16,d.end_utf16),d.definition);
   eq("complete own header "+i+" "+d.name,text.slice(d.start_utf16,d.type_end_utf16),d.header);
   eq("own body pin "+i+" "+d.name,G.textPin(d.definition),d.definition_pin);
   eq("own header pin "+i+" "+d.name,G.textPin(d.header),d.header_pin);}
  for(const d of api.public_types){publicCount++;eq("public type slice "+i+" "+d.name,text.slice(d.start_utf16,d.type_end_utf16),d.type);eq("public type pin "+i+" "+d.name,G.textPin(d.type),d.type_pin);}
  const suppliers={};
  for(const s of api.supplier_source_files){
   const pin={git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes},a=originalsByHash[s.git_blob];
   ok("complete supplier available "+i+" "+s.role,!!a);if(!a)continue;
   eq("complete supplier pin "+i+" "+s.role,a.pin,pin);
   const names=Object.entries(M).filter(([n,r])=>r.source_sha256===s.sha256).map(([n])=>n).concat(c.target_order.slice(0,i).filter(n=>C.TARGET_BINDINGS[n].sha256===s.sha256));
   eq("unique supplier source module "+i+" "+s.role,names.length,1);
   suppliers[s.role]={module:names[0],pin,text:a.text};
  }
  for(const s of api.complete_supplier_declarations){supplierCount++;const v=suppliers[s.role];
   ok("supplier declaration owner "+i+" "+s.qualified_name,!!v);if(!v)continue;
   eq("supplier source pin "+i+" "+s.qualified_name,s.source,v.pin);
   ok("supplier header containment "+i+" "+s.qualified_name,0<=s.start_utf16&&s.start_utf16<=s.type_end_utf16&&s.type_end_utf16<=s.end_utf16&&s.end_utf16<=v.text.length);
   eq("supplier body slice "+i+" "+s.qualified_name,v.text.slice(s.start_utf16,s.end_utf16),s.definition);
   eq("supplier header slice "+i+" "+s.qualified_name,v.text.slice(s.start_utf16,s.type_end_utf16),s.header);
   eq("supplier body pin "+i+" "+s.qualified_name,G.textPin(s.definition),s.definition_pin);
   eq("supplier header pin "+i+" "+s.qualified_name,G.textPin(s.header),s.header_pin);
  }
  for(const a of api.private_aliases){aliasCount++;const v=suppliers[a.role],owners=api.complete_supplier_declarations.filter(d=>d.role===a.role&&d.qualified_name===a.target);
   eq("private macro block "+i+" "+a.token,text.slice(a.start_utf16,a.end_utf16),a.definition);
   eq("private macro block pin "+i+" "+a.token,G.textPin(a.definition),a.definition_pin);
   eq("private provider identity "+i+" "+a.token,[v.module,v.pin],[a.module,a.source]);
   eq("private declaration owner count "+i+" "+a.token,owners.length,1);
   if(owners.length===1)eq("private declaration complete binding "+i+" "+a.token,[owners[0].private,owners[0].header,owners[0].header_pin,owners[0].definition_pin],[true,a.header,a.header_pin,a.complete_definition_pin]);
   ok("private exact module and target token "+i+" "+a.token,a.definition.includes('macro "'+a.token+'"')&&a.definition.includes("`"+a.module)&&a.definition.includes("`"+a.target));
  }
 }
 eq("full source API scope",[declarationCount,publicCount,supplierCount,aliasCount],[12,6,89,14]);
 const per={};for(let i=0;i<2;i++){const name=c.target_order[i],seen=new Set(),pending=new Set();
  function visit(n){if(c.target_order.includes(n)){ok("pending order "+name+" "+n,c.target_order.indexOf(n)<i);if(pending.has(n))return;pending.add(n);for(const d of C.TARGET_BINDINGS[n].imports)visit(d);return;}
   ok("accepted dependency exists "+name+" "+n,Object.hasOwn(M,n));if(!M[n]||seen.has(n))return;seen.add(n);for(const d of M[n].imports)if(d.startsWith("P196."))visit(d);}
  for(const d of C.TARGET_BINDINGS[name].imports)visit(d);
  eq("derived complete101 "+name,[...seen].sort(),Object.keys(req.records).sort());eq("derived pending predecessors "+name,[...pending],i?[c.target_order[0]]:[]);
  eq("target required list "+name,D.targets[i].required_project_dependency_names,[...seen].sort());per[name]=seen.size;}
 eq("derived per-source counts",per,C.STAGING.per_source_project_dependency_counts);
 const allowed=new Set(["status","branch","proposal_parent_commit","target_order","modules","target_counts","scope","native_input","intake_path","intake_sha256","actual_intake_control","source_restoration_policy","evidence","support_files","required_result_intake","historical_required_result_intake","historical_Crop_native_required_result_intake",c.staging_key]);
 for(const key of new Set([...Object.keys(plan),...Object.keys(basePlan)]))if(!allowed.has(key))eq("unchanged original proof plan root "+key,plan[key],basePlan[key]);
 eq("old465 evidence prefix",plan.evidence.slice(0,465),basePlan.evidence);eq("old21 support prefix",plan.support_files.slice(0,21),basePlan.support_files);
 eq("plan exact pair",plan.modules,C.TARGET_BINDINGS);eq("plan counts",plan.target_counts,{modules:2,restoration_modules:0,new_proof_modules:2,literal_data_modules:0,printed_endpoints:6,restored_endpoints:0,new_endpoints:6});
 eq("plan actual input",plan.native_input,X.contract.json.input);
 eq("plan old historical result helper",plan.historical_required_result_intake,basePlan.required_result_intake);
 eq("plan historical Crop helper",plan.historical_Crop_native_required_result_intake,X.repair_proof_plan.json.historical_Crop_native_required_result_intake);
 eq("gate and runtime unchanged",[plan.runner_path,plan.runner_sha256,plan.utility_path,plan.utility_sha256,plan.runtime,plan.limits],[basePlan.runner_path,basePlan.runner_sha256,basePlan.utility_path,basePlan.utility_sha256,basePlan.runtime,basePlan.limits]);
 eq("current input plan exact",C.INPUT_PLAN_VALUE,X.actual_input_plan.json);
 eq("current runtime unchanged",C.ORIGINAL_RUNTIME,X.actual_input_plan.json.runtime);eq("current native limits unchanged",C.ORIGINAL_NATIVE_LIMITS,X.actual_input_plan.json.limits);
 eq("input validator full unchanged",X.input_validator.pin.git_blob,"df79cd16ec1e326832c9e4a311bfd2c4f0b54cce");
 eq("historical validator full unchanged",X.historical_validator.pin.git_blob,"c45838dcea434ff52728e78acfd5a5039999550d");
 eq("transport full unchanged",X.restore_helper.pin.git_blob,"6c2687255db826d7738b0284360124805c1c6b29");
 eq("exact8 control installations",C.SOURCE_CONTROL_BINDINGS.length,8);
 const hist=C.SOURCE_CONTROL_BINDINGS.find(b=>b.role==="unchanged_historical_after622_c458");
 eq("historical c458 bytes",[hist.sha256,hist.bytes],[X.historical_validator.pin.sha256,X.historical_validator.pin.bytes]);
 eq("historical c458 exact installed sibling",hist.path,C.INPUT_VALIDATOR_PATH.replace("intake_after_scalar_moving622_v1.py","intake_after_scalar_moving622_c458_history.py"));
 ok("unchanged mandatory df79 sibling check",X.input_validator.text.includes('path = Path(__file__).resolve().with_name(HISTORICAL_AFTER622_FILENAME)')&&X.input_validator.text.includes("assert path.is_file() and not path.is_symlink()"));
 const restore=U.functions(X.driver.text).find(f=>f.name==="restore").text;
 ok("install all controls before first recovery",restore.indexOf("install_input_controls(c)")>=0&&restore.indexOf("install_input_controls(c)")<restore.indexOf("original_recovered(c,"));
 const intake=U.functions(X.driver.text).find(f=>f.name==="intake_plan").text;
 eq("literal actual original input status",intake.match(/plan\["status"\] == "([^"]+)"/)[1],X.actual_input_plan.json.status);
 eq("typed genuine check-list guard",X.guard.text.includes('peer_checks["failures"] == []'),true);
 const env={peer:R,packet:P,api:A,deps:dep,admission,left_root:leftRoot,bindings:X.contract.json,complete:req,specification:D,history:X.source_descriptor.json,peer_checks:X.source_review_checks.json,stage:plan[c.staging_key]};
 for(const match of X.guard.text.matchAll(/\b([a-z_]+)((?:\["[^"]+"\])+)/g)){if(!(match[1]in env))continue;let v=env[match[1]],exists=true;for(const key of [...match[2].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1])){if(v===null||typeof v!=="object"||!(key in v)){exists=false;break;}v=v[key];}ok("current guard field exists "+match[0],exists);}
 const af=U.functions(X.baseline_driver.text),rf=U.functions(X.repair_driver.text),nf=U.functions(X.driver.text);
 eq("42 functions and signatures",nf.map(f=>f.header),af.map(f=>f.header));eq("42 function inventory",nf.length,42);
 eq("unchanged executed functions",nf.filter((f,i)=>f.text===af[i].text).length,31);
 for(const f of nf){ok("current Python function header containment "+f.name,f.start_utf16<=f.header_end_utf16&&f.header_end_utf16<=f.end_utf16);eq("current Python function body "+f.name,X.driver.text.slice(f.start_utf16,f.end_utf16),f.text);}
 eq("current constant API values",X.api.json.current_constants,C);
 for(const [name,v]of Object.entries(X.api.json.full_current_constant_spans))eq("constant full span "+name,X.driver.text.slice(v.start,v.end),v.text);
 eq("outer exact bindings",X.outer.json,{schema:C.SCHEMA,binding_status:"FROZEN_READY",repository:C.REPO,branch:C.BRANCH,workflow_path:C.WORKFLOW,runner:{path:c.CI+"/hosted_primitive_two_prepare.py",sha256:X.driver.pin.sha256,bytes:X.driver.pin.bytes},helpers:C.HELPERS,artifacts:C.ARTIFACTS,source:C.SOURCE_BINDING,original_intake:C.ORIGINAL_INTAKE,accepted_input:C.ACCEPTED,staging:C.STAGING,limits:C.LIMITS});
 eq("source gates/caps unchanged",C.LIMITS,X.repair_constants.values.LIMITS);
 eq("stage counts",[C.STAGING.original_bundle_members,C.STAGING.fresh_data_write_count,C.STAGING.fresh_write_count],[19,22,30]);
 eq("static bundle19",X.static.json.bundle_files,C.BUNDLE_BINDINGS);
 eq("static byte sum",X.static.json.bundle_bytes,X.static.json.bundle_files.reduce((s,x)=>s+x.bytes,0));
 eq("static exact maintenance",X.static.json.maintenance_files,X.repair_static.json.maintenance_files);
 const parts=X.parts_manifest.json;eq("opaque count",parts.parts.length,66);eq("opaque length",parts.parts.reduce((s,b)=>s+b.bytes,0),parts.original_member_bytes);
 for(let i=0;i<66;i++){const b=parts.parts[i];eq("part offset "+i,b.offset,i*4194304);eq("part length "+i,b.bytes,Math.min(4194304,parts.original_member_bytes-i*4194304));ok("part exact path "+i,b.path.startsWith(c.original_output_prefix+"/original_member_parts/18014335175/packed/intake_delta_content.zip/")&&b.path.endsWith("/part-"+String(i).padStart(3,"0")+".bin"));}
 eq("original opaque whole not created",parts.original_member_git_blob_created,false);
 eq("actual delta manifest",C.DELTA_MANIFEST,X.pack_receipt.json.delta_manifest_sha256);eq("actual delta zip",C.DELTA_ZIP,{bytes:parts.original_member_bytes,sha256:parts.original_member_sha256});
 const paths=X.workflow_values.runtime_paths;
 eq("explicit runtime selector count",paths.length,122);eq("unique runtime selectors",new Set(paths).size,122);
 eq("workflow exact selector set",[...X.workflow.text.matchAll(/^            \/(.+)$/gm)].map(m=>m[1]),paths);
 ok("no prior input prefix in workflow",!/(FoundationAfterCrop623|postseven|FOUNDATION|accepted_foundation)/.test(X.workflow.text));
 for(const b of parts.parts)ok("opaque required checkout "+b.path,paths.includes(b.path));
 for(const b of C.SOURCE_CONTROL_BINDINGS)ok("installed control checkout "+b.control_path,paths.includes(b.control_path));
 for(const b of X.static.json.maintenance_files)ok("maintenance checkout "+b.path,paths.includes(c.CI+"/"+b.path));
 ok("current workflow plan SHA",X.workflow.text.includes("LEFT_PLAN_SHA256: '"+X.outer.pin.sha256+"'"));
 ok("first original attempt guarded",X.workflow.text.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&X.driver.text.includes('need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ok("three bounded source-only stages",["restore","prepare","freeze"].every(phase=>X.workflow.text.includes('hosted_primitive_two_prepare.py" '+phase)));
 ok("fixed external phase caps",X.workflow.text.match(/timeout --signal=TERM --kill-after=30s 1260s/g)?.length===3);
 const pinToText=Object.fromEntries(Object.values(X).filter(a=>a?.pin&&typeof a.text==="string").map(a=>[a.pin.git_blob,a.text]));
 for(const inv of X.inverse.json.text){const a=pinToText[inv.before.git_blob],b=pinToText[inv.after.git_blob];ok("inverse complete bodies "+inv.label,typeof a==="string"&&typeof b==="string");if(typeof a==="string"&&typeof b==="string"){eq("forward exact text "+inv.label,U.applyText(a,inv.groups,false),b);eq("reverse exact text "+inv.label,U.applyText(b,inv.groups,true),a);}}
 for(const inv of X.inverse.json.json){
  const a=JSON.parse(pinToText[inv.old_pin.git_blob]),b=JSON.parse(pinToText[inv.new_pin.git_blob]);
  function apply(v,reverse){const out={...v};for(const g of inv.groups){const present=reverse?g.old_present:g.new_present,value=reverse?g.old_value:g.new_value;if(present)out[g.key]=value;else delete out[g.key];}return Object.fromEntries((reverse?inv.old_key_order:inv.new_key_order).map(k=>[k,out[k]]));}
  eq("forward complete JSON "+inv.label,JSON.stringify(apply(a,false),null,2)+"\n",pinToText[inv.new_pin.git_blob]);
  eq("reverse complete JSON "+inv.label,JSON.stringify(apply(b,true),null,2)+"\n",pinToText[inv.old_pin.git_blob]);
 }
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.e8.seam-heads-left624-author-control-checks.v1",status:failed.length?"BLOCKED":"PASS_SOURCE_PREPARATION_AUTHOR_STATIC_UNINVOKED",
 check_count:checks.length,failed_count:failed.length,checks,mathematical_review_repeated:false,reused_source_review_results:693,
 source_edits:0,accepted_proof_replays:0,compiler_calls:0,original_requests:0,opaque_reads:0,remote_LOCAL_gets:0,ref_writes:0,
 new_source_freeze:null,new_native_result:null,scope:{targets:2,endpoints:6,required_records:101,full_input:624}};
}
