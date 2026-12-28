function DerivePostSevenIntake02(input,G){
 const OLD="research/ci/e8_postseven_after_foundation624_intake01_v1",NEW="research/ci/e8_postseven_after_foundation624_intake02_v1";
 const OLD_SUBJECT="e8-postseven-after-foundation624-intake01",NEW_SUBJECT="e8-postseven-after-foundation624-intake02";
 const clone=x=>JSON.parse(JSON.stringify(x));
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(", ")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+py(v)).join(", ")+"}":String(x);
 function rewriteJSON(x){if(typeof x==="string")return x.split(OLD).join(NEW).split(OLD_SUBJECT).join(NEW_SUBJECT);if(Array.isArray(x))return x.map(rewriteJSON);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rewriteJSON(v)]));return x;}
 function apply(text,groups,name,before,after,count=null){if(before===after)throw Error("empty "+name);const n=text.split(before).length-1;if(count!==null&&n!==count)throw Error("count "+name+" "+n);if(!n)throw Error("absent "+name);const positions=[];for(let p=text.indexOf(before);p>=0;p=text.indexOf(before,p+before.length))positions.push(p);groups.push({name,before,after,count:n,before_start_utf16:positions});return text.split(before).join(after);}
 function close(before,after,groups){let restored=after;for(const g of [...groups].reverse()){if(restored.split(g.after).length-1!==g.count)throw Error("reverse_count "+g.name);restored=restored.split(g.after).join(g.before);}if(restored!==before)throw Error("whole_inverse");return{before:G.textPin(before),after:G.textPin(after),groups,whole_forward_and_reverse_exact:true};}
 const outputGroups=[],partsGroups=[],wrapperGroups=[],wfGroups=[];
 const oldSHA=input.old_adapter.sha256,newSHA=input.adapter.sha256;
 const output=apply(input.transport,outputGroups,"output_intake_guard_only",'INTAKE_SHA = "'+oldSHA+'"','INTAKE_SHA = "'+newSHA+'"',1);
 const parts=apply(input.parts,partsGroups,"original_directory_namespace_only",'DIRECTORY_REL = "'+OLD+'/ORIGINAL_ARCHIVE_DIRECTORY.json"','DIRECTORY_REL = "'+NEW+'/ORIGINAL_ARCHIVE_DIRECTORY.json"',1);
 const outputPin=G.textPin(output),partsPin=G.textPin(parts);
 const oldPlan=JSON.parse(input.result_plan),resultPlan=clone(oldPlan);if(oldPlan.intake_sha256!==oldSHA)throw Error("old result guard");resultPlan.intake_sha256=newSHA;
 const resultPlanText=JSON.stringify(resultPlan,null,2)+"\n",resultPlanPin=G.textPin(resultPlanText);
 const oldOuter=JSON.parse(input.outer),outer=rewriteJSON(oldOuter);
 outer.helpers.result_content.sha256=outputPin.sha256;outer.helpers.result_content.bytes=outputPin.bytes;
 outer.helpers.result_parts.sha256=partsPin.sha256;outer.helpers.result_parts.bytes=partsPin.bytes;
 outer.helpers.prior_result_intake={path:NEW+"/intake_after_scalar_moving622_df79_history.py",sha256:oldSHA,bytes:input.old_adapter.bytes};
 outer.result_intake.controller_sha256=newSHA;outer.result_intake.controller_bytes=input.adapter.bytes;
 outer.result_intake.plan.sha256=resultPlanPin.sha256;outer.result_intake.plan.bytes=resultPlanPin.bytes;
 let wrapper=input.wrapper;
 wrapper=apply(wrapper,wrapperGroups,"current_subject_namespace",OLD_SUBJECT,NEW_SUBJECT);
 wrapper=apply(wrapper,wrapperGroups,"current_control_namespace",OLD,NEW);
 wrapper=apply(wrapper,wrapperGroups,"current_result_adapter_identity",'CURRENT_RESULT_INTAKE = "'+oldSHA+'"','CURRENT_RESULT_INTAKE = "'+newSHA+'"',1);
 wrapper=apply(wrapper,wrapperGroups,"current_output_transport_identity",'OUTPUT_TRANSPORT = "'+input.transport_pin.sha256+'"','OUTPUT_TRANSPORT = "'+outputPin.sha256+'"',1);
 function constant(name,obj){const re=new RegExp("^"+name+" = .*?$","m"),m=wrapper.match(re);if(!m)throw Error("constant "+name);wrapper=apply(wrapper,wrapperGroups,"fixed_"+name,m[0],name+" = "+py(obj),1);}
 constant("HELPERS",outer.helpers);
 const resultControl={...outer.result_intake};delete resultControl.plan;constant("RESULT_CONTROL",resultControl);
 const resultPlanControl={...resultPlan};delete resultPlanControl.status;delete resultPlanControl.transport_artifact;constant("RESULT_PLAN_CONTROL",resultPlanControl);
 const wrapperPin=G.textPin(wrapper);outer.runner.sha256=wrapperPin.sha256;outer.runner.bytes=wrapperPin.bytes;
 const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);
 let workflow=input.workflow;
 workflow=apply(workflow,wfGroups,"current_subject_namespace",OLD_SUBJECT,NEW_SUBJECT);
 workflow=apply(workflow,wfGroups,"current_control_namespace",OLD,NEW);
 workflow=apply(workflow,wfGroups,"current_outer_plan_digest",G.textPin(input.outer).sha256,outerPin.sha256,1);
 const checkoutLine="            /"+NEW+"/intake_after_scalar_moving622_c458_history.py\n";
 workflow=apply(workflow,wfGroups,"adjacent_df79_sparse_checkout",checkoutLine,checkoutLine+"            /"+NEW+"/intake_after_scalar_moving622_df79_history.py\n",1);
 const guards="('intake_after_scalar_moving622_c458_history.py',plan['helpers']['historical_result_intake'])";
 workflow=apply(workflow,wfGroups,"adjacent_df79_same_preflight_guard",guards,guards+",('intake_after_scalar_moving622_df79_history.py',plan['helpers']['prior_result_intake'])",1);
 const roots=Object.keys(oldOuter).filter(k=>JSON.stringify(oldOuter[k])!==JSON.stringify(outer[k])).map(key=>({key,before:oldOuter[key],after:outer[key]}));
 let backOuter=clone(outer);for(const g of roots)backOuter[g.key]=g.before;if(JSON.stringify(backOuter,null,2)+"\n"!==input.outer)throw Error("outer inverse");
 let backResult=clone(resultPlan);backResult.intake_sha256=oldPlan.intake_sha256;if(JSON.stringify(backResult,null,2)+"\n"!==input.result_plan)throw Error("result inverse");
 return {texts:{wrapper,workflow,outer:outerText,result_plan:resultPlanText,output_transport:output,parts},pins:{wrapper:wrapperPin,workflow:G.textPin(workflow),outer:outerPin,result_plan:resultPlanPin,output_transport:outputPin,parts:partsPin},objects:{outer,result_plan:resultPlan},inverse:{wrapper:close(input.wrapper,wrapper,wrapperGroups),workflow:close(input.workflow,workflow,wfGroups),output_transport:close(input.transport,output,outputGroups),parts:close(input.parts,parts,partsGroups),outer:{before:G.textPin(input.outer),after:outerPin,root_groups:roots,whole_forward_and_reverse_exact:true},result_plan:{before:G.textPin(input.result_plan),after:resultPlanPin,root_groups:[{key:"intake_sha256",before:oldSHA,after:newSHA}],whole_forward_and_reverse_exact:true}},control_prefix:NEW,branch:"research/"+NEW_SUBJECT,workflow_path:".github/workflows/research-"+NEW_SUBJECT+".yml",unchanged_input_transport:input.transport_pin,adjacent_prior_df79:input.old_adapter,current_adapter:input.adapter};
}
