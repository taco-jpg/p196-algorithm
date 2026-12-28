function(input){
 const oldPrefix="research/ci/e8_sixth_after_carry624_intake01_v1",newPrefix="research/ci/e8_sixth_after_carry624_intake02_v1",oldSlug="e8-sixth-after-carry624-intake01",newSlug="e8-sixth-after-carry624-intake02";
 const originalSHA="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",current=input.current;
 const edits={outer:[],workflow:[],current_plan:[],output_transport:[],result_parts:[]};
 function edit(s,field,before,after,expected){const count=s.split(before).length-1;if(count!==expected)throw Error(field+" count "+count+" expected "+expected);edits[field].push({before,after,count});return s.split(before).join(after);}
 function all(s,field,before,after){return edit(s,field,before,after,s.split(before).length-1);}
 function line(s,prefix){const xs=s.split("\n").filter(x=>x.startsWith(prefix+" = "));if(xs.length!==1)throw Error("global "+prefix);return xs[0];}
 const outputTransport=edit(input.outputBaseline,"output_transport",'INTAKE_SHA = "'+originalSHA+'"','INTAKE_SHA = "'+current.sha256+'"',1);
 const outputPin=input.pin(outputTransport),oldTransportPin=input.pin(input.outputBaseline);
 const resultParts=edit(input.partsBaseline,"result_parts",oldPrefix,newPrefix,1),partsPin=input.pin(resultParts),oldPartsPin=input.pin(input.partsBaseline);
 const history={path:newPrefix+"/intake_after_scalar_moving622_c6b42d5_history.py",sha256:originalSHA,bytes:90387};
 let outer=input.outer;outer=edit(outer,"outer",oldPrefix,newPrefix,12);outer=edit(outer,"outer",oldSlug,newSlug,3);
 outer=edit(outer,"outer",'CURRENT_RESULT_INTAKE = "'+originalSHA+'"','CURRENT_RESULT_INTAKE = "'+current.sha256+'"',1);
 outer=edit(outer,"outer",'OUTPUT_TRANSPORT = "'+oldTransportPin.sha256+'"','OUTPUT_TRANSPORT = "'+outputPin.sha256+'"',1);
 const hl=line(outer,"HELPERS");outer=edit(outer,"outer",hl,hl.slice(0,-1)+', "historical_parent_reuse_intake": '+JSON.stringify(history)+"}",1);
 const resultClause='"result_content": {"path": "'+newPrefix+'/intake_delta_content_transport_after622_v1.py", "sha256": "'+oldTransportPin.sha256+'", "bytes": '+oldTransportPin.bytes+'}';
 outer=edit(outer,"outer",resultClause,resultClause.replace(oldTransportPin.sha256,outputPin.sha256),1);
 const partsClause='"result_parts": {"path": "'+newPrefix+'/reassemble_sixth_original.py", "sha256": "'+oldPartsPin.sha256+'", "bytes": '+oldPartsPin.bytes+'}';
 outer=edit(outer,"outer",partsClause,partsClause.replace(oldPartsPin.sha256,partsPin.sha256),1);
 const rc=line(outer,"RESULT_CONTROL");outer=edit(outer,"outer",rc,rc.replace('"controller_sha256": "'+originalSHA+'"','"controller_sha256": "'+current.sha256+'"').replace('"controller_bytes": 90387','"controller_bytes": '+current.bytes),1);
 const rp=line(outer,"RESULT_PLAN_CONTROL");outer=edit(outer,"outer",rp,rp.replace('"intake_sha256": "'+originalSHA+'"','"intake_sha256": "'+current.sha256+'"'),1);
 let currentPlan=edit(input.currentPlan,"current_plan",originalSHA,current.sha256,1);
 const currentPlanPin=input.pin(currentPlan),outerPin=input.pin(outer);
 const plan=JSON.parse(input.plan.split(oldPrefix).join(newPrefix).split(oldSlug).join(newSlug));
 plan.helpers.historical_parent_reuse_intake=history;
 plan.helpers.result_content.sha256=outputPin.sha256;plan.helpers.result_content.bytes=outputPin.bytes;
 plan.helpers.result_parts.sha256=partsPin.sha256;plan.helpers.result_parts.bytes=partsPin.bytes;
 plan.result_intake.controller_sha256=current.sha256;plan.result_intake.controller_bytes=current.bytes;
 plan.result_intake.plan.sha256=currentPlanPin.sha256;plan.result_intake.plan.bytes=currentPlanPin.bytes;
 plan.runner.sha256=outerPin.sha256;plan.runner.bytes=outerPin.bytes;
 const planText=JSON.stringify(plan,null,2)+"\n",planPin=input.pin(planText);
 let workflow=input.workflow;workflow=all(workflow,"workflow",oldPrefix,newPrefix);workflow=all(workflow,"workflow",oldSlug,newSlug);
 const oldPlanSHA=input.pin(input.plan).sha256;
 workflow=edit(workflow,"workflow","PREFIX_PLAN_SHA256: '"+oldPlanSHA+"'","PREFIX_PLAN_SHA256: '"+planPin.sha256+"'",1);
 const sparse="            /"+newPrefix+"/intake_after_scalar_moving622_c458_history.py\n";
 workflow=edit(workflow,"workflow",sparse,sparse+"            /"+history.path+"\n",1);
 const tuple="('intake_after_scalar_moving622_c458_history.py',plan['helpers']['historical_result_intake'])";
 workflow=edit(workflow,"workflow",tuple,tuple+",('intake_after_scalar_moving622_c6b42d5_history.py',plan['helpers']['historical_parent_reuse_intake'])",1);
 for(const[field,result,original]of[["outer",outer,input.outer],["workflow",workflow,input.workflow],["current_plan",currentPlan,input.currentPlan],["output_transport",outputTransport,input.outputBaseline],["result_parts",resultParts,input.partsBaseline]]){let inverse=result;for(const e of [...edits[field]].reverse()){if(inverse.split(e.after).length-1!==e.count)throw Error("inverse count "+field);inverse=inverse.split(e.after).join(e.before);}if(inverse!==original)throw Error("inverse bytes "+field);}
 const beforePlan=JSON.parse(input.plan),delta=[];
 function diff(a,b,path){if(JSON.stringify(a)===JSON.stringify(b))return;if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){for(const k of new Set([...Object.keys(a),...Object.keys(b)]))diff(a[k],b[k],path.concat(k));}else delta.push({path,before:a===undefined?null:a,after:b===undefined?null:b});}
 diff(beforePlan,plan,[]);
 function defs(s){const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\([^\n]*/gm)];return ms.map((m,i)=>({name:m[1],header:m[0],start:m.index,end:i+1<ms.length?ms[i+1].index:s.length,text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));}
 const beforeDefs=defs(input.outer),afterDefs=defs(outer);
 if(beforeDefs.length!==31||afterDefs.length!==31)throw Error("function count");
 const api=beforeDefs.map((d,i)=>{const q=afterDefs[i];if(d.name!==q.name||d.header!==q.header)throw Error("API changed "+d.name);return {name:d.name,header:d.header,before:input.pin(d.text),after:input.pin(q.text),body_unchanged:d.text===q.text,fixed_namespace_only:d.text.split(oldSlug).join(newSlug)===q.text};});
 if(api.some(x=>!x.fixed_namespace_only))throw Error("function algorithm changed");
 const beforeOutputDefs=defs(input.outputBaseline),afterOutputDefs=defs(outputTransport);
 if(beforeOutputDefs.length!==17||afterOutputDefs.length!==17||beforeOutputDefs.some((d,i)=>d.text!==afterOutputDefs[i].text))throw Error("output transport function change");
 const outputAPI=beforeOutputDefs.map((d,i)=>({name:d.name,header:d.header,before:input.pin(d.text),after:input.pin(afterOutputDefs[i].text),body_unchanged:true}));
 const beforePartsDefs=defs(input.partsBaseline),afterPartsDefs=defs(resultParts);
 if(beforePartsDefs.length!==5||afterPartsDefs.length!==5||beforePartsDefs.some((d,i)=>d.text!==afterPartsDefs[i].text))throw Error("reassembler function change");
 const partsAPI=beforePartsDefs.map((d,i)=>({name:d.name,header:d.header,before:input.pin(d.text),after:input.pin(afterPartsDefs[i].text),body_unchanged:true}));
 const oldSparse=input.workflow.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
 const newSparse=workflow.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
 if(new Set(newSparse).size!==newSparse.length||newSparse.length!==oldSparse.length+1)throw Error("checkout inventory");
 return {outer,workflow,currentPlan,plan:planText,outputTransport,resultParts,edits,plan_delta:delta,api,outputAPI,partsAPI,checkout:{before:oldSparse,after:newSparse},identities:{oldPrefix,newPrefix,oldSlug,newSlug,history},pins:{outer:outerPin,workflow:input.pin(workflow),currentPlan:currentPlanPin,plan:planPin,outputTransport:outputPin,resultParts:partsPin}};
}
