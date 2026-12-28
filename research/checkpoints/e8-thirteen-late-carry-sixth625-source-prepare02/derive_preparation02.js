(function DeriveQ13Preparation02(B,C,repair,P,H,G){
 const json=x=>JSON.stringify(x,null,2)+"\n";
 const rename=s=>C.identity_groups.reduce((t,g)=>t.split(g.before).join(g.after),s);
 function deep(x){if(typeof x==="string")return rename(x);if(Array.isArray(x))return x.map(deep);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,deep(v)]));return x;}
 function leaves(a,b,path=[]){if(JSON.stringify(a)===JSON.stringify(b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)&&JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)))return Object.keys(a).flatMap(k=>leaves(a[k],b[k],[...path,Array.isArray(a)?Number(k):k]));return[{path,before:a,after:b}];}
 function jsonInverse(name,before,after){if(json(JSON.parse(before))!==before||json(JSON.parse(after))!==after)throw Error("Noncanonical JSON "+name);return{name,before_pin:G.textPin(before),after_pin:G.textPin(after),groups:leaves(JSON.parse(before),JSON.parse(after)),serialization:"JSON.stringify(value,null,2) + LF; complete ordered keys unchanged"};}
 const proof_plan=deep(JSON.parse(B.proof_plan)),proofText=json(proof_plan),proofPin=G.textPin(proofText);
 const stat=deep(JSON.parse(B.static));let updates=0;
 for(const row of stat.bundle_files)if(row.path==="bundle/proof_plan.json"){row.sha256=proofPin.sha256;row.bytes=proofPin.bytes;updates++;}
 if(updates!==1)throw Error("One proof plan in static bundle");
 stat.bundle_bytes=stat.bundle_files.reduce((s,r)=>s+r.bytes,0);
 const staticText=json(stat),staticPin=G.textPin(staticText);
 const outer=deep(JSON.parse(B.outer));outer.staging.proof_plan.sha256=proofPin.sha256;outer.staging.proof_plan.bytes=proofPin.bytes;
 outer.staging.static_inputs.sha256=staticPin.sha256;outer.staging.static_inputs.bytes=staticPin.bytes;
 const de=P.editor(B.driver);for(const[gIndex,g]of repair.groups.entries())de.replace("reviewed scoped_endpoints region "+(gIndex+1),g.before,g.after,1);
 if(G.textPin(de.get()).git_blob!==C.repair.driver.git_blob)throw Error("Reviewed intermediate driver mismatch");
 for(const g of C.identity_groups)if(de.get().includes(g.before))de.replace(g.label,g.before,g.after);
 const oldProof=G.textPin(B.proof_plan),oldStatic=G.textPin(B.static);
 de.replace("new staged source plan digest",oldProof.sha256,proofPin.sha256);
 de.replace("new static input digest",oldStatic.sha256,staticPin.sha256);
 if(oldProof.bytes!==proofPin.bytes||oldStatic.bytes!==staticPin.bytes)throw Error("Unexpected equal-length namespace byte delta requires explicit new size group");
 const driver=de.finish(),driverPin=G.textPin(driver.text);
 outer.runner.sha256=driverPin.sha256;outer.runner.bytes=driverPin.bytes;
 const outerText=json(outer),outerPin=G.textPin(outerText),we=P.editor(B.workflow);
 for(const g of C.identity_groups)if(we.get().includes(g.before))we.replace(g.label,g.before,g.after);
 const oldOuter=G.textPin(B.outer);we.replace("new outer plan digest",oldOuter.sha256,outerPin.sha256);
 if(we.get().includes(C.baseline.controls.driver.sha256))we.replace("new driver digest",C.baseline.controls.driver.sha256,driverPin.sha256);
 const workflow=we.finish(),workflowPin=G.textPin(workflow.text);
 const out={driver:driver.text,workflow:workflow.text,outer:outerText,proof_plan:proofText,static:staticText,descriptor:B.descriptor,input_bindings:B.input_bindings,required105:B.required105};
 const pins=Object.fromEntries(Object.entries(out).map(([k,v])=>[k,G.textPin(v)]));
 const inverse={schema:"p196.e8-q13-preparation02-exact-control-inverse.v1",source_unchanged:C.source.source,executed_baseline:C.baseline.candidate,executed_baseline_failure:C.baseline.diagnosis,reviewed_intermediate_driver:C.repair.driver,reviewed_scoped_inverse:C.repair.inverse,driver:{before_pin:G.textPin(B.driver),after_pin:driverPin,groups:driver.groups},workflow:{before_pin:G.textPin(B.workflow),after_pin:workflowPin,groups:workflow.groups},json:["outer","proof_plan","static"].map(k=>jsonInverse(k,B[k],out[k])),unchanged:["descriptor","input_bindings","required105"].map(k=>({role:k,pin:pins[k],byte_exact:true})),all_source_and_accepted_record_bytes_unchanged:true,no_host_or_compiler_execution:true};
 if(P.apply(B.driver,inverse.driver.groups)!==out.driver||P.apply(out.driver,inverse.driver.groups,true)!==B.driver||P.apply(B.workflow,inverse.workflow.groups)!==out.workflow||P.apply(out.workflow,inverse.workflow.groups,true)!==B.workflow)throw Error("Whole executable inverse mismatch");
 return{...out,pins,inverse,metadata:{outer,proof_plan,static:stat},counts:{driver_groups:driver.groups.length,driver_regions:driver.groups.reduce((s,g)=>s+g.count,0),workflow_groups:workflow.groups.length,workflow_regions:workflow.groups.reduce((s,g)=>s+g.count,0),json_groups:Object.fromEntries(inverse.json.map(x=>[x.name,x.groups.length]))}};
})
