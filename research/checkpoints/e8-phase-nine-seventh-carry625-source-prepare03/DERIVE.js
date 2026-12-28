(function GenerateSeventhPrepare03(b,c,H,G,P){
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",pin=x=>G.textPin(typeof x==="string"?x:json(x)),same=(a,z)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(z));
 const rename=s=>c.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),s);
 const walk=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(walk):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,walk(v)])):x;
 if(!same(pin(b.proof_plan),c.failed_plan)||!same(pin(b.outer),c.failed_outer)||!same(pin(b.driver),c.failed_driver)||!same(pin(b.workflow),c.failed_workflow))throw Error("Exact failed-preparation predecessor required");
 const proof=clone(b.proof_plan),oldPrefix=proof.evidence.slice(0,465),extras=[...b.outer.staging.evidence_copies,...b.outer.staging.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 if(proof.evidence.length!==484||extras.length!==19||b.outer.staging.evidence_copies.length!==16||b.outer.staging.actual_metadata.length!==3)throw Error("Exact fixed evidence scope");
 proof.evidence=[...oldPrefix,...extras];
 if(!same(pin(proof),c.repaired_plan))throw Error("Only exact reviewed ordering repair is selected");
 const originalInstallations=clone(proof.phase_nine_seventh_carry625_staging.source_control_installations);
 const currentInstallations=walk(clone(originalInstallations));
 const expectedInstallations=clone(originalInstallations);
 expectedInstallations[6].control_path=rename(expectedInstallations[6].control_path);
 if(originalInstallations.length!==9||currentInstallations[6].role!=="current_sixth_carry625_input_and_future_result_intake"||!same(currentInstallations,expectedInstallations)||currentInstallations[6].control_path===originalInstallations[6].control_path)throw Error("Only the exact current physical validator alias is rebound");
 proof.phase_nine_seventh_carry625_staging.source_control_installations=currentInstallations;
 const proofPin=pin(proof),stat=walk(clone(b.static));
 const proofRows=stat.bundle_files.filter(x=>x.path==="bundle/proof_plan.json");if(proofRows.length!==1)throw Error("One proof-plan bundle member required");
 Object.assign(proofRows[0],{sha256:proofPin.sha256,bytes:proofPin.bytes});
 if(stat.bundle_bytes!==stat.bundle_files.reduce((n,x)=>n+x.bytes,0)||stat.bundle_file_count!==18)throw Error("Unchanged exact bundle bounds");
 const staticPin=pin(stat),outer=walk(clone(b.outer));
 if(stat.input_checkpoint_prefix!==outer.staging.input_checkpoint_prefix)throw Error("One exact current physical checkpoint prefix");
 outer.staging.proof_plan={...outer.staging.proof_plan,sha256:proofPin.sha256,bytes:proofPin.bytes};
 outer.staging.static_inputs={...outer.staging.static_inputs,sha256:staticPin.sha256,bytes:staticPin.bytes};
 let driver=b.driver;const driverGroups=[];
 function replace(text,groups,before,after,label,expected){const at=[];let p=0;while((p=text.indexOf(before,p))>=0){at.push(p);p+=before.length;}if(!before||!at.length||(expected!==undefined&&at.length!==expected))throw Error("Exact region "+label);const aa=at.map((p,i)=>p+i*(after.length-before.length));let out="",q=0;for(const p of at){out+=text.slice(q,p)+after;q=p+before.length;}out+=text.slice(q);groups.push({label,before,after,before_offsets:at,after_offsets:aa,count:at.length});return out;}
 for(const g of c.identity_groups)if(driver.includes(g.before))driver=replace(driver,driverGroups,g.before,g.after,g.label);
 for(const[name,value]of Object.entries({STATIC_INPUTS:outer.staging.static_inputs,STAGING:outer.staging,BUNDLE_BINDINGS:stat.bundle_files})){const current=P.extract(driver,name);driver=replace(driver,driverGroups,current.raw,P.dump(value),"complete constant "+name,1);}
 const driverPin=pin(driver);outer.runner={...outer.runner,sha256:driverPin.sha256,bytes:driverPin.bytes};const outerPin=pin(outer);
 let workflow=b.workflow;const workflowGroups=[];
 for(const g of c.identity_groups)if(workflow.includes(g.before))workflow=replace(workflow,workflowGroups,g.before,g.after,g.label);
 workflow=replace(workflow,workflowGroups,"name: E8 Phase-nine Seventh Sixth-on-Carry625 source preparation 02","name: E8 Phase-nine Seventh Sixth-on-Carry625 source preparation 03","preparation title",1);
 for(const [oldp,newp,label]of [[c.failed_driver,driverPin,"driver"],[c.failed_outer,outerPin,"outer plan"]]){
  const digestCount=workflow.split(oldp.sha256).length-1;if(digestCount!==c.workflow_digest_counts[label])throw Error("Exact inherited workflow digest count "+label);
  if(digestCount)workflow=replace(workflow,workflowGroups,oldp.sha256,newp.sha256,label+" digest",digestCount);
  if(oldp.bytes!==newp.bytes)workflow=replace(workflow,workflowGroups,String(oldp.bytes),String(newp.bytes),label+" byte guard",1);
 }
 function apply(text,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.after:g.before,to=reverse?g.before:g.after,at=reverse?g.after_offsets:g.before_offsets;for(const p of [...at].reverse()){if(text.slice(p,p+from.length)!==from)throw Error("Inverse exact region "+g.label);text=text.slice(0,p)+to+text.slice(p+from.length);}}return text;}
 if(apply(b.driver,driverGroups,false)!==driver||apply(driver,driverGroups,true)!==b.driver||apply(b.workflow,workflowGroups,false)!==workflow||apply(workflow,workflowGroups,true)!==b.workflow)throw Error("Whole executable inverse");
 function diff(a,z,path=[]){if(same(a,z))return[];if(a&&z&&typeof a==="object"&&typeof z==="object"&&Array.isArray(a)===Array.isArray(z)&&(!Array.isArray(a)||a.length===z.length)){let out=[];for(const k of new Set([...Object.keys(a),...Object.keys(z)])){const ap=Object.prototype.hasOwnProperty.call(a,k),zp=Object.prototype.hasOwnProperty.call(z,k);if(ap&&zp)out=out.concat(diff(a[k],z[k],[...path,Array.isArray(a)?Number(k):k]));else out.push({path:[...path,k],before_present:ap,after_present:zp,...(ap?{before:a[k]}:{}),...(zp?{after:z[k]}:{})});}return out;}return[{path,before_present:true,after_present:true,before:a,after:z}];}
 const jsonInverses={};for(const[name,value]of Object.entries({proof_plan:proof,static:stat,outer}))jsonInverses[name]={before:pin(b[name]),after:pin(value),groups:diff(b[name],value)};
 return{driver,workflow,outer,static:stat,proof_plan:proof,descriptor:clone(b.descriptor),pins:{driver:driverPin,workflow:pin(workflow),outer:outerPin,static:staticPin,proof_plan:proofPin,descriptor:pin(b.descriptor)},driver_groups:driverGroups,workflow_groups:workflowGroups,json_inverses:jsonInverses};
})