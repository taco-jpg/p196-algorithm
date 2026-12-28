(function GenerateSeventhPrepare02(b,c,H,G,P){
 const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,z)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(z)),json=x=>JSON.stringify(x,null,2)+"\n",pin=x=>G.textPin(typeof x==="string"?x:json(x));
 if(!c.review||!c.review_checks||!c.review_custody||!c.review_guard_before||!c.review_guard_after)throw Error("Current SOURCE02 genuine-review binding is required");
 const rename=s=>c.path_groups.reduce((v,g)=>v.split(g.before).join(g.after),s);
 const walk=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(walk):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,walk(v)])):x;
 const desc=walk(clone(b.descriptor)),target=desc.targets[0];
 if(desc.targets.length!==1||target.module!==c.module||c.public_endpoints.length!==2)throw Error("sole target");
 Object.assign(target,{git_blob:c.source.git_blob,sha256:c.source.sha256,bytes:c.source.bytes});
 target.intended_types=target.intended_types.map(v=>{const e=c.public_endpoints.find(x=>x.name===v.endpoint);if(!e||e.header!==v.statement)throw Error("public type "+v.endpoint);return{...v,start_utf16:e.start_utf16,type_end_utf16:e.type_end_utf16};});
 Object.assign(desc,{source_packet:c.source_packet,source_api:c.source_api,source_dependencies:c.source_dependencies,current_source_review:c.review,current_source_checks:c.review_checks,current_source_whole_checks:c.review_whole_checks,current_source_detached_checks:c.review_detached_checks,source_author_custody:c.source_author_custody,source_peer_final_custody_locator:c.review_custody,source_peer_final_custody_qualification:c.review_custody_qualification});
 const descriptorPin=pin(desc);
 const stage=walk(clone(b.outer.staging));
 const named={source_packet:c.source_packet,source_api:c.source_api,source_dependencies:c.source_dependencies,source_review:c.review,source_checks:c.review_checks,source_author_custody:c.source_author_custody,closed_source_descriptor:descriptorPin};
 for(const[k,v]of Object.entries(named)){if(!stage[k])throw Error("stage "+k);stage[k]={path:stage[k].path,...v};}
 for(const x of c.extra_review_files)stage[x.key]={path:x.path,...x.pin};
 stage.original_bundle_members=c.bundle_count;stage.fresh_write_count=c.fresh_write_count;
 const bundlePins=clone(c.baseline_bundle_pins);
 bundlePins["source/"+c.module.replaceAll(".","/")+".lean"]=c.source;
 for(const[k,v]of Object.entries(named))bundlePins[stage[k].path]=v;
 for(const x of c.extra_review_files)bundlePins[x.path]=x.pin;
 stage.evidence_copies=stage.evidence_copies.map(e=>{const p=bundlePins[e.bundle_path];if(!p)throw Error("bundle evidence "+e.bundle_path);return{...e,sha256:p.sha256,bytes:p.bytes};});
 const evidencePrefix=stage.evidence_copies[0].path.slice(0,stage.evidence_copies[0].path.lastIndexOf("/")+1);
 for(const x of c.extra_review_files)stage.evidence_copies.push({bundle_path:x.path,path:evidencePrefix+x.path.replaceAll("/","__"),sha256:x.pin.sha256,bytes:x.pin.bytes});
 const proof=walk(clone(b.proof_plan));
 Object.assign(proof.modules[c.module],{path:target.path,sha256:c.source.sha256,bytes:c.source.bytes});
 proof.evidence=proof.evidence.map(e=>{const n=stage.evidence_copies.find(x=>x.path===e.path);return n?{...e,sha256:n.sha256,bytes:n.bytes}:e;});
 proof.evidence=[...proof.evidence.slice(0,465),...[...stage.evidence_copies,...stage.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))];
 const ps=proof.phase_nine_seventh_carry625_staging;
 ps.current_source_review=stage.source_review;ps.current_source_checks=stage.source_checks;ps.current_source_whole_checks=stage.source_whole_checks;ps.current_source_detached_checks=stage.source_detached_checks;ps.actual_metadata=stage.actual_metadata;ps.source_control_installations=stage.source_control_bindings;
 const proofPin=pin(proof);stage.proof_plan={...stage.proof_plan,sha256:proofPin.sha256,bytes:proofPin.bytes};bundlePins["proof_plan.json"]=proofPin;
 const stat=walk(clone(b.static));
 stat.bundle_files=stat.bundle_files.map(e=>{const p=bundlePins[e.path.slice(7)];if(!p)throw Error("static "+e.path);return{...e,sha256:p.sha256,bytes:p.bytes};});
 for(const x of c.extra_review_files)stat.bundle_files.push({path:"bundle/"+x.path,sha256:x.pin.sha256,bytes:x.pin.bytes});
 stat.bundle_file_count=c.bundle_count;
 stat.bundle_bytes=stat.bundle_files.reduce((n,e)=>n+e.bytes,0);
 if(stat.bundle_files.length!==c.bundle_count||stat.bundle_file_count!==c.bundle_count)throw Error("static count");
 const staticPin=pin(stat);stage.static_inputs={...stage.static_inputs,sha256:staticPin.sha256,bytes:staticPin.bytes};
 const outer=walk(clone(b.outer));outer.staging=stage;
 let driver=b.driver;const groups=[];
 function replace(before,after,label,expected){const at=[];let q=0;while((q=driver.indexOf(before,q))>=0){at.push(q);q+=before.length;}if(!before||!at.length||(expected!==undefined&&at.length!==expected))throw Error("driver group "+label);const afterAt=at.map((p,i)=>p+i*(after.length-before.length));let out="",cursor=0;for(const p of at){out+=driver.slice(cursor,p)+after;cursor=p+before.length;}out+=driver.slice(cursor);groups.push({label,before,after,before_offsets:at,after_offsets:afterAt,count:at.length});driver=out;}
 for(const g of c.path_groups)if(driver.includes(g.before))replace(g.before,g.after,g.label);
 for(const[n,v]of Object.entries({STATIC_INPUTS:stage.static_inputs,STAGING:stage,BUNDLE_BINDINGS:stat.bundle_files,TARGET_BINDINGS:proof.modules})){const x=P.extract(driver,n);replace(x.raw,P.dump(v),"constant "+n,1);}
 replace(c.review_guard_before,c.review_guard_after,"current SOURCE02 genuine review and custody predicates",1);
 replace('manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 16','manifest["bundle_file_count"] == len(manifest["bundle_files"]) == '+c.bundle_count,"exact bundle count",1);
 replace("Exact 16-input copy readback differs","Exact "+c.bundle_count+"-input copy readback differs","bundle copy diagnostic",1);
 replace('len(prepared) == len({name for name, _ in prepared}) == 19','len(prepared) == len({name for name, _ in prepared}) == '+c.fresh_data_writes,"exact data-write count",1);
 replace('STAGING["fresh_write_count"] == 28','STAGING["fresh_write_count"] == '+c.fresh_write_count,"exact total-write count",1);
 const driverPin=pin(driver);outer.runner={...outer.runner,sha256:driverPin.sha256,bytes:driverPin.bytes};
 const outerPin=pin(outer);
 let workflow=b.workflow;const wfGroups=[];
 function wreplace(before,after,label){const at=[];let q=0;while((q=workflow.indexOf(before,q))>=0){at.push(q);q+=before.length;}if(!before||!at.length)throw Error("workflow group "+label);const afterAt=at.map((p,i)=>p+i*(after.length-before.length));let out="",cursor=0;for(const p of at){out+=workflow.slice(cursor,p)+after;cursor=p+before.length;}out+=workflow.slice(cursor);wfGroups.push({label,before,after,before_offsets:at,after_offsets:afterAt,count:at.length});workflow=out;}
 for(const g of c.path_groups)if(workflow.includes(g.before))wreplace(g.before,g.after,g.label);
 const reviewSelector="            /"+c.checkpoint+"/bundle/reviews/SEVENTH_SOURCE_CHECKS.json";
 wreplace(reviewSelector,reviewSelector+c.extra_review_files.map(x=>"\n            /"+c.checkpoint+"/bundle/"+x.path).join(""),"two complete root canonical review inputs");
 wreplace("name: E8 Phase-nine Seventh Sixth-on-Carry625 source preparation 01","name: E8 Phase-nine Seventh Sixth-on-Carry625 source preparation 02","workflow title");
 for(const [oldp,newp,label]of [[c.baseline_driver_pin,driverPin,"driver"],[c.baseline_outer_pin,outerPin,"outer plan"]]){
  if(workflow.includes(oldp.sha256))wreplace(oldp.sha256,newp.sha256,label+" digest");
  const count=(workflow.match(new RegExp("\\b"+oldp.bytes+"\\b","g"))||[]).length;
  if(count)wreplace(String(oldp.bytes),String(newp.bytes),label+" byte count");
 }
 function apply(text,gs,reverse=false){for(const g of reverse?[...gs].reverse():gs){const from=reverse?g.after:g.before,to=reverse?g.before:g.after,at=reverse?g.after_offsets:g.before_offsets;for(const p of [...at].reverse()){if(text.slice(p,p+from.length)!==from)throw Error("inverse region "+g.label);text=text.slice(0,p)+to+text.slice(p+from.length);}}return text;}
 if(apply(b.driver,groups)!==driver||apply(driver,groups,true)!==b.driver||apply(b.workflow,wfGroups)!==workflow||apply(workflow,wfGroups,true)!==b.workflow)throw Error("complete text inverse");
 function diff(x,y,path=[]){if(same(x,y))return[];if(x&&y&&typeof x==="object"&&typeof y==="object"&&Array.isArray(x)===Array.isArray(y)&&(!Array.isArray(x)||x.length===y.length)){const out=[];for(const k of new Set([...Object.keys(x),...Object.keys(y)])){const ap=Object.prototype.hasOwnProperty.call(x,k),bp=Object.prototype.hasOwnProperty.call(y,k);if(ap&&bp)out.push(...diff(x[k],y[k],[...path,Array.isArray(x)?Number(k):k]));else out.push({path:[...path,k],before_present:ap,after_present:bp,...(ap?{before:x[k]}:{}),...(bp?{after:y[k]}:{})});}return out;}return[{path,before_present:true,after_present:true,before:x,after:y}];}
 const jsonInverses={};for(const[name,current]of Object.entries({descriptor:desc,proof_plan:proof,static:stat,outer}))jsonInverses[name]={before:pin(b[name]),after:pin(current),groups:diff(b[name],current)};
 return{driver,workflow,outer,static:stat,proof_plan:proof,descriptor:desc,bundle_pins:bundlePins,pins:{driver:driverPin,workflow:pin(workflow),outer:outerPin,static:staticPin,proof_plan:proofPin,descriptor:descriptorPin},driver_groups:groups,workflow_groups:wfGroups,json_inverses:jsonInverses};
})