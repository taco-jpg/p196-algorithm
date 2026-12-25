function finalizeCohortPinsWorkflow(d,basePins,basePinsRaw,baseWorkflow,baseBindings,commonRows,runtimeBindings,H){
 function assert(v,m){if(!v)throw Error(m);}
 const j=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v));
 function deltaJson(a,b){
  const ops=[],work=clone(a);
  function get(path){let x=work;for(const k of path)x=x[k];return x;}
  function edit(op,back=false){
   const par=get(op.path.slice(0,-1)),key=op.path.at(-1),has=back?op.before_present:op.after_present,val=back?op.before:op.after;
   const index=back?op.before_index:op.after_index,keys=Object.keys(par),i=keys.indexOf(key);
   if(i>=0)keys.splice(i,1);
   if(has)keys.splice(index,0,key);
   const values={...par};if(has)values[key]=clone(val);else delete values[key];
   for(const k of Object.keys(par))delete par[k];for(const k of keys)par[k]=values[k];
  }
  function walk(path,aa,bb){
   if(JSON.stringify(aa)===JSON.stringify(bb))return;
   if(aa&&bb&&typeof aa==="object"&&typeof bb==="object"&&!Array.isArray(aa)&&!Array.isArray(bb)){
    for(const k of Object.keys(aa))if(!(k in bb)){const par=get(path),op={path:path.concat(k),before_present:true,after_present:false,before:clone(par[k]),before_index:Object.keys(par).indexOf(k)};ops.push(op);edit(op);}
    for(const k of Object.keys(bb)){const par=get(path);if(!(k in par)){const op={path:path.concat(k),before_present:false,after_present:true,after:clone(bb[k]),after_index:Object.keys(bb).indexOf(k)};ops.push(op);edit(op);}else walk(path.concat(k),par[k],bb[k]);}
   }else{const par=get(path.slice(0,-1)),ix=Object.keys(par).indexOf(path.at(-1)),op={path,before_present:true,after_present:true,before:clone(aa),after:clone(bb),before_index:ix,after_index:ix};ops.push(op);edit(op);}
  }
  walk([],work,b);
  assert(j(work)===j(b),"pins exact forward");
  for(const op of [...ops].reverse()){const present=Object.prototype.hasOwnProperty.call(get(op.path.slice(0,-1)),op.path.at(-1));assert(present===op.after_present,"reverse presence");if(present)assert(JSON.stringify(get(op.path))===JSON.stringify(op.after),"reverse value");edit(op,true);}
  assert(j(work)===j(a),"pins exact inverse");
  return ops;
 }
 const p=d.pins,cfg=d.config,rows=[...commonRows,...d.new_public_rows.filter(r=>r.path.startsWith(cfg.package+"/"))];
 const names={gate:"gate.py",report:"make_report.py",publisher:"publish_lane.py",controller_delta:"CONTROLLER_DELTA.json",source_preparation:"SOURCE_PREPARATION.json"};
 for(const[k,b]of Object.entries(runtimeBindings))rows.push({path:cfg.package+"/"+names[k],...b});
 const unique=new Map;for(const r of rows){const o=unique.get(r.path);assert(!o||JSON.stringify(o)===JSON.stringify(r),"path conflict");unique.set(r.path,r);}
 for(const r of unique.values()){
  const pin={sha256:r.sha256,bytes:r.bytes};assert(!p.public_files[r.path]||JSON.stringify(p.public_files[r.path])===JSON.stringify(pin),"inherited path mismatch");
  p.public_files[r.path]=pin;
 }
 p.controller_sha256=runtimeBindings.gate.sha256;p.new_target_preparation={path:cfg.package+"/SOURCE_PREPARATION.json",...runtimeBindings.source_preparation};
 for(const[n,v]of Object.entries(basePins.public_files))assert(JSON.stringify(p.public_files[n])===JSON.stringify(v),"old public pin");
 assert(p.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT","status");
 assert(p.controller_sha256===p.public_files[cfg.package+"/gate.py"].sha256,"triple gate hash");
 assert(j(basePins)===basePinsRaw,"baseline pins serialization");
 const pinsRaw=j(p),pinsHash=H(pinsRaw),operations=deltaJson(basePins,p);
 const pinsDelta={schema:"p196-original-saved-six-cohort-pins-delta.v1",status:"EXACT_FORWARD_AND_REVERSE",baseline:baseBindings.pins,result:pinsHash,operations,forward_exact:true,reverse_exact:true,insertion_indices_preserved:true,old_public_files_preserved:Object.keys(basePins.public_files).length,accepted_modules:269,accepted_files:718,new_targets:cfg.target_count};
 const wc=[],hyp=cfg.id.replace("_","-");let workflow=baseWorkflow;
 const changes=[
 ["research-d13-original-saved-six-initial-ci","research-d13-original-saved-six-"+hyp+"-ci"],
 ["research/d13-original-saved-six-initial-ci",cfg.branch],
 ["research/ci/d13_original_saved_six_initial",cfg.package],
 ["research/checkpoints/d13-original-saved-six-initial/","research/checkpoints/d13-original-saved-six-"+hyp+"/"],
 ["lane: initial","lane: "+cfg.lane],
 [baseBindings.pins.sha256,pinsHash.sha256],
 ["d13-original-saved-six-initial-",cfg.output_prefix],
 [baseBindings.report.sha256,runtimeBindings.report.sha256],
 [baseBindings.publisher.sha256,runtimeBindings.publisher.sha256],
 [baseBindings.controller_delta.sha256,runtimeBindings.controller_delta.sha256],
 ["Verify original saved-six data and first four proof blocks","Verify original saved-six "+cfg.id+" proof cohort"]
 ];
 for(const[before,after]of changes){const count=workflow.split(before).length-1;assert(count>0,"workflow match "+before);workflow=workflow.split(before).join(after);wc.push({before,after,count});}
 const oldLines=baseWorkflow.split("\n"),newLines=workflow.split("\n");assert(oldLines.length===newLines.length,"workflow line count");
 const lineOps=[];for(let i=0;i<oldLines.length;i++)if(oldLines[i]!==newLines[i])lineOps.push({line:i+1,before:oldLines[i],after:newLines[i]});
 const forward=oldLines.slice();for(const op of lineOps){assert(forward[op.line-1]===op.before,"workflow line before");forward[op.line-1]=op.after;}assert(forward.join("\n")===workflow,"workflow line forward");
 const reverse=newLines.slice();for(const op of [...lineOps].reverse()){assert(reverse[op.line-1]===op.after,"workflow line after");reverse[op.line-1]=op.before;}assert(reverse.join("\n")===baseWorkflow,"workflow line reverse");
 assert(workflow.includes("timeout-minutes: 165")&&workflow.includes("timeout-minutes: 155"),"workflow caps");
 assert(workflow.includes("matrix")&&workflow.includes("fail-fast: false"),"workflow topology");
 const workflowDelta={schema:"p196-original-saved-six-cohort-workflow-delta.v1",status:"EXACT_FORWARD_AND_REVERSE",baseline:baseBindings.workflow,result:H(workflow),operations:lineOps,recorded_global_edits:wc,forward_exact:true,reverse_exact:true,proof_retries:0};
 return{pins:p,pinsRaw,pinsDelta,workflow,workflowDelta,newPublicRows:[...unique.values()]};
}
