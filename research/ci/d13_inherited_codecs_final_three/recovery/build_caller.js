async function buildCodecsThreeCaller(){
 const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")"),m=load("codecs_three_metadata"),old=load("binary03_source_pins"),ctx=load("binary03_context548");
 const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];const ck=(n,p)=>{checks.push({name:n,pass:!!p});if(!p)throw Error(n);};
 const c=clone(old),art=m.artifacts,archive=clone(load("binary03_archive_rows"));
 const base="research/results/d13-inherited-codecs-source03-run51890166510";
 const finalArchive=[{path:base+"/HANDOFF.json",...load("binary03_complete_publication").handoff},{path:base+"/PATH_RECEIPT.json",blob:"cf4b1930075b27437fe3b73283a563a993029dd2",sha256:"2cba14acf58df79231366e8c7606ba1dff546740d130de88723e047d28b5d7ea",bytes:13898}];
 for(const r of finalArchive)if(!archive.some(x=>x.path===r.path))archive.push(r);
 ck("archive67",archive.length===67);
 const rows=new Map();
 function add(r){if(!r?.path||!r.blob||!r.sha256||!Number.isInteger(r.bytes))throw Error("Incomplete public row "+JSON.stringify(r));const p=rows.get(r.path);if(p&&!same([p.blob,p.sha256,p.bytes],[r.blob,r.sha256,r.bytes]))throw Error("Row conflict "+r.path);rows.set(r.path,{...r,mode:r.mode||"100644"});}
 for(const r of archive)add(r);
 for(const r of Object.values(art))add(r);
 add(m.base_caller);add(m.base_context);add(m.base_helper);
 c.schema="p196-inherited-codecs-final-three-native-plan.v1";
 c.status="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT";
 c.branch=m.branch;c.parent_commit=m.parent_receipt;c.original_source_commit="58b9cdec240590ffa13eaddb446545c07533fcb8";
 c.verified_dependency_count=548;c.lane=m.lane;c.target_order=clone(m.target_order);c.targets=clone(m.targets);
 c.target_reachable_project_dependencies=clone(m.reachable);c.target_reachable_project_dependency_count=m.reachable.length;
 c.scope="Compile repaired Ninth SOURCE03 and the unchanged TripleZero and HighTail codecs, sixteen audits. Copy all548 actual accepted pairs including Binary SOURCE03. Preserve original failed masters and unstarted targets. No accepted proof replay, new object intake, query, monitor, solver or formatter execution.";
 c.historical_source03_remaining4_target_order=clone(old.target_order);
 c.historical_source03_remaining4_source_split=clone(old.source_split);
 c.historical_source03_remaining4_current_source_factoring=clone(old.current_source_factoring);
 c.historical_source03_remaining4_copy_plan=clone(old.copy_plan);
 c.historical_source03_remaining4_groups=clone(old.accepted_after241_groups);
 c.base547_context=clone(m.base_context);c.base547_original_caller=clone(m.base_caller);c.base547_restoration_helper=clone(m.base_helper);
 c.accepted_context=clone(art["CONTEXT548.json"]);c.restoration_helper=clone(art["restore_accepted548.py"]);c.copy_plan=clone(art["COPY_PLAN.json"]);
 c.accepted_after241_groups=[clone(load("binary03_copy_group"))];
 c.modules=clone(ctx.modules);c.files=clone(m.expected_files);c.controller_sha256=art["gate.py"].sha256;
 c.source_split={version:"ninth-source03-plus-original-unstarted2",target_count:3,audits:16,source_manifest:clone(art["SOURCE_MANIFEST.json"]),only_ninth_proof_body_changes:true};
 c.current_source_factoring={status:"SOURCE_API_REVIEWED_NATIVE_PENDING",accepted_dependencies:548,target_count:3,imported_audits:16,source_peers:[art["source_peers/ninth_source03.json"],art["source_peers/triple.json"],art["source_peers/high.json"]],controller_delta:clone(art["CONTROLLER_DELTA.json"]),actual_binary_adoption:clone(art["GROUP_ADOPTION.json"])};
 c.original_source03_partial_attempt={source_commit:"58b9cdec240590ffa13eaddb446545c07533fcb8",receipt_commit:m.parent_receipt,run_id:51890166510,job_id:160429482316,status:"failed",accepted:[old.target_order[0]],failed:old.target_order[1],unstarted:old.target_order.slice(2),full_intake:clone(art["accepted/binary/FULL_INTAKE.json"]),original_byte_receipt:clone(art["accepted/binary/BYTE_RECEIPT.json"])};
 for(const r of rows.values()){
  const p={sha256:r.sha256,bytes:r.bytes};if(c.public_files[r.path])ck("same_existing_public:"+r.path,same(c.public_files[r.path],p));else c.public_files[r.path]=p;
 }
 for(const [k,p] of Object.entries(old.public_files))ck("old_public_preserved:"+k,same(c.public_files[k],p));
 ck("accepted_modules548",Object.keys(c.modules).length===548);ck("input_files1279",Object.keys(c.files).length===1279);
 ck("source_count3",c.target_order.length===3&&Object.keys(c.targets).length===3);
 ck("audits16",c.target_order.reduce((a,n)=>a+c.targets[n].endpoints.length,0)===16);
 ck("accepted_binary_excluded",!c.targets[old.target_order[0]]&&!!c.modules[old.target_order[0]]);
 ck("original_interrupted_attempts_exact",same(c.interrupted_native_attempts,old.interrupted_native_attempts));
 ck("old_callers_exact",same(c.base545_original_caller,old.base545_original_caller)&&same(c.base541_original_caller,old.base541_original_caller));
 ck("old_runtime_exact",same(ctx.runtime,load("binary03_actual_context547").runtime));
 ck("ready_literal",load("codecs_three_control_gate.py_text").includes("c['status'] == '"+c.status+"'"));
 const raw=JSON.stringify(c,null,2)+"\n",oldRaw=load("binary03_source_pins_text");
 ck("old_canonical_json_exact",JSON.stringify(old,null,2)+"\n"===oldRaw);
 const ops=[];
 function diff(a,b,path=[]){
  if(same(a,b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   const ak=Object.keys(a),bk=Object.keys(b);
   for(let i=ak.length-1;i>=0;i--){const k=ak[i];if(!Object.hasOwn(b,k))ops.push({op:"remove",path:[...path,k],before:a[k],index:i});}
   for(let i=0;i<bk.length;i++){const k=bk[i];if(!Object.hasOwn(a,k))ops.push({op:"add",path:[...path,k],after:b[k],index:i});else diff(a[k],b[k],[...path,k]);}
  }else ops.push({op:"replace",path,before:a,after:b});
 }
 diff(old,c);
 function apply(doc,o,inverse){
  let op=o.op,before=o.before,after=o.after;if(inverse){op=op==="add"?"remove":op==="remove"?"add":"replace";[before,after]=[after,before];}
  let p=doc;for(const k of o.path.slice(0,-1))p=p[k];const k=o.path.at(-1);
  if(op==="replace"){if(!same(p[k],before))throw Error("replace mismatch "+o.path.join("/"));p[k]=clone(after);}
  else if(op==="remove"){if(!same(p[k],before))throw Error("remove mismatch "+o.path.join("/"));delete p[k];}
  else{if(Object.hasOwn(p,k))throw Error("add collision");const e=Object.entries(p);e.splice(o.index,0,[k,clone(after)]);for(const n of Object.keys(p))delete p[n];for(const[n,v]of e)p[n]=v;}
 }
 const forward=clone(old);for(const o of ops)apply(forward,o,false);ck("all_forward_operations_exact",JSON.stringify(forward,null,2)+"\n"===raw);
 const inverse=clone(c);for(const o of [...ops].reverse())apply(inverse,o,true);ck("all_inverse_operations_exact",JSON.stringify(inverse,null,2)+"\n"===oldRaw);
 await P("codecs_three_caller",raw);
 const pin={path:m.package+"/source_pins_remaining.json",...load("codecs_three_caller_identity"),mode:"100644",role:"exact_three_target_caller"};
 const delta={schema:"p196-codecs-final-three-caller-delta.v1",status:"PASS_PREPARATION_ONLY",original:m.base_caller,current:pin,operations:ops,operation_count:ops.length,forward_exact:true,inverse_exact:true,old_module_records:547,old_public_pins:Object.keys(old.public_files).length,preserved_public_pins:Object.keys(old.public_files).length,current_public_pins:Object.keys(c.public_files).length,checks_count:checks.length,checks};
 await P("codecs_three_pins_delta",JSON.stringify(delta,null,2)+"\n");
 m.artifacts["source_pins_remaining.json"]=pin;m.artifacts["PINS_DELTA.json"]={path:m.package+"/PINS_DELTA.json",...load("codecs_three_pins_delta_identity"),mode:"100644",role:"ordered_exact_caller_delta"};
 m.counts.current_public_pins=Object.keys(c.public_files).length;store("codecs_three_metadata",m);store("codecs_three_public_addition_rows",[...rows.values()]);store("codecs_three_caller_checks",checks);
 return {caller:pin,delta:m.artifacts["PINS_DELTA.json"],checks:checks.length,operations:ops.length,counts:m.counts};
}
