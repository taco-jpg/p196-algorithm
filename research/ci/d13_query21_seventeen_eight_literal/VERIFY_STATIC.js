function verifyLiteral21Packet(){
 const checks=[],ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const H=eval("("+load("p196_hash_utf8_function")+")"),c=load("packet_l21_caller"),old=load("packet_l21_base_caller"),ctx=load("packet_l21_context329"),base=load("packet_l21_context326"),mod=load("packet_l21_source_handoff").module,target=c.targets[mod],w=load("packet_l21_wrapper_text"),gate=load("packet_l21_gate_text"),wf=load("packet_l21_workflow_text");
 ok("329/838/839 scope",Object.keys(ctx.modules).length===329&&Object.keys(ctx.files).length===838&&Object.keys(c.files).length===839&&c.verified_dependency_count===329);
 ok("single fresh target",eq(c.target_order,[mod])&&Object.keys(c.targets).length===1&&!ctx.modules[mod]);
 ok("17 audit selectors",target.endpoints.length===17&&eq(target.endpoints,Array.from(load("packet_l21_audit_text").matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1])));
 ok("exact emitted source",target.source_blob===load("packet_l21_source_identity").blob&&target.source_sha256===load("packet_l21_source_identity").sha256&&target.source_bytes===56410);
 ok("source header imports",eq(target.imports,Array.from(load("packet_l21_source_text").matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1])));
 ok("exact actual context",eq(c.modules,ctx.modules)&&eq(ctx.runtime,base.runtime));
 for(const [name,row]of Object.entries(base.modules))ok("old module "+name,eq(ctx.modules[name],row));
 for(const [name,pin]of Object.entries(base.files))ok("old file "+name,eq(ctx.files[name],pin));
 for(const [path,pin]of Object.entries(old.public_files))ok("old public pin "+path,eq(c.public_files[path],pin));
 ok("old4345/current4568 pins",Object.keys(old.public_files).length===4345&&Object.keys(c.public_files).length===4568);
 for(const [path,pin]of Object.entries(load("packet_l21_materials")))ok("material pin "+path,eq(c.public_files[path],{sha256:pin.sha256,bytes:pin.bytes})&&pin.bytes<=33554432);
 ok("unchanged original326 caller/helper bindings",eq(c.base326_context,old.accepted_context)&&eq(c.base326_restoration_helper,old.restoration_helper)&&c.base326_plan.blob===load("packet_l21_base_caller_identity").blob);
 ok("original delegate source slots",eq(c.historical_literal20_source_order,old.target_order)&&eq(c.historical_literal20_source_targets,old.targets));
 const extra=Object.keys(ctx.modules).filter(n=>!base.modules[n]);
 ok("exact three accepted additions",eq(extra,c.accepted_after326_groups.map(e=>e.group.modules[0])));
 for(const e of c.accepted_after326_groups){
  const label=e.label,g=e.group,original=load("packet_l21_"+label+"_group"),input=load(label==="literal"?"packet_l21_context326":label==="packing"?"packet_l21_packing_input545":"packet_l21_support_input550");
  const m=load("packet_l21_"+label+"_strict_object_verification_json"),p=load("packet_l21_"+label+"_source_pins_json"),t=load("packet_l21_"+label+"_target_0_json"),name=g.modules[0],row=ctx.modules[name],spec=g.pairs[name];
  ok(label+" selected one actual pair",g.modules.length===1&&original.modules.includes(name)&&eq(Object.fromEntries(Object.entries(g).filter(([k])=>k!=="modules")),Object.fromEntries(Object.entries(original).filter(([k])=>k!=="modules"))));
  ok(label+" complete original input",eq(m.modules,p.modules)&&eq(m.modules,input.modules)&&Object.keys(m.modules).length===g.original_dependency_count);
  ok(label+" original group status/source/order/completion",m.status===g.original_master_status&&m.source_commit===g.original_source_commit&&eq(p.target_order,e.original_target_order)&&eq(m.completed_targets,e.original_completed_targets));
  ok(label+" original receipt identity",g.original_receipt_commit===row.provenance.receipt_commit&&g.original_source_commit===row.provenance.source_commit);
  for(const [n,r]of Object.entries(input.modules))if(ctx.modules[n])ok(label+" shared full row "+n,eq(ctx.modules[n],r));
  ok(label+" selected original passed",eq(m.targets[name],t)&&t.status==="passed"&&t.stage==="complete"&&t.source_unchanged&&t.object_unchanged&&t.strict_object_and_replayed_object_identical);
  ok(label+" actual pair hashes",t.source_sha256===row.source_sha256&&t.object_sha256===row.object_sha256&&spec.source.sha256===row.source_sha256&&spec.object_sha256===row.object_sha256&&spec.object_bytes===row.object_bytes&&spec.encoded_object.blob===row.provenance.encoded_object_blob);
  ok(label+" full master and selected target hashes",g.master_sha256===load("packet_l21_"+label+"_strict_object_verification_json_identity").sha256&&row.provenance.target_sha256===load("packet_l21_"+label+"_target_0_json_identity").sha256);
  for(const [key,n]of [["build","strict_build_0_json"],["replay","official_same_object_replay_0_json"],["endpoint_audit","audit_imported_endpoints_0_json"]]){
   const a=t[key];ok(label+" "+key+" original action",eq(a,load("packet_l21_"+label+"_"+n))&&m.actions.some(z=>eq(z,a)));
   ok(label+" "+key+" success and limits",a.exit_code===0&&a.status==="passed"&&!a.wall_timeout&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"&&a.cpu_affinity.length===1);
  }
  const evidence=g.evidence.map((x,i)=>({pin:x,data:load("packet_l21_"+label+"_evidence_"+i)})),byte=evidence.find(x=>/BYTE/i.test(x.pin.path));
  ok(label+" preserved byte receipt",!!byte&&/PASS|VERIFIED|ACCEPTED|COMPLETE/.test(byte.data.status));
  ok(label+" original input pinned",e.original_input_context.sha256===load((label==="literal"?"packet_l21_context326":label==="packing"?"packet_l21_packing_input545":"packet_l21_support_input550")+"_identity").sha256);
 }
 const expectedFiles={...ctx.files,[target.source]:{sha256:target.source_sha256,bytes:target.source_bytes}};
 ok("exact initial file map",eq(c.files,expectedFiles));
 const closure=new Set();function visit(n){ok("accepted dependency exists "+n,!!ctx.modules[n]);if(closure.has(n))return;closure.add(n);for(const d of ctx.modules[n].imports)if(d.startsWith("P196."))visit(d);}target.imports.forEach(visit);
 ok("182 exact accepted closure",closure.size===182&&eq(Array.from(closure).sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===182);
 const funcs=s=>{const a=Array.from(s.matchAll(/^def (\w+)\(/gm));return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
 const f0=funcs(load("packet_l21_base_gate_text")),f1=funcs(gate),names=["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"];
 for(const n of names)ok("unchanged proof routine "+n,f0[n]===f1[n]);
 ok("validate_plan count-only",f0.validate_plan.replace("== 326","== 329")===f1.validate_plan);
 ok("canonical caller status",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"&&gate.includes("assert c['status'] == '"+c.status+"'"));
 ok("gate context/controller binding",gate.includes(load("packet_l21_context329_identity").sha256)&&c.controller_sha256===load("packet_l21_gate_identity").sha256);
 ok("namespace/source constants",gate.includes(target.audit_namespace)&&gate.includes(target.source_sha256)&&target.endpoints.every(n=>gate.includes(n)));
 ok("fixed limits",gate.includes("(1200, 1200)")&&gate.includes("wall=1210")&&gate.includes("(8 * 1024**3, 8 * 1024**3)")&&gate.includes("LEAN_NUM_THREADS='1'"));
 ok("unchanged publication helper cap32",eq(c.publication_helper,old.publication_helper)&&w.includes(c.publication_helper.sha256)&&c.publication_helper.sha256==="dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3");
 for(const k of ["caller","report","publisher","controller_delta"])ok("workflow direct digest "+k,wf.includes(load("packet_l21_"+k+"_identity").sha256));
 ok("branch/package binding",wf.includes(c.branch)&&load("packet_l21_publisher_text").includes(c.branch)&&wf.includes(load("packet_l21_package"))&&gate.includes(load("packet_l21_package")));
 const output=load("packet_l21_config").current_output,roots=new Set();function rootsOf(o){if(!o||typeof o!=="object")return;for(const[k,v]of Object.entries(o)){if(k==="original_output"&&typeof v==="string")roots.add(v);else if(typeof v==="object")rootsOf(v);}}rootsOf(c);
 ok("current output isolated",!roots.has(output)&&c.accepted_after326_groups.every(e=>!Array.from((()=>{const s=new Set();function walk(o){if(!o||typeof o!=="object")return;for(const[k,v]of Object.entries(o)){if(k==="original_output"&&typeof v==="string")s.add(v);else if(typeof v==="object")walk(v);}}walk(old);return s;})()).includes(e.group.original_output)));
 ok("one current output prefix",["gate","report","publisher","workflow"].every(k=>load("packet_l21_"+k+"_text").includes(load("packet_l21_new_prefix"))));
 ok("all exact edit reversals recorded",["wrapper","gate","report","publisher","workflow"].every(k=>load("packet_l21_"+k+"_build").forward_inverse_exact)&&load("packet_l21_caller_delta_build").forward_inverse_exact);
 return{schema:"p196-query21-literal-native-static-v1",status:"PASS_NATIVE_PENDING",checks_count:checks.length,checks,original_roots:roots.size,counts:load("packet_l21_config").counts,source_peer_reused:load("packet_l21_source_peer_identity"),syntax_qualification:"Executor returned 502 before process creation; no fresh Python AST or YAML parse is claimed.",no_helper_or_proof_invocation:true,no_original_object_operations:true};
}
