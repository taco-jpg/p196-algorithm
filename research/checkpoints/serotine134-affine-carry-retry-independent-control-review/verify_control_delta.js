function pythonRegions(body){
 const lines=body.match(/[^\n]*\n|[^\n]+$/g)||[],offsets=[];let n=0;for(const line of lines){offsets.push(n);n+=line.length;}
 const declarations=[];
 for(let i=0;i<lines.length;i++){
  const m=/^(\s*)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;
  declarations.push({line:i,indent:m[1].length,kind:m[2],short:m[3]});
 }
 return declarations.map((d,idx)=>{
  let endLine=lines.length;
  for(let i=d.line+1;i<lines.length;i++){
   if(!lines[i].trim())continue;
   const indent=/^ */.exec(lines[i])[0].length;
   if(indent<=d.indent){endLine=i;break;}
  }
  let raw=body.slice(offsets[d.line],endLine<lines.length?offsets[endLine]:body.length);
  const parents=declarations.slice(0,idx).filter(p=>p.indent<d.indent&&p.line<d.line).filter((p,j,a)=>!a.slice(j+1).some(q=>q.indent<=p.indent));
  return{name:parents.map(x=>x.short).concat(d.short).join("."),kind:d.kind,body:raw,start:offsets[d.line]};
 });
}

function verifyCarryRetryControl(N,B,E,OLD,H,R,priorText){
 const checks=[],types=[];const add=(group,id,ok,evidence)=>checks.push({group,id,status:ok?"PASS":"FAIL",evidence});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.parse(x.content),local=p=>p.slice(N.identity.prefix.length+1),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const scope=J(N.core["scope.json"]),fs=J(N.final["scope.json"]),bs=J(B.core["scope.json"]),ct=J(N.final["CONTROL_REVIEW_CONTRACT.json"]),d=J(N.core["CONTROL_DELTA.json"]),full=J(N.core["FULL_TYPE_INVENTORY.json"]),api=J(N.core["SOURCE_API_BINDINGS.json"]);
 const nc=N.core[N.identity.controller_name],bc=B.core[N.identity.controller_name],nw=N.core[N.identity.workflow_name],bw=B.core[N.identity.workflow_name],tree=N.packet_tree.data,ent=p=>tree.tree.find(e=>e.path===p);
 for(const [g,rs]of Object.entries({core:N.core,final:N.final,parent:N.parent_docs}))for(const [name,r]of Object.entries(rs))add("hashes",g+"/"+name,pin(H(r.content),r.pin),r.pin);
 for(const t of N.targets)for(const role of ["source","audit","review"])add("hashes","target"+t.index+"/"+role,pin(H(t[role].content),t[role].pin),t[role].pin);
 const prior=JSON.parse(priorText),bb=J(N.core["BASELINE_BINDINGS.json"]);
 add("baseline","genuine_report",pin(H(priorText),bb.genuine_control_baseline)&&prior.schema===ct.required_schema&&prior.status===ct.required_status&&prior.reviewed_commit===N.identity.baseline_core&&prior.checks_failed===0&&eq(prior.blockers,[]),bb.genuine_control_baseline);
 add("control","fixed_scope",scope.new_module_count===6&&scope.new_endpoint_count===12&&scope.new_native_stages===18&&scope.old_module_count===5&&eq(scope.targets.map(x=>x.module),bs.targets.map(x=>x.module)),{modules:6,endpoints:12,stages:18,old:5});
 add("control","same_retry_branch",scope.activation_branch===bs.activation_branch&&scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&nc.content.includes('BRANCH="'+scope.activation_branch+'"'),scope.activation_branch);
 const p=d.controller.substitutions[0];
 add("control","one_descriptor_zero_workflow",d.controller.substitutions.length===1&&d.workflow.substitutions.length===0&&p.before.startsWith("TARGET_DESCRIPTOR_SHA=")&&p.after.startsWith("TARGET_DESCRIPTOR_SHA="),d.controller.substitutions);
 add("control","whole_forward_inverse",bc.content.split(p.before).length===2&&nc.content.split(p.after).length===2&&bc.content.replace(p.before,p.after)===nc.content&&nc.content.replace(p.after,p.before)===bc.content,{before:H(bc.content),after:H(nc.content)});
 add("control","delta_pins",pin(H(bc.content),d.controller.before)&&pin(H(nc.content),d.controller.after)&&pin(H(bw.content),d.workflow.before)&&pin(H(nw.content),d.workflow.after)&&nw.content===bw.content,d.workflow);
 const br=R(bc.content),nr=R(nc.content),fb=J(N.core["FUNCTION_BINDINGS.json"]);
 add("regions","inventory",br.length===35&&nr.length===35&&eq(br.map(x=>x.name),nr.map(x=>x.name))&&fb.regions.length===35&&fb.non_nested_callables===32&&fb.unchanged_non_nested_callables===32&&fb.exact_nested_closures===2&&eq(fb.changed_non_nested_callables,[]),{regions:35,callables:32,closures:2});
 for(const f of fb.regions){const a=br.find(x=>x.name===f.name),b=nr.find(x=>x.name===f.name);add("regions",f.name,!!a&&!!b&&a.kind===b.kind&&a.body===b.body&&pin(H(a.body),f.baseline)&&pin(H(b.body),f.current)&&f.byte_identical===true,f.current);}
 add("control","unchanged_native_class",br.find(x=>x.name==="NativeGate").body===nr.find(x=>x.name==="NativeGate").body,H(nr.find(x=>x.name==="NativeGate").body));
 add("control","resources_and_summary",nc.content.includes("CAP=8*1024**3\nBUDGET=1200")&&nc.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&nc.content.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,')&&nc.content.includes('"endpoint_count":12,"explicit_imported_types":12,')&&nw.content.includes("ulimit -v 8388608")&&nw.content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'),{cpu:1,memory:8589934592,seconds:1200,stages:18});
 for(const name of ["original_provider.py","restore_original_members.py","ADDITIONAL_ORIGINAL_IMPORTS.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","minimal-dependency-closure.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"])add("unchanged",name,N.core[name].content===B.core[name].content&&pin(N.core[name].pin,B.core[name].pin),N.core[name].pin);
 const orig=B.packet_tree.data.tree.filter(x=>x.type==="blob"&&x.path.startsWith("original-members/"));
 add("original_metadata","all_original_blobs_preserved",orig.length>0&&orig.every(x=>{const y=ent(x.path);return y&&["sha","mode","type","size"].every(k=>x[k]===y[k]);})&&tree.tree.filter(x=>x.type==="blob"&&x.path.startsWith("original-members/")).length===orig.length,{blobs:orig.length,body_reads:0});
 const project=J(N.core["PROJECT_CLOSURE.json"]);
 add("control","five_originals_no_old_execution",project.old_modules.length===5&&eq(project.old_modules,J(B.core["PROJECT_CLOSURE.json"]).old_modules)&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false,project.old_modules.map(x=>x.module));
 add("control","accepted_NineTwo_excluded",scope.targets.every(x=>!x.module.endsWith(".NineTwoSevenAffineIncomingProfile")),"previously accepted module absent from new targets");
 const encoded=JSON.stringify(canon(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 add("control","descriptor_exact",H(encoded).sha256===ct.target_descriptor_sha256&&nc.content.includes('TARGET_DESCRIPTOR_SHA="'+ct.target_descriptor_sha256+'"'),H(encoded).sha256);
 add("contract","eight_roles",Object.keys(ct.roles).length===8,Object.keys(ct.roles));
 for(const [role,rp]of Object.entries(ct.roles)){const r=N.core[local(rp.path)],e=ent(local(rp.path));add("contract",role,!!r&&pin(r.pin,rp)&&e?.type==="blob"&&e?.mode==="100644"&&e?.sha===rp.git_blob&&e?.size===rp.bytes,rp);}
 for(const x of E){
  const i=x.index,t=scope.targets[i],r=J(x.review),cop=N.targets[i],pub={},exp={},at=api.targets[i];
  for(const role of ["source","audit","review"])add("source","origin_copy_"+i+"_"+role,cop[role].content===x[role].content&&pin(cop[role].pin,x[role].pin),{commit:x[role].commit,path:x[role].path,...x[role].pin});
  add("source","genuine_peer_"+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false&&r.reviewed_commit===x.source.commit&&r.module===t.module&&eq(r.endpoints,t.endpoints),{module:r.module,reviewed_commit:r.reviewed_commit,report:x.review.commit});
  for(const role of ["source","audit"]){const q=x[role],rp=r[role],e=ent(local(t[role+"_path"]));add("source","paired_origin_"+i+"_"+role,t[role+"_origin_commit"]===q.commit&&t[role+"_origin_path"]===q.path&&t[role+"_bytes"]===q.pin.bytes&&t[role+"_sha256"]===q.pin.sha256&&t[role+"_git_blob"]===q.pin.git_blob&&rp.commit===q.commit&&rp.path===q.path&&rp.bytes===q.pin.bytes&&rp.sha256===q.pin.sha256&&(rp.git_blob||rp.git_blob_sha1)===q.pin.git_blob&&e?.mode==="100644"&&e?.type==="blob"&&e?.sha===q.pin.git_blob&&e?.size===q.pin.bytes&&at[role].commit===q.commit&&at[role].path===q.path&&pin(at[role],q.pin),{commit:q.commit,path:q.path,...q.pin});}
  const gp=t.original_source_review,ge=ent(gp.local_file);add("source","review_origin_"+i,gp.commit===x.review.commit&&gp.path===x.review.path&&pin(gp,x.review.pin)&&ge?.sha===x.review.pin.git_blob&&ge?.mode==="100644"&&ge?.size===x.review.pin.bytes&&eq(at.genuine_source_review,gp),gp);
  for(const m of x.source.content.matchAll(/^theorem (\w+)\b/gm))pub[t.module+"."+m[1]]=x.source.content.slice(m.index+m[0].length,x.source.content.indexOf(":=",m.index)).trim();
  const examples=[...x.audit.content.matchAll(/^example\b/gm)];for(let j=0;j<examples.length;j++){const m=examples[j];exp[t.endpoints[j]]=x.audit.content.slice(m.index+m[0].length,x.audit.content.indexOf(":=",m.index)).trim();}
  const inv=full.modules.find(v=>v.module===t.module);
  add("types","complete_types_"+i,eq(pub,exp)&&eq(pub,r.full_public_types)&&eq(exp,r.full_expanded_types)&&eq(pub,inv.full_public_types)&&eq(exp,inv.full_expanded_types)&&eq(Object.keys(pub),t.endpoints)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true&&examples.length===t.explicit_imported_types,{module:t.module,types:pub});
  add("types","imports_"+i,eq(x.source.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.imports)&&eq(x.audit.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),[t.module]),t.imports);
  const cs=[...x.source.content.matchAll(/^#print axioms (.+)$/gm)],ca=[...x.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),resolved=cs.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]),ns=x.source.content.indexOf("namespace "+t.module+"\n"),en=x.source.content.lastIndexOf("end "+t.module);
  add("types","axiom_commands_"+i,eq(cs.map(m=>m[1]),t.source_axiom_commands)&&eq(ca,t.audit_axiom_commands)&&eq(ca,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints)&&eq(resolved,t.endpoints)&&cs.every(m=>ns<m.index&&m.index<en),{source:cs.map(m=>m[1]),audit:ca,resolved});
  add("types","audit_unchanged_"+i,x.audit.content===OLD[i].audit.content,OLD[i].audit.pin);
  if([2,3,5].includes(i))add("source","unchanged_complete_target_"+i,eq(t,bs.targets[i])&&x.source.content===OLD[i].source.content&&x.review.content===OLD[i].review.content,t.module);
  types.push({module:t.module,endpoints:t.endpoints,full_public_types:pub,full_expanded_types:exp});
 }
 const sd=J(N.core["CARRY_RETRY_SOURCE_DELTA.json"]);
 add("source_delta","three_exact_targets",eq(sd.targets.map(x=>x.module),[0,1,4].map(i=>scope.targets[i].module))&&sd.public_statements_changed===false&&pin(sd.full_type_inventory_unchanged,N.core["FULL_TYPE_INVENTORY.json"].pin)&&sd.audit_files_unchanged===true,sd.targets.map(x=>x.module));
 for(const t of sd.targets){const i=scope.targets.findIndex(x=>x.module===t.module),old=OLD[i].source.content,now=E[i].source.content;add("source_delta","inverse_"+i,old.split(t.before).length===2&&now.split(t.after).length===2&&old.replace(t.before,t.after)===now&&now.replace(t.after,t.before)===old&&H(old).bytes-H(now).bytes===58&&pin(t.source_before,OLD[i].source.pin)&&pin(t.source_after,E[i].source.pin)&&pin(t.audit_after,E[i].audit.pin)&&pin(t.genuine_review,E[i].review.pin),{module:t.module,bytes_removed:58,helper:t.helper});}
 const get=(o,p)=>p.reduce((x,k)=>x[k],o),set=(o,p,v)=>{p.slice(0,-1).reduce((x,k)=>x[k],o)[p[p.length-1]]=v;};
 function frameCheck(group,f,oldText,newText){
  const old=JSON.parse(f.before),now=JSON.parse(f.after),fw=clone(old),bw=clone(now);let ok=true;
  for(const c of f.changes){ok=ok&&c.operation==="replace"&&eq(get(fw,c.path),c.before);set(fw,c.path,clone(c.after));}
  for(const c of [...f.changes].reverse()){ok=ok&&eq(get(bw,c.path),c.after);set(bw,c.path,clone(c.before));}
  add(group,"raw_"+local(f.path),f.before===oldText&&f.after===newText&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin),{path:f.path,before:f.before_pin,after:f.after_pin});
  add(group,"inverse_"+local(f.path),ok&&eq(fw,now)&&eq(bw,old),{path:f.path,changes:f.changes});
 }
 const md=J(N.core["METADATA_DELTA.json"]);add("metadata","leaf_counts",eq(md.frames.map(f=>f.changes.length),[41,5,39,1]),[41,5,39,1]);
 for(const f of md.frames)frameCheck("metadata",f,N.parent_docs[local(f.path)].content,N.core[local(f.path)].content);
 const fd=J(N.final["FINAL_BINDING_DELTA.json"]);add("final","four_frames_fifteen_fields",fd.frames.length===4&&fd.frames.reduce((s,f)=>s+f.changes.length,0)===15&&fd.source_snapshot===N.identity.core,fd.frames.map(f=>({path:f.path,count:f.changes.length})));
 for(const f of fd.frames)frameCheck("final",f,N.core[local(f.path)].content,N.final[local(f.path)].content);
 add("final","core_binding",fs.source_commit===N.identity.core&&ct.reviewed_commit===N.identity.core&&ct.source_snapshot===N.identity.core,N.identity.core);
 add("final","unfrozen_null_approvals",fs.status==="UNFROZEN"&&fs.activation_base===null&&fs.root_control_review===null&&fs.independent_control_review===null&&eq(fs.targets,scope.targets),{status:fs.status,base:fs.activation_base,root:fs.root_control_review,peer:fs.independent_control_review});
 add("git_metadata","complete_packet",tree.truncated===false&&tree.tree.every(e=>e.type==="tree"||e.mode==="100644"),{sha:tree.sha,entries:tree.tree.length});
 add("git_metadata","core_identity_parent",N.metadata.core_commit.data.sha===N.identity.core&&N.metadata.core_commit.data.tree.sha==="1ddc28a4b5c2dd028a11d254fb27cb179cbd1b7d"&&eq(N.metadata.core_commit.data.parents.map(x=>x.sha),["24a1aad730ac44b31199234a5a01cc382781e669","db62118548577f6843f098bb62e97672d068e228","7a9b583ba396264c27c1e2d79c246638eb1a102c"]),N.metadata.core_commit.data.parents.map(x=>x.sha));
 const comp=N.metadata.core_compare.data;add("git_metadata","core_only_packet_changes",comp.too_large!==true&&comp.files.length<300&&comp.files.length===23&&comp.files.every(f=>f.filename.startsWith(N.identity.prefix+"/")),comp.files.map(f=>({path:f.filename,status:f.status})));
 const bind=N.metadata.binding_compare.data,fin=N.metadata.final_compare.data,exp=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","PREPARATION_MANIFEST.json","FINAL_BINDING_DELTA.json","CORE_READBACK_RECEIPT.json"].map(f=>N.identity.prefix+"/"+f).sort();
 add("git_metadata","six_documentary_binding_paths",bind.too_large!==true&&bind.files.length<300&&eq(bind.files.map(f=>f.filename).sort(),exp),bind.files.map(f=>({path:f.filename,status:f.status})));
 add("git_metadata","receipt_only_final",fin.too_large!==true&&fin.files.length<300&&fin.files.length===1&&fin.files[0].filename===N.identity.prefix+"/PUBLICATION_READBACK.json",fin.files.map(f=>({path:f.filename,status:f.status})));
 add("git_metadata","final_identity_parent",N.metadata.final_commit.data.sha===N.identity.final&&N.metadata.final_commit.data.tree.sha==="fceb9ba13c71eeffc7f3c491087bef8703922b42"&&eq(N.metadata.final_commit.data.parents.map(x=>x.sha),[N.identity.binding]),N.metadata.final_commit.data.tree);
 const ready=J(N.final["READINESS.json"]),line=J(N.core["NATIVE_ATTEMPT_LINEAGE.json"]);
 add("lineage","failure_partition",line.prior.run_id===51939563167&&line.prior.job_id===160586767528&&line.prior.original_terminal_acquisitions===1&&line.prior.original_terminal_status==="CLOSED"&&line.prior.conclusion==="FAILURE"&&eq(line.prior.accepted_modules,[])&&line.prior.first_failed_module===scope.targets[0].module&&eq(line.prior.later_unattempted_modules,scope.targets.slice(1).map(t=>t.module)),line.prior);
 add("lineage","ready_is_inactive",ready.source_snapshot===N.identity.core&&ready.original_custody_ready===true&&ready.original_restoration_unchanged===true&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.activation_performed===false&&ready.new_native_actions===0&&ready.accepted_module_reexecution===0&&ready.original_endpoint_requests===0,ready);
 const read=J(N.final["PUBLICATION_READBACK.json"]);
 add("publication","author_receipt_binding",read.status==="PASS"&&read.source_snapshot===N.identity.core&&read.core_tree===N.metadata.core_commit.data.tree.sha&&read.documentary_binding_commit===N.identity.binding&&read.target_descriptor_sha256===ct.target_descriptor_sha256&&read.complete_file_version_readbacks===read.core_complete_file_readbacks.length+read.binding_complete_file_readbacks.length,{core:read.core_complete_file_readbacks.length,binding:read.binding_complete_file_readbacks.length,receipt_separately_read:true});
 const loaded=new Map([...Object.values(N.core),...N.targets.flatMap(t=>[t.source,t.audit,t.review])].map(r=>[r.path,r]));
 add("publication","core_readback_metadata",read.core_complete_file_readbacks.every(r=>{const e=ent(local(r.path)),a=loaded.get(r.path);return r.commit===N.identity.core&&r.full_content_equal===true&&e?.sha===r.git_blob&&e?.size===r.bytes&&(!a||pin(a.pin,r));}),read.core_complete_file_readbacks.length);
 add("publication","binding_readbacks",read.binding_complete_file_readbacks.every(r=>r.commit===N.identity.binding&&r.full_content_equal===true&&pin(N.final[local(r.path)].pin,r)),read.binding_complete_file_readbacks.length);
 const groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.status==="PASS"?"passed":"failed"]++;}
 return {checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,groups,types,prior_genuine_checks_reused:prior.checks_passed,original_member_blob_metadata_preserved:orig.length};
}
