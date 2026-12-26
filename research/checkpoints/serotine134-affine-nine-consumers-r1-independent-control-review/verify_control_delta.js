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

function verifyAffineRetryCore(N,B,S,H,regions){
 const checks=[],types=[],add=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]),J=r=>JSON.parse(r.content);
 const nc=N.core[N.identity.controller_name],nw=N.core[N.identity.workflow_name],bc=B.core["prepare_affine_nine_consumers_gate.py"],bw=B.core["research-serotine95-affine-nine-consumers.yml.txt"];
 const scope=J(N.core["scope.json"]),finalScope=J(N.final["scope.json"]),contract=J(N.final["CONTROL_REVIEW_CONTRACT.json"]),delta=J(N.core["CONTROL_DELTA.json"]),project=J(N.core["PROJECT_CLOSURE.json"]),oldProject=J(B.core["PROJECT_CLOSURE.json"]),full=J(N.core["FULL_TYPE_INVENTORY.json"]);
 for(const[group,records]of Object.entries({core:N.core,final:N.final}))for(const[name,r]of Object.entries(records))add("hash_"+group+"_"+name,pin(H(r.content),r.pin),r.pin);
 add("exact_scope_cardinality",scope.new_module_count===6&&scope.new_endpoint_count===12&&scope.new_native_stages===18&&scope.old_module_count===5,{modules:scope.new_module_count,endpoints:scope.new_endpoint_count,stages:scope.new_native_stages,old:scope.old_module_count});
 const expectedBranch="research/serotine95-affine-nine-consumers-r1-native-20261224";
 add("distinct_retry_branch",scope.activation_branch===expectedBranch&&finalScope.activation_branch===expectedBranch&&nc.content.includes('BRANCH="'+expectedBranch+'"')&&nw.content.includes("branches: ["+expectedBranch+"]"),expectedBranch);
 const freezeFields=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 add("only_authorized_final_scope_binding",eq(Object.fromEntries(Object.entries(scope).filter(([k])=>!freezeFields.has(k))),Object.fromEntries(Object.entries(finalScope).filter(([k])=>!freezeFields.has(k)))),"final scope differs only in allowed freeze fields");
 const expectedModules=S.map(s=>J(s.review).module),expectedEndpoints=S.flatMap(s=>J(s.review).endpoints);
 add("six_exact_ordered_targets",eq(scope.targets.map(t=>t.module),expectedModules),expectedModules);
 add("twelve_unique_expected_endpoints",new Set(expectedEndpoints).size===12&&eq(scope.targets.flatMap(t=>t.endpoints),expectedEndpoints),expectedEndpoints);
 add("accepted_NineTwo_excluded",scope.targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")),"accepted source is absent from new targets");
 add("no_selection_caller_expansion",scope.targets.every(t=>!t.module.endsWith(".FourElevenThirteenSelectedGrowth")),"selected-growth caller remains separate");
 for(const[role,before,after]of[["controller",bc.content,nc.content],["workflow",bw.content,nw.content]]){
  const d={baseline:delta["baseline_"+role],current:delta["current_"+role],ordered_substitutions:delta[role+"_substitutions"]};add(role+"_baseline_pin",pin(H(before),d.baseline),d.baseline);add(role+"_current_pin",pin(H(after),d.current),d.current);
  let f=before,b=after;
  for(const[i,p]of d.ordered_substitutions.entries()){add(role+"_forward_occurrence_"+i,f.split(p.before).length-1===1,{id:p.label,before:p.before,after:p.after});f=f.split(p.before).join(p.after);}
  add(role+"_whole_forward",f===after,H(f));
  for(const[i,p]of[...d.ordered_substitutions].reverse().entries()){add(role+"_inverse_occurrence_"+i,b.split(p.after).length-1===1,p.label);b=b.split(p.after).join(p.before);}
  add(role+"_whole_inverse",b===before,H(b));
 }
 add("exact_documented_patch_counts",delta.controller_substitution_count===12&&delta.workflow_substitution_count===4&&delta.controller_substitutions.length===12&&delta.workflow_substitutions.length===4,"12 controller and 4 workflow substitutions");
 const oldR=regions(bc.content),newR=regions(nc.content),fn=J(N.core["FUNCTION_BINDINGS.json"]);
 add("complete_region_names",eq(oldR.map(x=>x.name),newR.map(x=>x.name))&&oldR.length===35&&fn.regions.length===35,"35 complete definitions/classes/methods/closures");
 for(const r of fn.regions){const old=oldR.find(x=>x.name===r.name),now=newR.find(x=>x.name===r.name);add("region_binding_"+r.name,!!old&&!!now&&pin(H(old.body),r.baseline)&&pin(H(now.body),r.current)&&(old.body===now.body)===r.byte_identical,r);}
 const protectedNames=["restore_original_imports","provider_module","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt"];
 for(const name of protectedNames)add("protected_exact_"+name,oldR.find(x=>x.name===name)?.body===newR.find(x=>x.name===name)?.body,H(newR.find(x=>x.name===name).body));
 const oldExec=oldR.find(x=>x.name==="NativeGate.execute").body,newExec=newR.find(x=>x.name==="NativeGate.execute").body;
 add("native_execute_only_endpoint_summary",oldExec.replace('"endpoint_count":11,"explicit_imported_types":11,','"endpoint_count":12,"explicit_imported_types":12,')===newExec,H(newExec));
 add("native_summary_counts",nc.content.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,')&&nc.content.includes("assert len(self.receipts)==18 and len(self.accepted)==6")&&nc.content.includes('"old_source_object_files_unchanged":10,'),"six compile/replay/audit triples; five original source/object pairs");
 add("resource_limits_exact",nc.content.includes("CAP=8*1024**3\nBUDGET=1200")&&nc.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&nw.content.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&nw.content.includes("ulimit -v 8388608"),"1 CPU / 8 GiB / 1200 s");
 for(const name of ["original_provider.py","restore_original_members.py","ADDITIONAL_ORIGINAL_IMPORTS.json","minimal-dependency-closure.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json"])add("original_component_exact_"+name,N.core[name].content===B.core[name].content&&pin(N.core[name].pin,B.core[name].pin),B.core[name].pin);
 add("old_five_project_records_exact",eq(project.old_modules,oldProject.old_modules)&&project.old_modules.length===5,project.old_modules.map(x=>x.module));
 add("project_scope_counts",project.new_module_count===6&&project.new_endpoint_count===12&&project.new_native_stages===18&&project.old_module_count===5&&full.new_module_count===6&&full.new_endpoint_count===12,"project and full-type inventory agree");
 add("project_order_exact",eq(project.project_order,project.old_modules.map(x=>x.module).concat(expectedModules)),project.project_order);
 const seen=new Set();for(const t of project.old_modules.concat(project.new_modules)){add("dependency_order_"+t.module,t.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)),t.imports);seen.add(t.module);}
 const inputPins=JSON.parse(nc.content.slice(nc.content.indexOf("INPUT_PINS=")+11,nc.content.indexOf("\nCONTROL_PATHS=")));
 for(const[name,p]of Object.entries(inputPins))add("controller_input_pin_"+name,!!N.core[name]&&N.core[name].pin.bytes===p.bytes&&N.core[name].pin.sha256===p.sha256,p);
 add("unfrozen_null_approvals",finalScope.status==="UNFROZEN"&&finalScope.activation_base===null&&finalScope.root_control_review===null&&finalScope.independent_control_review===null,finalScope.status);
 add("current_core_binding",finalScope.source_commit===N.identity.core&&contract.reviewed_commit===N.identity.core&&contract.source_snapshot===N.identity.core,N.identity.core);
 const encoded=JSON.stringify(canon(scope.targets)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 add("exact_descriptor",H(encoded).sha256===contract.target_descriptor_sha256&&nc.content.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'),contract.target_descriptor_sha256);
 add("eight_roles",Object.keys(contract.roles).length===8,Object.keys(contract.roles));
 const tree=N.packet_tree.data,entry=p=>tree.tree.find(x=>x.path===p);add("complete_packet_metadata",tree.truncated===false,tree.sha);
 for(const[role,p]of Object.entries(contract.roles)){const local=p.path.slice(N.identity.prefix.length+1),r=N.core[local],e=entry(local);add("role_"+role,!!r&&pin(r.pin,p)&&e?.mode==="100644"&&e?.type==="blob"&&e?.sha===p.git_blob&&e?.size===p.bytes,p);}
 for(const x of S){
  const i=x.index,t=scope.targets[i],r=J(x.review),pub={},exp={};
  add("genuine_peer_"+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false&&r.reviewed_commit===x.source.commit,r.reviewed_commit);
  add("target_peer_scope_"+i,r.module===t.module&&eq(r.endpoints,t.endpoints),r.endpoints);
  for(const[role,q]of[["source",x.source],["audit",x.audit]]){
   const p=r[role],e=entry(t[role+"_path"].slice(N.identity.prefix.length+1));
   add("paired_origin_"+i+"_"+role,t[role+"_origin_commit"]===q.commit&&t[role+"_origin_path"]===q.path&&p.commit===q.commit&&p.path===q.path&&t[role+"_bytes"]===q.pin.bytes&&t[role+"_sha256"]===q.pin.sha256&&t[role+"_git_blob"]===q.pin.git_blob&&(p.git_blob??p.git_blob_sha1)===q.pin.git_blob,{commit:q.commit,path:q.path,pin:q.pin});
   add("local_source_graft_"+i+"_"+role,e?.type==="blob"&&e?.mode==="100644"&&e?.sha===q.pin.git_blob&&e?.size===q.pin.bytes,e);
  }
  const rp=t.original_source_review,re=entry(rp.local_file);add("genuine_review_graft_"+i,rp.commit===x.review.commit&&rp.path===x.review.path&&pin(rp,x.review.pin)&&re?.sha===x.review.pin.git_blob&&re?.size===x.review.pin.bytes&&re?.mode==="100644",rp);
  for(const m of x.source.content.matchAll(/^theorem (\w+)\b/gm))pub[t.module+"."+m[1]]=x.source.content.slice(m.index+m[0].length,x.source.content.indexOf(":=",m.index)).trim();
  const examples=[...x.audit.content.matchAll(/^example\b/gm)];for(let j=0;j<examples.length;j++){const m=examples[j];exp[t.endpoints[j]]=x.audit.content.slice(m.index+m[0].length,x.audit.content.indexOf(":=",m.index)).trim();}
  add("all_full_types_"+i,eq(pub,exp)&&eq(pub,r.full_public_types)&&eq(exp,r.full_expanded_types)&&eq(Object.keys(pub),t.endpoints)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,pub);
  const inv=full.modules.find(x=>x.module===t.module);add("full_type_inventory_"+i,!!inv&&eq(inv.endpoints,t.endpoints)&&eq(inv.full_public_types,pub)&&eq(inv.full_expanded_types,exp),inv?.endpoints);
  add("audit_count_"+i,examples.length===t.explicit_imported_types&&examples.length===t.endpoints.length,examples.length);
  add("imports_"+i,eq(x.source.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.imports)&&eq(x.audit.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),[t.module]),t.imports);
  const cs=[...x.source.content.matchAll(/^#print axioms (.+)$/gm)],ca=[...x.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),resolved=cs.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]);
  const ns=x.source.content.indexOf("namespace "+t.module+"\n"),en=x.source.content.lastIndexOf("end "+t.module);
  add("source_audit_axiom_commands_"+i,eq(cs.map(m=>m[1]),t.source_axiom_commands)&&eq(ca,t.audit_axiom_commands)&&eq(ca,t.endpoints)&&eq(resolved,t.source_axiom_resolved_endpoints)&&eq(resolved,t.endpoints)&&cs.every(m=>ns<m.index&&m.index<en),{source:cs.map(m=>m[1]),audit:ca,resolved});
  types.push({module:t.module,endpoints:t.endpoints,full_public_types:pub,full_expanded_types:exp});
 }
 const frames=J(N.final["FINAL_BINDING_DELTA.json"]).frames;
 for(const f of frames)add("final_documentary_frame_"+f.path,f.before===N.core[f.path].content&&f.after===N.final[f.path].content,{before:H(f.before),after:H(f.after)});
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,types,actual_controller_substitutions:delta.controller_substitutions.length,actual_workflow_substitutions:delta.workflow_substitutions.length};
}

function verifyAffineRetryMetadata(N,B,S,H){
 const checks=[],add=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),J=r=>JSON.parse(r.content);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const prior=J(N.core["successor-baseline/COMBINED_CONTROL_REVIEW.json"]),oldContract=J(B.final["CONTROL_REVIEW_CONTRACT.json"]),contract=J(N.final["CONTROL_REVIEW_CONTRACT.json"]),prep=J(N.final["PREPARATION_MANIFEST.json"]),lineage=J(N.core["NATIVE_ATTEMPT_LINEAGE.json"]);
 const tree=N.packet_tree.data.tree,oldTree=B.packet_tree.data.tree,entry=p=>tree.find(x=>x.path===p);
 add("genuine_prior_report_identity",pin(N.core["successor-baseline/COMBINED_CONTROL_REVIEW.json"].pin,{bytes:82500,sha256:"871f8c4f5d09aea1267c4a031f8c69668975d93405e864a3c89fe7a5bb902b45",git_blob:"171f8e9ee81a81f248e1327c986bbc4d09d27024"}),N.core["successor-baseline/COMBINED_CONTROL_REVIEW.json"].pin);
 add("genuine_prior_result",prior.schema===contract.required_schema&&prior.status===contract.required_status&&prior.reviewed_commit==="98e3c90e64851ff615541ddc94ff6f7466b965b8"&&prior.checks_passed===757&&prior.checks_failed===0&&eq(prior.blockers,[]),{checks:757,contract_checks:20,reused:true});
 for(const[role,p]of Object.entries(oldContract.roles))add("prior_role_binding_"+role,pin(prior[role],p),p);
 add("source_reports_used_without_math_rerun",S.length===6&&S.every(s=>J(s.review).native_acceptance===false),"Current source/API reports are authenticated inputs; no mathematical self-review replaces them.");
 add("independent_94102_peer",S[3].review.commit==="996514d58bd4414071cc7fbcb3f2827efd86abed"&&J(S[3].review).reviewed_commit==="da2328abba2bae013f86400a8970a9afc3193b86","Reviewer authored this source; mathematical approval is the other agent's genuine report.");
 const md=J(N.core["METADATA_DELTA.json"]);
 for(const f of md.frames){
  const b=f.path==="scope.json"?N.parent_scope:(B.core[f.path]?.content===f.before?B.core[f.path]:B.final[f.path]);
  add("metadata_before_authentic_"+f.path,!!b&&f.before===b.content&&pin(H(f.before),f.before_pin),b?{commit:b.commit,path:b.path,pin:b.pin}:null);
  add("metadata_after_exact_"+f.path,f.after===N.core[f.path].content&&pin(H(f.after),f.after_pin),f.after_pin);
 }
 add("metadata_frame_set",eq(md.frames.map(f=>f.path).sort(),["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json"].sort()),md.frames.map(f=>f.path));
 for(const f of md.unchanged_old_files){const e=entry(f.path),o=oldTree.find(x=>x.path===f.path);add("current_old_file_metadata_"+f.path,e?.type==="blob"&&e.mode==="100644"&&e.sha===f.git_blob&&e.size===f.bytes&&o?.sha===e.sha&&o?.mode===e.mode&&o?.size===e.size,f);}
 const om=entry("original-members"),bm=oldTree.find(x=>x.path==="original-members");
 add("whole_original_member_tree_exact",om?.sha==="7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4"&&om.sha===bm?.sha&&om.type==="tree"&&om.mode==="040000",om);
 const oldMembers=oldTree.filter(x=>x.type==="blob"&&x.path.startsWith("original-members/"));
 add("all_original_member_metadata_exact",oldMembers.length===76&&oldMembers.every(o=>{const n=entry(o.path);return n?.sha===o.sha&&n.mode===o.mode&&n.type===o.type&&n.size===o.size;}),{members:oldMembers.length,bodies_read:false});
 const before=J(N.parent_scope),after=J(N.core["scope.json"]);
 add("retired_approval_reset",before.status==="FROZEN"&&after.status==="UNFROZEN"&&after.source_commit===null&&after.activation_base===null&&after.root_control_review===null&&after.independent_control_review===null,"Old control approvals are not inherited as current approvals.");
 add("actual_partial_partition_preserved",lineage.prior.run_id===51936027442&&lineage.prior.job_id===160575642811&&lineage.prior.accepted_module.endsWith(".NineTwoSevenAffineIncomingProfile")&&lineage.prior.failed_module.endsWith(".FourElevenThirteenAffineIncomingProfile")&&lineage.prior.unattempted_modules===4&&lineage.successor.accepted_nine_two_excluded===true&&lineage.successor.repaired_four_eleven_last===true,"Attribution to Root's saved original evidence is retained; no original terminal reread.");
 const coreCompare=N.metadata.core_compare.data,bindingCompare=N.metadata.binding_compare.data,finalCompare=N.metadata.final_compare.data;
 add("core_parent_exact",N.metadata.core_commit.data.parents.length===1&&N.metadata.core_commit.data.parents[0].sha==="9f4d3ae22a5edfd28f76928e4a71f897bc6efd32"&&coreCompare.total_commits===1&&coreCompare.files.length===31&&coreCompare.files.every(x=>x.filename.startsWith(N.identity.prefix+"/")),coreCompare.files.map(x=>x.filename));
 const docNames=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION_MANIFEST.json","READINESS.json","scope.json"];
 add("binding_only_six_documentary_files",bindingCompare.total_commits===1&&eq(bindingCompare.files.map(x=>x.filename.slice(N.identity.prefix.length+1)).sort(),docNames.sort()),bindingCompare.files.map(x=>x.filename));
 add("final_only_publication_receipt",finalCompare.total_commits===1&&finalCompare.files.length===1&&finalCompare.files[0].filename===N.identity.prefix+"/PUBLICATION_READBACK.json"&&N.metadata.final_commit.data.parents[0].sha===N.identity.binding,finalCompare.files);
 const fd=J(N.final["FINAL_BINDING_DELTA.json"]);let leaves=0;
 for(const f of fd.frames){
  let forward=JSON.parse(f.before),reverse=JSON.parse(f.after);
  const set=(root,path,value)=>{let o=root;for(const k of path.slice(0,-1))o=o[k];o[path.at(-1)]=value;};
  for(const c of f.json_changes){set(forward,c.path,c.after);leaves++;}
  for(const c of f.json_changes.slice().reverse())set(reverse,c.path,c.before);
  add("final_json_forward_inverse_"+f.path,eq(forward,JSON.parse(f.after))&&eq(reverse,JSON.parse(f.before))&&f.before===N.core[f.path].content&&f.after===N.final[f.path].content&&pin(H(f.before),f.before_pin)&&pin(H(f.after),f.after_pin),{changes:f.json_changes.length});
 }
 add("final_exact_four_frames_fifteen_leaves",fd.frames.length===4&&leaves===15&&fd.semantic_leaf_changes===15&&fd.source_snapshot===N.identity.core,{frames:4,leaves});
 add("final_contract_roles_preserved",eq(J(N.core["CONTROL_REVIEW_CONTRACT.json"]).roles,contract.roles)&&eq(contract.roles,prep.roles)&&contract.new_module_count===6&&contract.new_endpoint_count===12&&contract.new_native_stages===18&&contract.old_module_count===5,contract.roles);
 const pr=J(N.final["PUBLICATION_READBACK.json"]);
 add("publication_receipt_identity",pin(H(N.final["PUBLICATION_READBACK.json"].content),N.final["PUBLICATION_READBACK.json"].pin)&&pr.status==="PASS"&&pr.core_commit===N.identity.core&&pr.documentary_binding_commit===N.identity.binding&&pr.readback_count===46&&pr.readbacks.length===46,N.final["PUBLICATION_READBACK.json"].pin);
 for(const r of pr.readbacks){
  const e=entry(r.name),current=N.core[r.name],bound=N.final[r.name];
  const p=r.commit===N.identity.binding?bound?.pin:(current?.pin??(e?{bytes:e.size,git_blob:e.sha,sha256:r.sha256}:null));
  add("author_readback_binding_"+r.commit+"_"+r.name,!!p&&pin(p,r)&&r.api_git_blob===r.git_blob&&r.full_text_equal===true,{commit:r.commit,name:r.name,pin:p});
 }
 add("no_activation_or_native_in_preparation",pr.scope_status==="UNFROZEN"&&pr.active_workflow_written===false&&pr.ref_actions===0&&pr.native_actions===0&&pr.original_endpoint_requests===0&&prep.genuine_current_control_reviews===null,"Root retains activation ownership.");
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length};
}
