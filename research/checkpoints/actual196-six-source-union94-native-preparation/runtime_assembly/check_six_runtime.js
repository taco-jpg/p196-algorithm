"use strict";
function checkSixAssembly(I,B,P,H,R) {
  const checks=[],eq=(a,b)=>R.stable(a)===R.stable(b);
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const F=B.files,pre=I.prefix,C=F["prepare_six_union94_gate.py"],W=F["research-serotine95-six-source-union94.yml.txt"];
  const S=JSON.parse(F["scope.json"]),U=JSON.parse(F["PROVIDER_UNION94.json"]),base=JSON.parse(F["PROVIDER_UNION.json"]);
  const G=JSON.parse(F["PROJECT_CLOSURE.json"]),A=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),T=JSON.parse(F["FULL_PUBLIC_TYPES.json"]);
  const M=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),K=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]),Q=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]),plan=JSON.parse(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]);
  const mods=S.targets.map(t=>t.module),extras=plan.providers.map(p=>p.module);
  const expectedExtra=["P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"];
  ck("fixed6_full6_stages18_provider94",S.new_module_count===6&&S.new_endpoint_count===6&&S.new_native_stages===18&&S.provider_union_count===94&&S.old_module_count===94);
  ck("unarmed_scope",S.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
  ck("current_controls_pending",Q.current_approval===false&&Q.reviewed_commit===null&&Q.source_identity_binding_pending===true&&eq(Q.controls_required,["root","independent"]));
  ck("fixed_source_descriptors",eq(S.targets,P.original_scope.targets)&&B.descriptor===H(R.stable(S.targets)).sha256&&Q.target_descriptor_sha256===B.descriptor);
  ck("actual_custody_is_bound",S.extra3_restoration_binding_pending===false&&S.received_three_final===I.preceding.carrier_final&&I.actual_parent.parents.length===1&&I.actual_parent.parents[0].sha===I.preceding.receiving_retirement.sha);
  ck("no_accepted_new3_or_eight_or_five_recompiled",mods.every(m=>![...expectedExtra,...I.preceding.eight.selected_three,...P.five_modules].includes(m)));
  ck("base91_full_file_exact",F["PROVIDER_UNION.json"]===I.baseline.support["PROVIDER_UNION.json"]&&base.provider_count===91);
  ck("94_exact_order_and91_rows",U.provider_count===94&&U.providers.length===94&&eq(U.providers.slice(0,91),base.providers)&&eq(U.order.slice(0,91),base.order)&&eq(U.order.slice(91),expectedExtra));
  ck("ready_plan_exact3_order",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&eq(extras,expectedExtra)&&plan.provider_count_before===91&&plan.provider_count_after===94);
  ck("plan_zero_original_proof_native_actions",plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0);
  for(const role of ["restorer","plan"]){const n=role==="restorer"?"restore_received_git3.py":"EXTRA_PROVIDER_RESTORATION_PLAN.json";ck("actual_extra_authority:"+role,eq(H(F[n]),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,I.extra3_authority[role][k]]))));}
  const inv=P.installer_inverse;
  ck("exact_installer_PLAN_PIN_inverse",F["restore_received_git3.py"].split(inv.after).length===2&&H(F["restore_received_git3.py"].replace(inv.after,inv.before)).git_blob==="939fba77509b583987bd0d584ab64b9ac213b03a");
  for(let i=0;i<3;i++){
    const p=plan.providers[i],r=U.providers[91+i];
    ck("actual_member_origins:"+p.module,eq(r.source,p.members.source)&&eq(r.object,p.members.object)&&eq(r.imports,p.imports));
    ck("accepted_null_keys:"+p.module,r.accepted_key===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null&&r.restoration==="received_git3"&&r.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
    ck("original_source_object_pins:"+p.module,["source","object"].every(k=>r[k].bytes===p[k].bytes&&r[k].sha256===p[k].sha256));
  }
  ck("offdiagonal_imports_both_earlier_received",expectedExtra.slice(0,2).every(m=>plan.providers[2].imports.includes(m)));
  ck("exact_project_old_rows",eq(G.old_modules,U.providers.map(p=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,p[k]])))));
  ck("exact_project_new_rows",eq(G.new_modules,S.targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]])))));
  ck("project94plus6_order",G.old_module_count===94&&G.new_module_count===6&&G.new_endpoint_count===6&&G.new_native_stages===18&&eq(G.project_order,[...U.order,...mods])&&G.project_order.length===100);
  const seen=new Set();
  for(const row of [...G.old_modules,...G.new_modules]){const deps=row.imports.filter(n=>n.startsWith("P196."));ck("DAG:"+row.module,eq(G.project_edges[row.module],deps)&&deps.every(m=>seen.has(m)));seen.add(row.module);}
  ck("closed100_DAG",seen.size===100&&G.unselected_dependencies.length===0&&G.native_reexecution_of_old===0);
  ck("only_two_exact_review_schemas",eq(A.allowed,["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"])&&eq(Object.keys(A.per_module).sort(),[...mods].sort()));
  const map=new Map(M.entries.map(e=>[e.original_commit+"\n"+e.original_path,e]));
  function textOrigin(o,text){const e=map.get(o.commit+"\n"+o.path),p=H(text);return !!e&&e.expected.bytes===p.bytes&&e.expected.sha256===p.sha256&&e.expected.git_blob_sha1===p.git_blob&&["bytes","sha256","git_blob"].every(k=>o[k]===p[k]);}
  for(const t of S.targets){
    const source=F[t.source_path.slice(pre.length+1)],audit=F[t.audit_path.slice(pre.length+1)],rt=F[t.original_source_review.local_file],r=JSON.parse(rt);
    for(const role of ["source","audit"])ck("full_origin:"+t.module+":"+role,textOrigin({commit:t[role+"_origin_commit"],path:t[role+"_origin_path"],bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},role==="source"?source:audit));
    ck("full_review_origin:"+t.module,textOrigin(t.original_source_review,rt));
    ck("source_review_contract:"+t.module,r.schema===t.source_review_schema&&r.schema===A.per_module[t.module]&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.blockers.length===0&&r.checks_failed===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    ck("review_source_audit_authorities:"+t.module,["source","audit"].every(k=>{const x=r[k];return x.commit===t[k+"_origin_commit"]&&x.path===t[k+"_origin_path"]&&x.bytes===t[k+"_bytes"]&&x.sha256===t[k+"_sha256"]&&x.git_blob_sha1===t[k+"_git_blob"];}));
    const pub={},exp={};
    for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const i=m.index+m[0].length;pub[t.module+"."+m[1]]=source.slice(i,source.indexOf(":=",i)).trim();}
    const examples=[...audit.matchAll(/^example\b/gm)];
    for(let j=0;j<examples.length;j++){const m=examples[j],i=m.index+m[0].length;exp[t.endpoints[j]]=audit.slice(i,audit.indexOf(":=",i)).trim();}
    ck("complete_literal_types:"+t.module,eq(pub,exp)&&eq(pub,r.full_public_types)&&eq(exp,r.full_expanded_types)&&eq(pub,Object.fromEntries(t.endpoints.map(e=>[e,T.full_public_types[e]])))&&examples.length===1);
    ck("exact_source_audit_imports:"+t.module,eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
    const ns=source.indexOf("namespace "+t.module+"\n"),ne=source.lastIndexOf("end "+t.module),commands=[...source.matchAll(/^#print axioms (.+)$/gm)];
    const resolved=commands.map(m=>t.endpoints.includes(m[1])?m[1]:/^[A-Za-z_][A-Za-z0-9_]*$/.test(m[1])&&ns<m.index&&m.index<ne?t.module+"."+m[1]:null);
    ck("exact_axiom_resolution:"+t.module,eq(resolved,t.endpoints)&&eq(commands.map(m=>m[1]),t.source_axiom_commands)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
  }

  ck("cache180_origins30_opaque17",M.entries.length===180&&Object.keys(M.original_api_commits).length===30&&M.entries.filter(e=>e.content_kind==="opaque_binary").length===17&&M.scope.addresses===180&&M.scope.original_commits===30&&M.scope.opaque_binary_entries===17);
  ck("actual_DATA_snapshot_binding",K.snapshot_commit===P.data_metadata.sha&&K.snapshot_tree===P.data_metadata.tree.sha&&K.snapshot_cache_tree===P.data_cache_path.entry.sha&&K.manifest_origin.path===pre+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&eq(H(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,K.manifest_origin[k]]))));
  ck("153_original_mappings_preserved",M.entries.slice(0,153).every((e,i)=>eq({...e,cache_path:P.baseline_cache.entries[i].cache_path},P.baseline_cache.entries[i])));
  const originSet=new Set(),cacheSet=new Set(),leaves=new Map(P.data_subtree_delta.filter(d=>d.path.startsWith("origin-cache/")).map(d=>[pre+"/"+d.path,d.after]));
  for(const e of M.entries){
    originSet.add(e.original_commit);const parts=e.original_path.split("/");let tree=M.original_api_commits[e.original_commit]?.tree.sha,ok=tree===e.original_root_tree&&parts.length===e.original_path_chain.length;
    for(let i=0;i<parts.length;i++){const q=e.original_path_chain[i];ok=ok&&q.parent_tree_sha===tree&&q.path===parts[i]&&q.type===(i+1===parts.length?"blob":"tree")&&q.mode===(i+1===parts.length?"100644":"040000");tree=q.sha;}
    const leaf=e.original_path_chain.at(-1),current=leaves.get(e.cache_path),keys=["path","mode","type","sha","size"];
    ok=ok&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&e.cache_path===pre+"/origin-cache/"+e.original_commit+"/"+e.original_path&&!cacheSet.has(e.cache_path)&&current?.sha===leaf.sha&&current?.size===leaf.size&&current?.mode==="100644"&&eq(Object.fromEntries(keys.map(k=>[k,e.original_leaf[k]])),Object.fromEntries(keys.map(k=>[k,leaf[k]])));
    ck("original_and_current_cache_leaf:"+e.original_commit+":"+e.original_path,ok);cacheSet.add(e.cache_path);
  }
  ck("cache_no_unused_origin_or_duplicate",originSet.size===30&&eq([...originSet].sort(),Object.keys(M.original_api_commits).sort())&&cacheSet.size===180);
  ck("new3_exact25_read_boundary",P.new3_readbacks.length===25&&P.new3_readbacks.filter(x=>x.kind==="opaque_binary").length===3&&P.new3_readbacks.filter(x=>typeof x.text==="string").length===22);
  for(const r of P.new3_readbacks){
    const e=map.get(r.commit+"\n"+r.path);let ok=!!e&&e.expected.git_blob_sha1===r.git_blob&&e.expected.bytes===r.bytes&&e.expected.sha256===r.sha256;
    ok=ok&&(r.kind==="opaque_binary"?!Object.hasOwn(r,"text"):eq(H(r.text),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
    ck("new3_custody:"+r.path,ok);
  }
  let reader=P.baseline_reader;
  for(const fr of I.reader_frames){ck("reader_forward:"+fr.id,reader.split(fr.before).length===2);reader=reader.replace(fr.before,fr.after);}
  ck("whole_reader_forward",reader===F["git_origin_cache.py"]);
  for(const fr of [...I.reader_frames].reverse()){ck("reader_inverse:"+fr.id,reader.split(fr.after).length===2);reader=reader.replace(fr.after,fr.before);}
  ck("whole_reader_inverse",reader===P.baseline_reader);
  const rb=R.blocks(P.baseline_reader).list,ra=R.blocks(F["git_origin_cache.py"]).list;
  ck("only_reader_class_guard_changes",eq(ra.filter(x=>rb.find(y=>y.name===x.name)?.body!==x.body).map(x=>x.name),["ApiOriginCache"]));
  const actual=pre+"/GIT_ORIGIN_CACHE_MANIFEST.json",old="research/checkpoints/nine-source-git-transport-recovery/",derived=(pre+"/origin-cache").split("/").slice(0,-1).join("/")+"/";
  ck("old_guard_rejects_actual_SIX",!actual.startsWith(old));ck("derived_guard_accepts_actual_SIX",actual.startsWith(derived));
  for(const bad of ["research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json","research/checkpoints/actual196-five-exterior-union93-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",pre+"-other/GIT_ORIGIN_CACHE_MANIFEST.json",old+"GIT_ORIGIN_CACHE_MANIFEST.json"])ck("wrong_prefix_rejected:"+bad,!bad.startsWith(derived));
  let c=I.baseline.controller,w=I.baseline.workflow;
  for(const fr of B.frames){let x=fr.file.endsWith(".py")?c:w;ck("runtime_forward:"+fr.id,x.split(fr.before).length===2);x=x.replace(fr.before,fr.after);if(fr.file.endsWith(".py"))c=x;else w=x;}
  ck("whole_runtime_forward",c===C&&w===W);
  for(const fr of [...B.frames].reverse()){let x=fr.file.endsWith(".py")?c:w;ck("runtime_inverse:"+fr.id,x.split(fr.after).length===2);x=x.replace(fr.after,fr.before);if(fr.file.endsWith(".py"))c=x;else w=x;}
  ck("whole_runtime_inverse",c===I.baseline.controller&&w===I.baseline.workflow);
  const cb=R.blocks(I.baseline.controller).list,ca=R.blocks(C).list;
  ck("five_changed_whole_controller_blocks",eq(ca.filter(x=>cb.find(y=>y.name===x.name)?.body!==x.body).map(x=>x.name),["load_scope","bind_control_review","preflight","prepare","NativeGate"])&&eq(cb.map(x=>x.name),ca.map(x=>x.name)));
  for(const x of ca)if(!B.functionBindings.changed_controller_callables.includes(x.name))ck("unchanged_callable:"+x.name,x.body===cb.find(y=>y.name===x.name).body);
  const method=(text,name)=>{const i=text.indexOf("    def "+name+"("),j=text.indexOf("\n    def ",i+1);return text.slice(i,j<0?text.length:j);};
  ck("strict_stage_body_literal",method(C,"stage")===method(I.baseline.controller,"stage")&&method(C,"stage").includes("subprocess.Popen"));
  ck("fixed_resource_checker_globals",["FLAGS","CAP","BUDGET","VERIFIER_SHA","PROVIDER_SHA","CLOSURE_SHA","BRANCH"].every(k=>{const re=new RegExp("^"+k+"=.*$","m");return C.match(re)?.[0]===I.baseline.controller.match(re)?.[0];}));
  for(const n of ["restore_union91.py","restore_original_members.py","original_provider.py"])ck("unchanged_program:"+n,F[n]===I.baseline.support[n]);
  ck("current_installer_whole_exact",F["restore_received_git3.py"]===P.ready_installer);
  const pins=JSON.parse(C.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]);
  for(const[n,p]of Object.entries(pins))ck("INPUT_PINS:"+n,Object.entries(p).every(([k,v])=>H(F[n])[k]===v));
  ck("24_exact_control_roles",Object.keys(Q.roles).length===24&&Object.entries(Q.roles).every(([role,p])=>p.path===pre+"/"+B.roles[role]&&eq(H(F[B.roles[role]]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob})));
  ck("all_runtime_files_present",[...B.controlFiles,...B.executableFiles].every(n=>typeof F[n]==="string"||n==="AUTHOR_CHECKS.json"));
  ck("distinct_fresh_controls_required",C.includes('len(reviewers)==len(set(reviewers))==2')&&Q.required_report_schema==="p196-six-source-union94-control-review-v1");
  const prepare=ca.find(x=>x.name==="prepare").body,gate=ca.find(x=>x.name==="NativeGate").body;
  ck("91_182_base_guards",prepare.includes('restoration["provider_count"]==91 and restoration["source_object_files"]==182')&&gate.includes('restored_result["provider_count"]==91')&&gate.includes('restored_result["source_object_files"]==182'));
  ck("94_188_only_after_actual_extra_restore",prepare.indexOf("restore_received_git3.restore")>prepare.indexOf('restoration["provider_count"]==91')&&prepare.indexOf('"source_object_files":188')>prepare.indexOf("restore_received_git3.restore")&&gate.includes('self.bound["source_object_files"]==188'));
  ck("exact_eight_old_map_fields",["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"].every(k=>prepare.includes('"'+k+'"'))&&prepare.includes("==base_old")&&gate.includes('item[role]==self.bound["dependencies"][module][role]'));
  ck("zero_extra_action_guards",["original_artifact_requests","accepted_proof_processes","native_processes","ref_mutations","canonical_keys_created","trace_files_created"].every(k=>prepare.includes('extra_result["'+k+'"]')&&gate.includes('extra_result["'+k+'"]')));
  const grafts=JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]).grafts,gm=new Map(P.graft_bindings.map(x=>[x.path,x.leaf]));
  ck("old6_111_exact_graft_metadata",grafts.length===111&&grafts.every(g=>{const l=gm.get(g.path);return l?.sha===g.git_blob&&l?.size===g.bytes&&l?.mode==="100644"&&(!F[g.path]||H(F[g.path]).git_blob===g.git_blob);}));
  ck("inactive_owned_workflows",P.parent_workflows.filter(n=>/^research-serotine(95|134)-/.test(n)).every(n=>n==="research-serotine95-metadata.yml"));
  ck("unchanged_workflow_resources_permissions",W.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&W.includes("contents: read")&&!W.includes("contents: write")&&W.includes("timeout-minutes: 40")&&W.includes("ulimit -v 8388608")&&W.includes("ulimit -s 65536")&&W.includes("ulimit -t 1200")&&W.includes("fetch-depth: 2"));
  return {schema:"p196-six-runtime-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,new_module_count:6,new_endpoint_count:6,new_native_stages:18,provider_count:94,base_provider_count:91,base_source_object_files:182,completed_source_object_files:188,descriptor_sha256:B.descriptor,python_executions:0,lean_executions:0,original_endpoint_requests:0,archive_requests:0,terminal_body_reads:0,opaque_payload_reads:0,ref_mutations:0,qualification:"Generated-source and actual metadata checks only. Prior source approvals, receiver execution and prior controls keep their separate counts and authorship. No native acceptance is inferred."};
}
