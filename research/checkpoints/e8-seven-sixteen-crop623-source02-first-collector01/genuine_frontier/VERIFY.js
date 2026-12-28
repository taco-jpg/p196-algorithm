function verifyLeading716CollectorPeer(T,I,E,G){
 const checks=[],sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),j=k=>JSON.parse(T[k]),pin=t=>G.textPin(t),c=(name,ok,detail)=>{checks.push({name,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
 for(const r of I.records){c("input.full_text."+r.role,typeof T[r.role]==="string",r.pin);const p=pin(T[r.role]);for(const k of ["git_blob","sha256","bytes"])c("input."+k+"."+r.role,p[k]===r.pin[k],p[k]);}
 const C=j("config"),P=j("packet"),A=j("API"),D=j("derivation"),K=j("contract"),S=j("scope"),H=j("author_handoff"),M=j("author_manifest"),U=j("author_custody");
 const source=T.publisher,workflow=T.workflow,old=T.baseline_publisher,ow=T.baseline_workflow;
 c("fixed_root158",eq(C.fixed_parent,{commit:"41adf6fa0ab571c6a529ff80a1a0631ab8198de4",tree:"4a3e423127bb5e75d255b607ce9b3c7f84c43aa6"}),C.fixed_parent);
 c("selected_candidate",H.candidate.commit==="0a1edd28223ba15f4fc8840ddbc0798c20cac4ca"&&H.candidate.tree==="633dbf4a5bda43c4f1f7f0d4e078f3949deb22ac"&&H.candidate.sole_parent===C.fixed_parent.commit,H.candidate);
 c("packet_exact_selected_controls",eq(P.publisher,pin(source))&&eq(P.workflow_pin,pin(workflow))&&eq(H.publisher,P.publisher)&&eq(H.workflow,P.workflow_pin),{publisher:pin(source),workflow:pin(workflow)});
 c("packet_manifest_custody_triangle",eq(U.packet,pin(T.packet))&&eq(U.manifest,pin(T.author_manifest))&&eq(H.custody,pin(T.author_custody))&&eq(H.manifest,pin(T.author_manifest)),null);
 for(const [role,before,after,expectedGroups,expectedRegions]of [["publisher",old,source,9,12],["workflow",ow,workflow,5,14]]){
  const d=D[role];c(role+".baseline_pin",eq(pin(before),d.baseline),d.baseline);c(role+".current_pin",eq(pin(after),d.current),d.current);
  c(role+".exact_group_count",d.groups.length===expectedGroups,expectedGroups);c(role+".exact_region_count",d.groups.reduce((s,g)=>s+g.occurrences,0)===expectedRegions,expectedRegions);
  let f=before;for(const [i,g]of d.groups.entries()){c(role+".forward_input."+i,eq(pin(f),g.input),g.input);c(role+".forward_count."+i,g.before.length>0&&f.split(g.before).length-1===g.occurrences,g.label);f=f.split(g.before).join(g.after);c(role+".forward_output."+i,eq(pin(f),g.output),g.output);}
  c(role+".forward_full_body",f===after,pin(f));let r=after;for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];c(role+".reverse_count."+i,g.after.length>0&&r.split(g.after).length-1===g.occurrences,g.label);r=r.split(g.after).join(g.before);c(role+".reverse_input."+i,eq(pin(r),g.input),g.input);}c(role+".reverse_full_body",r===before,pin(r));
 }
 c("literal_delta_labels",eq(D.publisher.groups.map(g=>g.label),["source preparation scope","collector identity","producer run","producer job","producer head","exact selected originals","original output prefix","source producer workflow","explicit receipt-first tuple"]),D.publisher.groups.map(g=>g.label));
 c("no_algorithm_or_limits_delta",D.archive_algorithm_changes===0&&D.resource_changes===0&&D.producer_success_guards_unchanged===true&&D.explicit_receipt_first_semantics_unchanged===true,null);
 const ds=s=>{const lines=s.split("\n"),off=[];let at=0;for(const l of lines){off.push(at);at+=l.length+1;}const out=[];for(let n=0;n<lines.length;n++){const m=/^( *)def ([A-Za-z_]\w*)\(.*\):$/.exec(lines[n]);if(!m)continue;let end=n+1;for(;end<lines.length;end++){if(lines[end].trim()&&/^\s*/.exec(lines[end])[0].length<=m[1].length)break;}const e=end<lines.length?off[end]:s.length;out.push({qualified:m[2]==="redirect_request"?"NoRedirect.redirect_request":["flush","add"].includes(m[2])?"main."+m[2]:m[2],header:lines[n],start:off[n],header_end:off[n]+lines[n].length,end:e,body:s.slice(off[n],e),start_line:n+1,end_line:end+1});}return out;};
 const before=ds(old),after=ds(source);c("callable_inventory_exact",before.length===11&&after.length===11&&A.declarations.length===11,after.map(x=>x.qualified));
 const expectedNames=["NoRedirect.redirect_request","sha","git_blob","save","stop","request","upload_blob","download","main","main.flush","main.add"];
 c("callable_names_exact",eq(after.map(x=>x.qualified),expectedNames),expectedNames);let same=0;
 for(let n=0;n<11;n++){const b=before[n],a=after[n],d=A.declarations[n];c("header_unchanged."+a.qualified,b.header===a.header&&d.header_unchanged&&d.name===a.qualified,a.header);
  for(const [tag,x,s,record]of [["before",b,old,d.before],["after",a,source,d.after]]){
   c("header_slice."+a.qualified+"."+tag,s.slice(x.start,x.header_end)===record.header&&record.header===x.header&&record.header_start_utf16===x.start&&record.header_end_utf16===x.header_end&&s[x.header_end]==="\n",{start:x.start,end:x.header_end});
   c("whole_definition_slice."+a.qualified+"."+tag,record.body_start_utf16===x.start&&record.body_end_utf16===x.end&&record.body===x.body&&eq(record.pin,pin(x.body)),record.pin);
   c("definition_lines."+a.qualified+"."+tag,record.start_line===x.start_line&&record.end_line_exclusive===x.end_line,{start:x.start_line,end:x.end_line});
   c("definition_contains_header."+a.qualified+"."+tag,x.start<x.header_end&&x.header_end<x.end&&record.body.startsWith(record.header+"\n"),null);
  }
  const identical=b.body===a.body;if(identical)same++;c("whole_body_classification."+a.qualified,d.complete_body_unchanged===identical&&(a.qualified==="main"?!identical:identical),identical);
 }
 c("ten_unchanged_complete_bodies",same===10&&A.unchanged_complete_bodies===10,10);
 const extractLoop=s=>{const a=s.indexOf("            data = download(aid)\n"),b=s.indexOf("        flush()\n        STATE.update(status=",a);if(a<0||b<=a)throw Error("complete archive body");return s.slice(a,b);},loop=extractLoop(source);
 c("complete_archive_loop_identical",loop===extractLoop(old)&&loop===A.complete_archive_loop.current.text&&eq(pin(loop),A.complete_archive_loop.current.pin),pin(loop));
 c("complete_nested_publishers_identical",["main.flush","main.add"].every(name=>before.find(x=>x.qualified===name).body===after.find(x=>x.qualified===name).body),null);
 c("redirect_class_identical",source.slice(source.indexOf("class NoRedirect("),source.indexOf("def sha("))===old.slice(old.indexOf("class NoRedirect("),old.indexOf("def sha(")),null);
 const rt=j("producer_terminal"),bt=j("baseline_terminal");
 for(const [label,term,e]of [["producer",rt,C.producer],["executed_baseline",bt,C.baseline]]){const r=term.run,js=term.jobs.jobs;c(label+".completed_success",r.status==="completed"&&r.conclusion==="success"&&r.run_attempt===1,{status:r.status,conclusion:r.conclusion});c(label+".head_run_job",r.id===e.run&&r.head_sha===(e.head||e.commit)&&js.length===1&&js[0].id===e.job&&js[0].run_id===r.id&&js[0].status==="completed"&&js[0].conclusion==="success",{run:r.id,head:r.head_sha,job:js[0]?.id});}
 c("producer_branch_workflow",rt.run.head_branch===C.producer.branch&&rt.run.path===C.producer.workflow,{branch:rt.run.head_branch,workflow:rt.run.path});
 c("baseline_original_history_consumed",C.baseline.current_original_and_log_status==="CONSUMED_FOREVER"&&j("root_state").current_runtime.Fifth03.first_original_collector.candidate===C.baseline.commit&&j("root_state").current_runtime.Fifth03.first_original_collector.originals==="CONSUMED_ALL_MEMBERS_PRESERVED",null);
 c("prior_genuine_and_root_adoptions",j("baseline_peer").candidate.commit===C.baseline.commit&&j("baseline_adoption").candidate.commit===C.baseline.commit&&j("preparer_peer").candidate.commit===C.producer.head&&j("preparer_adoption").candidate.commit===C.producer.head,null);
 const expectedOriginals=[{id:18027817249,bytes:488,sha256:"ce8a3b28fed57d7ee0bf49e15e63eb18e746a72a840369036602d0e7bdf335af",label:"original_upload_receipt",name:"e8-seven-sixteen-crop623-source-prepare02-receipt-52240269960-1"},{id:18027981979,bytes:8679648,sha256:"06896fb4b683b1721978ebd61a9f7dedf05de6dce6e6b088155e0c8b1f0e5b51",label:"original_output",name:"e8-seven-sixteen-crop623-source-prepare02-52240269960-1"}];
 c("exact_only_two_selected_originals",eq(C.originals,expectedOriginals)&&eq(H.selected_originals,expectedOriginals)&&eq(P.selected_originals,expectedOriginals),expectedOriginals);
 for(const o of expectedOriginals){const r=rt.artifacts.artifacts.find(x=>x.id===o.id);c("original_saved_metadata."+o.id,r&&r.size_in_bytes===o.bytes&&r.digest==="sha256:"+o.sha256&&r.name===o.name&&r.expired===false,{id:o.id,bytes:o.bytes,sha256:o.sha256});c("original_exact_producer."+o.id,r.workflow_run.id===C.producer.run&&r.workflow_run.head_sha===C.producer.head,r.workflow_run);c("original_publisher_fixed_pin."+o.id,source.includes(o.id+': ('+o.bytes+', "'+o.sha256+'", "'+o.label+'")'),o.id);}
 c("receipt_first_explicit_tuple",source.includes("for aid in (18027817249, 18027981979):")&&!source.includes("sorted(EXPECTED)")&&eq(C.download_order,[18027817249,18027981979])&&eq(K.download_order,C.download_order),C.download_order);
 c("own_log_unrequested_and_unused",C.ownlog==="UNREQUESTED_ROOT_EXCLUSIVE_UNNECESSARY_FOR_COLLECTOR"&&!source.includes("/logs"),C.ownlog);
 const required=[
 ["request_mutation_allowlist",'assert path in ("/git/blobs", "/git/trees")'],
 ["request_read_allowlist",'assert path.startswith(("/actions/", "/git/commits/"))'],
 ["request_no_redirect_follows",'urllib.request.build_opener(NoRedirect())'],
 ["request_fixed_https","\"https://api.github.com/repos/\" + REPO + path"],
 ["request_bounded_metadata",'data = r.read(8 * 1024**2 + 1)'],
 ["request_bound_assert",'assert len(data) <= 8 * 1024**2'],
 ["download_fixed_size_expiration",'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]'],
 ["download_fixed_digest",'assert a["digest"] == "sha256:" + digest'],
 ["download_fixed_run",'assert a["workflow_run"]["id"] == ORIGINAL_RUN'],
 ["download_fixed_head",'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD'],
 ["signed_url_no_credentials",'assert p.scheme == "https" and p.hostname and not p.username and not p.password'],
 ["download_bound",'assert len(data) <= size'],
 ["download_final_integrity",'assert len(data) == size and sha(data) == digest'],
 ["upload_hash_before_post",'expected = git_blob(data)'],
 ["upload_confirm_git_identity",'assert response["sha"] == expected'],
 ["one_attempt",'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
 ["only_push",'assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
 ["only_job",'assert os.environ["GITHUB_JOB"] == "preserve"'],
 ["one_workflow_run",'assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
 ["current_head_guard",'assert current["head_sha"] == STATE["publisher_commit"]'],
 ["current_branch_workflow",'assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW'],
 ["source_completed_success",'assert original["status"] == "completed" and original["conclusion"] == "success"'],
 ["one_source_job",'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB'],
 ["source_job_success",'assert jobs["jobs"][0]["conclusion"] == "success"'],
 ["private_output",'out.mkdir(mode=0o700)'],
 ["no_existing_output",'assert not out.exists()'],
 ["token_removed_from_environment",'TOKEN = os.environ.pop("GH_TOKEN")'],
 ["one_cpu",'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
 ["no_core_dump",'resource.setrlimit(resource.RLIMIT_CORE, (0, 0))'],
 ["one_gib_as",'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
 ["cpu_600",'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
 ["wall_1200",'signal.setitimer(signal.ITIMER_REAL, 1200)'],
 ["parts_4mib",'PART = 4 * 1024**2'],
 ["expanded_512mib",'MAX_EXPANDED = 512 * 1024**2'],
 ["member_64mib",'MAX_MEMBER = 64 * 1024**2'],
 ["no_optimization",'if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
 ["path_unique_prefix",'assert path.startswith(PREFIX + "/") and path not in seen_paths'],
 ["opaque_archive_remains_opaque",'if origin.get("opaque_original_zip"): text = None'],
 ["exact_members_count",'assert 0 < len(infos) <= 10000'],
 ["exact_expanded_guard",'assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
 ["no_unsafe_name",'assert name not in names and "\\\\" not in name and "\\0" not in name'],
 ["no_absolute_dotdot",'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
 ["normalized_paths",'assert rel.parts and rel.as_posix() == name.rstrip("/")'],
 ["regular_or_directory_no_encryption",'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],
 ["regular_member_guard",'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
 ["exact_member_length",'assert len(raw) == info.file_size'],
 ["failure_receipt",'STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'],
 ["redacted_failure",'raise RuntimeError("Immutable metadata publication failed; original receipt is authoritative") from None'],
 ["token_cleanup",'finally:\n        TOKEN = None']
 ];
 for(const [name,s]of required)c("unchanged_safety."+name,source.includes(s)&&old.includes(s),s);
 const download=after.find(x=>x.qualified==="download").body,main=after.find(x=>x.qualified==="main").body;
 c("download_started_durable_before_original_get",download.indexOf('STATE["artifacts"].append(record); save()')<download.indexOf('"/zip", redirect=True'),null);
 c("started_receipt_before_resource_limits",main.indexOf('STATE["publisher_run"]')<main.indexOf("resource.setrlimit")&&main.indexOf("    save()\n")<main.indexOf("resource.setrlimit"),null);
 c("archive_hash_manifest_flush_before_parse",loop.indexOf("parts_manifest =")<loop.indexOf("with zipfile.ZipFile")&&loop.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<loop.indexOf("with zipfile.ZipFile"),null);
 c("directory_durable_before_all_guards",loop.indexOf('STATE.setdefault("archive_directories"')<loop.indexOf("assert 0 < len(infos)")&&loop.indexOf('"/archive_directories/"')<loop.indexOf('STATE.setdefault("archive_directories"'),null);
 c("failure_catches_publication_operations",main.indexOf("    try:\n")<main.indexOf('current = request(')&&main.includes("    except BaseException as error:")&&main.includes("        save()\n        print("),null);
 c("no_proof_runtime_commands",!/\b(subprocess|os\.system|eval\(|exec\()/.test(source)&&!source.includes("/dispatches")&&!source.includes("/git/refs")&&!source.includes('request("/git/commits",'),null);
 const wg=["actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s python3","persist-credentials: false","fetch-depth: 1","sparse-checkout-cone-mode: false","PYTHONOPTIMIZE: '0'","LEAN_NUM_THREADS: '1'","cancel-in-progress: false","if-no-files-found: error","retention-days: 90","assert p.is_file() and not p.is_symlink()","ast.parse(p.read_text(encoding='utf-8'))","test \"$PUBLISH_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 for(const [i,s]of wg.entries())c("workflow_guard."+i,workflow.includes(s)&&ow.includes(s),s);
 c("workflow_byte_digest_guards",workflow.includes("assert p.stat().st_size == "+pin(source).bytes)&&workflow.includes("'"+pin(source).sha256+"'"),pin(source));
 const sp=workflow.match(/sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/);const selected=sp?sp[1].trim().split("\n").map(x=>x.trim().replace(/^\//,"")):[];
 c("all_runtime_dependencies_exact_one_publisher",eq(selected,[C.publisher_path])&&eq(A.runtime_checkout_paths,selected)&&eq(P.runtime_checkout_paths,selected),selected);
 c("workflow_branch_and_changed_paths",workflow.includes("branches: ["+C.branch+"]")&&workflow.includes("      - "+C.workflow_path)&&workflow.includes("      - "+C.control_dir+"/**"),null);
 c("same_resource_contract",eq(C.limits,K.limits)&&eq(C.limits,j("baseline_packet").limits)&&eq(C.limits,A.limits),C.limits);
 const R=j("required101"),SD=j("source_dependencies"),map=j("crop_map"),cr=j("crop_receipt"),root=j("crop_root"),plan=j("proof_plan"),pd=j("preparer_descriptor"),sr=j("source_review"),spacket=j("source_packet");
 c("actual_crop623_map_and_receipt",Object.keys(map).length===623&&cr.pairs===623&&root.pairs===623&&eq(root.actual_tuple,C.accepted_input.identity),C.accepted_input.identity);
 c("actual_input_full_pins",eq(root.modules,pin(T.crop_map))&&eq(root.intake_receipt,pin(T.crop_receipt))&&eq(root.source_plan,pin(T.crop_plan))&&cr.modules_sha256===pin(T.crop_map).sha256&&cr.source_plan_sha256===pin(T.crop_plan).sha256,null);
 c("exact_required101_count",R.count===101&&Object.keys(R.records).length===101&&Object.keys(SD.records).length===101&&SD.original100_count===100&&SD.accepted_crop_count===1,null);
 for(const [name,r]of Object.entries(R.records)){c("required_record_actual_map."+name,eq(r,map[name]),{module:name,full_record_sha256:pin(JSON.stringify(sort(r))).sha256});c("required_record_descriptor."+name,eq(r,SD.records[name])&&pd.targets[0].required_project_dependency_names.includes(name)&&plan.seven_sixteen_crop623_staging.accepted_dependency_names.includes(name),name);}
 const direct=T.prepared_source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim()),seen=new Set(),visit=n=>{if(seen.has(n))return;const r=map[n];if(!r)throw Error("missing actual import "+n);seen.add(n);for(const m of r.imports||[]){if(m.startsWith("P196."))visit(m);else c("toolchain_import."+n+"."+m,SD.toolchain_imports.includes(m),m);}};for(const n of direct)visit(n);
 c("exact_transitive_closure",eq([...seen].sort(),Object.keys(R.records).sort())&&eq(direct,SD.direct_imports),{direct,count:seen.size});
 const order=SD.dependency_before_consumer_order;for(const [i,n]of order.entries())c("topological."+n,(map[n].imports||[]).filter(x=>x.startsWith("P196.")).every(x=>order.indexOf(x)>=0&&order.indexOf(x)<i),i);
 c("target_source_and_plan_exact",eq(pin(T.prepared_source),C.prepared_source)&&eq(spacket.target.source,C.prepared_source)&&eq(pin(T.proof_plan),C.prepared_proof_plan),C.prepared_source);
 c("source_genuine_unchanged",sr.status==="PASS_SOURCE_REPAIR_UNCOMPILED"&&eq(sr.current_source,C.prepared_source)&&sr.requested_source_corrections.length===0,pin(T.source_review));
 c("one_source_two_endpoints",C.target_order.length===1&&C.public_endpoints.length===2&&eq(plan.target_order,C.target_order)&&eq(plan.modules[C.target_order[0]].endpoints,C.public_endpoints)&&eq(pd.target_order,C.target_order),C.public_endpoints);
 for(const ty of spacket.target.public_types)c("complete_public_type."+ty.name,T.prepared_source.includes(ty.header)&&eq(pin(ty.header),ty.header_pin)&&eq(S.complete_public_types.find(x=>x.name===ty.name),ty),ty.header_pin);
 c("no_pending_provider_or_map_union",SD.pending_provider_count===0&&!SD.accepted_object_union_created&&R.pending_external_source_dependencies.length===0&&!S.runtime_map_union,null);
 for(const k of ["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result"])c("actual_result_unclaimed."+k,C[k]===null&&H[k]===null&&P[k]===null&&K[k]===null&&S[k]===null,null);
 c("complete_author_manifest_totals",M.primary_payload_count===43&&M.primary_payload_bytes===2526501&&M.records.length===43&&M.records.reduce((s,r)=>s+r.pin.bytes,0)===2526501,null);
 for(const r of M.records){const matching=I.records.find(x=>x.pin.git_blob===r.pin.git_blob);c("manifest_full_body."+r.files[0].role,matching&&eq(pin(T[matching.role]),r.pin),r.pin);for(const f of r.files)c("manifest_path."+f.role,H.physical_additions.some(x=>x.path===f.path&&eq(x.pin,r.pin)),f.path);}
 c("author_static_exact_reproduction",eq(pin(T.author_reproduced_checks),pin(T.static)),pin(T.static));
 c("author_claims_no_correction",H.known_blockers.length===0&&H.source_changes_requested.length===0&&H.control_changes_requested.length===0,null);
 for(const [sha,n]of Object.entries(E.trees))c("canonical_complete_tree."+sha,n.sha===sha&&n.truncated===false&&G.treeHash(n.tree)===sha,{entries:n.tree.length});
 function replayDiff(label,d,expected){const found=[],nodes=[];function walk(a,b,path){if(a===b)return;const A=a?E.trees[a]:{tree:[]},B=E.trees[b];c(label+".complete_pair."+path,!!A&&!!B,{before:a,after:b});nodes.push({path,before:a,after:b});const am=new Map(A.tree.map(x=>[x.path,x])),bm=new Map(B.tree.map(x=>[x.path,x]));for(const[name,x]of am)c(label+".no_deletion."+path+name,bm.has(name),x.sha);for(const[name,y]of bm){const x=am.get(name),p=path+name;if(x&&x.sha===y.sha&&x.type===y.type&&x.mode===y.mode)continue;c(label+".compatible_entry."+p,!x||(x.type===y.type&&x.mode===y.mode),{before:x?.sha||null,after:y.sha});if(y.type==="tree")walk(x?.sha||null,y.sha,p+"/");else{c(label+".new_regular_leaf."+p,!x&&y.type==="blob"&&y.mode==="100644",y.sha);found.push({path:p,git_blob:y.sha,bytes:y.size,mode:y.mode,type:y.type});}}}walk(d.before,d.after,"");c(label+".all_planned_paths",eq(found.map(x=>x.path).sort(),expected.map(x=>x.path).sort()),found.length);for(const x of found){const e=expected.find(r=>r.path===x.path);c(label+".exact_planned_pin."+x.path,e.pin.git_blob===x.git_blob&&e.pin.bytes===x.bytes,e.pin);}c(label+".recomputed_nodes",eq(nodes.sort((a,b)=>a.path.localeCompare(b.path)),d.pairs),nodes.length);return{leaves:found.length,nodes:nodes.length};}
 const candidateRows=H.physical_additions.slice(0,41),closureRows=H.physical_additions.slice(41);
 const counts=replayDiff("candidate",E.candidate_diff,candidateRows),closure=replayDiff("author_closure",E.author_closure_diff,closureRows);
 c("candidate_scope_41_13",counts.leaves===41&&counts.nodes===13,counts);c("author_closure_scope_5_4",closure.leaves===5&&closure.nodes===4,closure);
 const commitSpecs=[[C.fixed_parent.commit,C.fixed_parent.tree,null],[H.candidate.commit,H.candidate.tree,C.fixed_parent.commit],[H.detached.commit,H.detached.tree,H.candidate.commit],[C.baseline.commit,C.baseline.tree,null],[C.producer.head,C.producer.tree,null]];
 for(const [sha,tree,parent]of commitSpecs){const r=E.commits[sha];c("commit_exact."+sha,r?.sha===sha&&r.tree.sha===tree&&(!parent||(r.parents.length===1&&r.parents[0].sha===parent)),{tree,parent});}
 function resolve(tree,path){for(const [i,name]of path.split("/").entries()){const node=E.trees[tree],e=node?.tree.find(x=>x.path===name);if(!e)throw Error("unbound "+path);if(i===path.split("/").length-1)return e;if(e.type!=="tree")throw Error("non-tree "+path);tree=e.sha;}}
 const F=j("fresh_bindings"),expectedLists=[["baseline",C.baseline.tree,Object.entries(F.baseline.paths.leaves).map(([path,p])=>({path,pin:{git_blob:p.sha,bytes:p.size}}))],["producer",C.producer.tree,Object.entries(F.producer.paths.leaves).map(([path,p])=>({path,pin:{git_blob:p.sha,bytes:p.size}}))],["runtime",H.candidate.tree,[{path:C.publisher_path,pin:pin(source)},{path:C.workflow_path,pin:pin(workflow)}]]];
 for(const [label,tree,rows]of expectedLists)for(const r of rows){const e=resolve(tree,r.path);c(label+".fresh_leaf."+r.path,e.type==="blob"&&e.mode==="100644"&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes,r.pin);}
 c("runtime_no_extra_checkout",selected.length===1&&selected[0]===C.publisher_path,null);
 return{schema:"p196.e8.leading716-source02-first-collector.genuine-peer-checks.v1",status:"PASS",check_count:checks.length,checks,counts:{primary_payloads:43,primary_bytes:2526501,callable_headers:11,unchanged_complete_bodies:10,publisher_groups:9,publisher_regions:12,workflow_groups:5,workflow_regions:14,complete_required_records:101,candidate_additions:counts.leaves,candidate_nodes:counts.nodes,author_closure_additions:closure.leaves,author_closure_nodes:closure.nodes,runtime_checkout_leaves:1},compiler_calls:0,original_requests:0,ref_actions:0,source_changes_requested:[],control_changes_requested:[]};
}
