function reviewMainHelperDelta(H,d){
 const rows=[],groupRows=[];const ok=(id,pass,detail={})=>rows.push({id,pass:pass===true,...detail});
 const eq=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const order=["publisher","boundpublisher","activation","admission"],counts=[7,8,5,6];
 ok("delta.four_files_26_groups",d.delta.files.length===4&&d.delta.total_groups===26);
 for(let i=0;i<4;i++){
  const name=order[i],x=d.delta.files[i],old=d.old[name],cur=d.current[name];
  ok(name+".old_pin",eq(H.fingerprint(old),x.original));ok(name+".current_pin",eq(H.fingerprint(cur),x.current));
  ok(name+".group_count",x.groups.length===counts[i]&&x.group_count===counts[i]);
  let f=old,b=cur,fu=true,bu=true;
  for(const g of x.groups){const n=f.split(g.before).length-1;groupRows.push({file:name,group:g.id,direction:"forward",occurrences:n});fu&&=n===1&&g.occurrences===1;if(n!==1)break;f=f.replace(g.before,g.after);}
  for(const g of x.groups.slice().reverse()){const n=b.split(g.after).length-1;groupRows.push({file:name,group:g.id,direction:"inverse",occurrences:n});bu&&=n===1&&g.occurrences===1;if(n!==1)break;b=b.replace(g.after,g.before);}
  ok(name+".whole_forward",fu&&f===cur);ok(name+".whole_inverse",bu&&b===old);
  const guard=cur.split("\n").find(s=>s.startsWith("if(!mainRoute||"))||"";
  const terms=['mainRoute.schema!=="p196-root797-main-cas-route-state-v1"','mainRoute.enabled!==true','mainRoute.repository!=="taco-jpg/p196-algorithm"','mainRoute.branch!=="main"','mainRoute.ref!=="refs/heads/main"','typeof mainRoute.expected_sha!=="string"','!/^[0-9a-f]{40}$/.test(mainRoute.expected_sha)','typeof mainRoute.base_tree_sha!=="string"','!/^[0-9a-f]{40}$/.test(mainRoute.base_tree_sha)'];
  ok(name+".main_state_guard",terms.every(s=>guard.includes(s)));
  ok(name+".guard_precedes_external_call",guard.length>0&&(cur.indexOf("await tools.")<0||cur.indexOf(guard)<cur.indexOf("await tools.")));
  ok(name+".no_legacy_head_or_force_override",!cur.includes('load("root198_latest_ref")')&&!cur.includes('load("root198_latest_tree")')&&!cur.includes("p196-custody/f86-v163-recovery")&&!cur.includes("force:true"));
  const m=d.map.candidate_functions[i];ok(name+".dependency_binding",m.function===x.current_function&&m.code_store===x.new_code_store&&eq(m.pin,H.fingerprint(cur))&&eq(m.predecessor,H.fingerprint(old)));
 }
 const span=(s,a,z)=>{const i=s.indexOf(a),j=s.indexOf(z,i+a.length);return i<0||j<i?null:s.slice(i,j);};
 const same=(n,id,a,z)=>{const x=span(d.old[n],a,z),y=span(d.current[n],a,z);ok(id,x!==null&&x===y,{start:a,end:z,bytes:x===null?null:H.fingerprint(x).bytes});};
 same("publisher","publisher.create_and_hash_span","for(const p of paths)","const candidate=");
 same("publisher","publisher.readback_span","const rows=[];","const moved=");
 same("boundpublisher","boundpublisher.packet_tree_span"," const pins={};"," let candidate=");
 same("boundpublisher","boundpublisher.critical_readback_span"," let critical="," const moved=");
 same("activation","activation.existing_review_claim_closure_ledger_span","const current=load(","const files=");
 same("admission","admission.existing_actual_evidence_decimal_cost_span","const a=load(",'files["research/checkpoints/root797-');
 same("admission","admission.shared_cost_prepared_stores",'store("root"+scope+"_unique_cost",cost);',"\n}\nconst p=");
 same("admission","admission.shared_accepted_result",'const cp=load("root516_current_checkpoint");cp.current_accepted_components',"\nreturn{...published,scope,");
 for(const n of ["publisher","boundpublisher"]){
  const s=d.current[n],cas=n==="publisher"?'branch_name:"main",expected_sha:parent,force:false,sha:commit.sha':'branch_name:"main",expected_sha:candidate.parent,force:false,sha:candidate.commit';
  ok(n+".exact_nonforced_CAS",s.includes(cas)&&(s.match(/github_update_ref/g)||[]).length===1&&(s.match(/force:false/g)||[]).length===1);
  ok(n+".isolated_key_before_cache",s.indexOf('!key.startsWith("root797_main_")')>=0&&s.indexOf('!key.startsWith("root797_main_")')<s.indexOf('load(key+"_published")'));
  ok(n+".state_after_success",s.indexOf('store("root797_main_route_state"')>s.indexOf('if(moved.success!==true)'));
  ok(n+".main_publication_tags",s.includes('route_ref:"refs/heads/main"')&&s.includes('const out={...candidate,branch:"main"'));
 }
 const b=d.current.boundpublisher,a=d.current.activation,n=d.current.admission;
 ok("boundpublisher.cached_main_guard",b.includes('if(done.branch!=="main"||done.route_ref!=="refs/heads/main")throw Error("Cached publication is not main")'));
 ok("boundpublisher.cached_current_parent_tree_ref",b.includes('candidate.parent!==mainRoute.expected_sha||candidate.base_tree!==mainRoute.base_tree_sha||candidate.route_ref!=="refs/heads/main"'));
 ok("activation.global_dedup",a.includes('if(load("root"+scope+"_native_activation_head"))throw Error("Native already activated");'));
 ok("activation.main_preparation_before_renew",a.includes('prep.branch!=="main"||prep.route_ref!=="refs/heads/main"')&&a.indexOf('throw Error("Reviewed preparation is not a main-route publication")')<a.indexOf("serotine_renew"));
 ok("activation.current_template_hashes",a.includes('routeTemplate.expected_branch!=="main"||routeTemplate.approved_runner_sha256!==H.fingerprint(cf["HOSTED_RUNNER.py"]).sha256||routeTemplate.approved_workflow_sha256!==H.fingerprint(cf["HOSTED_WORKFLOW.yml.txt"]).sha256'));
 ok("activation.main_publisher_key",a.includes('load("root797_main_publish_reviewed_files_code")')&&a.includes('("root797_main_root"+scope+"_native_activation_publication"'));
 ok("activation.no_direct_ref",!a.includes("github_update_ref"));
 ok("admission.isolated_cache_global_cost_key",n.includes('key="root797_main_root"+scope+"_accepted_publication"')&&n.includes('costKey="unique_native"+scope+"_reconciliation"'));
 ok("admission.cached_main_guard",n.includes('if(done.branch!=="main"||done.route_ref!=="refs/heads/main")throw Error("Cached admission publication is not main")'));
 ok("admission.main_preparation_before_stage",n.includes('mainPrep.branch!=="main"||mainPrep.route_ref!=="refs/heads/main"')&&n.indexOf('throw Error("Admission requires the actual main-route preparation")')<n.indexOf('if(!load(key+"_prepared"))'));
 ok("admission.global_once_cost_guard",n.includes('if(ledger[costKey]||Object.entries(ledger).some(([k,v])=>k.includes("reconciliation")&&v?.run_id===spec.run_id)||cp.current_accepted_components["native"+scope])throw Error("Duplicate charge or admission");'));
 ok("admission.prepared_candidate_guard",n.includes('if(load(key+"_candidate"))throw Error("Resume existing publication candidate without repeating charge");')&&n.includes('if(!load(key+"_prepared")){'));
 ok("admission.main_publisher_no_direct_ref",n.includes('load("root797_main_publish_reviewed_files_code")')&&!n.includes("github_update_ref"));
 ok("state.disabled_unset",d.state.enabled===false&&d.state.expected_sha===null&&d.state.base_tree_sha===null&&d.state.last_successful_publication===null);
 ok("state.exact_main",d.state.schema==="p196-root797-main-cas-route-state-v1"&&d.state.repository==="taco-jpg/p196-algorithm"&&d.state.branch==="main"&&d.state.ref==="refs/heads/main");
 ok("map.disabled_custody",d.map.main_route_state.enabled===false&&d.map.main_route_state.expected_sha===null&&d.map.main_route_state.base_tree_sha===null&&d.map.main_route_state.actual_custody_binding===null);
 ok("map.no_actual_main_preparation",d.map.current245_main_route.actual_main_preparation_commit===null&&d.map.current245_main_route.detached_not_live_main===true);
 for(const name of ["unwrap","integrity"]){const key=name==="unwrap"?"root198_unwrap_code":"root198_hash_helpers_code",x=d.map.unchanged_shared_code.find(x=>x.store_key===key);ok(name+".unchanged_dependency",eq(x,H.fingerprint(d.dependencies[name]))&&x.unchanged_reference===true);}
 ok("author.actual_authorities_unset",["current_independent_peer","actual_main_route_state","actual_main_head","actual_main_tree","actual_main_custody","actual_native_authority","actual_operative_ledger"].every(k=>d.author[k]===null));
 ok("author.observer_history",d.observation.source_changed===false&&d.observation.helper_invoked===false&&d.observation.retained_successful_predicates===151&&d.observation.final_current_predicates===152);
 ok("current.no_old_publisher_dependency",order.every(k=>!d.current[k].includes('load("root797_publish_reviewed_files_recovered_code")')));
 return {schema:"p196-independent-main-helper-current-static-checks-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_SOURCE_DELTA":"FAIL_CURRENT_SOURCE_DELTA",rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,exact_group_directions:groupRows,helper_installation:0,helper_invocation:0,native:0,provider:0,ref_mutation:0,old_suite_rerun:0};
}
