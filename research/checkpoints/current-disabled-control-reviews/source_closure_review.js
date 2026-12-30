function semantic(p,H){
 const prev=load(p+"_root_control_delta_review"),fs=load(p+"_files"),runner=fs.find(x=>x.path==="HOSTED_RUNNER.py").content,t=JSON.parse(fs.find(x=>/TEMPLATE|template/.test(x.path)).content),ts=load(p+"_targets"),checks=[...prev.checks],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(p+": "+name);},eq=(a,b)=>H.canon(a)===H.canon(b),pin=s=>H.fingerprint(s),target=ts[0];
 C("Exactly the reviewed sole target",ts.length===1&&eq(t.target_order,[target.module]));
 const queries=s=>{const ns=[...s.matchAll(/^namespace ([A-Za-z0-9_.]+)$/gm)].at(-1)?.[1];return[...s.matchAll(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/gm)].map(x=>[x[1]==="check"?"check":"axioms",x[2].startsWith("P196.")?x[2]:ns+"."+x[2]]);};
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 for(const kind of ["source","audit"]){const s=load(p+"_"+kind),fp=pin(s);C(kind+" whole current source pin",eq([fp.bytes,fp.sha256],target[kind+"_pin"])&&fp.git_blob_sha1===target[kind+"_git_sha1"]);C(kind+" exact current imports",eq(imports(s),target[kind+"_imports"]));C(kind+" exact ordered query inventory",eq(queries(s),target[kind+"_queries"]));}
 C("Exact genuine current source peer",pin(load(p+"_source_peer")).git_blob_sha1===target.source_review_blob);
 C("All actual leaf checks remain enabled",runner.includes('"default_replay"')&&runner.includes('"full_literal_audit"')&&runner.includes('lean4checker')&&runner.includes('-DwarningAsError=true')&&runner.includes('-DautoImplicit=false'));
 C("Failure cannot give canonical admission",runner.includes('"canonical_pool_admission": False')&&runner.includes('receipt["accepted_provider_replays_started"] == 0')&&runner.includes('receipt["accepted_source_recompilations_started"] == 0'));
 if(p==="root285"){
   const m=JSON.parse(fs.find(x=>x.path==="CLOSED_ACCEPTED_OBJECT_MANIFEST.json").content),b=JSON.parse(load(p+"_baseline_manifest")),ids=JSON.parse(fs.find(x=>x.path==="ACCEPTED_OBJECT_IDENTITIES_62.json").content),bi=JSON.parse(load(p+"_baseline_identities")),ad=JSON.parse(load("prior_addon282"));
   C("Prior57 actual provider rows unchanged",eq(m.objects.slice(0,57),b.objects)&&b.objects.length===57);
   C("Sole added actual282 carrier exact",m.objects.length===58&&eq(m.objects[57],ad.carrier));
   C("Prior61 accepted identities unchanged",eq(ids.objects.slice(0,61),bi.objects)&&bi.objects.length===61);
   C("Sole added actual282 identity exact",ids.objects.length===62&&eq(ids.objects[61],ad.identity));
   C("Exactly241 encoded parts and126112056 decoded bytes",m.objects.reduce((n,x)=>n+x.parts.length,0)===241&&m.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===126112056);
   C("Parent provider imports preserved",Object.entries(b.accepted_imports).every(([k,v])=>eq(m.accepted_imports[k],v))&&eq(m.accepted_imports[ad.carrier.module],ad.accepted_imports[ad.carrier.module]));
   C("No duplicate provider or pending object",new Set(m.objects.map(x=>x.module)).size===58&&m.complete===true&&m.unresolved.length===0);
   C("Current target is not an accepted provider",!m.objects.some(x=>x.module===target.module));
   C("Exact generic18/original22 current source authority",t.current_source_authority.public_arities.join(",")==="18,22"&&t.current_source_authority.full_literal_arities.join(",")==="18,22");
 }else if(p==="root598r1"){
   const plan=JSON.parse(load(p+"_plan")),base=JSON.parse(load(p+"_baseline_plan")),m=JSON.parse(load(p+"_manifest")),bm=JSON.parse(load(p+"_baseline_manifest"));
   C("All125 accepted provider records unchanged",Object.keys(plan.providers).length===125&&eq(plan.providers,base.providers));
   C("All125 physical closure rows unchanged",m.rows.length===125&&eq(m.rows,bm.rows));
   C("Exact original dependency graph and topological order",eq(plan.graph,base.graph)&&eq(plan.topological_order,base.topological_order)&&eq(m.topological_order,bm.topological_order));
   C("No accepted provider recompilation or replay",plan.accepted_provider_rebuilds===0&&plan.accepted_provider_replays===0);
   C("Exact four gates",eq(target.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(t.required_leaf_actions,target.required_leaf_stage_order));
   const s=load(p+"_imported_audit"),fp=pin(s);C("Exact imported audit and three ordered axiom queries",eq([fp.bytes,fp.sha256],target.imported_axiom_pin)&&fp.git_blob_sha1===target.imported_axiom_git_sha1&&eq(queries(s),target.imported_axiom_queries)&&target.source_queries.length===3&&target.audit_queries.length===3);
   C("Thirteen full literal examples retained",target.literal_declarations===13&&[...load(p+"_audit").matchAll(/^example\b/gm)].length===13);
   C("Hierarchical object path is exact",target.object_relative_path==="P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor.olean");
   C("Original failure whole cost retained exactly once",t.prior_accounting.selected_known_lower_bound_seconds==="36.839523121"&&t.prior_accounting.selected_first_failure.counted_once===true);
   C("Unknown historical runs remain unresolved",t.prior_accounting.all_research_seconds===null&&t.prior_accounting.original6697_status.includes("FAILED")&&t.prior_accounting.original30107_status.includes("UNKNOWN"));
 }else{
   C("Closure remains57providers61identities234parts124834304bytes",t.required_selected_providers===57&&t.required_historical_identities===61&&t.final_encoded_parts===234&&t.final_decoded_bytes===124834304);
   C("Current genuine repair02 source peer and17-group repair",t.current_source_authority.source_peer.git_blob_sha1==="33c42b2f87defee56559be7d59875136bab1bca3"&&t.current_source_authority.source.git_blob_sha1==="65455752f20611f6fbef4c0de5a5c1bf96156857");
   C("Actual repair01 failure retained",t.required_original284repair01_failure_closure.run===52792549387&&t.required_original284repair01_failure_closure.whole_seconds==="91.400324212");
   C("Large public proof no longer invokes omega",load(p+"_source").slice(load(p+"_source").indexOf("theorem same_selected_five_fifteen_endpoint_exclusions")).split("#check")[0].includes("omega")===false);
 }
 return{...prev,status:"PASS_CURRENT_DISABLED_STANDARD_CONTROLLER_SOURCE_AND_CLOSURE",checks,comparison_count:checks.length,failed:0,reviewer:{logical_agent:"/root",historical_serotine_agent_number:797,current_serotine_session_available:false,github_authenticated_actor:load("root_actual_github_identity")},current_source_peer:pin(load(p+"_source_peer")),no_native_permission_granted:true};
}
