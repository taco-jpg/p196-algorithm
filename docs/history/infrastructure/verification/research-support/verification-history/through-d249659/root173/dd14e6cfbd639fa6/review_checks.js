return function review(input,H){
 const checks=[], add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=JSON.parse;
 const a=input.author_input,f=a.files,q=input.independent,m=p(q.manifest),cl=p(q.closed),pl=p(a.original_core_plan),old=p(a.original_routes),c=p(q.config),d=p(q.delta),ts=p(q.targets),t=ts[0];
 for(const row of m.files)add("manifest:"+row.name,eq(H.pin(f[row.name]),row.pin));
 for(const [k,n] of Object.entries({runner:"HOSTED_RUNNER.py",donor:"references/donor_runner.py",preparer:"prepare_receiver.py",tests:"test_receiver_context.py",config:"CONFIG.unactivated.json",closed:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",targets:"TARGETS.json",delta:"EXACT_CONTROL_DELTA.json"}))add("independent_read:"+k,q[k]===f[n]);
 add("intake",q.source_intake===a.source_intake);add("manifest_identity",eq(H.pin(q.manifest),input.packet.selected.manifest));
 let s=q.donor;for(const [i,e] of d.edits.entries()){add("edit_count:"+i,s.split(e.before).length-1===e.count);s=s.split(e.before).join(e.after);}add("39edits",d.edits.length===39);add("whole_forward",s===q.runner);
 s=q.runner;for(const e of d.edits.slice().reverse())s=s.split(e.after).join(e.before);add("whole_inverse",s===q.donor);
 const om=new Map(old.rows.map(r=>[r.module,r]));add("124providers",cl.rows.length===124&&Object.keys(pl.providers).length===124);
 for(const r of cl.rows){add("literal_original:"+r.module,eq(r,om.get(r.module)));add("selected_pair:"+r.module,eq(r.selected_record,pl.providers[r.module]));}
 add("archives_literal",eq(cl.archives,old.archives));add("90carrier_definitions_literal",cl.physical_git_inputs.length===90&&eq(cl.physical_git_inputs,old.physical_git_inputs));
 const tr=q.carrier_tree.data;add("carrier_tree_identity",tr.sha==="1c3ca192537be4b3f09be997782da3faa81d878d"&&tr.truncated===false);
 for(const v of cl.physical_git_inputs){const e=tr.tree.find(x=>x.path==="git/"+v.pin.git_blob+".bin");add("carrier_tree:"+v.pin.git_blob,e&&e.type==="blob"&&e.mode==="100644"&&e.sha===v.pin.git_blob&&e.size===v.pin.bytes);}
 const reg=p(f["ACCEPTED1038.json"]),ledger=p(f["CONSUMED710.json"]),rn=new Set(reg.map(r=>r.module)),rs=new Set(reg.map(r=>r.source.git_blob)),ro=new Set(reg.map(r=>r.object.git_blob));
 add("1038registry",reg.length===1038&&rn.size===1038);
 for(const r of cl.rows)add("external_pair:"+r.module,!rn.has(r.module)&&!rs.has(r.raw_source.git_blob)&&!ro.has(r.raw_object.git_blob));
 add("710unconsumed",ledger.count===710&&ledger.consumed_source_ids.length===710&&!ledger.consumed_source_ids.includes(t.source_git_sha1));
 const nodes=Object.keys(pl.graph),order=pl.topological_order,pos=new Map(order.map((v,i)=>[v,i]));add("125nodes_zero_pending",nodes.length===125&&order.length===125&&pos.size===125&&Object.keys(pl.pending_providers).length===0);
 let edges=0;for(const n of nodes){add("literal_import:"+n,eq(pl.graph[n],n===t.module?t.source_imports:pl.providers[n].imports));for(const z of pl.graph[n])if(!["Lean","Std"].includes(z)){edges++;add("topology:"+n+"->"+z,pos.has(z)&&pos.get(z)<pos.get(n));}}
 add("193project_edges",edges===193);const seen=new Set();const visit=n=>{if(["Lean","Std"].includes(n)||seen.has(n))return;seen.add(n);for(const z of pl.graph[n]||[])visit(z);};visit(t.module);add("full_reachability",seen.size===125&&nodes.every(n=>seen.has(n)));
 add("one_exact_target",ts.length===1&&t.source_git_sha1==="3c9a58a9b06971dcd8228fa4a5c798704f44dbde");
 for(const k of ["source","audit","imported_axiom"]){const raw=f[t[k+"_archive_path"]],pin=H.pin(raw);add(k+"_pin",pin.git_blob===t[k+"_git_sha1"]&&eq([pin.bytes,pin.sha256],t[k+"_pin"]));add(k+"_imports",eq([...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),t[k+"_imports"]));add(k+"_commands",eq(raw.split("\n").filter(x=>x.trimStart().startsWith("#")),t[k+"_commands"]));add(k+"_three_axioms",t[k+"_queries"].length===3&&t[k+"_queries"].every(x=>x[0]==="axioms"));}
 add("literal_scope",t.public_theorem_declarations===2&&t.predicate_declarations===1&&t.literal_declarations===3);
 add("four_gates",eq(t.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 const sr=p(f["CURRENT_SOURCE_REVIEW.json"]);add("source_peer",sr.status==="SOURCE_API_REVIEW_PASS_AFTER_TWO_RESOLVED_FINDINGS"&&sr.actual_checks.failed===0);
 add("disabled",c.enabled===false&&c.task===null&&c.current_control_review_pin===null&&c.approved_preparation_commit===null&&c.approved_workflow_sha256===null);
 add("600s8GiB1CPU",c.limits.memory_bytes===8589934592&&c.limits.cpu_seconds===600&&c.limits.wall_seconds===600&&c.limits.cpu_count===1&&c.runner_budget_seconds===750);
 add("owner_policy_distinct",c.resource_policy.native59_policy_not_relabelled.seconds===1200&&c.resource_policy.native59_policy_not_relabelled.address_space_bytes===6442450944);
 add("providers_never_executed",c.provider_restoration.provider_compile_count===0&&c.provider_restoration.provider_replay_count===0&&c.provider_restoration.accepted_modules===124);
 add("84+38+2",eq(cl.categories,{original334_actions:84,historical_physical_carriers:38,individual_accepted_archives:2,m203_ordinary_git_files:0}));
 add("source_total",cl.rows.reduce((n,r)=>n+r.raw_source.bytes,0)===1481532);add("object_total",cl.rows.reduce((n,r)=>n+r.raw_object.bytes,0)===97609120);
 add("9fixtures",(q.tests.match(/^    def test_/gm)||[]).length===9);
 add("test_success_before_staging",q.preparer.indexOf("need(result.returncode==0")<q.preparer.indexOf('bindings={"CONFIG.unactivated.json"'));
 add("preparation_not_native_clock",q.preparer.includes('output/"evidence/control/PREPARATION_BOOTSTRAP.json"')&&!q.preparer.includes('output/"evidence/control/BOOTSTRAP.json"'));
 add("no_activation_authority",input.packet.activation_boundary.enabled===false&&input.packet.activation_boundary.workflow_supplied===false&&input.packet.activation_boundary.reservation_created===false&&input.packet.activation_boundary.ref_changed===false);
 return {schema:"p196.a0.receiver.distinct-root-static-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,Python:"NOT_RUN",native:"NOT_RUN",raw_provider_acquisition:false};
}