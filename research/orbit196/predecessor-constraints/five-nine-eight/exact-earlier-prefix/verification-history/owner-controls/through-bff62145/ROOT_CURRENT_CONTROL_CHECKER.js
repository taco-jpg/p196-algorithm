function review(i,H,M){
 const J=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>H.canon(a)===H.canon(b),checks=[],C=(name,ok,details=null)=>{checks.push({name,ok,details});if(!ok)throw Error(name);};
 const f=i.files,d=JSON.parse(f["EXACT_SUCCESSOR_DELTA.json"].text),r=f["HOSTED_RUNNER.py"].text,w=f["WORKFLOW.yml"].text,t=JSON.parse(f["ACTIVATION.template.json"].text),p=JSON.parse(i.plan),m=JSON.parse(i.manifest),installation=JSON.parse(f["INSTALLATION.json"].text);
 const all={plan:i.plan,manifest:i.manifest,template:f["ACTIVATION.template.json"].text,installation:f["INSTALLATION.json"].text},old={};
 for(const [name,body]of Object.entries(f))C("complete current file pin "+name,same(H.fingerprint(body.text),body.pin));
 C("runner exact reviewed baseline",same(H.fingerprint(i.baseRunner),d.runner.preimage));
 C("workflow exact reviewed baseline",same(H.fingerprint(i.baseWorkflow),d.workflow.preimage));
 C("genuine baseline review pin",same(H.fingerprint(i.basePeer),d.baseline.genuine_prior_control_review));
 C("genuine baseline review status",JSON.parse(i.basePeer).status.startsWith("PASS"));
 C("exactly seven runner groups",d.runner.groups.length===7);
 C("exactly six workflow groups",d.workflow.groups.length===6);
 for(const [name,body,base] of [["runner",r,i.baseRunner],["workflow",w,i.baseWorkflow]]){
  C(name+" exact current pin",same(H.fingerprint(body),d[name].current));
  C(name+" complete forward delta",M.applyTextGroups(base,d[name].groups)===body);
  C(name+" complete inverse delta",M.applyTextGroups(body,d[name].groups,true)===base);
 }
 for(const [name,raw]of Object.entries(all)){
  const md=d.metadata[name];C(name+" no root operation",[...md.forward,...md.inverse].every(x=>x.path!==""));
  C(name+" complete current metadata identity",same(H.fingerprint(raw),md.current));
  old[name]=M.applyJsonDelta(JSON.parse(raw),md.inverse,md.inverse_orders);
  C(name+" complete baseline reconstructed",same(H.fingerprint(J(old[name])),md.preimage));
  C(name+" complete forward restoration",J(M.applyJsonDelta(old[name],md.forward,md.forward_orders))===raw);
 }
 C("all127 accepted provider records literal unchanged",same(p.providers,old.plan.providers)&&Object.keys(p.providers).length===127);
 C("all127 physical restoration rows literal unchanged",same(m.rows,old.manifest.rows)&&m.rows.length===127);
 C("all99 physical inputs literal unchanged",same(m.physical_git_inputs,old.manifest.physical_git_inputs)&&m.physical_git_inputs.length===99);
 C("all archive identities literal unchanged",same(m.archives,old.manifest.archives));
 C("provider source and object totals unchanged",m.raw_totals.provider_sources===1582360&&m.raw_totals.provider_objects===104131872);
 C("retained historical target subtotal fields have no execution role",same(m.raw_totals,old.manifest.raw_totals)&&!r.includes("raw_totals"));
 C("exact graph retained",same(p.graph,old.plan.graph)&&same(p.topological_order,old.plan.topological_order)&&same(m.topological_order,old.manifest.topological_order));
 const selected=new Set(Object.keys(p.providers)),seen=new Set(),visit=n=>{if(!selected.has(n)||seen.has(n))return;seen.add(n);for(const z of p.graph[n]??[])visit(z);};for(const z of p.target.imports)visit(z);
 C("exact reachable provider closure",seen.size===127&&[...selected].every(x=>seen.has(x)));
 const pos=Object.fromEntries(p.topological_order.map((n,k)=>[n,k]));C("all project imports precede consumers",Object.entries(p.graph).every(([n,ds])=>ds.every(x=>!(x in pos)||pos[x]<pos[n])));
 const targets=JSON.parse(JSON.parse(r.match(/^TARGETS = json\.loads\((.*)\)$/m)[1]));C("exactly one disabled target",targets.length===1&&targets[0].enabled===false);const q=targets[0],sp=H.fingerprint(i.source),ap=H.fingerprint(i.audit),peer=H.fingerprint(i.sourcePeer);
 C("exact current source bytes and Git identity",same(q.source_pin,[sp.bytes,sp.sha256])&&q.source_git_sha1===sp.git_blob_sha1);
 C("exact current full literal bytes and Git identity",same(q.audit_pin,[ap.bytes,ap.sha256])&&q.audit_git_sha1===ap.git_blob_sha1);
 C("exact genuine source peer authority",q.source_review_blob===peer.git_blob_sha1&&same(t.current_source_review_pin,[peer.bytes,peer.sha256])&&JSON.parse(i.sourcePeer).status.startsWith("PASS"));
 C("seven full public endpoints",q.public_theorem_declarations===7&&q.literal_declarations===7&&q.predicate_declarations===0);
 for(const [k,raw]of [["source",i.source],["audit",i.audit]]){const commands=raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));C(k+" fourteen exact declared query lines",commands.length===14&&same(commands,q[k+"_commands"]));C(k+" fourteen exact fully qualified outputs",same(commands.map(x=>x.startsWith("#check ")?["check",x.slice(7)]:["axioms",x.slice(14)]),q[k+"_queries"])&&q[k+"_queries"].every(x=>x[1].startsWith("P196.")));}
 C("current source published and peer published together",q.source_publication===i.sourcePublication&&q.source_review_publication===i.sourcePublication);
 C("all three exact gates",same(q.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&q.required_leaf_stage_count===3&&same(t.required_leaf_actions,q.required_leaf_stage_order));
 C("no provider compilation or replay authority",q.provider_scope.provider_execution_permitted===false&&p.accepted_provider_rebuilds===0&&p.accepted_provider_replays===0);
 C("target source not an accepted provider",!selected.has(q.module)&&!m.rows.some(x=>x.module===q.module));
 C("template runner and workflow match complete bytes",t.approved_runner_sha256===H.fingerprint(r).sha256&&t.approved_workflow_sha256===H.fingerprint(w).sha256);
 C("current selected plan pin",t.physical_custody_sha256===H.fingerprint(i.plan).sha256&&q.source_plan_git_sha1===H.fingerprint(i.plan).git_blob_sha1);
 C("current manifest pin",same(t.closed_manifest_pin,[H.fingerprint(i.manifest).bytes,H.fingerprint(i.manifest).sha256]));
 C("runtime and resource controls unchanged",same(t.limits,old.template.limits)&&t.runner_budget_seconds===old.template.runner_budget_seconds&&t.standard_pins_sha256===old.template.standard_pins_sha256);
 C("strict single target unchanged",t.maximum_new_targets===1&&same(t.target_order,[q.module]));
 C("disabled template",t.enabled===false);
 for(const k of ["activation_id","approved_preparation_commit","owner_authorization","legacy_preflight","authority_delta_review","current_consumed_source_record","current_owner_activation","operative_ledger","current_root_ledger","current_genuine_control_review","current_control_review_pin"])C("fresh authority remains null "+k,t[k]===null);
 C("new source has a distinct claim and activation path",t.activation_path.endsWith(sp.sha256+".json")&&t.claim_path.endsWith(sp.sha256+".json")&&t.claim_path!==old.template.claim_path);
 const dg=d.runner.groups[3];C("only measured decoder addition at exact old site",dg.label==="measured selected296 concat-base64 allowlist and fixed object triple"&&dg.occurrences===1&&dg.old_text.includes('if codec == "concat-base64":'));
 C("fixed admitted296 object triple",dg.new_text.includes('643344, "3f1800afbf74ba0990afd6cf97fac49a7bf3b42b670a427848c26bf5efdc6b59"')&&dg.new_text.includes('"9cb1bc62b4875aff7635a2b99e18d058feb5a6e2"'));
 C("all previous three module allowances retained",["P196.Actual196TwoFourteenOuterOneZeroCorrelation","P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext","P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"].every(n=>dg.old_text.includes('"'+n+'"')&&dg.new_text.includes('"'+n+'"')));
 C("strict compressed absence and raw byte identity checks retained",dg.new_text.endsWith(dg.old_text.slice(dg.old_text.indexOf('            require(route.get("compressed")'))));
 C("exact admitted296 row and decoder object identity agree",same(m.rows.find(x=>x.module==="Actual196FiveNineEightTwoStepPredecessorCore").raw_object,d.exact_selected296_decoder_correction.raw_object));
 C("whole historical unknowns preserved",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_research_seconds===null&&t.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&t.prior_accounting.exact_prefix_provider_transport_failure.whole_control_seconds===null&&t.prior_accounting.exact_prefix_provider_transport_failure.source_claim_spent===true&&t.prior_accounting.exact_prefix_provider_transport_failure.refunded===false);
 C("prior first failure retained unchanged",same(t.prior_accounting.earlier_head_original_pre_native_failure,old.template.prior_accounting.earlier_head_original_pre_native_failure));
 C("zero scope limited to unentered new source",t.prior_accounting.selected_known_lower_bound_seconds==="0"&&t.prior_accounting.selected_target_source_sha256===sp.sha256);
 const bodies=new Map(Object.entries(f).map(([k,v])=>[k,v.text]));for(const [k,v]of Object.entries({SELECTED127_DEPENDENCY_PLAN:i.plan,CLOSED_ACCEPTED_OBJECT_MANIFEST:i.manifest,STANDARD_LIBRARY_PINS:i.std,CURRENT_SOURCE_REVIEW:i.sourcePeer}))bodies.set(k+".json",v);bodies.set(q.source_archive_path,i.source);bodies.set(q.audit_archive_path,i.audit);
 for(const row of installation.operative_files){const local=row.path===installation.workflow_path?"WORKFLOW.yml":row.path.slice(installation.root.length+1),raw=bodies.get(local);C("physical operative install "+local,typeof raw==="string"&&H.fingerprint(raw).git_blob_sha1===row.git_blob_sha1&&H.fingerprint(raw).bytes===row.bytes&&H.fingerprint(raw).sha256===row.sha256);}
 return{status:"PASS",checks,comparison_count:checks.length,metadata_forward_operations:Object.values(d.metadata).reduce((n,x)=>n+x.forward.length,0),metadata_forward_orders:Object.values(d.metadata).reduce((n,x)=>n+x.forward_orders.length,0),native_executions:0,provider_executions:0,old_suites_repeated:false};
}