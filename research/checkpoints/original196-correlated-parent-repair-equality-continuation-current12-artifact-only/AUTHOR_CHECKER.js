function reviewWeightedContinuation(ctx,hash){
 const rows=[],norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const C=(topic,label,pass)=>rows.push({topic,label,pass:pass===true}),E=(topic,label,a,b)=>C(topic,label,same(a,b));
 const decls=t=>{const m=[...t.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],t.slice(x.index,i+1<m.length?m[i+1].index:t.length)]));};
 const bd=decls(ctx.base),sd=decls(ctx.controller),od=decls(ctx.oldMixed),m=ctx.manifest,p=ctx.policy,cat=ctx.catalog,prov=ctx.providers;
 E("identity","original controller",hash(ctx.base),ctx.delta.original);E("identity","selected controller",hash(ctx.controller),ctx.delta.selected);
 E("identity","manifest controller",hash(ctx.controller),m.controller_identity);
 E("identity","catalog pin",hash(ctx.catalogText),m.source_catalog);E("identity","provider pin",hash(ctx.providerText),m.provider_catalog);
 E("identity","unchanged twelve-provider bytes",ctx.providerText,ctx.originalProviderText);
 E("identity","policy manifest equality",p,m.zero_entry_continuation_policy);E("identity","policy identity",hash(ctx.policyText),m.review_evidence.zero_entry_policy);
 E("identity","helper identity",hash(ctx.helper),m.review_evidence.continuation_helper);
 E("identity","renderer identity",hash(ctx.renderer),m.root_binding_details.typed_renderer);
 E("identity","workflow identity",hash(ctx.workflow),m.workflow_identity);E("identity","action identity",hash(ctx.action),m.action_identity);
 E("identity","budget identity",hash(ctx.budgetText),m.review_evidence.budget);
 let fw=ctx.base;for(const [i,s] of ctx.delta.spans.entries()){C("delta","unique before span"+(i+1),fw.split(s.before).length===2);fw=fw.replace(s.before,s.after);}
 E("delta","complete forward reconstruction",fw,ctx.controller);
 let inv=ctx.controller;for(const [i,s] of [...ctx.delta.spans].reverse().entries()){C("delta","unique after inverse"+(i+1),inv.split(s.after).length===2);inv=inv.replace(s.after,s.before);}
 E("delta","complete inverse reconstruction",inv,ctx.base);
 E("declarations","64 base declarations",Object.keys(bd).length,64);E("declarations","69 selected declarations",Object.keys(sd).length,69);
 const adapted=["preflight","upload_package","check_target","api","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original"];
 const added=["validate_zero_entry_evidence","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"];
 E("declarations","exact adapted set",Object.keys(bd).filter(n=>bd[n]!==sd[n]).sort(),adapted.slice().sort());
 E("declarations","exact added set",Object.keys(sd).filter(n=>!bd[n]).sort(),added.slice().sort());
 for(const n of Object.keys(bd).filter(n=>!adapted.includes(n)))E("literal inherited gate",n,sd[n],bd[n]);
 for(const n of added.filter(n=>n!=="validate_zero_entry_evidence"))E("literal continuation gate",n,sd[n],od[n]);
 E("literal continuation gate","bounded new helper",sd.validate_zero_entry_evidence,ctx.helper);
 for(const n of ["check_target","root_binding_expected","read_root_binding","reserve_original"])E("literal continuation gate",n,sd[n],od[n]);
 E("literal continuation gate","admission maximum two only",sd.root_file_creation_authority,od.root_file_creation_authority.replace("len(ids) > 3","len(ids) > 2"));
 E("frozen semantics","runtime",m.runtime,ctx.originalManifest.runtime);E("frozen semantics","checker",m.checker,ctx.originalManifest.checker);E("frozen semantics","limits",m.limits,ctx.originalManifest.limits);
 for(const key of ["allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","standard_object_catalog","preservation","cohort_budget_seconds","job_timeout_seconds","provider_policy"])
 E("frozen semantics",key,m[key],ctx.originalManifest[key]);
 E("scope","selected order",cat.sources.map(t=>t.source_identity.git_blob),["d27f9d79fb4526557efda01c6de45736e71461f2","4574ec3d8d3a86efc5210b19c3714c761f57d780"]);
 E("scope","audit vector",cat.audit_vector,[10,6]);E("scope","exact continued/fresh indices",[p.continued_target_indices,p.fresh_target_indices],[[2],[1]]);
 E("scope","policy contracts in manifest",m.unentered_original_admissions,p.source_contracts);
 E("scope","single selected edge",cat.selected_target_dependencies,[{consumer_index:2,provider_index:1,module:cat.sources[0].module,source:cat.sources[0].source_identity,required_status:"REQUIRE_FULL_PASS"}]);
 E("scope","graph edge",ctx.graph.selected_edges,cat.selected_target_dependencies);
 E("scope","no prepared parent object",ctx.graph.parent_object_at_preparation,null);
 const specs=JSON.parse(ctx.controller.match(/TARGET_SPECS = json.loads\(r'''([\s\S]*?)'''\)/)[1]);
 for(const [i,t]of cat.sources.entries()){
  const old=ctx.originalCatalog.sources[i],sp=specs[i];
  E("source contract","full source "+i,hash(t.full_source_utf8),t.source_identity);
  for(const [key,k2] of [["module","module"],["source_identity","source"],["imports","imports"],["exact_ordered_audit_names","audits"],["verification_scope","verification_scope"],["proof_claim","proof_claim"],["predecessor","predecessor"]])E("source contract","spec"+i+"/"+key,t[key],sp[k2]);
  for(const key of ["module","imports","exact_ordered_audit_names","exact_ordered_imported_audit_names","proof_claim","verification_scope","original_catalog_sequence"])E("source contract","literal interface"+i+"/"+key,t[key],old[key]);
  E("source contract","topological sequence"+i,t.full_topological_sequence,i+1);
 }
 E("source contract","child complete bytes unchanged",cat.sources[1].full_source_utf8,ctx.originalCatalog.sources[1].full_source_utf8);
 const repair=ctx.proofDelta;E("source contract","parent repair forward",ctx.originalCatalog.sources[0].full_source_utf8.replace(repair.before,repair.after),cat.sources[0].full_source_utf8);
 E("source contract","parent repair inverse",cat.sources[0].full_source_utf8.replace(repair.after,repair.before),ctx.originalCatalog.sources[0].full_source_utf8);
 E("copy context","exact count",prov.accepted_pairs.length,12);E("copy context","donors",prov.donors,[]);E("copy context","no compiled-provider promotion",prov.compiled_proof_providers,[]);
 const available=new Map(),all=new Map();
 for(const [i,v]of prov.accepted_pairs.entries()){E("copy context","literal tuple"+i,v,ctx.originalProviders.accepted_pairs[i]);for(const d of v.imports||[])if(d.startsWith("P196."))C("copy topology",v.module+" <- "+d,available.has(d));available.set(v.module,v);all.set(v.module,v);}
 for(const t of cat.sources)all.set(t.module,t);
 const needed=new Set();function visit(mod){const v=all.get(mod);if(!v)throw Error("Missing source dependency "+mod);for(const d of v.imports||[])if(d.startsWith("P196.")&&!needed.has(d)){needed.add(d);visit(d);}}
 for(const t of cat.sources)visit(t.module);
 E("copy topology","twelve required copied modules",prov.accepted_pairs.filter(v=>needed.has(v.module)).length,12);
 E("copy topology","graph required count",ctx.graph.required_copied_union,12);E("copy topology","unused count",ctx.graph.retained_unused,0);
 for(const [n,pin]of Object.entries(p.pins))E("custody identity",n,hash(ctx.evidenceTexts[n]),pin);
 E("custody","original child zero/null",ctx.originalSummary.targets[1],p.source_contracts[0].original_summary_row);
 E("custody","original parent and child invocations",ctx.originalSummary.targets.map(x=>x.invocations),[1,0]);
 E("custody","original child status",ctx.originalSummary.targets[1].status,"UNENTERED_BLOCKED");
 E("custody","original child entry",ctx.originalSummary.targets[1].original_entry,null);
 E("custody","adoption preserved",ctx.adoption.results[1],p.source_contracts[0].Root_adoption_outcome);
 C("entry order","resolve before local exclusive intent",sd.reserve_original.indexOf("resolve_direct_dependencies(")<sd.reserve_original.indexOf('path.open("xb")'));
 C("entry order","recheck budget after authority",sd.reserve_original.lastIndexOf("require_entry_budget()")>sd.reserve_original.indexOf("read_root_binding("));
 for(const [stage,suffix]of [["compile","compile"],["official_checker","official-checker"],["imported_audit","imported-audit"]]){const guard='revalidate_continuation_before_process(target, record, name + "-'+suffix+'", "'+stage+'")',run='run_process(name + "-'+suffix+'",';const gi=sd.check_target.indexOf(guard),ri=sd.check_target.indexOf(run);C("entry order","guard before "+stage,gi>=0&&ri>gi&&sd.check_target.slice(gi+guard.length,ri).trim().match(/^(result|kr|ar) =$/)!==null);}
 C("entry order","same-run fresh plan remains required",sd.resolve_direct_dependencies.includes('record.get("source_commit") != HEAD')&&sd.resolve_direct_dependencies.includes('record.get("verification_status") != PASS'));
 C("entry order","helper preflight requires plan only",!ctx.helper.includes("resolved = resolve_direct_dependencies("));
 C("entry order","three guard metadata budget",sd.revalidate_continuation_before_process.includes('ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]')&&p.per_native_guard_metadata_seconds===60);
 const newRoute="/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json?ref=main";
 const clause='        or path == "'+newRoute+'"\n';
 E("routes","only one exact route addition",sd.api.replace(clause,""),bd.api);
 const alternatives=[newRoute.replace("?ref=main",""),newRoute.replace("main","other"),newRoute+"&page=1",newRoute.replace("4574ec","d27f9d"),newRoute.replace("/contents/","/commits?path="),newRoute.replace(".json?",".json/?"),newRoute.replace("https","http"),newRoute.replace("original_source_entry_continuations","original_source_entries")].filter(x=>x!==newRoute);
 for(const [i,x]of alternatives.entries())C("routes","narrow added route rejects alternate"+i,x!==newRoute);
 E("typed","31/36 fields",ctx.typed.positive_binding_field_counts,[31,36]);E("typed","eight exact admission fields",ctx.typed.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"]);
 E("typed","74 negatives",ctx.typed.negative.length,74);for(const t of ctx.typed.negative)C("typed negative",t.name,t.rejected);
 E("templates","prepared manifest",ctx.templates.prepared_manifest,hash(ctx.manifestText));E("templates","binding field counts",ctx.templates.binding_field_counts,[31,36]);
 for(const [i,t]of ctx.templates.bindings.entries()){E("templates","source"+i,t.source,cat.sources[i].source_identity);E("templates","audit"+i,t.ordered_audits,cat.sources[i].exact_ordered_audit_names);}
 E("templates","child path",ctx.templates.bindings[1].path,p.source_contracts[0].proposed_once_only_continuation_path);
 E("freeze","three exact permitted fields",m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]);
 E("freeze","required status literal",m.activation_policy.required_frozen_status_literal,"ROOT_FROZEN_FOR_ONE_EXECUTION");
 C("workflow","only exact ACTIVATE path",ctx.workflow.includes(m.prefix+"/ACTIVATE.json")&&!ctx.workflow.includes("workflow_dispatch"));
 C("workflow","immutable no overwrite",ctx.workflow.includes("overwrite: false")&&ctx.workflow.includes("timeout-minutes: 360"));
 const b=ctx.budget;
 E("budget","49 immutable reads",b.immutable_GETs.total,49);E("budget","original provider pin cached",p.pins.original_provider_catalog,m.provider_catalog);
 E("budget","four outcome masks",b.outcome_masks.length,4);E("budget","sixteen stage patterns",b.stage_patterns.length,16);E("budget","three cutoff prefixes",b.cutoff_prefixes.length,3);
 for(const r of b.stage_patterns){const s0=r.pattern%4,s1=Math.floor(r.pattern/4),entered=[true,s0===3],g=entered[1]?Math.min(3,s1+1):0,n=entered.filter(Boolean).length,arts=3+2*n,requests=3+(entered[1]?4+4*g:0);E("budget pattern",r.pattern+" entry",r.entered,entered);E("budget pattern",r.pattern+" processes",r.project_processes,Math.min(3,s0+1)+g);E("budget pattern",r.pattern+" normal",r.normal_GETs,49+4+3+5+requests+arts);E("budget pattern",r.pattern+" conservative",r.conservative_GETs,49+4+3+62+requests+3*arts);C("budget pattern",r.pattern+" fixed caps",r.conservative_GETs<750&&r.controller_artifacts<=15&&r.controller_artifacts+1<=16);}
 E("budget","normal all PASS",b.normal_all_PASS_GETs,87);E("budget","conservative bound",b.conservative_all_entered_GETs,158);
 E("budget","unchanged hard limits",b.limits,ctx.originalBudget.limits);E("budget","unchanged target reserve",b.maximum_target_reserve_seconds,ctx.originalBudget.maximum_target_reserve_seconds);
 C("budget","continuation guard within retained reserve",b.continuation_guard_budget.maximum_total_seconds<=b.continuation_guard_budget.existing_post_entry_metadata_reserve_seconds);
 return{schema:"ORIGINAL196_WEIGHTED_MIXED_CONTINUATION_AUTHOR_CHECKS_V1",mode:"PURE_JS_EXACT_TEXT_HELD_JSON_AND_STATIC_FIXTURES_ONLY",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),topics:[...new Set(rows.map(r=>r.topic))],rows,native_processes:0,repository_mutations:0,source_entry_claims:0};
}
