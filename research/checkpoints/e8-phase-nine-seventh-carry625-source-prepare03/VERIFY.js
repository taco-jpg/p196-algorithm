(function VerifyPrepare03(input,texts,H,G,P,X,Apply){
 const checks=[],json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(id,pass)=>checks.push({id,pass:pass===true});
 function body(k){const p=input.roles[k],t=texts[p.git_blob];if(typeof t!=="string")throw Error("Missing "+k);ck("identity:"+k,eq(G.textPin(t),p));return t;}
 const val=k=>JSON.parse(body(k)),cfg=val("configuration"),api=val("api"),co=val("checkout"),inv=val("inverse"),meta=val("metadata_inverse"),contract=val("contract");
 const b={driver:body("before_driver"),workflow:body("before_workflow"),outer:val("before_outer"),static:val("before_static"),proof_plan:val("before_proof_plan"),descriptor:val("descriptor")};
 const r={driver:body("driver"),workflow:body("workflow"),outer:val("outer"),static:val("static"),proof_plan:val("proof_plan"),descriptor:b.descriptor};
 const gen=eval(body("generator"))(b,cfg,H,G,P);
 for(const k of Object.keys(r))ck("exact-derivation:"+k,(typeof r[k]==="string"?r[k]:json(r[k]))===(typeof gen[k]==="string"?gen[k]:json(gen[k])));
 function applyText(t,groups,rev){for(const g of rev?[...groups].reverse():groups){const from=rev?g.after:g.before,to=rev?g.before:g.after,at=rev?g.after_offsets:g.before_offsets;if(at.length!==g.count)throw Error("Region count");for(const p of [...at].reverse()){if(t.slice(p,p+from.length)!==from)throw Error("Exact region "+g.label);t=t.slice(0,p)+to+t.slice(p+from.length);}}return t;}
 for(const k of ["driver","workflow"]){ck("text-forward:"+k,applyText(b[k],inv[k].groups,false)===r[k]);ck("text-reverse:"+k,applyText(r[k],inv[k].groups,true)===b[k]);}
 function applyJson(x,groups,rev){x=clone(x);for(const g of rev?[...groups].reverse():groups){let p=x;for(const k of g.path.slice(0,-1))p=p[k];const k=g.path.at(-1),from=rev?g.after:g.before,to=rev?g.before:g.after;if(!eq(p[k],from))throw Error("JSON region");p[k]=clone(to);}return x;}
 for(const k of ["proof_plan","static","outer"]){ck("json-forward:"+k,json(applyJson(b[k],inv.json[k].groups,false))===json(r[k]));ck("json-reverse:"+k,json(applyJson(r[k],inv.json[k].groups,true))===json(b[k]));}
 for(const k of ["api","checkout"]){const old=body("before_"+k),now=texts[input.roles[k].git_blob];ck("metadata-forward:"+k,json(Apply(JSON.parse(old),meta[k],false,H))===now);ck("metadata-reverse:"+k,json(Apply(JSON.parse(now),meta[k],true,H))===old);}
 const bd=X(b.driver,G),ad=X(r.driver,G);
 ck("42-complete-functions",bd.filter(x=>!x.indent).length===42&&eq(bd.map(x=>x.text),ad.map(x=>x.text))&&api.unchanged_function_count===42&&api.changed_function_count===0);
 ck("7-nested-functions",bd.filter(x=>x.indent).length===7&&api.nested_functions.length===7);
 for(const d of [...api.functions,...api.nested_functions])for(const k of ["before","after"]){const a=d[k],t=k==="before"?b.driver:r.driver;ck("body:"+k+":"+d.name,t.slice(a.start_utf16,a.end_utf16)===a.text&&eq(G.textPin(a.text),a.pin));ck("header:"+k+":"+d.name,t.slice(a.header_start_utf16,a.header_end_utf16)===a.header&&a.start_utf16<=a.header_start_utf16&&a.header_end_utf16<=a.end_utf16&&eq(G.textPin(a.header),a.header_pin));ck("unchanged:"+k+":"+d.name,d.whole_unchanged===true&&d.signature_unchanged!==false);}
 const s=P.extract(r.driver,"STAGING").value;
 ck("outer-driver-staging",eq(s,r.outer.staging)&&eq(P.extract(r.driver,"BUNDLE_BINDINGS").value,r.static.bundle_files)&&eq(P.extract(r.driver,"STATIC_INPUTS").value,s.static_inputs));
 ck("fresh-identity",r.outer.branch==="research/e8-phase-nine-seventh-carry625-source-prepare03"&&P.extract(r.driver,"BRANCH").value===r.outer.branch&&P.extract(r.driver,"WORKFLOW").value===r.outer.workflow_path);
 ck("one-current-prefix",r.static.input_checkpoint_prefix===s.input_checkpoint_prefix&&s.input_checkpoint_prefix==="research/checkpoints/e8-phase-nine-seventh-carry625-source-prepare03");
 ck("no-stale-CI-identity",!/source-prepare02|source_prepare02_v1/.test(r.driver+r.workflow+json(r.outer)+json(r.static)));
 ck("logical-source02-paths",r.proof_plan.branch===b.proof_plan.branch&&P.extract(r.driver,"NEW_PLAN").raw===P.extract(b.driver,"NEW_PLAN").raw&&eq(s.actual_metadata,b.outer.staging.actual_metadata));
 ck("outer-driver-digest",r.outer.runner.sha256===input.roles.driver.sha256&&r.outer.runner.bytes===input.roles.driver.bytes);
 ck("workflow-outer-digest",r.workflow.includes(input.roles.outer.sha256)&&!r.workflow.includes(input.roles.before_outer.sha256));
 ck("unchanged-limits-input",eq(r.outer.limits,b.outer.limits)&&eq(r.outer.accepted_input,b.outer.accepted_input)&&eq(r.outer.original_intake,b.outer.original_intake)&&eq(r.proof_plan.native_input,b.proof_plan.native_input));
 const oldInstall=clone(b.outer.staging.source_control_bindings),expectedInstall=clone(oldInstall);
 expectedInstall[6].control_path=cfg.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),expectedInstall[6].control_path);
 ck("exact-nine-current-installations",eq(s.source_control_bindings,expectedInstall)&&s.source_control_bindings.length===9&&eq(api.source_control_bindings,s.source_control_bindings));
 const ps=r.proof_plan.phase_nine_seventh_carry625_staging,expectedStage=clone(b.proof_plan.phase_nine_seventh_carry625_staging);expectedStage.source_control_installations=expectedInstall;
 ck("whole-current-staging-identity",eq(ps,expectedStage)&&eq(ps.source_control_installations,s.source_control_bindings));
 ck("original-source-stage-identity",ps.original_source_commit===P.extract(r.driver,"SOURCE").value&&ps.original_source_tree===P.extract(r.driver,"SOURCE_TREE").value&&ps.original_source_plan_sha256===P.extract(r.driver,"SOURCE_PLAN_SHA").value);
 ck("required105-stage-identity",ps.accepted_dependency_count===s.required_project_dependency_count&&ps.accepted_dependency_count===105&&eq(ps.accepted_dependency_names,s.required_project_dependency_names)&&ps.accepted_dependency_modules_sha256===r.proof_plan.native_input.modules_sha256);
 ck("all-source-stage-predicates",ps.status==="SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SIXTH_CARRY625_BOUND"&&ps.original_dependency_count===102&&ps.accepted_tail_count===1&&ps.accepted_carry_count===1&&ps.accepted_sixth_count===1&&eq(ps.actual_metadata,s.actual_metadata)&&eq(ps.pending_external_source_dependencies,[])&&eq(ps.same_cohort_imports,s.same_cohort_imports)&&eq(ps.endpoint_counts,[2])&&ps.all105_required_imports_must_equal_actual_restored_map===true&&ps.no_accepted_proof_repetition===true&&ps.all_public_types_preserved===true);
 for(const k of ["current_source_review","current_source_checks","current_source_whole_checks","current_source_detached_checks"])ck("plan-review-stage:"+k,eq(ps[k],s[k.replace("current_","")]));
 for(let i=0;i<s.source_control_bindings.length;i++){const f=s.source_control_bindings[i],row=co.paths.find(x=>x.path===f.control_path);ck("installed-control-consumer:"+i,!!row&&row.sha256===f.sha256&&row.bytes===f.bytes);}

 const original=val("successful_source01_plan"),project=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}),extra=[...s.evidence_copies,...s.actual_metadata].map(project),controls=s.source_control_bindings.map(project);
 ck("ordered484-evidence-guard",eq(r.proof_plan.evidence,[...original.evidence.slice(0,465),...extra]));
 ck("ordered30-support-guard",eq(r.proof_plan.support_files,[...original.support_files.slice(0,21),...controls]));
 const prior=clone(r.proof_plan);prior.evidence=b.proof_plan.evidence;prior.phase_nine_seventh_carry625_staging.source_control_installations[6].control_path=b.proof_plan.phase_nine_seventh_carry625_staging.source_control_installations[6].control_path;ck("all-other-proof-plan-bytes",json(prior)===json(b.proof_plan)&&eq(input.roles.proof_plan,contract.repaired_plan));
 for(const k of ["source_review","source_checks","source_whole_checks","source_detached_checks"])ck("source-authority:"+k,eq(s[k],b.outer.staging[k]));
 const oldco=val("before_checkout"),rename=t=>cfg.identity_groups.reduce((v,g)=>v.split(g.before).join(g.after),t),pinMap={};
 for(const k of ["driver","workflow","outer","static","proof_plan"])pinMap[input.roles["before_"+k].git_blob]=input.roles[k];
 const sparse=r.workflow.split("\n").filter(x=>/^\s{12}\//.test(x)).map(x=>x.trim().slice(1));
 ck("137-exact-sparse-paths",co.total===137&&co.paths.length===137&&new Set(sparse).size===137&&eq([...sparse].sort(),co.paths.map(x=>x.path).sort()));
 ck("29-new108-inherited",co.new_paths===29&&co.inherited_paths===108&&co.paths.filter(x=>x.source==="candidate_addition").length===29);
 for(let i=0;i<oldco.paths.length;i++){const o=oldco.paths[i],n=co.paths[i],op={git_blob:o.git_blob,sha256:o.sha256,bytes:o.bytes},known=pinMap[o.git_blob]||op,expected=n.opaque?known:G.textPin(texts[n.git_blob]);ck("known-runtime-identity:"+i,expected.git_blob===known.git_blob&&(known.bytes===undefined||expected.bytes===known.bytes)&&(known.sha256===undefined||expected.sha256===known.sha256));ck("path:"+i,n.path===rename(o.path)&&eq({git_blob:n.git_blob,sha256:n.sha256,bytes:n.bytes},expected)&&n.opaque===(o.opaque===true));ck("origin:"+i,n.predecessor.path===o.path&&eq(n.predecessor.pin,op));if(!n.opaque){const t=texts[n.git_blob];if(typeof t!=="string")throw Error("Missing ordinary runtime "+n.path);ck("full-runtime-body:"+i,eq(G.textPin(t),expected));}}
 ck("91-opaque-metadata-only",co.paths.filter(x=>x.opaque).length===91&&co.opaque_bodies_not_read===true);
 ck("18-bundle30-writes",r.static.bundle_files.length===18&&r.static.bundle_file_count===18&&s.original_bundle_members===18&&s.fresh_write_count===30);
 for(const f of r.static.bundle_files){const row=co.paths.find(x=>x.path===s.input_checkpoint_prefix+"/"+f.path);ck("bundle:"+f.path,!!row&&row.sha256===f.sha256&&row.bytes===f.bytes);}
 ck("bundle-byte-count",r.static.bundle_bytes===r.static.bundle_files.reduce((n,x)=>n+x.bytes,0));
 const required=val("required105"),actual=val("actual_map");
 ck("105-of-625",Object.keys(required.records).length===105&&Object.keys(actual).length===625&&eq(required.input,r.proof_plan.native_input));
 for(const[name,record]of Object.entries(required.records))ck("complete-accepted-record:"+name,eq(actual[name],record));
 const source=body("source"),sourceApi=val("source_api"),oldApi=JSON.parse(texts[input.roles.before_api.git_blob]);
 ck("source02-and-public-types-unchanged",eq(api.source,oldApi.source)&&eq(api.public_types,oldApi.public_types)&&sourceApi.own_declarations.every(x=>source.includes(x.text)&&source.includes(x.header)));
 const root=val("root_minimal_checks");ck("root19-correction-review",root.passed===19&&root.failed===0&&root.checks.length===19&&root.checks.every(x=>x.pass)&&root.actual_freeze===null);
 ck("no-activation-acceptance-claim",contract.actual_source_freeze===null&&contract.native_result===null&&api.actual_source_freeze===null&&api.native_result===null&&co.actual_source_freeze===null);
 const failures=checks.filter(x=>!x.pass);return{schema:"p196.e8.seventh-source02-preparation03-author-checks.v1",status:failures.length?"FAIL":"PASS_FULL_STATIC_CONTROL_DERIVATION_UNEXECUTED",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,controls:gen.pins,original_requests:0,opaque_reads:0,compiler_calls:0,runtime_actions:0,ref_actions:0};
})