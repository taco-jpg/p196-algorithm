function checkRemaining45(input) {
  const {oldCaller:c0,caller:c,selected:ctx,sourceRecords:s,closure:cl,plan:p,copyPlan:cp,dual:d,adjacent:a,envelope:e,config:q,programs,workflow,callerPin,controls,hash}=input;
  const rows=[];
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const check=(id,ok,details)=>{rows.push({id,pass:!!ok,...(details===undefined?{}:{details})});};
  const pinEqual=(x,y)=>x&&y&&["blob","sha256","bytes"].every(k=>x[k]===y[k]);
  const publicPin=(id,pin)=>{check(id+".shape",!!pin&&typeof pin.path==="string"&&/^[0-9a-f]{64}$/.test(pin.sha256||"")&&Number.isInteger(pin.bytes)&&pin.bytes>=0);if(pin&&typeof pin.path==="string")check(id+".public",eq(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));};
  check("suffix.order",eq(c.target_order,c0.target_order.slice(1)));
  check("suffix.length",c.target_order.length===45&&new Set(c.target_order).size===45);
  check("suffix.endpoint_count",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===81);
  check("sources.order",eq(s.source_order,c.target_order));
  check("sources.count",s.targets.length===45&&s.audit_count===81);
  for(let i=0;i<c.target_order.length;i++){
    const m=c.target_order[i],t=c.targets[m],o=c0.targets[m],r=s.targets[i];
    check("target."+i+".source_record",r.module===m&&r.index===i&&r.original_frozen49_index===i+4);
    check("target."+i+".source_identity",t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path);
    check("target."+i+".imports",eq(t.imports,r.imports));
    check("target."+i+".endpoints",eq(t.endpoints,r.endpoints));
    check("target."+i+".audit",eq(t.audit,r.audit));
    check("target."+i+".not_accepted",!(m in ctx.modules));
    check("target."+i+".literal_other",i===0||eq(t,o));
    check("target."+i+".audit_unchanged",eq(t.audit,o.audit)&&eq(t.endpoints,o.endpoints));
    check("target."+i+".imports_unchanged",eq(t.imports,o.imports));
    publicPin("target."+i+".source",r.source);
    publicPin("target."+i+".audit_public",r.audit);
  }
  check("first.source02",c.targets[c.target_order[0]].source_blob==="9a5b7ef3a9481f931eddee416ae8c6c8d92f26fd");
  check("accepted.count",Object.keys(ctx.modules).length===409&&Object.keys(ctx.files).length===998);
  check("accepted.caller_modules",eq(c.modules,ctx.modules));
  for(const [m,row]of Object.entries(c0.modules))check("accepted.old_module."+m,eq(c.modules[m],row));
  for(const [f,row]of Object.entries(ctx.files))check("accepted.file."+f,eq(c.files[f],row));
  const expectedFiles={...ctx.files};for(const m of c.target_order){const t=c.targets[m];expectedFiles[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};}
  check("files.exact_staged",eq(c.files,expectedFiles)&&Object.keys(c.files).length===1043);
  check("context.pin",pinEqual(c.accepted_context,p.accepted_context)&&pinEqual(c.accepted_context,d.outer_context)&&pinEqual(c.accepted_context,a.outer_context));
  check("context.prior408",pinEqual(c.base408_context,p.prior_selected_context)&&c.base408_context.blob==="97102dc1b08280dddea44533ca939adfe57c93f9");
  for(const [path,pin]of Object.entries(c0.public_files))check("old_public."+path,eq(c.public_files[path],pin));
  for(const [path,pin]of Object.entries(c.public_files))check("public_shape."+path,/^[^\\]+$/.test(path)&&/^[0-9a-f]{64}$/.test(pin.sha256||"")&&Number.isInteger(pin.bytes)&&pin.bytes>=0);
  check("public.counts",Object.keys(c0.public_files).length===9452&&Object.keys(c.public_files).length===9568);
  check("groups.count",c.accepted_after322_groups.length===31&&cp.accepted_after322_groups.length===31);
  check("groups.copy_plan",eq(c.accepted_after322_groups,cp.accepted_after322_groups));
  check("groups.old30",eq(c.accepted_after322_groups.slice(0,-1),c0.accepted_after322_groups));
  const allModules=new Set(),labels=new Set();
  c.accepted_after322_groups.forEach((g,i)=>{
    check("group."+i+".label_unique",!labels.has(g.label));labels.add(g.label);
    for(const [member,pin]of Object.entries(g.records))publicPin("group."+i+".record."+member,pin);
    (g.evidence||[]).forEach((pin,j)=>publicPin("group."+i+".evidence."+j,pin));
    for(const m of g.modules){check("group."+i+".module_unique."+m,!allModules.has(m));allModules.add(m);const sp=g.pairs[m],row=ctx.modules[m];check("group."+i+".pair_identity."+m,sp.object_sha256===row.object_sha256&&sp.object_bytes===row.object_bytes&&sp.source.sha256===row.source_sha256&&sp.source.bytes===row.source_bytes);publicPin("group."+i+".source."+m,sp.source);publicPin("group."+i+".encoded."+m,sp.encoded_object);}
  });
  const g=c.accepted_after322_groups.at(-1);
  check("original46.output",g.original_output==="/home/runner/work/_temp/d13-query22-reviewed-remaining46-seventeen-one-source02-chain");
  check("original46.receipt",g.original_receipt_commit===q.parent);
  check("original46.records",Object.keys(g.records).length===58&&g.evidence.length===15&&g.modules.length===1);
  check("original46.module",g.modules[0]==="P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor");
  check("original46.helper",eq(g.original_publication_helper,c.original46_inputs_api));
  check("original46.envelope",eq(g.original_caller_envelope,c.original46_caller_envelope));
  check("original46.caller",g.records["source_pins.json"].blob==="20a7d3afc2517d278a7f3ed287241e920a36abca"&&g.records["source_pins.json"].bytes===9034181);
  check("original46.publication_exit",g.original_publication_exit_code===0);
  check("closure.counts",cl.accepted_order.length===223&&cl.accepted_import_count===223&&cl.edges.length===454&&cl.core_imports.length===11&&cl.new_target_count===45);
  check("closure.target_order",eq(cl.target_order,c.target_order));
  check("closure.accepted_order",eq(c.target_reachable_project_dependencies,cl.accepted_order));
  for(const m of cl.accepted_order)check("closure.module."+m,eq(cl.accepted_modules[m],ctx.modules[m]));
  const core=new Set(cl.core_imports),accepted=new Set(cl.accepted_order),active=new Set(),visited=new Set();let acyclic=true;const visit=(m)=>{if(visited.has(m))return;if(active.has(m)){acyclic=false;return;}active.add(m);for(const x of ctx.modules[m].imports){if(accepted.has(x))visit(x);}active.delete(m);visited.add(m);};for(const m of cl.accepted_order){check("closure.accepted_imports."+m,ctx.modules[m].imports.every(x=>accepted.has(x)||core.has(x)));visit(m);}check("closure.accepted_acyclic",acyclic);const available=new Set([...cl.core_imports,...cl.accepted_order]);
  for(const m of c.target_order){check("closure.target_topology."+m,c.targets[m].imports.every(x=>available.has(x)));available.add(m);}
  for(const [name,sp,operation,body] of [["dual",d,q.copy_operation_id,programs.selected_hosted_helper],["adjacent",a,q.adjacent_copy_operation_id,programs.selected_adjacent_helper]]){
    check(name+".operation",sp.copy_operation_id===operation&&body.includes("'"+operation+"'"));
    check(name+".guard",sp.native_guard===q.guard);
    check(name+".helper",pinEqual(sp.helper,controls[name==="dual"?"selected_hosted_helper":"selected_adjacent_helper"]));
    check(name+".projection_fields",eq(sp.projection.changed_fields,["accepted_context","modules","publication_helper"]));
    check(name+".projection_context",eq(sp.projection.accepted_context,sp.final_selected_context)&&eq(sp.projection.modules_from,sp.final_selected_context));
    check(name+".projection_publisher",eq(sp.projection.publication_helper,sp.publication_helper));
    check(name+".wrapper_hash",programs.wrapper.includes(sp.helper.sha256));
    publicPin(name+".plan",c[name==="dual"?"selected_hosted_dual_copy":"selected_hosted_adjacent_copy"].plan);
  }
  check("dual.historical_context",d.current_basis_context.blob==="3cd41e7cbd2629967632cd629de72bc5fc7c9fe3"&&d.final_selected_context.blob==="4c019597c5bf16d012e1f0d144f238c239891145");
  check("adjacent.historical_context",a.current_basis_context.blob==="4a42e66f2464ecb25aa11c441011d0189f73d5ea"&&a.final_selected_context.blob==="1c64fad9b843cfe8df4663adfd5d099ecd2d5896");
  check("envelope.caller_identity",pinEqual(e.source_pins,callerPin));
  check("envelope.acyclic",!(e.repository_path in c.public_files));
  check("envelope.scope",e.status==="BOUND_EXACT_REMAINING45_CALLER"&&e.native_guard===q.guard&&e.branch===q.branch&&e.endpoint_audit_count===81&&eq(e.target_order,c.target_order));
  check("envelope.inventory",e.inventory_blob===s.current_blob||e.inventory_blob==="b3ff0899040309f1cd0041d4350997171d35bad7");
  check("envelope.helper",pinEqual(e.publication_helper,c.publication_helper)&&pinEqual(c.publication_helper,controls.publication_helper));
  check("envelope.order_hash",hash(JSON.stringify(c.target_order)).sha256==="c9ec41919f72f6efaf1c4c5df96b47f9985348eb24f2c807eb2785c876715818");
  check("workflow.branch",workflow.includes("branches: ["+q.branch+"]")&&workflow.includes("EXPECTED_BRANCH: "+q.branch));
  check("workflow.path",workflow.includes("      - '"+q.workflow_path+"'"));
  check("workflow.caller_hash",workflow.includes(callerPin.sha256));
  check("workflow.envelope_hash",workflow.includes(hash(JSON.stringify(e,null,2)+"\n").sha256));
  check("workflow.limits",workflow.includes("timeout-minutes: 165")&&workflow.includes("timeout-minutes: 155")&&workflow.includes("ulimit -v 8388608"));
  check("limits.literal",p.limits.cpu_seconds===1200&&p.limits.wall_seconds===1210&&p.limits.address_space_bytes===8589934592&&p.limits.threads===1&&p.limits.object_limit_bytes===33554432);
  check("publication.defaults",p.publication.default_metadata_limit===8388608&&p.publication.exact_caller_limit===33554432&&p.publication.default_target_cap===32&&p.publication.exact_frozen_target_cap===45&&p.publication.exact_endpoint_audits===81);
  check("activation.none",q.candidate===null&&q.guard_consumed===false&&q.ref_created===false&&q.original_calls===0);
  return {schema:"p196.remaining45-author-static-checks.v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",independent_review:false,check_count:rows.length,failed:rows.filter(r=>!r.pass),checks:rows,operations:{original:0,decoder:0,helper:0,compiler:0,replay:0,audit:0,ref:0}};
}
