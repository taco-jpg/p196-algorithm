(function(ctx,H){
  const checks=[];
  function check(topic,label,pass,detail){checks.push({topic,label,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const same=(text,pin)=>eq(H.id(text),pin);
  const a=ctx.current,p=ctx.prior,d=JSON.parse(a.delta_utf8),old=a.prior_subject.source,now=a.selected_subject.source;
  check("identity","current complete additive API",same(ctx.current_text,ctx.current_pin));
  check("identity","current author complete text",same(ctx.author_text,ctx.author_pin));
  check("identity","prior complete API",same(ctx.prior_text,a.mandatory_prior_complete_API));
  check("identity","prior route",same(ctx.route_text,a.mandatory_prior_route));
  check("identity","old source",same(old,a.prior_subject.identity)&&eq(a.prior_subject.identity,d.original)&&eq(p.subject.identity,d.original));
  check("identity","new source",same(now,a.selected_subject.identity)&&eq(a.selected_subject.identity,d.selected));
  check("identity","delta exact text",same(a.delta_utf8,a.delta)&&eq(a.delta,d?ctx.delta_pin:null));
  check("identity","author binds selected source",eq(ctx.author.source,d.selected)&&eq(ctx.author.complete_additive_api,ctx.current_pin)&&eq(ctx.author.delta,a.delta));
  const route=JSON.parse(ctx.route_text);
  check("mandatory basis","five mandatory complete API parts",ctx.parts.length===5&&route.parts.length===5);
  for(let i=0;i<ctx.parts.length;i++)check("mandatory basis","part "+(i+1)+" full hash",same(ctx.parts[i],route.parts[i].identity));
  check("mandatory basis","ordered no-separator reconstruction",ctx.parts.join("")===ctx.prior_text);
  check("mandatory basis","prior source text literal",p.subject.source===old&&p.review_inputs.subject.full_text===old);
  check("mandatory basis","closed prior peer unchanged",eq(a.prior_distinct_peer,ctx.prior_peer_pin));
  check("one proof span","unique before occurrence",old.split(d.before).length===2);
  check("one proof span","unique after occurrence",now.split(d.after).length===2);
  check("one proof span","exact forward replacement",old.replace(d.before,d.after)===now);
  check("one proof span","exact inverse replacement",now.replace(d.after,d.before)===old);
  check("one proof span","one explicit center annotation",d.after==="  have hc : v.center = w.center := congrArg Prod.snd he\n  exact Prod.ext hs.symm hc\n");
  check("one proof span","byte delta 36",d.selected.bytes-d.original.bytes===36);
  check("declarations","44 complete current and prior captures",a.selected_own_contracts.length===44&&p.review_inputs.own_contracts.length===44);
  const changed=[];
  for(let i=0;i<a.selected_own_contracts.length;i++){
    const n=a.selected_own_contracts[i],o=p.review_inputs.own_contracts[i];
    check("declarations",n.name+" order kind visibility",n.name===o.name&&n.kind===o.kind&&n.private===o.private);
    check("declarations",n.name+" exact new capture with whitespace delimiter",now.slice(n.start_utf16,n.end_utf16).startsWith(n.full_declaration)&&now.slice(n.start_utf16+n.full_declaration.length,n.end_utf16).trim()==="");
    check("declarations",n.name+" new declaration hash",same(n.full_declaration,n.identity));
    check("declarations",n.name+" old capture and hash",old.slice(o.start_utf16,o.end_utf16).startsWith(o.full_declaration)&&old.slice(o.start_utf16+o.full_declaration.length,o.end_utf16).trim()===""&&same(o.full_declaration,o.identity));
    check("declarations",n.name+" literal header",n.full_header===o.full_header&&eq(n.header_identity,o.header_identity)&&same(n.full_header,n.header_identity));
    if(n.full_declaration!==o.full_declaration)changed.push(n.name);
    check("declarations",n.name+" body inverse",n.name==="observer_preserves_base"?o.full_declaration.replace(d.before.trimEnd(),d.after.trimEnd())===n.full_declaration:n.full_declaration===o.full_declaration);
  }
  check("declarations","sole changed declaration",eq(changed,["observer_preserves_base"]));
  const imports=t=>t.split("\n").filter(l=>/^(?:import|open |set_option )/.test(l));
  const audits=t=>t.split("\n").filter(l=>/^#print axioms /.test(l));
  check("interface","imports opens options literal",eq(imports(old),imports(now)));
  check("interface","10 ordered source audits literal",eq(audits(old),audits(now))&&audits(now).length===10);
  check("interface","full qualified audit metadata literal",eq(a.ordered_audits,p.review_inputs.ordered_audits)&&a.ordered_audits.length===10);
  check("interface","imported audit full bytes literal",eq(a.imported_audit,p.review_inputs.imported_audit)&&same(a.imported_audit.full_text,a.imported_audit.identity));
  check("interface","no new sorry/admit/axiom",!/\b(?:sorry|admit|axiom)\b/.test(d.after));
  check("interface","no resource or import change",!/(?:set_option|import|#print)/.test(d.after));
  const od=a.unchanged_dependencies.full_project_owners,op=p.review_inputs.full_project_owners;
  check("dependencies","12 canonical defining owners retained",od.length===12&&op.length===12);
  for(let i=0;i<od.length;i++){
    check("dependencies",od[i].module+" exact source/object tuple",od[i].module===op[i].module&&eq(od[i].source,op[i].source)&&eq(od[i].object,op[i].object));
    check("dependencies",od[i].module+" full prior owner hash",same(op[i].source_text,op[i].source));
  }
  for(const [key,n] of [["project_contracts",62],["standard_contracts",31]]){
    const xs=a.unchanged_dependencies[key],ys=p.review_inputs[key];
    check("dependencies",key+" complete inherited count",xs.length===n&&ys.length===n);
    for(let i=0;i<xs.length;i++)check("dependencies",(xs[i].module||xs[i].path)+" "+xs[i].name+" literal contract",xs[i].name===ys[i].name&&(xs[i].module||xs[i].path)===(ys[i].module||ys[i].path)&&eq(xs[i].identity,ys[i].identity)&&same(ys[i].full_declaration,ys[i].identity));
  }
  const own=Object.fromEntries(a.selected_own_contracts.map(x=>[x.name,x]));
  check("typing","observation is run-state and unchanged center",own.observation.full_declaration.includes("(M.run M.start w.pairs, w.center)")&&own.observation.full_header.includes("Fin N × Option Nat"));
  check("typing","typed center annotation matches retained neighboring theorem",own.readsPredecessor_congr.full_declaration.includes("have hc : v.center = w.center := congrArg Prod.snd he"));
  check("typing","base-state orientation retained",own.observer_preserves_base.full_declaration.includes("have hs := (reached_echo A M w _).mp hr'")&&own.observer_preserves_base.full_declaration.includes("exact Prod.ext hs.symm hc"));
  check("typing","complete public statement literal",own.observer_preserves_base.full_header===p.review_inputs.own_contracts.find(x=>x.name==="observer_preserves_base").full_header);
  const r=JSON.parse(a.original_native.receipt_utf8),s=JSON.parse(ctx.summary_text),n=a.original_native;
  check("original native","complete original receipt hash",same(n.receipt_utf8,n.receipt));
  check("original native","complete original stdout hash",same(n.stdout_utf8,n.stdout));
  check("original native","complete terminal summary hash",same(ctx.summary_text,n.summary));
  check("original native","one actual rejected original compile",r.invocations===1&&r.stages.compile.process_created===true&&r.stages.compile.exit_code===1&&r.status==="COMPILE_OR_INLINE_AUDIT_REJECTED");
  check("original native","only compile stage existed",eq(Object.keys(r.stages),["compile"]));
  check("original native","old source exact in receipt",eq(r.source,d.original)&&r.exact_source_utf8===old);
  check("original native","stdout same compiler output",r.stages.compile.stdout===n.stdout_utf8&&eq(r.stages.compile.stdout_identity,n.stdout));
  check("original native","observed product projection mismatch",n.stdout_utf8.includes("510:44: error: application type mismatch")&&n.stdout_utf8.includes("congrArg Prod.snd he")&&n.stdout_utf8.includes("observation (observer A M) v = observation (observer A M) w")&&n.stdout_utf8.includes("observation A v = observation A w"));
  check("original native","original run and head exact",String(n.run)===String(s.run_id)&&n.head===s.head&&n.run===d.original_run&&n.job===d.original_job&&n.attempt===1);
  check("original native","accepted providers not rebuilt",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0&&s.accepted_provider_compiles===0&&s.accepted_provider_replays===0);
  check("original native","unchanged child was blocked before entry",s.targets.length===2&&s.targets[1].source.git_blob==="4574ec3d8d3a86efc5210b19c3714c761f57d780"&&s.targets[1].status==="UNENTERED_BLOCKED"&&s.targets[1].invocations===0&&s.targets[1].original_entry===null&&eq(s.targets[1].blocked_by,[a.selected_subject.module]));
  check("qualification","selected source native pending",n.selected_native_entries===0&&ctx.author.native_entries===0&&d.selected_invocations===0);
  check("qualification","prior whole source peer retained without native promotion",ctx.prior_peer_pin.git_blob==="906f6f1538ebbbd98cebcece74587ad99a4328cc"&&a.qualification.includes("uncompiled repair"));
  return {schema:"ENV_CORRELATED_PARENT_PROJECTION_REPAIR_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_count:checks.length,topics:[...new Set(checks.map(x=>x.topic))],failures:checks.filter(x=>!x.pass),checks};
})