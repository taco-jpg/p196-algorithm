function reviewFourteenBoundary241(I) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,detail)=>{
    const row={name,pass:!!ok};if(detail!==undefined)row.detail=detail;checks.push(row);
    if(I.observe)I.observe(checks);
    if(!ok)throw Error("Current independent comparison failed: "+name);
  };
  const text=k=>I.files[k];
  const obj=k=>JSON.parse(text(k));
  const fp=s=>I.fingerprint(s);
  const clone=x=>JSON.parse(JSON.stringify(x));
  const mapRows=rows=>new Map(rows.map(r=>[r.module,r]));
  const triple=r=>[r.bytes,r.sha256,r.git_blob_sha1];
  const line=(s,name)=>{const rows=s.split("\n").filter(x=>x.startsWith(name+" = "));if(rows.length!==1)throw Error("assignment "+name);return rows[0];};
  const literal=(s,name)=>{
    const l=line(s,name),v=l.slice(name.length+3);
    return v.startsWith("json.loads(")?JSON.parse(JSON.parse(v.slice(11,-1))):JSON.parse(v);
  };
  const replaceUnique=(s,a,b)=>{
    if(!a||s.split(a).length!==2)throw Error("Nonunique exact delta context");
    return s.replace(a,()=>b);
  };
  function patchJSON(initial,ops,inverse){
    let root=clone(initial);
    const steps=inverse?ops.slice().reverse():ops;
    const read=path=>path.reduce((v,k)=>v[k],root);
    const set=(path,value)=>{
      if(!path.length){root=value;return;}
      read(path.slice(0,-1))[path[path.length-1]]=value;
    };
    for(const original of steps){
      let o=original;
      if(inverse)o=original.op==="replace"?{...original,before:original.after,after:original.before}:
        original.op==="add"?{...original,op:"remove",before:original.after}:
        {...original,op:"add",after:original.before};
      if(!o.path.length)throw Error("Root replacement is outside current delta scope");
      const pp=o.path.slice(0,-1),key=o.path[o.path.length-1],p=read(pp);
      if(o.op==="replace"){
        if(!same(p[key],o.before))throw Error("Replacement preimage mismatch");
        p[key]=clone(o.after);
      }else if(o.op==="remove"){
        if(!same(p[key],o.before))throw Error("Removal preimage mismatch");
        if(Array.isArray(p))p.splice(Number(key),1);else delete p[key];
      }else if(o.op==="add"){
        if(Array.isArray(p)){p.splice(Number(key),0,clone(o.after));}
        else{
          if(Object.prototype.hasOwnProperty.call(p,key))throw Error("Added key already exists");
          const es=Object.entries(p),at=o.insert_at===undefined?es.length:o.insert_at;
          if(!Number.isInteger(at)||at<0||at>es.length)throw Error("Bad insertion position");
          es.splice(at,0,[key,clone(o.after)]);set(pp,Object.fromEntries(es));
        }
      }else throw Error("Unknown metadata operation");
    }
    return JSON.stringify(root,null,2)+"\n";
  }
  const im=I.input_map,d=obj("delta"),m=obj("manifest"),old=obj("old_manifest"),head=obj("head_manifest");
  const ids=obj("identities"),oldIds=obj("old_identities"),headIds=obj("head_identities");
  const cl=obj("closure"),oldCl=obj("old_closure"),t=obj("template"),oldT=obj("old_template"),ins=obj("installation");
  const runner=text("runner"),oldRunner=text("old_runner"),workflow=text("workflow"),oldWorkflow=text("old_workflow");
  const spec=im.spec,target=literal(runner,"TARGETS")[0],selected=literal(runner,"SELECTED_PROVIDERS");
  const cm=mapRows(m.objects),om=mapRows(old.objects),hm=mapRows(head.objects);
  const ci=mapRows(ids.objects),oi=mapRows(oldIds.objects),hi=mapRows(headIds.objects);
  check("Thirty complete text input pins",Object.entries(im.files).length===30&&Object.entries(im.files).every(([k,v])=>same(triple(fp(text(k))),triple(v.pin))));
  check("Current module and actual reviewer scope",spec.module==="Actual196FirstHitFourteenReturnBoundaryCore"&&I.reviewer==="/root/audit_existing");
  check("Single current target",literal(runner,"TARGETS").length===1&&same(target,im.target));
  check("Current runner and workflow pins",same(triple(fp(runner)),triple(d.runner.after))&&same(triple(fp(workflow)),triple(d.workflow.after)));
  check("Actual donor runner and workflow pins",same(triple(fp(oldRunner)),triple(d.runner.before))&&same(triple(fp(oldWorkflow)),triple(d.workflow.before)));
  for(const [kind,current,baseline,n] of [["runner",runner,oldRunner,18],["workflow",workflow,oldWorkflow,10]]){
    const groups=d[kind].groups;
    check(kind+" exact context count",groups.length===n);
    let forward=baseline;
    for(const g of groups){check(kind+" context "+g.label,forward.split(g.before).length===2);forward=replaceUnique(forward,g.before,g.after);}
    check(kind+" whole forward reconstruction",forward===current);
    let inverse=current;
    for(const g of groups.slice().reverse())inverse=replaceUnique(inverse,g.after,g.before);
    check(kind+" whole inverse reconstruction",inverse===baseline);
  }
  check("Metadata delta totals and no root replacement",d.metadata.length===4&&d.metadata.reduce((n,x)=>n+x.operations.length,0)===816&&d.metadata.every(x=>x.operation_count===x.operations.length&&x.property_order_operations===0&&x.root_value_replacements===0&&x.operations.every(o=>o.path.length>0)));
  for(const item of d.metadata){
    const before=text("old_"+item.name),after=text(item.name);
    check(item.name+" exact declared pins",same(triple(fp(before)),triple(item.before))&&same(triple(fp(after)),triple(item.after)));
    check(item.name+" whole metadata forward",patchJSON(JSON.parse(before),item.operations,false)===after);
    check(item.name+" whole metadata inverse",patchJSON(JSON.parse(after),item.operations,true)===before);
  }
  check("Primary186 complete provider records retained",old.objects.length===186&&old.objects.every(r=>same(r,cm.get(r.module))));
  check("Primary249 complete identities retained",oldIds.objects.length===249&&same(ids.objects.slice(0,249),oldIds.objects));
  const additions=head.objects.filter(r=>!om.has(r.module));
  check("Secondary existing union is exactly53",head.objects.length===210&&additions.length===53);
  for(const r of additions)check("Literal accepted provider "+r.module,same(r,cm.get(r.module))&&same(head.accepted_imports[r.module],m.accepted_imports[r.module]));
  const shared=head.objects.filter(r=>om.has(r.module));
  check("Shared157 raw object identities agree",shared.length===157&&shared.every(r=>same(triple(oi.get(r.module)),triple(hi.get(r.module)))&&oi.get(r.module).permissions===hi.get(r.module).permissions));
  const addedIds=additions.map(r=>hi.get(r.module)).filter(r=>!oi.has(r.module));
  check("Exactly six literal additional historical identities",addedIds.length===6&&addedIds.every(r=>same(r,ci.get(r.module))));
  check("All five original archive specifications literal",same(m.archives,old.archives)&&same(m.archives,head.archives)&&same(m.archives,literal(runner,"ORIGINAL_ACCEPTED_ARCHIVES")));
  check("All original archive-member rows literal",m.objects.filter(r=>r.encoding==="archive-member").length===158&&m.objects.filter(r=>r.encoding==="archive-member").every(r=>same(r,om.get(r.module))));
  check("Both original control authorities retained",obj("old_control_peer").reviewer==="/root/audit_existing"&&obj("old_control_peer").current_comparisons===194&&obj("head_control_peer").current_comparisons===84);
  for(const [prefix,n,expectedModule,run,job,expectedParts] of [
    ["",186,"Actual196FirstHitElevenFourteenThirdCore",52917247208,163828623294,7],
    ["head_",210,"OneEightLow111FirstHitHeadElevenSmallPrefixCore",52905317660,163789627757,10]]){
    const admission=obj(prefix+"admission"),addon=obj(prefix+"addon"),meta=obj(prefix+"parts_metadata");
    const peer=obj(prefix?"head_control_peer":"old_control_peer"),peerPin=im.files[prefix?"head_control_peer":"old_control_peer"].pin;
    const row=cm.get(expectedModule),identity=ci.get(expectedModule);
    check(expectedModule+" actual success and three gates",admission.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&admission.module===expectedModule&&admission.actual.conclusion==="success"&&admission.actual.run_id===run&&admission.actual.job_id===job&&admission.actual.run_attempt===1&&admission.validation.counts.failed===0&&admission.validation.counts.leaf_stages===3&&admission.validation.counts.accepted_providers===n);
    check(expectedModule+" actual independent control peer",admission.control_peer.git_blob_sha1===peerPin.git_blob_sha1&&peer.reviewer!=="/root/uniform_gluing");
    check(expectedModule+" exact addon authority",addon.complete===true&&addon.module===expectedModule&&addon.provider_execution_permitted===false&&addon.admission.git_blob_sha1===im.files[prefix+"admission"].pin.git_blob_sha1&&same(addon.source,admission.source)&&same(addon.full_literal_audit,admission.full_literal_audit));
    check(expectedModule+" native raw object and mode",same(triple(addon.expected_object),triple(admission.object))&&same(triple(row.expected_object),triple(admission.object))&&same(triple(identity),triple(admission.object))&&row.expected_object.permissions===admission.object.permissions&&identity.permissions===admission.object.permissions&&identity.binding_match===true&&identity.symlink===false);
    check(expectedModule+" source admission and imports",same(row.original_source,addon.source)&&same(row.admission,addon.admission)&&same(m.accepted_imports[expectedModule],addon.imports)&&same(row.provenance.source_imports,addon.imports));
    check(expectedModule+" exact base64 parts normalization",addon.encoding==="base64-concatenated-parts"&&row.encoding==="base64"&&row.parts.length===expectedParts&&same(row.parts.map(({commit,...p})=>p),addon.parts)&&row.parts.every((p,i)=>p.order===i+1&&p.commit===addon.admission.commit));
    const directory=JSON.parse(meta.whole_directory_response);
    check(expectedModule+" all published part aliases",meta.commit===addon.admission.commit&&directory.length===expectedParts&&row.parts.every(p=>directory.some(q=>q.type==="file"&&q.path===p.path&&q.size===p.bytes&&q.sha===p.git_blob_sha1&&q.download_url==="https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+p.commit+"/"+p.path)));
    check(expectedModule+" no payload acquisition or recharged donor",meta.encoded_payload_reads===0&&meta.raw_object_reads===0&&meta.provider_execution===0&&row.provenance.payload_read_here===false&&row.provenance.provider_compile===0&&row.provenance.provider_replay===0);
  }
  check("Current union exactly241 distinct providers",m.objects.length===241&&cm.size===241&&selected.length===241&&new Set(selected).size===241&&selected.every(n=>cm.has(n)));
  check("Current identities exactly257",ids.objects.length===257&&ci.size===257&&selected.every(n=>ci.has(n)));
  check("Current graph has no new target provider",!cm.has(spec.module)&&!ci.has(spec.module)&&same(m.target_order,[spec.module]));
  check("All selected provider raw identities and modes",m.objects.every(r=>{const id=ci.get(r.module);return id&&r.expected_object&&same(triple(r.expected_object),triple(id))&&r.expected_object.permissions===id.permissions&&id.binding_match===true&&id.symlink===false;}));
  const counts={providers:m.objects.length,historical_identities:ids.objects.length,git_carrier_parts:m.objects.reduce((n,r)=>n+r.parts.length,0),archive_object_members:m.objects.filter(r=>r.encoding==="archive-member").length,archives:Object.keys(m.archives).length,archive_download_bytes:Object.values(m.archives).reduce((n,r)=>n+r.bytes,0),decoded_object_bytes:selected.reduce((n,name)=>n+ci.get(name).bytes,0)};
  check("Exact restoration totals",same(counts,{providers:241,historical_identities:257,git_carrier_parts:191,archive_object_members:158,archives:5,archive_download_bytes:30136147,decoded_object_bytes:197409976}));
  check("Totals bound in every current metadata consumer",same(counts,spec.provider_counts)&&same(counts,m.selected_provider_counts)&&same(counts,cl.counts)&&same(counts,t.expected_provider_counts)&&same(counts,ins.counts));
  check("All donor dependency edges retained",Object.entries(old.accepted_imports).every(([n,deps])=>same(deps,m.accepted_imports[n])));
  check("Target direct imports exact",same(target.source_imports,cl.direct_imports)&&same(target.source_imports,["Actual196FirstHitElevenFourteenThirdCore","OneEightLow111FirstHitHeadElevenSmallPrefixCore"]));
  const graph={...m.accepted_imports,[spec.module]:target.source_imports};
  check("Complete current graph equals literal closure graph",same(graph,cl.graph));
  const seen=new Set(),active=new Set(),top=[];
  const visit=n=>{if(n==="Std")return;if(active.has(n)||!graph[n])throw Error("Unresolved or cyclic dependency "+n);if(seen.has(n))return;active.add(n);for(const dep of graph[n])visit(dep);active.delete(n);seen.add(n);top.push(n);};
  visit(spec.module);
  check("Minimal242-node reachability with Std only",seen.size===242&&selected.every(n=>seen.has(n))&&same(cl.external,["Std"]));
  check("Topological provider order agrees with runner",same(top.filter(n=>n!==spec.module),cl.topological_order)&&same(selected,cl.topological_order));
  const fixed=literal(runner,"FIXED_HISTORICAL_JSON_OBJECTS");
  check("Fixed ten JSON map byte-unchanged",line(runner,"FIXED_HISTORICAL_JSON_OBJECTS")===line(oldRunner,"FIXED_HISTORICAL_JSON_OBJECTS")&&Object.keys(fixed).length===10&&same(fixed,obj("fixed_json_map").modules));
  check("Fixed ten carrier routes unchanged",m.objects.filter(r=>r.encoding==="json-zlib-base64-file").length===10&&Object.entries(fixed).every(([n,f])=>same(cm.get(n),om.get(n))&&same(cm.get(n).parts,[f.part])&&same(triple(ci.get(n)),triple(f.raw))));
  const decoder=s=>s.slice(s.indexOf("def bind_fixed_historical_identity("),s.indexOf("def validate_closed_manifest("));
  check("Whole fixed decoder and three-field normalization unchanged",decoder(runner)===decoder(oldRunner));
  const stageSlice=s=>s.slice(s.indexOf("    def native_environment("),s.indexOf("    def fetch_source("));
  check("Whole subprocess isolation and kernel-stage engine unchanged",stageSlice(runner)===stageSlice(oldRunner));
  const exporter=s=>s.slice(s.indexOf("def emit_leaf_failure_excerpt("),s.indexOf("def main("));
  check("Whole failure/success exporter unchanged",exporter(runner)===exporter(oldRunner));
  check("Protected runtime tuple unchanged",line(runner,"STANDARD_PINS")===line(oldRunner,"STANDARD_PINS")&&line(runner,"LEAN_SHA")===line(oldRunner,"LEAN_SHA")&&line(runner,"CHECKER_REF")===line(oldRunner,"CHECKER_REF")&&line(runner,"ALLOWED_AXIOMS")===line(oldRunner,"ALLOWED_AXIOMS"));
  check("Source and audit exact content pins",same([fp(text("source")).bytes,fp(text("source")).sha256],target.source_pin)&&fp(text("source")).git_blob_sha1===target.source_git_sha1&&same([fp(text("audit")).bytes,fp(text("audit")).sha256],target.audit_pin)&&fp(text("audit")).git_blob_sha1===target.audit_git_sha1);
  const imports=s=>s.split("\n").filter(x=>/^import /.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
  const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  check("Exact source and audit import inventory",same(imports(text("source")),target.source_imports)&&same(imports(text("audit")),target.audit_imports)&&same(target.audit_imports,[spec.module]));
  check("Six ordered source query commands",same(commands(text("source")),target.source_commands)&&target.source_commands.length===6);
  check("Six ordered full-literal query commands",same(commands(text("audit")),target.audit_commands)&&target.audit_commands.length===6);
  const queries=cs=>cs.map(c=>c.startsWith("#check ")?["check",c.slice(7)]:["axioms",c.slice(14)]);
  check("Source and audit query event tuples exact",same(queries(target.source_commands),target.source_queries)&&same(queries(target.audit_commands),target.audit_queries));
  check("Three public and three literal declarations",target.public_theorem_declarations===3&&target.literal_declarations===3&&(text("source").match(/^theorem /gm)||[]).length===3&&(text("audit").match(/^theorem /gm)||[]).length===3);
  check("Five exact public proposition definitions",target.proposition_definition_declarations===5&&(text("source").match(/^def /gm)||[]).length===5);
  check("Three current mandatory native gates",same(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&target.required_leaf_stage_count===3&&same(t.required_leaf_actions,target.required_leaf_stage_order));
  const sp=obj("source_peer");
  check("Genuine original204/18 source authority retained",sp.reviewer==="/root"&&sp.current_comparisons===204&&sp.mathematical_assessments===18&&same(triple(sp.source),triple(im.files.source.pin))&&same(triple(sp.full_literal_audit),triple(im.files.audit.pin))&&target.source_review_blob===im.files.source_peer.pin.git_blob_sha1);
  check("All three immutable publication aliases physically read",["source","audit","source_peer"].every(k=>I.physical_aliases[k]===true&&same(im.files[k].origin,target[k==="source_peer"?"source_review_origin":k+"_origin"])));
  check("Disabled target and template",target.enabled===false&&t.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY");
  check("Fresh ownership and accounting fields remain null",["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"].every(k=>t[k]===null)&&["preparation_commit","actual_head","owner_authorization","activation","ledger","current_review_body"].every(k=>ins[k]===null));
  check("Original resource envelope unchanged",same(t.limits,oldT.limits)&&t.limits.memory_bytes===8589934592&&t.limits.wall_seconds===600&&t.limits.cpu_seconds===600&&t.runner_budget_seconds===750&&t.limits.cpu_count===1);
  check("Current provider restoration cannot compile or replay",same(t.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:241,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
  check("Fixed source-keyed permanent claim and activation",t.claim_path==="research/checkpoints/owner-native-verification/claims/"+target.source_pin[1]+".json"&&t.activation_path===spec.root+"/activations/"+target.source_pin[1]+".json"&&ins.operative_permanent_claim_path===t.claim_path&&ins.operative_activation_path===t.activation_path);
  check("Exact current activation status matches runner",t.required_activation_status===spec.status_approved&&runner.includes('"'+spec.status_approved+'"')&&runner.includes('"'+spec.status_pass+'"'));
  check("Current workflow root status and runner binding",t.workflow_path===spec.workflow&&t.scope_id===spec.scope&&t.approved_runner_sha256===fp(runner).sha256&&t.approved_workflow_sha256===fp(workflow).sha256&&workflow.includes("P196_PACKET: "+spec.root));
  check("Global serialization and read-only workflow permissions",workflow.includes("permissions:\n  actions: read\n  contents: read\n")&&workflow.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&!workflow.includes("contents: write"));
  check("Authentic owner identity and executing workflow retained",runner.includes('os.environ.get("GITHUB_ACTOR") == "sodium-qed"')&&runner.includes('os.environ.get("GITHUB_ACTOR_ID") == "128518157"')&&runner.includes(spec.workflow+"@refs/heads/main")&&runner.includes('os.environ.get("GITHUB_JOB") == "verify"'));
  check("Ten required physical file aliases",ins.files.length===10&&ins.files.every(f=>f.required===true&&same(triple(f.pin),triple(im.files[f.kind].pin)))&&new Set(ins.files.map(f=>f.path)).size===10);
  const fileByKind=Object.fromEntries(ins.files.map(f=>[f.kind,f]));
  check("Runtime and identity aliases exact",fileByKind.standard.path===spec.root+"/STANDARD_LIBRARY_PINS.json"&&fileByKind.identities.path===spec.root+"/ACCEPTED_OBJECT_IDENTITIES_257.json"&&runner.includes('control/ACCEPTED_OBJECT_IDENTITIES_257.json')&&workflow.includes('packet+"/ACCEPTED_OBJECT_IDENTITIES_257.json"'));
  check("Native source audit and workflow aliases exact",fileByKind.source.path===spec.root+"/"+target.source_archive_path&&fileByKind.audit.path===spec.root+"/"+target.audit_archive_path&&fileByKind.workflow.path===spec.workflow&&fileByKind.runner.path===spec.root+"/HOSTED_RUNNER.py");
  check("All runtime-fetched frozen PACKET files have aliases",["HOSTED_RUNNER.py","ACCEPTED_OBJECT_IDENTITIES_257.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","STANDARD_LIBRARY_PINS.json",target.source_archive_path,target.audit_archive_path].every(p=>ins.files.some(f=>f.path===spec.root+"/"+p)));
  check("Fresh required review ledger and ACT intentionally unbound",ins.required_fresh_files.length===3&&ins.required_fresh_files.every(f=>f.pin===null)&&ins.required_fresh_files.some(f=>f.path===spec.root+"/CURRENT_CONTROL_REVIEW.json")&&ins.required_fresh_files.some(f=>f.path===spec.root+"/CURRENT_ROOT_LEDGER.json")&&ins.required_fresh_files.some(f=>f.path===t.activation_path));
  check("Complete current metadata fits unchanged bootstrap bounds",fp(runner).bytes<200000&&fp(workflow).bytes<100000&&fp(text("identities")).bytes<1048576&&fp(text("manifest")).bytes<2097152&&fp(text("template")).bytes<262144);
  return {schema:"p196-independent-fourteen-boundary241-current-checks-v1",reviewer:I.reviewer,total:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,counts,runner_groups:18,workflow_groups:10,metadata_operations:816,metadata_orders:0,author_suite_repeated:false,parent_suite_repeated:false,provider_execution:0,native_execution:0};
}