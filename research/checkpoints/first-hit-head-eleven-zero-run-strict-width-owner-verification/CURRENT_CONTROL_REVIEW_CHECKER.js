function reviewStrictWidthRepair01(I) {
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

  const d=obj("delta"),m=obj("manifest"),oldM=obj("oldManifest"),
    c=obj("closure"),oldC=obj("oldClosure"),t=obj("template"),oldT=obj("oldTemplate"),
    ins=obj("installation"),oldIns=obj("oldInstallation"),ids=obj("identities"),
    peer=obj("sourcePeer"),oldPeer=obj("oldControlPeer"),failure=obj("failure"),
    receipt=obj("failureReceipt"),sourceDelta=obj("sourceDelta");
  const spec=I.spec,runner=text("runner"),oldRunner=text("oldRunner"),
    workflow=text("workflow"),oldWorkflow=text("oldWorkflow");
  const target=literal(runner,"TARGETS")[0],oldTarget=literal(oldRunner,"TARGETS")[0];
  const sourceHash=fp(text("source")).sha256,oldHash=fp(text("oldSource")).sha256;
  const commands=s=>s.split("\n").filter(l=>l.trimStart().startsWith("#"));
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const queryRows=cs=>cs.map(l=>l.startsWith("#check ")?["check",l.slice(7)]:["axioms",l.slice(14)]);
  check("Independent current reviewer and frozen scope",I.reviewer==="/root/audit_existing"&&I.author==="/root/uniform_gluing"&&spec.module==="OneEightLow111FirstHitHeadElevenZeroRunStrictWidthCore");
  check("Complete current text input pins",Object.entries(I.input_pins).every(([k,p])=>same(triple(fp(text(k))),triple(p))));
  check("Retained genuine baseline control authority",oldPeer.reviewer==="/root"&&oldPeer.author==="/root/uniform_gluing"&&oldPeer.current_comparisons===63&&oldPeer.current_assessments===12);
  check("Baseline peer binds executed runner workflow",same(triple(oldPeer.runner),triple(fp(oldRunner)))&&same(triple(oldPeer.workflow),triple(fp(oldWorkflow))));
  check("Baseline peer binds complete metadata",["template","manifest","identities","closure","installation"].every(k=>same(triple(oldPeer[k]),triple(fp(text(k==="identities"?k:"old"+k[0].toUpperCase()+k.slice(1)))))));
  for(const kind of ["runner","workflow"]){
    const current=text(kind),old=text("old"+kind[0].toUpperCase()+kind.slice(1)),ops=d[kind].operations;
    check(kind+" declared before and after pins",same(triple(fp(old)),triple(d[kind].before))&&same(triple(fp(current)),triple(d[kind].after)));
    check(kind+" bounded exact context inventory",ops.length===(kind==="runner"?1:4));
    let forward=old;
    for(const o of ops){check(kind+" unique context "+o.label,forward.split(o.before).length===2&&current.split(o.after).length===2);forward=replaceUnique(forward,o.before,o.after);}
    check(kind+" whole forward equality",forward===current);
    let inverse=current;for(const o of ops.slice().reverse())inverse=replaceUnique(inverse,o.after,o.before);
    check(kind+" whole inverse equality",inverse===old);
  }
  check("Runner sole changed block is TARGETS",d.runner.operations[0].label==="current_repaired_target_authority"&&d.runner.operations[0].before.startsWith("TARGETS = json.loads(")&&d.runner.operations[0].after.startsWith("TARGETS = json.loads("));
  check("Entire executable complement preserved",replaceUnique(oldRunner,d.runner.operations[0].before,"TARGETS = <CURRENT_METADATA>")===replaceUnique(runner,d.runner.operations[0].after,"TARGETS = <CURRENT_METADATA>"));
  const changedKeys=Object.keys(target).filter(k=>!same(target[k],oldTarget[k])).sort();
  const allowedKeys=["source_pin","source_git_sha1","source_review_blob","source_review_scope","source_status","source_publication","source_review_publication","source_review_path","source_origin_publication","source_origin_root","source_origin","source_review_origin","canonical_source_filename","canonical_literal_audit_filename","physical_audit_alias_qualification"].sort();
  check("Exact15 changed target metadata fields",same(changedKeys,allowedKeys));
  check("One target and unchanged target module",literal(runner,"TARGETS").length===1&&target.module===oldTarget.module&&target.module===spec.module);
  check("Python-safe target JSON container",line(runner,"TARGETS").startsWith("TARGETS = json.loads(")&&same(target,I.target));
  check("Workflow delta is two source hashes and two runner hashes",same(d.workflow.operations.map(o=>o.label),["activation_trigger","runner_download_pin","activation_download","activation_runner_pin"]));
  check("Workflow complete security and bootstrap complement preserved",d.workflow.operations.reduce((s,o)=>replaceUnique(s,o.after,o.before),workflow)===oldWorkflow);
  const entries=Object.entries(d.metadata);
  check("Four complete metadata maps and110 operations",entries.length===4&&entries.reduce((n,[k,v])=>n+v.operations.length,0)===110);
  check("No metadata root or property-order replacement",entries.every(([k,v])=>v.operation_count===v.operations.length&&v.property_order_operations===0&&v.root_value_replacements===0&&v.operations.every(o=>o.path.length>0)));
  for(const [kind,patch] of entries){
    const old=text("old"+kind[0].toUpperCase()+kind.slice(1)),current=text(kind);
    check(kind+" metadata pins",same(triple(fp(old)),triple(patch.before))&&same(triple(fp(current)),triple(patch.after)));
    check(kind+" complete forward metadata equality",patchJSON(JSON.parse(old),patch.operations,false)===current);
    check(kind+" complete inverse metadata equality",patchJSON(JSON.parse(current),patch.operations,true)===old);
  }
  check("Manifest delta touches only target authority and failure provenance",d.metadata.manifest.operations.every(o=>["historical_strict_width_original_source_authority","current_strict_width_one_body_proof_repair","provenance","source_authority"].includes(o.path[0])));
  check("All214 accepted provider records stay literal",m.objects.length===214&&same(m.objects,oldM.objects));
  check("Accepted import map stays literal",same(m.accepted_imports,oldM.accepted_imports));
  check("Five original archive specifications stay literal",Object.keys(m.archives).length===5&&same(m.archives,oldM.archives));
  check("All231 historical identities stay exact",ids.objects.length===231&&same(triple(fp(text("identities"))),triple(oldPeer.identities)));
  check("Selected provider list stays exact",same(literal(runner,"SELECTED_PROVIDERS"),literal(oldRunner,"SELECTED_PROVIDERS"))&&literal(runner,"SELECTED_PROVIDERS").length===214);
  check("All archive runtime pins stay exact",same(literal(runner,"ORIGINAL_ACCEPTED_ARCHIVES"),literal(oldRunner,"ORIGINAL_ACCEPTED_ARCHIVES")));
  check("Closure graph and full topological order stay literal",same(c.graph,oldC.graph)&&same(c.topological_order,oldC.topological_order)&&same(c.external,oldC.external));
  check("Sole direct accepted Late parent retained",same(c.direct_imports,["OneEightLow111FirstHitHeadElevenZeroRunLateCore"])&&same(target.source_imports,c.direct_imports)&&same(c.direct_imports,oldC.direct_imports));
  check("Every selected object has its exact historical identity",m.objects.every(row=>ids.objects.some(id=>id.module===row.module&&id.bytes===row.expected_object.bytes&&id.sha256===row.expected_object.sha256&&id.git_blob_sha1===row.expected_object.git_blob_sha1)));
  const counts={providers:m.objects.length,historical_identities:ids.objects.length,
    git_carrier_parts:m.objects.reduce((n,r)=>n+(r.parts||[]).length,0),
    archive_object_members:m.objects.filter(r=>r.encoding==="archive-member").length,
    archives:Object.keys(m.archives).length,
    archive_download_bytes:Object.values(m.archives).reduce((n,r)=>n+r.bytes,0),
    decoded_object_bytes:m.objects.reduce((n,r)=>n+r.expected_object.bytes,0)};
  check("Exact2142311571575 restoration and byte counts",same(counts,spec.provider_counts)&&same(counts,c.counts)&&same(counts,oldC.counts));
  check("No target object added before native",!m.objects.some(r=>r.module===spec.module)&&!ids.objects.some(r=>r.module===spec.module));
  check("Protected PrivateName identity and exact allowances unchanged",same(t.protected_standard_import,oldT.protected_standard_import)&&t.protected_standard_import.file.bytes===84280&&t.protected_standard_import.file.path==="lib/lean/Lean/PrivateName.olean");
  check("Official standard pins unchanged",same(triple(fp(text("standard"))),triple(t.protected_standard_import.manifest))&&same(line(runner,"STANDARD_PINS"),line(oldRunner,"STANDARD_PINS")));
  check("Current source size SHA and Git triple",same(target.source_pin,[fp(text("source")).bytes,sourceHash])&&target.source_git_sha1===fp(text("source")).git_blob_sha1);
  check("Unchanged full literal audit exact triple",same(target.audit_pin,oldTarget.audit_pin)&&same(target.audit_pin,[fp(text("audit")).bytes,fp(text("audit")).sha256])&&target.audit_git_sha1===fp(text("audit")).git_blob_sha1);
  check("Current genuine56/6 source authority",peer.independent===true&&peer.reviewer==="/root"&&peer.current_comparisons===56&&peer.current_assessments===6&&same(triple(peer.source),triple(fp(text("source"))))&&same(triple(peer.full_literal_audit),triple(fp(text("audit")))));
  check("Prior291/18 mathematical review retained without repetition",peer.prior_comparisons_retained===291&&peer.prior_assessments_retained===18&&peer.prior_suite_repeated===false&&same(triple(peer.prior_genuine_peer),triple(fp(text("oldSourcePeer")))));
  check("Source interface arities9/10/7/0 retained",same(peer.interfaces.map(x=>x.arity),[9,10,7,0])&&same(t.current_source_authority.public_arities,[9,10,7,0]));
  check("Source repair pin and one exact proof span",same(triple(peer.exact_delta),triple(fp(text("sourceDelta"))))&&sourceDelta.changes.length===1);
  const sg=sourceDelta.changes[0];
  check("Current source is exact one-span forward image",replaceUnique(text("oldSource"),sg.before,sg.after)===text("source"));
  check("Current source has exact whole inverse",replaceUnique(text("source"),sg.after,sg.before)===text("oldSource"));
  check("Eight source commands remain exact and ordered",commands(text("source")).length===8&&same(commands(text("source")),target.source_commands)&&same(target.source_commands,oldTarget.source_commands)&&same(queryRows(target.source_commands),target.source_queries));
  check("Eight literal commands remain exact and ordered",commands(text("audit")).length===8&&same(commands(text("audit")),target.audit_commands)&&same(target.audit_commands,oldTarget.audit_commands)&&same(queryRows(target.audit_commands),target.audit_queries));
  check("Four full literal declarations retained",(text("audit").match(/^(?:theorem|example)\s+/gm)||[]).length===4&&target.literal_declarations===4&&target.public_theorem_declarations===4);
  check("Three target predicate definitions retained",(text("source").match(/^def\s+/gm)||[]).length===3&&target.predicate_declarations===3&&target.definition_declarations===3);
  check("Source and audit module imports exact",same(imports(text("source")),target.source_imports)&&same(imports(text("audit")),target.audit_imports)&&same(target.audit_imports,[spec.module]));
  check("All three native gates and order retained",same(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&target.required_leaf_stage_count===3&&same(t.required_leaf_actions,target.required_leaf_stage_order));
  check("All ten required physical aliases present",ins.files.length===10&&ins.files.every(f=>f.required===true)&&new Set(ins.files.map(f=>f.path)).size===10);
  for(const f of ins.files){
    const key=f.kind==="source_peer"?"sourcePeer":f.kind;
    check("Physical alias "+f.kind,same(triple(f.pin),triple(fp(text(key))))&&
      (f.kind==="workflow"?f.path===spec.workflow:f.path.startsWith(spec.root+"/")));
  }
  check("Runtime source and audit aliases match TARGETS",ins.files.find(f=>f.kind==="source").path===spec.root+"/"+target.source_archive_path&&ins.files.find(f=>f.kind==="audit").path===spec.root+"/"+target.audit_archive_path);
  check("Runtime standard and231 identity aliases included",ins.files.some(f=>f.path===spec.root+"/STANDARD_LIBRARY_PINS.json")&&ins.files.some(f=>f.path===spec.root+"/ACCEPTED_OBJECT_IDENTITIES_231.json"));
  check("Current immutable source and peer origins physically verified",I.physical_origins.source===true&&I.physical_origins.sourcePeer===true&&I.physical_origins.audit===true&&same(target.source_origin,ins.source_origin)&&same(target.source_review_origin,ins.source_peer_origin)&&same(target.audit_origin,ins.audit_origin));
  check("Current source publication and review aliases exact",target.source_publication==="b97fe7abc840773d577abf440076363b54ecc70d"&&target.source_review_publication===target.source_publication&&target.source_review_blob===fp(text("sourcePeer")).git_blob_sha1);
  check("Candidate control review remains null",t.current_control_review_pin===null&&t.current_genuine_control_review===null&&ins.current_review_body===null);
  check("Every fresh owner preparation activation and accounting binding null",["activation_id","approved_preparation_commit","prior_accounting","owner_authorization","legacy_preflight","operative_ledger","source_consumption_record","current_root_ledger","physical_installation"].every(k=>t[k]===null)&&["preparation_commit","actual_head","owner_authorization","activation","ledger"].every(k=>ins[k]===null));
  check("Disabled candidate cannot imply executed target",t.enabled===false&&target.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&t.current_target_attempt_status==="DISABLED_REPAIRED_SOURCE_NOT_ENTERED");
  const act=spec.root+"/activations/"+sourceHash+".json",claim="research/checkpoints/owner-native-verification/claims/"+sourceHash+".json";
  check("New source-specific activation and permanent claim paths",t.activation_path===act&&t.claim_path===claim&&ins.operative_activation_path===act&&ins.operative_permanent_claim_path===claim);
  check("Workflow binds new source twice and no old source",workflow.split(sourceHash).length===3&&!workflow.includes(oldHash)&&sourceHash!==oldHash);
  check("Both workflow runner hashes exact",workflow.split(fp(runner).sha256).length===3&&!workflow.includes(fp(oldRunner).sha256));
  check("Required activation status matches unchanged runtime",t.required_activation_status===spec.status_approved&&runner.includes(JSON.stringify(spec.status_approved)));
  check("Resource limits and finalization reserve unchanged",same(t.limits,oldT.limits)&&t.limits.memory_bytes===8589934592&&t.limits.cpu_seconds===600&&t.limits.wall_seconds===600&&t.runner_budget_seconds===750&&runner.includes("FINAL_RESERVE_NS = 30 * 10**9"));
  check("Authenticated owner identity and exact workflow context unchanged",runner.includes('os.environ.get("GITHUB_ACTOR_ID") == "128518157"')&&runner.includes('os.environ.get("GITHUB_JOB") == "verify"')&&runner.includes('"/'+spec.workflow+'@refs/heads/main"'));
  check("Repository read-only permissions and global serialization retained",workflow.includes("  actions: read\n  contents: read")&&workflow.includes("group: p196-owner-native-verification-v1")&&workflow.includes("cancel-in-progress: false"));
  check("Authenticated authority transport and safe exporter remain byte exact",runner.slice(runner.indexOf("def validate_owner_authorization("))===oldRunner.slice(oldRunner.indexOf("def validate_owner_authorization(")));
  check("Strict scanner restoration runtime and three-gate engine remain exact",runner.slice(runner.indexOf("class VerificationError"))===oldRunner.slice(oldRunner.indexOf("class VerificationError")));
  check("Complete original failed receipt and log pins",same(triple(failure.full_receipt),triple(fp(text("failureReceipt"))))&&same(triple(failure.complete_compile_log),triple(fp(text("failureLog")))));
  check("Exact actual old run head and first attempt",receipt.github.GITHUB_RUN_ID==="52921011362"&&receipt.github.GITHUB_SHA==="0e1bd56bd65db8002be0a19ddb079f23f5814a07"&&receipt.github.GITHUB_RUN_ATTEMPT==="1"&&failure.job===163840843851);
  const leaves=receipt.stages.filter(s=>s.role==="leaf");
  check("Original failure entered only compile",leaves.length===1&&leaves[0].kind==="compile"&&leaves[0].returncode===1&&leaves[0].timed_out===false&&leaves[0].stage_elapsed_ns===1946820011);
  check("Original log complete single65:33 error and rejected sorry outputs",fp(text("failureLog")).bytes===3155&&(text("failureLog").match(/: error:/g)||[]).length===1&&text("failureLog").includes(".lean:65:33: error:")&&(text("failureLog").match(/sorryAx/g)||[]).length===4);
  check("Original target not admitted despite public query text",receipt.accepted_modules.length===0&&Array.isArray(receipt.component_verified_prefix)&&receipt.component_verified_prefix.length===0&&receipt.modules.every(x=>x.accepted===false)&&failure.actual_failure.admitted_modules.length===0);
  check("Original runtime and214 restored objects preserved",receipt.restored_accepted_objects.length===214&&receipt.runtime_inputs_unchanged===true&&receipt.final_input_integrity_errors.length===0);
  check("No original accepted-provider recompile or replay",receipt.accepted_provider_replays_started===0&&receipt.accepted_provider_stage_reruns_started===0&&receipt.accepted_source_recompilations_started===0);
  check("Original whole charge counted once with compile included",receipt.current_runner_charge_ns===30617303490&&receipt.current_runner_charge_seconds==="30.617303490"&&failure.whole_seconds_added_once==="30.617303490"&&failure.leaf_seconds_included_in_whole===true);
  check("Current metadata preserves whole charge without new charge",t.accounting_prerequisites.strict_width_original_whole_seconds_already_counted_once==="30.617303490"&&t.accounting_prerequisites.target_new_charge_here==="0"&&t.accounting_prerequisites.fresh_Root_ledger===null);
  check("Old source claim remains permanently spent",failure.source_claim_remains_consumed===true&&receipt.owner_authorization.claim_path.endsWith("/"+oldHash+".json")&&t.current_strict_width_original_failure.source_claim_remains_consumed===true&&ins.original_failed_target.source_claim_remains_consumed===true);
  check("Unknown historical accounting stays unknown",receipt.prior_consumed_seconds===null&&receipt.all_column50_seconds===null&&t.accounting_prerequisites.historical_all_time_totals===null&&t.accounting_prerequisites.unknown_historical_remainder==="UNQUANTIFIED");
  check("Original diagnosis and explicit correction both retained",failure.actual_failure.diagnosis.includes("requires Nat.add_zero")&&sourceDelta.diagnosis_correction.includes("already contained Nat.add_zero")&&t.current_strict_width_original_failure.diagnosis_correction===sourceDelta.diagnosis_correction&&ins.current_repair.diagnosis_correction===sourceDelta.diagnosis_correction);
  check("Corrected source-author publication addendum exact",obj("failurePublicationRecord").actual_failure_publication==="6ee19a45f7938fc77be97486263bbb1b639ee7c2"&&same(triple(obj("failurePublicationRecord").current_source),triple(fp(text("source")))));
  check("No prior suites or execution in current independent evidence",I.old_suite_runs===0&&I.native_calls===0&&I.provider_calls===0&&I.payload_reads===0&&I.ref_mutations===0);
  return {checks,counts,target_changed_keys:changedKeys,metadata_operations:110,property_order_operations:0,
    runner_operations:1,workflow_operations:4,reviewer:I.reviewer,author:I.author,passed:checks.every(c=>c.pass)};
}
