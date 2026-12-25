// Static review only. Inputs are immutable UTF-8 source/control records and Git metadata; no native, payload, ref or original-validator API is used.

function reviewFinal2Delta(i, hashText) {
  const checks=[],functions=[],patchResults={};
  const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v!==null&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  const check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const hp=(body,pin)=>{const a=hashText(body);return a.bytes===pin.bytes&&a.sha256===pin.sha256&&a.git_blob_sha1===(pin.git_blob_sha1||pin.git_blob);};
  const single=(s,q)=>s.split(q).length-1;
  const d=i.delta,old=i.cfg.baseline_source_snapshot,now=i.cfg.source_snapshot;
  check("actual baseline and source snapshot identities",d.baseline_commit===i.cfg.baseline&&d.source_snapshot===now&&d.baseline_native_head==="b81ff1d5a876e41d61791ea428e6958c0d32392c");
  check("controller actual old and new three-part pins",hp(i.controller.before,d.controller.before)&&hp(i.controller.after,d.controller.after),{before:hashText(i.controller.before),after:hashText(i.controller.after)});
  check("sole controller literal and occurrence counts",d.controller.replacement_count===1&&d.controller.forward.before==='SOURCE_PACKET_COMMIT="'+old+'"'&&d.controller.forward.after==='SOURCE_PACKET_COMMIT="'+now+'"'&&single(i.controller.before,d.controller.forward.before)===1&&single(i.controller.after,d.controller.forward.after)===1);
  check("whole controller forward reconstruction",i.controller.before.replace(d.controller.forward.before,d.controller.forward.after)===i.controller.after);
  check("whole controller inverse reconstruction",eq(d.controller.inverse,{before:d.controller.forward.after,after:d.controller.forward.before})&&i.controller.after.replace(d.controller.inverse.before,d.controller.inverse.after)===i.controller.before);
  check("workflow whole-byte identity and pin",i.workflow.before===i.workflow.after&&hp(i.workflow.after,d.workflow)&&d.workflow.changed===false,{pin:hashText(i.workflow.after)});
  const esc=k=>String(k).replace(/~/g,"~0").replace(/\//g,"~1");
  function diff(a,z,path="") {
    if(eq(a,z))return[];
    if(a!==null&&z!==null&&typeof a==="object"&&typeof z==="object"&&Array.isArray(a)===Array.isArray(z)) {
      const out=[];
      for(const k of Object.keys(a)){const p=path+"/"+esc(k);if(!Object.prototype.hasOwnProperty.call(z,k))out.push({path:p,operation:"remove",before:a[k]});else out.push(...diff(a[k],z[k],p));}
      for(const k of Object.keys(z))if(!Object.prototype.hasOwnProperty.call(a,k))out.push({path:path+"/"+esc(k),operation:"add",after:z[k]});
      return out;
    }
    return[{path,operation:"replace",before:a,after:z}];
  }
  function patch(obj,p,reverse=false) {
    const parts=p.path.split("/").slice(1).map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));
    let q=obj;for(const k of parts.slice(0,-1))q=q[k];
    const k=parts[parts.length-1],op=reverse?{add:"remove",remove:"add",replace:"replace"}[p.operation]:p.operation;
    const before=reverse?p.after:p.before,after=reverse?p.before:p.after;
    if(op==="add"){if(Object.prototype.hasOwnProperty.call(q,k))throw Error("add exists "+p.path);q[k]=after;}
    else {if(!Object.prototype.hasOwnProperty.call(q,k)||!eq(q[k],before))throw Error("before mismatch "+p.path);if(op==="remove")delete q[k];else q[k]=after;}
  }
  function orderLike(value,template) {
    if(Array.isArray(template))return template.map((v,k)=>orderLike(value[k],v));
    if(template!==null&&typeof template==="object"){const out={};for(const k of Object.keys(template))out[k]=orderLike(value[k],template[k]);return out;}
    return value;
  }
  for(const [kind,count] of [["scope",53],["manifest",42]]) {
    const section=d[kind],raw=i[kind],a=JSON.parse(raw.before),z=JSON.parse(raw.after),actual=diff(a,z);
    check(kind+" complete text endpoints and exact pins",section.before_text===raw.before&&section.after_text===raw.after&&hp(raw.before,section.before)&&hp(raw.after,section.after));
    check(kind+" independently derived field delta",actual.length===count&&section.field_changes.length===count&&eq(actual,section.field_changes),{count,paths:actual.map(p=>p.path)});
    const forward=JSON.parse(raw.before),inverse=JSON.parse(raw.after);
    for(const p of section.field_changes){let pass=true,error=null;try{patch(forward,p);}catch(e){pass=false;error=String(e);}check(kind+" forward field "+p.path,pass,{operation:p.operation,...error?{error}:{}});}
    let inversePass=true,error=null;try{for(const p of section.field_changes.slice().reverse())patch(inverse,p,true);}catch(e){inversePass=false;error=String(e);}
    check(kind+" complete forward and inverse semantic reconstruction",eq(forward,z)&&inversePass&&eq(inverse,a),error?{error}:{});
    const ftext=JSON.stringify(orderLike(forward,z),null,2)+"\n",itext=JSON.stringify(orderLike(inverse,a),null,2)+"\n";
    check(kind+" whole-byte reconstruction with recorded JSON member ordering",ftext===raw.after&&itext===raw.before);
    patchResults[kind]={field_count:actual.length,independently_derived:actual,forward_pin:hashText(ftext),inverse_pin:hashText(itext),serialization:"Original complete JSON snapshots supply member ordering; every field mutation is applied and inverted independently."};
  }
  function topBlocks(text) {
    const markers=[...text.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];
    return markers.map((x,n)=>({name:x[1],text:text.slice(x.index,n+1<markers.length?markers[n+1].index:text.length)}));
  }
  const ob=topBlocks(i.controller.before),nb=topBlocks(i.controller.after);
  check("32 complete top-level spans retained",ob.length===32&&nb.length===32&&eq(ob.map(x=>x.name),nb.map(x=>x.name))&&eq(nb.map(x=>x.name),d.unchanged_top_level_blocks.map(x=>x.name)));
  for(let n=0;n<nb.length;n++){const a=ob[n],z=nb[n],pin=hashText(z.text);check("unchanged top-level span "+z.name,a.text===z.text&&hp(z.text,d.unchanged_top_level_blocks[n]),{pin});functions.push({kind:"top_level",name:z.name,...pin});}
  function methods(text) {const ms=[...text.matchAll(/^    def ([A-Za-z_]\w*)[^\n]*/gm)];return ms.map((x,n)=>({name:x[1],text:text.slice(x.index,n+1<ms.length?ms[n+1].index:text.length)}));}
  const om=methods(ob.find(x=>x.name==="NativeGate").text),nm=methods(nb.find(x=>x.name==="NativeGate").text);
  check("seven complete NativeGate methods retained",om.length===7&&nm.length===7&&eq(nm.map(x=>x.name),d.unchanged_native_methods.map(x=>x.name)));
  for(let n=0;n<nm.length;n++){const a=om[n],z=nm[n],pin=hashText(z.text);check("unchanged NativeGate."+z.name,a.text===z.text&&hp(z.text,d.unchanged_native_methods[n]),{pin});functions.push({kind:"native_method",name:z.name,...pin});}
  return {checks,functions,patchResults,topBlocks:nb,nativeMethods:nm};
}

function reviewFinal2Bindings(i, prior, hashText) {
  const checks=[],bindings=[],types=[];
  const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v!==null&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  const check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const hp=(body,pin)=>{const a=hashText(body);return a.bytes===pin.bytes&&a.sha256===pin.sha256&&a.git_blob_sha1===(pin.git_blob_sha1||pin.git_blob);};
  const d=i.delta,b=JSON.parse(i.scope.before),s=JSON.parse(i.scope.after),bm=JSON.parse(i.manifest.before),m=JSON.parse(i.manifest.after),now=i.cfg.source_snapshot;
  const top=Object.fromEntries(prior.topBlocks.map(x=>[x.name,x.text])),native=Object.fromEntries(prior.nativeMethods.map(x=>[x.name,x.text]));
  check("strict fixed source cohort counts",s.new_module_count===2&&s.new_endpoint_count===2&&s.new_native_stage_count===6&&s.old_module_count===7&&s.targets.length===2&&s.targets.every(t=>t.endpoints.length===1)&&s.selected_old_modules.length===7);
  check("all original old-input module identities and control commitments unchanged",eq(s.selected_old_modules,b.selected_old_modules)&&["alignment_intake_sha256","additional_intakes_sha256","original_two_intake_sha256","full_closure_sha256","final2_original_byte_intake","local_original_archive_blob_copies_complete","existing_four_archive_blob_copies_complete"].every(k=>eq(s[k],b[k])));
  check("exact zero-old-native and no fabricated trace ledger scope",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","original_dependency_native_calls"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false);
  check("UNFROZEN root base acceptance and object bindings",s.status==="UNFROZEN"&&s.activation_base===null&&s.root_control_review===null&&s.native_acceptance===null&&s.produced_objects===null);
  check("unchanged armed preflight blocks this inactive packet",top.load_scope.includes('scope["status"]=="FROZEN"')&&top.load_scope.includes('is_hex(scope["activation_base"],40)')&&top.load_scope.includes('isinstance(scope["root_control_review"],dict)'));
  check("exact activation branch and two-path guard retained",s.activation_branch===b.activation_branch&&top.preflight.includes('assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}')&&top.preflight.includes('git("diff","--exit-code",base,"--","lean","tools")'));
  check("actual manifest target and source snapshot equality",eq(m.targets,s.targets)&&i.snapshot.manifest===i.manifest.after&&s.source_commit===now&&s.source_snapshot_commit===now);
  const snapshotScope=JSON.parse(i.snapshot.scope);
  check("source snapshot is an actual prebinding source manifest snapshot",snapshotScope.source_commit===null&&snapshotScope.source_snapshot_commit===null&&snapshotScope.targets[0].review===null&&eq(snapshotScope.targets.map((t,n)=>n===0?{...t,review:s.targets[0].review}:t),s.targets),{note:"The actual source snapshot contains the complete target source/review/manifest files. Its earlier scope has null source identities and target0 review; the unchanged parser consumes the current scope and snapshot manifest, not the earlier scope."});
  check("entire Small45 target unchanged",eq(s.targets[1],b.targets[1])&&eq(m.targets[1],bm.targets[1]));
  check("original public type and both audit pins unchanged",s.targets.every((t,n)=>t.public_source_type===b.targets[n].public_source_type&&["audit_bytes","audit_sha256","audit_git_blob"].every(k=>t[k]===b.targets[n][k])));
  check("previous symbolic source publication retained verbatim",eq(s.previous_symbolic_source_snapshot_publication,b.source_snapshot_publication));
  check("previous symbolic source repair retained verbatim",eq(s.previous_symbolic_source_repair,b.source_repair)&&eq(m.previous_symbolic_repair_provenance,bm.repair_provenance));
  check("new genuine source review selects an existing parser",s.targets[0].review.format==="expanded-reviewed-commit"&&top.preflight.includes('assert review["schema"]=="p196-independent-source-api-review-v1"')&&top.preflight.includes('assert review["full_public_type"].strip()==public_type'));
  for(let n=0;n<s.targets.length;n++) {
    const t=s.targets[n],raw=i.targets[n],r=JSON.parse(raw.review.content);
    for(const role of ["source","audit"]) {
      const p={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
      check("target "+n+" "+role+" complete copied bytes and Git response",hp(raw[role].content,p)&&raw[role].sha===p.git_blob,{pin:hashText(raw[role].content)});
      const x=r[role],origin=t[role+"_origin_path"],path=x.path?.startsWith("sources/")?r.packet+"/"+x.path:x.path;
      check("target "+n+" "+role+" genuine source review fields",x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob_sha1===p.git_blob&&path===origin&&(!x.commit||x.commit===t[role+"_origin_commit"]));
      const entry=i.directories.sources.find(x=>x.path===t[role+"_path"]);
      check("target "+n+" "+role+" actual immutable source-snapshot tree pin",entry?.sha===p.git_blob&&entry?.size===p.bytes);
      bindings.push({target:n,role,origin_commit:t[role+"_origin_commit"],origin_path:origin,snapshot_commit:now,local_path:t[role+"_path"],...hashText(raw[role].content)});
    }
    check("target "+n+" review copied pin and immutable source-snapshot placement",hp(raw.review.content,t.review)&&raw.review.sha===t.review.git_blob&&i.directories.reviews.some(e=>e.path===i.cfg.prefix+"/"+t.review.local_file&&e.sha===t.review.git_blob&&e.size===t.review.bytes));
    check("target "+n+" existing source review parser contract",r.schema==="p196-independent-source-api-review-v1"&&r.module===t.module&&r.reviewed_commit===t.source_origin_commit&&r.checks_failed===0&&eq(r.blockers,[])&&eq(r.endpoints,t.endpoints)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.status===t.review.status);
    const imports=raw.source.content.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7));
    const qs=[...raw.source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),qa=[...raw.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    check("target "+n+" exact imports and source/audit axiom queries",eq(imports,t.source_imports)&&eq(imports.filter(x=>x!=="Std"),t.imports)&&eq(qs,t.source_axiom_commands)&&eq(qa,t.endpoints)&&[...raw.audit.content.matchAll(/^example\b/gm)].length===1);
    const name=t.endpoints[0].split(".").pop(),marker="theorem "+name+"\n",p=raw.source.content.indexOf(marker)+marker.length;
    const sourceType=raw.source.content.slice(p,raw.source.content.indexOf(" := by",p)).trim(),q=raw.audit.content.indexOf("example\n")+8,auditType=raw.audit.content.slice(q,raw.audit.content.indexOf(" :=",q)).trim();
    check("target "+n+" complete public type equals actual expanded audit and genuine report",sourceType===auditType&&sourceType===r.full_public_type.trim()&&sourceType===t.public_source_type.slice(t.public_source_type.indexOf("\n")+1).trim(),{type_pin:hashText(sourceType)});
    types.push({module:t.module,endpoint:t.endpoints[0],full_public_type:sourceType,full_expanded_type:auditType,byte_for_byte_equal:true,...hashText(sourceType)});
  }
  for(const role of ["source","audit","review"])check("new target0 "+role+" copy equals independently read immutable origin",i.targets[0][role].content===i.newOrigins[role].content&&i.targets[0][role].sha===i.newOrigins[role].sha);
  const graph=i.closure;
  check("unchanged full dependency closure pin and exact order",hashText(JSON.stringify(graph,null,2)+"\n").sha256===s.full_closure_sha256&&eq(graph.old_modules,s.selected_old_modules)&&eq(graph.new_modules,s.targets.map(t=>t.module))&&eq(graph.project_order,[...s.selected_old_modules,...s.targets.map(t=>t.module)])&&eq(graph.new_endpoints,s.targets.flatMap(t=>t.endpoints))&&graph.old_native_calls===0);
  const seen=new Set(["Std"]);let closed=true;for(const module of graph.project_order){if(!graph.edges[module]||!graph.edges[module].every(m=>seen.has(m)))closed=false;seen.add(module);}
  check("full project graph closes without pending or undeclared dependency",closed&&eq(Object.keys(graph.edges).sort(),graph.project_order.slice().sort())&&s.targets.every(t=>eq(graph.edges[t.module],t.source_imports)));
  check("strict receipt cardinalities remain two two six and fourteen old files",native.execute.includes('len(self.receipts)==6 and len(self.accepted)==2')&&native.execute.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6')&&native.execute.includes('"old_source_object_files_unchanged":14'));
  check("genuine null standalone trace and key semantics remain",native.execute.includes('"trace":None,"canonical_replay_key":None')&&native.execute.includes('"old_module_builds":0,"old_module_replays":0,"old_mathematical_credit":0'));
  return {checks,bindings,types};
}

function reviewFinal2Preservation(i, prior, hashText) {
  const checks=[];
  const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v!==null&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  const check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const hp=(body,pin)=>{const a=hashText(body);return a.bytes===pin.bytes&&a.sha256===pin.sha256&&a.git_blob_sha1===(pin.git_blob_sha1||pin.git_blob);};
  const d=i.delta,s=JSON.parse(i.scope.after),old=i.cfg.baseline_source_snapshot;
  const beforeMap=new Map(i.directories.before.map(x=>[x.path,x])),afterMap=new Map(i.directories.after.map(x=>[x.path,x]));
  check("58 old-input and evidence identities are explicitly listed",d.unchanged_accepted_inputs_and_evidence.length===58);
  for(const e of d.unchanged_accepted_inputs_and_evidence){
    const a=beforeMap.get(e.path),z=afterMap.get(e.path);
    check("unchanged input/evidence "+e.path.slice(i.cfg.prefix.length+1),!!a&&!!z&&a.sha===z.sha&&a.sha===e.before_git_blob&&z.sha===e.after_git_blob&&a.type===z.type&&z.type===e.type&&a.size===e.bytes&&z.size===e.bytes,{type:e.type,git_blob:e.after_git_blob,bytes:e.bytes});
  }
  check("original evidence subtree retained without payload revalidation",beforeMap.get(i.cfg.prefix+"/evidence")?.sha==="b5993c14f88932a8d5c091ea3d7054be3b306ea5"&&afterMap.get(i.cfg.prefix+"/evidence")?.sha==="b5993c14f88932a8d5c091ea3d7054be3b306ea5");
  const archives=i.readiness.original_archive_blobs;
  check("five original archive placements use unchanged real Git objects",archives.length===5&&archives.every(x=>beforeMap.get(x.path)?.sha===x.git_blob_sha1&&afterMap.get(x.path)?.sha===x.git_blob_sha1&&afterMap.get(x.path)?.size===x.bytes));
  const expectedChanges={
    "CHECKPOINT.md":"modified","READINESS.json":"modified","SOURCE_MANIFEST.json":"modified","prepare_final2_physical_gate.py":"modified","scope.json":"modified","reviews/FourEightPhysical.COMBINED_REVIEW.json":"modified","sources/OuterElevenNineSixthColumnFourEightPhysical.lean.txt":"modified",
    "HEAD_EQUALITY_CONTROL_DELTA.json":"added","HEAD_EQUALITY_PREPARATION_MANIFEST.json":"added","HEAD_EQUALITY_PUBLICATION_READBACK.json":"added","HEAD_EQUALITY_STATIC_CHECKS.json":"added","verify_head_equality_continuation.js":"added"
  };
  check("actual baseline ancestry and exact 12 changed paths",i.compare.status==="ahead"&&i.compare.behind_by===0&&i.compare.base_commit.sha===i.cfg.baseline&&i.compare.merge_base_commit.sha===i.cfg.baseline&&i.compare.files.length===12&&i.compare.files.every(f=>f.filename.startsWith(i.cfg.prefix+"/")&&expectedChanges[f.filename.slice(i.cfg.prefix.length+1)]===f.status));
  check("no workflow source-main tools provider archives or original evidence changed",i.compare.files.every(f=>!f.filename.startsWith(".github/")&&!f.filename.startsWith("lean/")&&!f.filename.startsWith("tools/")&&!f.filename.includes("/evidence/")&&!/\.(zip|tar\.gz)$/.test(f.filename)));
  const h=JSON.parse(i.historicalPeer.content),hr=d.historical_control_reviews;
  check("genuine historical peer review pin and inherited controller match",hp(i.historicalPeer.content,hr.independent_control_review)&&h.schema==="p196-independent-native-control-review-v1"&&h.status==="PASS"&&h.checks_failed===0&&hp(i.controller.before,h.controller)&&h.source_snapshot===old);
  check("genuine historical root review retained unchanged and attributed",hp(i.historicalRoot.content,hr.root_review)&&hr.status==="HISTORICAL_PRIOR_SYMBOLIC_RETRY_ONLY"&&hr.current_independent_control_review===null&&hr.current_root_control_review===null);
  check("current failure binding retains only actual failed attempt",eq(s.source_repair.original_failure,d.actual_original_failure)&&eq(i.readiness.original_failure,d.actual_original_failure)&&d.actual_original_failure.commit===i.cfg.baseline&&d.actual_original_failure.run_id===51798529495&&d.actual_original_failure.job_id===160136069425&&d.actual_original_failure.status==="FAILED"&&eq(d.actual_original_failure.accepted_new_targets,[])&&Object.values(d.actual_original_failure.target_objects).every(x=>x===null)&&d.actual_original_failure.second_target_status==="UNATTEMPTED");
  check("current readiness remains native-pending and unactivated",i.readiness.status==="UNFROZEN_SOURCE_API_PASS_CURRENT_CONTROL_REVIEW_PENDING"&&i.readiness.activation_base===null&&i.readiness.root_control_review===null&&i.readiness.current_independent_control_review===null&&i.readiness.new_native_acceptance===null&&i.readiness.new_objects===null&&i.readiness.new_run===null&&i.readiness.new_job===null&&i.readiness.native_repair_verification==="PENDING");
  check("author preparation does not fabricate review or execution",i.preparation.root_control_review===null&&i.preparation.independent_control_review===null&&i.preparation.activation_base===null&&i.preparation.new_native_result===null&&d.current_control_review===null&&d.current_root_control_review===null&&Object.values(d.execution).every(x=>x===0));
  const top=Object.fromEntries(prior.topBlocks.map(x=>[x.name,x.text])),native=Object.fromEntries(prior.nativeMethods.map(x=>[x.name,x.text]));
  const preamble=i.controller.after.slice(0,i.controller.after.indexOf("def sha"));
  check("unchanged 1CPU 8GiB 1200-second aggregate limits",preamble.includes("CAP=8*1024**3")&&preamble.includes("BUDGET=1200")&&i.workflow.after.includes('LEAN_NUM_THREADS: "1"')&&i.workflow.after.includes('ulimit -v 8388608')&&i.workflow.after.includes('timeout --signal=TERM --kill-after=10s 1200')&&top.native_limits.includes("len(os.sched_getaffinity(0))==1"));
  check("unchanged strict compile same-object replay and full-type audit commands",preamble.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&native.stage.includes('command=[self.lean,*FLAGS,"-o"')&&native.stage.includes('command=[self.checker,"-v",module]')&&native.stage.includes('command=[self.lean,*FLAGS,"ImportedAudit"')&&native.stage.includes('same-object replay/audit changed an object'));
  return {checks,archives,evidence_tree:afterMap.get(i.cfg.prefix+"/evidence")?.sha,changed_files:i.compare.files.map(f=>({path:f.filename,status:f.status,git_blob_sha1:f.sha}))};
}

function reviewFinal2DirectEquality(inputs, hashText) {
  const delta=reviewFinal2Delta(inputs,hashText);
  const bindings=reviewFinal2Bindings(inputs,delta,hashText);
  const preservation=reviewFinal2Preservation(inputs,delta,hashText);
  const checks=[...delta.checks,...bindings.checks,...preservation.checks];
  return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,delta,bindings,preservation};
}
