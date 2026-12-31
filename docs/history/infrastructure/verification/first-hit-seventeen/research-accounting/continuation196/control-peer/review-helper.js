function inspectNative120Controls(input,H){
 const p=input.packet.obj,prior=input.prior_packet.obj,c=input.configuration.obj,a=input.activation.obj,basis=input.basis.obj,cache=input.blobs,rows=[];
 const check=(id,ok,evidence)=>rows.push({id,status:ok?"PASS":"FAIL",evidence});
 const canonical=v=>{if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;};
 const eq=(x,y)=>JSON.stringify(canonical(x))===JSON.stringify(canonical(y));
 const pinEq=(x,y)=>!!x&&!!y&&["blob","sha256","bytes"].every(k=>x[k]===y[k]);
 const external=n=>n==="Std"||n==="Lean"||n.startsWith("Init.");
 const cm=new Map(p.current_controls.map(x=>[x.role,x])),om=new Map(prior.current_controls.map(x=>[x.role,x])),bm=new Map(basis.map(x=>[x.module,x]));
 const expectedCounts={parents:182,targets:15,exports:44},prefix="research/checkpoints/2fda-native-symbolic/checkpoint162_hosted120",workflowPath=".github/workflows/2fda-checkpoint162-native.yml";
 for(const role of ["packet","prior_packet","configuration","activation","basis","ledger","original119_summary"]){const f=input[role];check("input/"+role,pinEq(H(f.raw),f.pin),{pin:f.pin});}
 check("packet/frozen",p.status==="PREPARED_NOT_ACTIVATED"&&eq(p.configuration,c)&&pinEq(p.configuration_pin,input.configuration.pin)&&eq(p.activation,a)&&pinEq(p.activation_pin,input.activation.pin),{configuration:input.configuration.pin,activation:input.activation.pin});
 check("authority",pinEq(c.provenance.accepted_basis,input.basis.pin)&&pinEq(c.provenance.accepted_ledger,input.ledger.pin)&&c.provenance.accepted_sources_never_recompiled===true,{basis:input.basis.pin,ledger:input.ledger.pin});
 check("counts",eq(c.counts,expectedCounts)&&eq(a.counts,expectedCounts)&&c.parents.length===182&&c.targets.length===15&&c.targets.reduce((n,t)=>n+t.endpoints.length,0)===44,expectedCounts);
 const expectedPolicy={lean:"4.19.0",threads:1,address_space_bytes:8589934592,cpu_seconds_per_stage:1200,wall_seconds_per_stage:1210,allowed_axioms:["propext","Classical.choice","Quot.sound"],provider_rebuilds:0,provider_replays:0,same_object_official_replay:true,full_imported_type_audit:true};
 check("policy/runtime",eq(c.policy,expectedPolicy)&&eq(c.policy,prior.configuration.policy)&&eq(c.runtime_artifact,prior.configuration.runtime_artifact),{policy:c.policy,runtime_artifact:c.runtime_artifact});
 check("operation/zero",eq(c.operation_boundary,{source_native_entries:0,provider_compiles:0,provider_replays:0,prior_variant_failures_retained:true})&&a.current_operation_native_entries_before_activation===0&&a.fence===null&&c.provenance.original073_excluded&&c.provenance.delegated_841e_excluded,{operation_boundary:c.operation_boundary,fence:a.fence});
 for(const x of p.current_controls)check("control/identity/"+x.role,pinEq(H(x.raw),x.pin),{pin:x.pin});
 for(const role of ["Driver","Dedup","RuntimeBootstrap"])check("control/unchanged/"+role,cm.get(role).raw===om.get(role).raw&&pinEq(cm.get(role).pin,om.get(role).pin),{current:cm.get(role).pin,prior:om.get(role).pin});
 const expectedPre=om.get("Preflight").raw.replace("original119","original120").replace("2fda-native119-same-eighth-survivors-low-seventh-and-fourth-nine","2fda-native120-terminal-seven-and-eighth-following").replace('{"parents":186,"targets":12,"exports":30}','{"parents":182,"targets":15,"exports":44}').replace('len(cfg["parents"])==186 and len(cfg["targets"])==12','len(cfg["parents"])==182 and len(cfg["targets"])==15').replace("p196.native119.control-preflight.v1","p196.native120.control-preflight.v1").replace('"accepted_provider_count":186','"accepted_provider_count":182').replace('"targets":12,"accepted_parents":186','"targets":15,"accepted_parents":182');
 const oldLines=om.get("Preflight").raw.split("\n"),newLines=cm.get("Preflight").raw.split("\n"),preDelta=oldLines.flatMap((s,i)=>s===newLines[i]?[]:[{line:i+1,prior:s,current:newLines[i]}]);
 check("control/preflight-delta",expectedPre===cm.get("Preflight").raw&&preDelta.length===6,{changed_lines:preDelta});
 check("control/exporter-delta",om.get("Exporter").raw.replaceAll("119","120")===cm.get("Exporter").raw,{prior:om.get("Exporter").pin,current:cm.get("Exporter").pin,change:"attempt labels only"});
 const w=cm.get("Workflow").raw,ow=om.get("Workflow").raw;
 const before=s=>s.slice(0,s.indexOf("      - name: Check ")),after=s=>s.slice(s.indexOf("      - name: Report all original target results"));
 check("control/workflow-template",before(ow).replaceAll("119","120")===before(w)&&after(ow).replaceAll("119","120")===after(w),{prior:om.get("Workflow").pin,current:cm.get("Workflow").pin,change:"attempt paths/concurrency labels and ordered target blocks only"});
 const starts=[...w.matchAll(/^      - name: /gm)].map(m=>m.index);
 const blocks=starts.map((start,i)=>w.slice(start,starts[i+1]||w.length)).filter(s=>s.startsWith("      - name: Check "));
 check("control/workflow-target-count",blocks.length===15,{count:blocks.length});
 c.targets.forEach((t,i)=>{
  const block=`      - name: Check ${t.key}\n        if: \${{ always() && steps.dedup.outputs.execute == 'true' && steps.materialize.outcome == 'success' }}\n        timeout-minutes: 63\n        env:\n          GH_TOKEN: \${{ github.token }}\n        run: python3 "$P196_PACKET/native162_driver.py" target ${t.key}`;
  check("workflow/target/"+i,blocks[i]?.trimEnd()===block,{key:t.key,one_ordered_call:true,guard:"dedup true and materialization success",timeout_minutes:63});
 });
 const driver=cm.get("Driver").raw;
 check("control/three-gates",driver.includes('stage(run,"strict-build"')&&driver.includes('stage(run,"official-replay",[checker,spec["module"]]')&&driver.includes('stage(run,"imported-audit"')&&driver.includes('if row["status"]!="passed":state["status"]="FAILED_STRICT";return')&&driver.includes('if row["status"]!="passed":state["status"]="FAILED_REPLAY";return')&&driver.includes('if row["status"]!="passed":state["status"]="FAILED_IMPORTED_AUDIT";return'),{driver:cm.get("Driver").pin,gates:["strict-build","official-replay","imported-audit"]});
 check("control/audit-same-object",driver.includes('exact(obj.read_bytes(),state["object"]);exact(dest.read_bytes(),state["object"])')&&driver.includes('assert cfg["literal_type_audit_allowlist"][spec["module"]]==spec["literal_type_audit"]')&&driver.includes('"-Dpp.deepTerms=true","-Dpp.maxSteps=1000000"')&&driver.includes('assert "⋯" not in audit_log and "…" not in audit_log')&&driver.includes('assert state["build_axioms"]==state["imported_axioms"]'),{same_object_replay:true,complete_imported_types:true,literal_allowlist_exact:true});
 const controlsName={Driver:"native162_driver.py",Preflight:"preflight.py",Exporter:"export_original.py",Dedup:"native162_dedup.py",RuntimeBootstrap:"runtime_bootstrap.py"};
 const wanted=new Map(p.current_controls.map(x=>[x.role==="Workflow"?workflowPath:prefix+"/"+controlsName[x.role],x.pin]));
 wanted.set(prefix+"/native162-inputs.json",input.configuration.pin);wanted.set(prefix+"/ACTIVATE.json",input.activation.pin);
 for(const t of c.targets)wanted.set(prefix+"/source/"+t.module.replaceAll(".","/")+".lean",t.source);
 check("files/inventory",p.files.length===23&&wanted.size===23&&new Set(p.files.map(f=>f.path)).size===23,{staged_files:p.files.length});
 for(const f of p.files)check("file/"+f.path,pinEq(f.pin,wanted.get(f.path))&&!f.path.startsWith("/")&&!f.path.split("/").includes(".."),{pin:f.pin});
 check("files/activation-map",eq(a.controls,p.files.filter(f=>f.path!==prefix+"/ACTIVATE.json"))&&eq(a.sources,c.targets.map(t=>t.source))&&pinEq(a.expected_prior_workflow,om.get("Workflow").pin),{controls:a.controls.length,expected_prior_workflow:a.expected_prior_workflow});
 check("files/sparse-coverage",w.includes("sparse-checkout-cone-mode: false")&&w.includes("/"+workflowPath)&&w.includes("/"+prefix+"/")&&p.files.every(f=>f.path===workflowPath||f.path.startsWith(prefix+"/"))&&new Set(a.controls.map(f=>f.path.split("/").at(-1))).size===a.controls.length,{patterns:["/"+workflowPath,"/"+prefix+"/"],all_preflight_paths_covered:true});
 const seen=new Set(),sourceIds=new Set(),parentByModule=new Map(c.parents.map(x=>[x.module,x]));
 for(const [i,r] of c.parents.entries()){
  const b=bm.get(r.module);
  check("parent/"+i,!!b&&pinEq(r.source,b.source)&&pinEq(r.object,b.object)&&eq(r.imports,b.imports)&&eq(r.locators,b.locators)&&!seen.has(r.module)&&r.imports.every(n=>seen.has(n)||external(n)),{module:r.module,source:r.source,object:r.object,imports:r.imports});
  seen.add(r.module);sourceIds.add(r.source.blob);
 }
 const usedParents=new Set(),allCurrent=new Map(c.targets.map(x=>[x.module,x]));
 function visit(name,visited){if(external(name)||visited.has(name))return;visited.add(name);const p=parentByModule.get(name),t=allCurrent.get(name);if(p){usedParents.add(name);p.imports.forEach(n=>visit(n,visited));}else if(t)t.imports.forEach(n=>visit(n,visited));else throw Error("Unknown project dependency "+name);}
 const pinsIn=(x,out=[])=>{if(x&&typeof x==="object"){if(typeof x.blob==="string")out.push(x);Object.values(x).forEach(v=>pinsIn(v,out));}return out;};
 const peerSeen=new Set();
 for(const [i,t] of c.targets.entries()){
  const src=cache[t.source.blob],aud=cache[t.literal_type_audit.blob],peer=cache[t.independent_source_peer.blob],claimRow=cache[c.provenance.public_exact_source_claim.blob].obj.targets[i];
  check("target/zero/"+i,t.native_status==="NEVER_STARTED"&&t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.expected_object===null&&!seen.has(t.module)&&!sourceIds.has(t.source.blob)&&!bm.has(t.module),{key:t.key,source:t.source,current_entries:t.current_source_invocations,status:t.native_status});
  check("target/import-order/"+i,t.imports.every(n=>seen.has(n)||external(n))&&eq([...src.raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports),{module:t.module,imports:t.imports});
  check("target/source-identity/"+i,pinEq(H(src.raw),t.source)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b/m.test(src.raw)&&!src.raw.includes("set_option warningAsError false"),{source:t.source});
  const names=[...src.raw.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>t.namespace+"."+m[1]),prints=[...src.raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:t.namespace+"."+m[1]);
  check("target/endpoint-order/"+i,eq(names,t.endpoints)&&eq(prints,names)&&eq(t.ordered_public_endpoints,names)&&eq(t.ordered_audit_endpoints,names),{endpoints:names});
  const peerPins=pinsIn(peer.obj),closed=/^CLOSED_PASS/.test(peer.obj.status);
  check("target/closed-peer/"+i,pinEq(H(peer.raw),t.independent_source_peer)&&closed&&peerPins.some(p=>pinEq(p,t.source))&&peerPins.some(p=>pinEq(p,t.literal_type_audit)),{source:t.source,peer:t.independent_source_peer,peer_status:peer.obj.status,audit:t.literal_type_audit});
  peerSeen.add(peer.pin.blob);
  check("target/literal-audit/"+i,pinEq(H(aud.raw),t.literal_type_audit)&&pinEq(c.literal_type_audit_allowlist[t.module],t.literal_type_audit)&&eq([...aud.raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[t.module])&&eq([...aud.raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints)&&!aud.raw.includes("set_option warningAsError false"),{module:t.module,audit:t.literal_type_audit,operative_field:"literal_type_audit"});
  check("target/claim-binding/"+i,claimRow.key===t.key&&claimRow.module===t.module&&pinEq(claimRow.source,t.source)&&eq(claimRow.imports,t.imports)&&eq(claimRow.ordered_endpoints,t.endpoints)&&pinEq(claimRow.literal_type_audit,t.literal_type_audit)&&pinEq(claimRow.independent_source_peer,t.independent_source_peer)&&claimRow.current_source_native_entries===0,{key:t.key,source:t.source,claim:c.provenance.public_exact_source_claim});
  visit(t.module,new Set());seen.add(t.module);sourceIds.add(t.source.blob);
 }
 check("closure/exact-union",usedParents.size===c.parents.length&&c.parents.every(p=>usedParents.has(p.module)),{parents:usedParents.size});
 check("targets/slice-and-allowlist",eq(c.slices,{original120:c.targets.map(t=>t.key)})&&Object.keys(c.literal_type_audit_allowlist).length===15&&eq(Object.keys(c.literal_type_audit_allowlist).sort(),c.targets.map(t=>t.module).sort()),{slices:c.slices,literal_audit_count:15});
 const previous=new Map(input.original119_summary.obj.targets.map(r=>[r.target.key,r])),blocked=c.targets.filter(t=>t.prior_zero_entry_evidence);
 check("history/blocked-count",blocked.length===3,{keys:blocked.map(t=>t.key)});
 for(const t of blocked){
  const e=t.prior_zero_entry_evidence,r=e.original_result,old=previous.get(t.key);
  check("history/blocked/"+t.key,eq(r,old)&&r.status==="BLOCKED_MISSING_ACCEPTED_PARENT"&&r.stages.length===0&&r.proof_invocations===0&&pinEq(r.target.source,t.source)&&pinEq(r.configuration,prior.configuration_pin),{source:t.source,status:r.status,stages:r.stages,proof_invocations:r.proof_invocations,original_configuration:r.configuration});
 }
 const repaired=c.targets[0],h=repaired.original119_history,old=previous.get(repaired.key);
 check("history/failed-parent-separate",h.source.blob==="da29c295f31acf52c6c8449b7c426e86160468dd"&&old.status==="FAILED_IMPORTED_AUDIT"&&old.proof_invocations===3&&old.stages.length===3&&old.stages[0].status==="passed"&&old.stages[1].status==="passed"&&old.stages[2].status==="failed"&&h.old_source_must_not_rerun===true&&pinEq(h.statement_equivalent_repair_source,repaired.source)&&!c.targets.some(t=>pinEq(t.source,h.source)),{old_source:h.source,old_result:h.result,old_status:old.status,old_stages:old.stages.map(s=>({name:s.name,status:s.status})),new_source:repaired.source,new_source_entries:0});
 const claim=cache[c.provenance.public_exact_source_claim.blob],receipt=cache[c.provenance.owned_comment_receipt.blob];
 check("claim/exact",pinEq(H(claim.raw),c.provenance.public_exact_source_claim)&&claim.obj.operation_id===a.operation_id&&pinEq(claim.obj.accepted_basis,input.basis.pin)&&pinEq(claim.obj.accepted_ledger,input.ledger.pin)&&claim.obj.current_operation_native_entries===0&&pinEq(a.coordination_claim.pin,claim.pin)&&pinEq(a.coordination_claim.owned_comment,c.provenance.owned_comment_receipt),{claim:claim.pin,operation_id:a.operation_id,owned_comment:c.provenance.owned_comment_receipt});
 check("claim/owned-comment",!!receipt&&pinEq(H(receipt.raw),c.provenance.owned_comment_receipt),{pin:c.provenance.owned_comment_receipt,readback_available:!!receipt});
 check("activation/prepared-only",p.status==="PREPARED_NOT_ACTIVATED"&&a.current_operation_native_entries_before_activation===0&&a.fence===null,{status:p.status,entries:0,fence:null,private_lease_inferred:false});
 return {schema:"p196.independent-native120-control-binding-results.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"FINDINGS",rows,counts:{checks:rows.length,passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,parents:182,targets:15,exports:44,source_peer_reports:peerSeen.size,files:p.files.length},operations:{native:0,source_proof_review_repeats:0,provider_execution:0,codec:0,activation:0,ref_updates:0},scope:"Current control delta, exact accepted119 descriptors, source/audit/peer identity linkage and original zero-entry custody only."};
}
