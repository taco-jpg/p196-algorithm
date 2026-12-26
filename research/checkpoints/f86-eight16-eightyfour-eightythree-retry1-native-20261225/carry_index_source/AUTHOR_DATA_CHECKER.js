function verifyCarryIndexRepair(files,H) {
 const checks=[];const ck=(check,v)=>{checks.push({check,passed:!!v});};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const delta=JSON.parse(files["SOURCE_DELTA.json"]),types=JSON.parse(files["PUBLIC_TYPES.json"]).types;
 const scope=JSON.parse(files["REPAIR_SCOPE.json"]),failure=JSON.parse(files["ORIGINAL_FAILURE_RECEIPT.json"]);
 ck("two source targets and four exact private groups",delta.modules.length===2&&delta.modules.every(m=>m.groups.length===2)&&delta.all_other_source_bytes_unchanged===true);
 for(let j=0;j<delta.modules.length;j++){
  const d=delta.modules[j],old=files["original/"+d.name+".lean.txt"],now=files["draft/"+d.name+".lean.txt"],audit=files["draft/"+d.name+".audit.lean.txt"],t=types[j];
  ck(d.name+" original full binding",eq(H.fingerprint(old),d.old));
  ck(d.name+" repaired full binding",eq(H.fingerprint(now),d.current));
  ck(d.name+" exact original audit",audit===files["original/"+d.name+".audit.lean.txt"]&&eq(H.fingerprint(audit),d.audit));
  let restored=now;for(const g of [...d.groups].reverse()){ck(d.name+" unique inverse "+g.id,restored.split(g.after).length===2);restored=restored.replace(g.after,g.before);ck(d.name+" insertion only "+g.id,g.after.replace(g.insertion,"")===g.before&&g.after.split(g.insertion).length===2);}
  ck(d.name+" all noninserted source bytes unchanged",restored===old);
  const oldStart=old.indexOf("theorem actual196_"),newStart=now.indexOf("theorem actual196_");
  ck(d.name+" complete public suffix exact",oldStart>=0&&newStart>=0&&old.slice(oldStart)===now.slice(newStart));
  const f=H.fingerprint(old.slice(oldStart));ck(d.name+" saved suffix SHA/Git/size",f.sha256===t.public_suffix.sha256&&f.git_blob_sha1===t.public_suffix.git_blob_sha1&&f.bytes===t.public_suffix.bytes);
  const headers=s=>[...s.matchAll(/^(?:private\s+)?(?:theorem|lemma)\s+[^\s(]+[\s\S]*?:=\s*by/gm)].map(m=>m[0]);
  ck(d.name+" every private/public theorem header exact",eq(headers(old),headers(now))&&headers(old).length===t.theorem_header_count);
  ck(d.name+" public declaration exact",old.slice(oldStart,old.indexOf(" := by",oldStart))===t.source_header);
  ck(d.name+" support definition exact",old.slice(0,old.indexOf("private theorem"))===now.slice(0,now.indexOf("private theorem")));
  ck(d.name+" import unchanged",eq([...old.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[...now.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1])));
  ck(d.name+" no prohibited proof syntax",!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(now)&&!/^\s*(?:axiom|unsafe)\b/m.test(now));
  ck(d.name+" new native attempts zero",d.current_native_attempts===0);
  ck(d.name+" retained seventeen fourteen five",t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5);
  const first="    change "+d.value+" % 10 + ("+d.value+" + carry B (N - 11)) % 10 =\n      "+d.constant+" + carry B (N - 11)\n";
  const second="    change ("+d.constant+" + carry B (N - 11) + 1) % 10 +\n      ("+d.constant+" + carry B (N - 11) + carry (nextColumns B N) (N - 11)) % 10 =\n      9 + 2 * carry B (N - 11) + carry (nextColumns B N) (N - 11)\n";
  ck(d.name+" exact first normalized index expression",d.groups[0].insertion===first);
  ck(d.name+" exact second normalized index expression",d.groups[1].insertion===second);
 }
 ck("Eight84 observed original errors only",delta.modules[0].status==="OBSERVED_ERROR_REPAIR"&&delta.modules[0].original_native_attempts===1&&eq(delta.modules[0].observed_lines,[373,380]));
 ck("Eight83 preventive static only",delta.modules[1].status==="STATIC_ONLY_PREVENTIVE_REPAIR"&&delta.modules[1].original_native_attempts===0&&delta.modules[1].observed_lines.length===0);
 ck("source-only no theorem admission",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.P196_status==="UNDECIDED"&&Object.values(scope.execution).every(v=>v===0));
 ck("one spent original log, no artifact request",failure.original.log_calls_spent===1&&failure.original.artifact_calls_spent===0&&failure.original.run===51951617398&&failure.original.job===160624571982);
 ck("actual original failed compile and no later stages",failure.status==="ACTUAL_FIRST_COMPILE_FAILED_NO_NEW_NATIVE_ACCEPTANCE"&&failure.new_objects===0&&failure.official_replays===0&&failure.imported_audits===0&&failure.eighty_three_stages===0);
 ck("whole actual error log exact",H.fingerprint(files["original/EightyFour.compile.log"]).sha256===failure.compiler_error_log.sha256);
 const closure=JSON.parse(files["EXACT_SOURCE_CLOSURE.json"]),accepted=JSON.parse(files["authority/ACCEPTED46_INPUTS.json"]);
 ck("exact unchanged original closure body",H.fingerprint(files["EXACT_SOURCE_CLOSURE.json"]).sha256==="d358123e4bb25c4f22c20251d0a026b2d0f2fdafc65edc4a48a8402502238cbf");
 ck("exact unchanged original accepted body",H.fingerprint(files["authority/ACCEPTED46_INPUTS.json"]).sha256==="5120287ae3dbd826814c66b1714ac8825f81d5a6876e34b439284e0a0362b859");
 ck("46 accepted records and 48 graph nodes",accepted.imports.length===46&&closure.accepted_inputs===46&&closure.nodes.length===48&&closure.project_edges.length===84&&closure.standard_edges.length===5);
 for(const rec of accepted.imports){ck("accepted graph imports "+rec.module,eq(closure.graph[rec.module],rec.imports));}
 ck("six-stage current scope retained",scope.scope.accepted_inputs===46&&scope.scope.selected_modules===2&&scope.scope.full_endpoints===2&&scope.scope.new_native_stages===6);
 ck("per-file resource limits retained",scope.limits.memory_bytes===8589934592&&scope.limits.cpu_seconds===1200&&scope.limits.wall_seconds===1200&&scope.limits.cpus===1&&scope.limits.stack_bytes===67108864);
 return {schema:1,status:checks.every(c=>c.passed)?"PASS_DATA_ONLY_UNCOMPILED":"FAIL_DATA",checks,check_count:checks.length,failed:checks.filter(c=>!c.passed)};
}
