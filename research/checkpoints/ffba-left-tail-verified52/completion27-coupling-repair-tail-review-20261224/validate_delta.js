function validateCouplingRepair(files, originalIndependent, dependencySources, sha) {
  const checkResults = [];
  const check = (name, ok) => { checkResults.push({name, passed:!!ok}); if(!ok) throw new Error(name); };
  const get = path => { const f=files.find(x=>x.path===path); if(!f) throw new Error("missing "+path); return f.content; };
  const old = get("history_f3629129/source.lean");
  const current = get("RootEightPhaseFifteenNineteenHeadCoupling.lean");
  const diff = get("proof_only.diff");
  const repair = JSON.parse(get("repair.json"));
  const manifest = JSON.parse(get("manifest.json"));
  const registry = JSON.parse(get("axiom_registry.json"));
  const deps = JSON.parse(get("dependency_bindings.json"));
  const receipt = JSON.parse(get("history_f3629129/receipt.json"));
  const failure = JSON.parse(get("history_f3629129/failure_binding.json"));
  const log = get("history_f3629129/compile.log");
  const bytes = s => unescape(encodeURIComponent(s)).length;
  for(const f of files) check("file_digest:"+f.path,sha(f.content)===f.sha256 && bytes(f.content)===f.bytes);
  check("original_independent_frozen27_readback",old===originalIndependent.content && sha(old)===originalIndependent.sha256);
  check("original_source_pin",sha(old)==="f3629129f7503f0bfdf3ef0734f722d026c234705177f789f6fa7a7faeebfdbe");
  check("successor_source_pin",sha(current)==="6383d3985b97f986f374c7e2923ecedfb1a18aeb6b6c89c09ca8ffd66331107d");
  check("source_length",bytes(current)===10116 && bytes(old)===5736);
  check("repair_source_and_diff_pins",repair.old_source_sha256===sha(old)&&repair.new_source_sha256===sha(current)&&repair.diff_sha256===sha(diff));
  function applyUnified(source, patch) {
    const originalLines=source.split("\n"), patchLines=patch.split("\n"), out=[];
    let cursor=0, i=2, hunks=0;
    while(i<patchLines.length) {
      if(patchLines[i]==="" && i===patchLines.length-1) break;
      const m=/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(patchLines[i++]);
      if(!m) throw new Error("unexpected diff hunk");
      const start=Number(m[1])-1, oldN=m[2]===undefined?1:Number(m[2]), newN=m[4]===undefined?1:Number(m[4]);
      if(start<cursor) throw new Error("overlapping diff");
      out.push(...originalLines.slice(cursor,start)); cursor=start;
      let oldSeen=0,newSeen=0;
      while(i<patchLines.length && !patchLines[i].startsWith("@@ ")) {
        const line=patchLines[i];
        if(line==="" && i===patchLines.length-1) break;
        i++;
        if(line[0]===" " || line[0]==="-") {
          if(originalLines[cursor]!==line.slice(1)) throw new Error("diff context mismatch");
          cursor++;oldSeen++;
        }
        if(line[0]===" " || line[0]==="+"){out.push(line.slice(1));newSeen++;}
        else if(line[0]!=="-") throw new Error("unsupported diff marker");
      }
      if(oldSeen!==oldN || newSeen!==newN) throw new Error("diff line count mismatch");
      hunks++;
    }
    out.push(...originalLines.slice(cursor));
    return {text:out.join("\n"),hunks};
  }
  const applied=applyUnified(old,diff);
  check("exact_unified_diff_reconstructs_successor",applied.text===current && applied.hunks===2);
  const headers = s => Array.from(s.matchAll(/^(?:private )?theorem ([A-Za-z0-9_']+)[\s\S]*?:= by/gm),m=>({name:m[1],header:m[0]}));
  const beforeHeaders=headers(old), afterHeaders=headers(current);
  check("original_two_header_count",beforeHeaders.length===2);
  for(const h of beforeHeaders) check("unchanged_header:"+h.name,afterHeaders.some(x=>x.name===h.name&&x.header===h.header));
  const helpers=["coupling_bit_cases","source_low_head","source_ten_head","next_head_three","next_head_four","next_head_seven_rejected","next_head_eight","next_head_nine"];
  const added=afterHeaders.filter(x=>!beforeHeaders.some(y=>y.name===x.name)).map(x=>x.name);
  check("exact_eight_private_helpers",JSON.stringify(added)===JSON.stringify(helpers)&&helpers.every(n=>current.includes("private theorem "+n+" ")));
  check("unchanged_preamble_and_five_tuple_abbreviation",old.slice(0,old.indexOf("private theorem coupled_head_scalar"))===current.slice(0,current.indexOf("private theorem coupling_bit_cases")));
  const physicalMarker="/-- All four word maps and both displayed tail carries belong to the";
  check("entire_public_physical_suffix_identical",old.slice(old.indexOf(physicalMarker))===current.slice(current.indexOf(physicalMarker)));
  const linesMatching=(s,re)=>s.split("\n").filter(x=>re.test(x));
  check("imports_options_unchanged",JSON.stringify(linesMatching(old,/^(import|set_option) /))===JSON.stringify(linesMatching(current,/^(import|set_option) /)));
  check("heartbeat_4000000_retained",current.includes("set_option maxHeartbeats 4000000"));
  check("no_added_axiom_sorry_native_decide",!/^\s*(?:axiom|opaque)\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(current));
  check("original_receipt_integrity",sha(get("history_f3629129/receipt.json"))===failure.receipt_sha256&&receipt.source_sha256===sha(old)&&receipt.passed===false&&receipt.source_unchanged===true);
  check("original_compile_log_integrity",sha(log)===failure.compile_log_sha256&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1&&receipt.steps[0].log_sha256===sha(log));
  check("actual_heartbeat_diagnostics",log.includes(":32:33: error: (deterministic) timeout at \x60whnf\x60")&&log.includes(":35:2: error: (deterministic) timeout at")&&log.includes("maximum number of heartbeats (4000000)"));
  check("original_attempt_and_no_replay",failure.run_id===51725989712&&failure.job_id===159903643805&&failure.attempt===receipt.started_utc&&failure.replayed===false);
  const mod=manifest.modules[0], group=registry.PhaseFifteenNineteenHeadCoupling;
  check("manifest_exact_source_and_count",manifest.module_count===1&&manifest.endpoint_audit_count===1&&mod.source_sha256===sha(current)&&mod.source_utf8_bytes===bytes(current));
  check("registry_exact_endpoint",JSON.stringify(group.modules)===JSON.stringify([mod.module])&&JSON.stringify(group.endpoints)===JSON.stringify(mod.endpoints)&&group.endpoint_modules[mod.endpoints[0]]===mod.module);
  const imports=linesMatching(current,/^import /).map(x=>x.slice(7));
  check("manifest_and_dependency_imports",JSON.stringify(imports)===JSON.stringify(mod.imports)&&JSON.stringify(imports)===JSON.stringify(deps.accepted_direct_dependencies.map(x=>x.module)));
  for(const d of deps.accepted_direct_dependencies) {
    const s=dependencySources.find(x=>x.module===d.module);
    check("fresh_support_source_digest:"+d.module,!!s&&sha(s.content)===d.source_sha256);
  }
  return {
    schema:"p196-coupling-repair-data-validation/v1",
    status:"PASS",
    execution_context:"CLOUD_V8_TEXT_ONLY",
    checks:checkResults,
    check_count:checkResults.length,
    diff_hunks:applied.hunks,
    original_declaration_count:beforeHeaders.length,
    successor_declaration_count:afterHeaders.length,
    added_private_helpers:helpers,
    compiler_calls:0,checker_calls:0,numeric_queries:0,accepted_replays:0,
    full_intake_calls:0,artifact_downloads:0,object_byte_reads:0,
    native_processes_created_for_this_review:0
  };
}
