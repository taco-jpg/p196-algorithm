"use strict";
function verifyCopy337Independent(input,U) {
  const rows=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const git=r=>r.computed_git_blob||r.git_blob;
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&git(a)===git(b);
  function check(name,ok){rows.push({name,pass:!!ok});if(!ok)throw Error(name);}
  for(const k of ["reviewed_index","author_input","author_verifier","author_result","utility"])
    check("Whole immutable "+k,same(identity(input[k].body),input[k].record));
  const ix=JSON.parse(input.reviewed_index.body),src=JSON.parse(input.author_input.body);
  check("Sole selected author index",git(input.reviewed_index.record)==="1e0ad050bb31bace87fd5bff70faab0861aa1357");
  const files=Object.fromEntries(src.inverse.pairs.map(x=>[x.key,x]));
  for(const [k,f] of Object.entries(files))check("Complete selected "+k,same(identity(f.after),f.after_record));
  const code=files.controller.after,spec=JSON.parse(files.spec.after),act=JSON.parse(files.activation.after),wf=files.workflow.after;
  const original=JSON.parse(src.originals["d3c2a34a971ab1cdc035d730ba33d53cd55718ef"].body);
  for(const [sha,r] of Object.entries(src.originals))check("Exact retained original "+sha,same(identity(r.body),r.record)&&git(r.record)===sha);
  function method(name) {
    const p=code.indexOf("    def "+name+"(");
    if(p<0)throw Error(name+" absent");
    const rest=code.slice(p),end=rest.slice(1).search(/\n(?:    def |def |class )/);
    return end<0?rest:rest.slice(0,end+1);
  }
  const parent=method("parent337"),recover=method("recover"),leaf=method("copy_leaf"),
    selected=method("selected"),stream=method("stream"),member=method("member_bytes"),finish=method("finish");
  check("Current337 identity exact",spec.current_primary.id===17959133028&&spec.current_primary.bytes===1811338917&&spec.current_primary.sha256==="a8542df54e50f34a347df1ce5fdc521f57dd8fc1ce95245df301c44f372123ca");
  check("Archive endpoint fixed to current337",spec.current_primary.archive_endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17959133028/zip"&&parent.includes('self.api(original["archive_endpoint"], "current337_archive_endpoint", 0, True)'));
  check("No older acquisition call remains",!code.includes("def primary(")&&!code.includes("def walk(")&&!code.includes("session.walk(")&&parent.includes('original = self.spec["current_primary"]'));
  check("Original-primary and historical counters are zero",spec.request_policy.original_primary320_endpoint===0&&spec.request_policy.historical_archive_endpoints===0&&spec.request_policy.historical_metadata===0);
  check("Single attempts with no retry or range",spec.request_policy.current337_archive_endpoint===1&&spec.request_policy.current337_storage_transfer===1&&spec.request_policy.retries===0&&spec.request_policy.resume===0&&spec.request_policy.range_requests===0&&code.includes('self.counts[name] == 0'));
  check("Attempt count stored before API open",method("api").indexOf("self.counted(counter)")<method("api").indexOf("self.opener.open")&&parent.indexOf('self.counted("current337_storage_transfer")')<parent.indexOf('self.opener.open'));
  const transfer=parent.slice(parent.indexOf('request = urllib.request.Request(location'));
  check("Signed storage transfer has no authorization header",transfer.includes('"Accept-Encoding": "identity"')&&!transfer.includes("Authorization")&&!transfer.includes("self.token"));
  check("No redirect following or sensitive URL output",code.includes("class NoRedirect(")&&code.includes("return None")&&!/\bprint\([^\n]*(?:location|self\.token)/.test(code)&&parent.includes('"Storage transfer failed; no retry"'));
  check("Fresh clearance exact logical task and first intake",parent.includes('clearance["task"] == self.spec["task"]["name"]')&&parent.includes('clearance["prior_endpoint_requests"] == 0')&&parent.includes('17959133028')&&code.includes('RESERVED_FIRST_COPY337_INTAKE'));
  check("Actual fresh current job identity is observed",method("current_job").includes('"/attempts/1/jobs?per_page=100"')&&method("current_job").includes('data.get("total_count") == 1')&&method("current_job").includes('job.get("head_sha") == source'));
  check("Whole archive exact length SHA and Git are measured",parent.includes('int(length) == original["bytes"]')&&parent.includes('observed = self.stream(response, part, original)')&&stream.includes("h.update(chunk)")&&stream.includes("g.update(chunk)")&&stream.includes("same_pin(observed, expected)"));
  check("Exact complete current337 binding",same(spec.original337.binding,src.originals["d3c2a34a971ab1cdc035d730ba33d53cd55718ef"].record)&&recover.includes('len(matches) == 1')&&recover.includes('self.member_bytes(z, item, bp)'));
  check("Failure original source/run/job/error/counters exact",eq(original.actual,spec.original337.actual)&&eq(original.error,spec.original337.error)&&eq(original.request_counts,spec.original337.request_counts)&&original.status==="FAILED_COPY_NOT_ACCEPTANCE"&&recover.includes('data.get("actual") == parent["actual"]')&&recover.includes('data.get("request_counts") == parent["request_counts"]'));
  check("75 payload plus binding exact bijection",Object.keys(original.files).length===75&&spec.original337.regular_zip_files===76&&recover.includes('regular_names == {root + name for name in files} | {binding_item.filename}'));
  const small=Object.entries(original.files).filter(([p])=>p!=="archives/251.zip");
  check("All74 original bounded records and byte total",small.length===74&&small.every(([p,r])=>r.status==="EXACT_SMALL_FILE"&&r.sha256&&git(r))&&small.reduce((n,[p,r])=>n+r.bytes,0)===14454518);
  check("Original small bodies retained literally",recover.includes('self.raw_record("original337-files/" + relative, raw)')&&recover.includes('self.raw_record("original337-files/artifact-bindings.json", binding_raw)')&&recover.includes('small_count == parent["payload_files"] - 1'));
  check("Exactly one deliberately size-only original leaf",Object.values(original.files).filter(x=>!x.sha256).length===1&&original.files["archives/251.zip"].status==="RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION");
  check("Route15 full identity is demanded from genuine original bytes",recover.includes('leaf_identity = pin(history[-1]["archive_identity"])')&&recover.includes('"git_blob" in leaf_identity')&&recover.includes('same_pin(leaf_identity, parent["retained251"])'));
  check("All16 historical receipts join pinned bindings",recover.includes('len(nodes) == 16 and len(edges) == 15')&&recover.includes('pin(route["binding"]) == identity(binding_raw_old)')&&recover.includes('pin(retired[number]) == pin(route["archive_identity"])'));
  check("No historical archive traversal repeated",(recover.match(/self\.zip_inventory\(/g)||[]).length===2&&(recover.match(/self\.stream\(/g)||[]).length===1&&!recover.includes("self.api(")&&recover.includes('"historical_route_reexecuted": False'));
  check("Retained251 fully streamed with exact Git SHA size CRC",recover.includes('self.stream(src, part, leaf_identity, item.CRC)')&&stream.includes("crc is None or (z & 0xffffffff) == crc")&&stream.includes("same_pin(observed, expected)"));
  check("Recovered251 root and binding match actual route15",recover.includes('root == history[-1]["logical_root"] and binding == pin(history[-1]["binding"])'));
  check("Direct copy_leaf only once",(recover.match(/self\.copy_leaf\(/g)||[]).length===1&&recover.indexOf("self.copy_leaf(")<recover.indexOf("self.delete_owned("));
  check("Mandatory selected size and SHA retained",selected.includes('bound["bytes"] == expected["bytes"] and bound["sha256"] == expected["sha256"]'));
  check("Optional Git only when missing in legacy record",selected.includes('"git_blob" not in bound or "git_blob" not in expected')&&selected.includes('bound["git_blob"] == expected["git_blob"]'));
  check("Expected full Git is preserved for final bytes",selected.includes('merged = dict(bound)\n        merged.update(expected)')&&member.includes("same_pin(identity(raw), expected)")&&member.includes("crc & 0xffffffff == item.CRC"));
  const join=(a,b)=>{
    if(a.bytes!==b.bytes||a.sha256!==b.sha256)return null;
    if(a.git_blob!==undefined&&b.git_blob!==undefined&&a.git_blob!==b.git_blob)return null;
    return {...a,...b};
  };
  const base={bytes:4,sha256:"a"},full={...base,git_blob:"g"};
  check("Bounded legacy-schema model keeps full expected Git",eq(join(base,full),full)&&eq(join(full,base),full));
  check("Bounded legacy-schema model rejects conflicting identity",join(full,{...full,git_blob:"h"})===null&&join(base,{...base,sha256:"b"})===null&&join(base,{...base,bytes:5})===null);
  const col=src.originals["f70c88147036b3535f8593a3895de7a31bfd90e0"].body;
  check("Original collector really emits two-field FILES",col.includes('FILES[name] = {"bytes": full["bytes"], "sha256": full["sha256"]}'));
  check("ZIP and CRC/header/path bounds stay active",["self.central_bounds(handle)","item.orig_filename == name","Local/central ZIP header mismatch","Local/central ZIP name mismatch","ZIP member outside local region","Overlapping ZIP members","ZIP expansion exceeds bound"].every(x=>method("zip_inventory").includes(x))&&code.includes('all(p and p not in (".", "..") for p in parts)'));
  check("Current outer carrier never retired",method("delete_owned").includes('path.parent == self.out / "archives"')&&!code.includes("delete_owned(path, observed)")&&parent.includes('"original/original337.zip"'));
  check("Whole archive stat continuity preserved",recover.includes("Current337 carrier changed during recovery")&&finish.includes('self.archive_stats[rel]'));
  const peak=spec.current_primary.bytes+spec.original337.retained251.bytes;
  check("Two archives fit4GiB and1GiB reserve",peak===3608190813&&peak<4294967296&&spec.limits.maximum_live_archive_bytes===4294967296&&spec.limits.minimum_free_reserve_bytes===1073741824);
  check("Peak and current measured room checks precede writes",parent.indexOf("shutil.disk_usage(self.out).free")<parent.indexOf('self.api(original["archive_endpoint"]')&&method("room").includes('live + next_bytes <=')&&stream.indexOf('self.room(expected["bytes"])')<stream.indexOf('path.open("xb")'));
  check("Exact ten target files",Object.keys(spec.target.products).length===7&&leaf.includes('len(selected) == 10')&&spec.target.source.git_blob==="50864499c100ec0ca70d3ef40dcf54af139a8561");
  check("Historical report binds source toolchain and accepted key",leaf.includes('report.get("toolchain") == t["toolchain"]')&&leaf.includes('kernel.get("accepted_module_keys", {}).get(t["module"]) == t["accepted_key"]')&&leaf.includes('report.get("source_modules_sha256", {}).get(t["module"]) == t["source"]["sha256"]'));
  check("Genuine whole ledger membership required",leaf.includes('ledger = parse_json(content[t["historical_ledger"]["member"]])')&&leaf.includes('ledger.get(t["module"]) == t["accepted_key"]'));
  check("Key recomputed over original object and trace",leaf.includes('content[self.olean_member()] + content[trace]')&&leaf.includes('computed_key == t["accepted_key"]'));
  check("Current provenance separated from historical320",leaf.includes('"current_copy_execution": self.actual')&&leaf.includes('"original_primary": self.spec["historical_primary320"]')&&leaf.includes('"recovery": self.recovery')&&spec.historical_primary320.id===17951910982);
  check("No fresh native or mathematical credit",leaf.includes('"new_mathematical_credit": 0, "compile": 0, "replay": 0')&&leaf.includes('"new_ledger_entries": 0')&&eq(spec.operations,{compile:0,replay:0,proof_audit:0,refs:0,artifact_requests_during_preparation:0}));
  check("Complete failure custody always attempted",code.includes("except BaseException as problem:")&&code.includes("session.finish(error)")&&finish.includes('"partial_bytes_preserved": True')&&finish.includes('"status": self.status if error is None else "FAILED_COPY_NOT_ACCEPTANCE"'));
  check("Final bounded exporter runs after either outcome",wf.includes("Export exact final copy custody\n        if: always()")&&wf.includes("Preserve complete delivery or partial evidence\n        if: always()")&&files.exporter.after.includes("LIMIT = 524288")&&files.exporter.after.includes("CHUNK = 16384"));
  check("Full upload includes hidden original and partial files",wf.includes("include-hidden-files: true")&&wf.includes(spec.paths.output_directory+"/")&&wf.includes("compression-level: 0"));
  check("Finite work/hard/cleanup limits retained",spec.limits.work_wall_seconds===3500&&spec.limits.os_term_seconds===3590&&spec.limits.os_kill_after_seconds===10&&wf.includes("--kill-after=10s 3590s"));
  check("Inactive future authority explicit",act.active===false&&act.base_commit===null&&act.parent_clearance===null&&act.source_peer_git_blob===null&&["future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>act[k]===null)&&Object.values(spec.future).every(x=>x===null));
  check("Only exact activation two paths permitted",code.includes("changed == expected")&&code.includes('activation["active"] is True')&&wf.includes(spec.workflow.packet+"/activation.json"));
  check("Selected workflow source pins agree",["controller","spec","exporter"].every(k=>wf.includes(files[k].after_record.sha256))&&same(act.controller,files.controller.after_record)&&same(act.spec,files.spec.after_record)&&same(act.workflow,files.workflow.after_record));
  check("Author148 reproduced exactly once without unrelated suites",input.author_reproduction.byte_exact===true&&input.author_reproduction.executions===1&&input.author_reproduction.passed===148&&same(input.author_reproduction.checks,input.author_result.record));
  check("No actual leaf or success invented",Object.values(input.runtime_evidence_limit).every(v=>v===null)&&Object.values(input.operations).every(v=>v===0));
  return {schema:"p196-copy337-recovery-independent-checks-v1",status:"PASS_SOURCE_ONLY_NO_CORRECTION",passed:rows.length,failed:0,checks:rows,selected:ix.selected,original337:{artifact_id:17959133028,payload_files:75,regular_files:76,small_originals:74,retained251_bytes:1796851896},author148_reproduced_once:true,provider:0,native:0,refs:0,qualification:"Source and record checks only; actual route15/full leaf/body restoration and interoperability remain future observations."};
}
