function verifyCopy337RecoverySource(input,U) {
  "use strict";
  const checks=[];
  function check(name,condition){checks.push({name,pass:!!condition});if(!condition)throw Error(name);}
  function canonical(v){if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";if(v&&typeof v==="object")return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
  const equal=(a,b)=>canonical(a)===canonical(b), identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const git=r=>r.computed_git_blob||r.git_blob, pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:git(r)});
  const rows=Object.fromEntries(input.inverse.pairs.map(r=>[r.key,r]));
  const after=k=>rows[k].after,before=k=>rows[k].before;
  check("input schema",input.schema==="p196-copy337-recovery-source-input-v1");
  check("five complete pairs",input.inverse.pairs.length===5);
  check("source-only zero operations",Object.values(input.observed_runtime_operations).every(v=>v===0));
  check("utility exact",equal(identity(input.utility.body),input.utility.record)&&git(input.utility.record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  let total=0;
  const expectedBefore={controller:"9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a",spec:"eb2e8831a9ed8cdb8f0c3f05f1f6c59bbaf5c501",exporter:"35a42e6feb4783fe16ff245365669bf7c540da2b",workflow:"4441ca7d7ebba8ded2c24e724d675dab5a22f7d4",activation:"304721dab8f8e549376da3c469a0aa356c704008"};
  const expectedAfter={controller:"0161caf574169f9152ffe1f843e1b062ff2dcc78",spec:"70516720eaf315c5192240b6e485ca2c61361d39",exporter:"fb7313ebcc6e9ca2ee74054993ae38d811eb9dff",workflow:"13cf7dcefe22429818a10dc2faa7a76a4b1f8def",activation:"ada60b4231ea71a57fb4999b5a124aebb17dfa7a"};
  for(const r of input.inverse.pairs){
    check(r.key+" complete before identity",equal(identity(r.before),r.before_record)&&git(r.before_record)===expectedBefore[r.key]);
    check(r.key+" complete selected identity",equal(identity(r.after),r.after_record)&&git(r.after_record)===expectedAfter[r.key]);
    let t=r.before;
    for(const s of r.stages){check(r.key+" forward span "+total,t.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before);t=t.slice(0,s.offset_utf16)+s.after+t.slice(s.offset_utf16+s.before.length);total++;}
    check(r.key+" full forward",t===r.after);
    for(const s of [...r.stages].reverse()){if(t.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error(r.key+" inverse span");t=t.slice(0,s.offset_utf16)+s.before+t.slice(s.offset_utf16+s.after.length);}
    check(r.key+" full inverse",t===r.before);
  }
  check("39 positioned stages",total===39&&input.inverse.counts.stages===39);
  for(const [g,r] of Object.entries(input.originals))check("actual saved original "+g,equal(identity(r.body),r.record)&&git(r.record)===g);
  const oldSpec=JSON.parse(before("spec")),spec=JSON.parse(after("spec")),activation=JSON.parse(after("activation")),code=after("controller"),wf=after("workflow");
  const parent=JSON.parse(input.originals["d3c2a34a971ab1cdc035d730ba33d53cd55718ef"].body);
  const collector=input.originals["f70c88147036b3535f8593a3895de7a31bfd90e0"].body;
  check("actual producer two-field FILES evidence",collector.includes('FILES[name] = {"bytes": full["bytes"], "sha256": full["sha256"]}'));
  check("actual337 exact failure",parent.status==="FAILED_COPY_NOT_ACCEPTANCE"&&parent.error.type==="Rejected"&&parent.error.message==="Selected relative member differs from authenticated binding");
  check("saved actual337 execution",equal(parent.actual,spec.original337.actual)&&parent.actual.source_commit==="543e77a8e942e5a3ffee579ddcb77c4b68086431"&&parent.actual.base_commit==="a3cb5184dc531f0cd1bc0483eae8bad4e5f3ef26"&&parent.actual.run_id===52067612236&&parent.actual.job_id===160994777304&&parent.actual.attempt===1);
  check("original request counts retained",equal(parent.request_counts,spec.original337.request_counts)&&parent.request_counts.current_primary_archive_endpoint===1&&parent.request_counts.historical_archive_endpoints===0);
  check("all75 payloads",Object.keys(parent.files).length===75&&spec.original337.payload_files===75&&spec.original337.regular_zip_files===76);
  const weak=Object.entries(parent.files).filter(([k,v])=>!v.sha256);
  check("sole original size-only member",weak.length===1&&weak[0][0]==="archives/251.zip"&&weak[0][1].bytes===1796851896&&weak[0][1].status==="RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION");
  check("all74 bounded originals",Object.entries(parent.files).filter(([k])=>k!=="archives/251.zip").every(([k,v])=>v.status==="EXACT_SMALL_FILE"&&typeof v.sha256==="string"&&typeof git(v)==="string")&&spec.original337.original_small_files===74);
  check("bounded originals byte count",Object.entries(parent.files).filter(([k])=>k!=="archives/251.zip").reduce((n,[k,v])=>n+v.bytes,0)===14454518&&spec.original337.original_small_file_bytes===14454518);
  check("historical15 retirements",parent.retired_authenticated_archives.length===15&&spec.original337.retired_archives===15);
  check("target whole source/report/ledger/products literal",equal(spec.target,oldSpec.target));
  check("expanded247/239 literal",equal(spec.expanded_leaf,oldSpec.expanded_leaf));
  check("historical16/15 nodes and edges literal",equal(spec.historical_route.nodes,oldSpec.route.nodes)&&equal(spec.historical_route.edges,oldSpec.route.edges)&&spec.historical_route.nodes.length===16&&spec.historical_route.edges.length===15);
  check("original320 metadata historical only",equal(spec.historical_primary320,oldSpec.current_primary)&&spec.historical_primary320.id===17951910982);
  check("sole current337 artifact",spec.current_primary.id===17959133028&&spec.current_primary.bytes===1811338917&&spec.current_primary.sha256==="a8542df54e50f34a347df1ce5fdc521f57dd8fc1ce95245df301c44f372123ca");
  check("sole current337 endpoint",spec.current_primary.archive_endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17959133028/zip");
  check("leaf251 static two-field identity",equal(spec.original337.retained251,{bytes:1796851896,sha256:"1516763ccb6a735ec27f83df431eb05d6fa88487bc603104e80f5d07f3caf3f1"}));
  check("whole final binding actual",equal(pin(spec.original337.binding),pin(input.originals["d3c2a34a971ab1cdc035d730ba33d53cd55718ef"].record)));
  check("bounded peak",spec.current_primary.bytes+spec.original337.retained251.bytes===3608190813&&spec.limits.maximum_live_archive_bytes===4294967296);
  check("all other finite limits literal",Object.entries(oldSpec.limits).filter(([k])=>k!=="maximum_live_archive_bytes").every(([k,v])=>spec.limits[k]===v));
  check("zero native operations",equal(spec.operations,oldSpec.operations)&&Object.values(spec.operations).every(x=>x===0));
  check("new request limits and no old endpoint",spec.request_policy.current337_archive_endpoint===1&&spec.request_policy.current337_storage_transfer===1&&spec.request_policy.original_primary320_endpoint===0&&spec.request_policy.historical_archive_endpoints===0&&spec.request_policy.retries===0);
  check("future metadata all NULL",Object.values(spec.future).every(x=>x===null));
  function method(text,name){
    const lines=text.split("\n"),i=lines.findIndex(l=>l.startsWith("    def "+name+"("));if(i<0)return null;let j=i+1;
    while(j<lines.length&&!(lines[j].trim()&&!lines[j].startsWith("        ")&&(/^\s{4}def |^def |^class /.test(lines[j]))))j++;
    return lines.slice(i,j).join("\n");
  }
  const unchanged=["tick","record","raw_record","event","counted","api","current_job","room","stream","central_bounds","zip_inventory","member_bytes","files_map","logical_root","olean_member","console_line","console_file"];
  for(const name of unchanged)check("unchanged invoked helper "+name,method(code,name)===method(before("controller"),name));
  const selected=method(code,"selected");
  check("selected mandatory bytes and SHA",selected.includes('bound["bytes"] == expected["bytes"] and bound["sha256"] == expected["sha256"]'));
  check("selected optional Git consistency",selected.includes('"git_blob" not in bound or "git_blob" not in expected')&&selected.includes('bound["git_blob"] == expected["git_blob"]'));
  check("expected full Git survives merge",selected.includes('merged = dict(bound)\n        merged.update(expected)')&&selected.includes('return members[name], merged'));
  check("unchanged member byte CRC and full identity rehash",method(code,"member_bytes").includes('same_pin(identity(raw), expected) and crc & 0xffffffff == item.CRC'));
  check("old chain walk removed",!code.includes("def walk(")&&!code.includes("session.walk(")&&!code.includes('self.spec["route"]'));
  check("old primary downloader removed",!code.includes("def primary(")&&!code.includes("session.primary(")&&!code.includes('self.api(original["archive_endpoint"], "current_primary_archive_endpoint"'));
  const recover=method(code,"recover");
  check("whole current337 exact member closure",recover.includes('regular_names == {root + name for name in files} | {binding_item.filename}')&&recover.includes('len(regular_names) == parent["regular_zip_files"]'));
  check("unique pinned parent binding",recover.includes('len(matches) == 1')&&recover.includes('self.member_bytes(z, item, bp)'));
  check("failed parent qualification retained",recover.includes('data.get("status") == "FAILED_COPY_NOT_ACCEPTANCE"')&&recover.includes('data.get("error") == parent["error"]'));
  check("only one unhashed historical entry",recover.includes('"status": "RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION"')&&recover.includes('bound.get("status") == "EXACT_SMALL_FILE"'));
  check("all original small files preserved",recover.includes('self.raw_record("original337-files/" + relative, raw)')&&recover.includes('self.raw_record("original337-files/artifact-bindings.json", binding_raw)'));
  check("live full leaf Git comes from route15",recover.includes('leaf_identity = pin(history[-1]["archive_identity"])')&&recover.includes('"git_blob" in leaf_identity'));
  check("derived251 full stream and CRC",recover.includes('self.stream(src, part, leaf_identity, item.CRC)'));
  check("historical routes not reexecuted",recover.includes('"historical_route_reexecuted": False')&&recover.includes('"new_archive_chain_walks": 0'));
  check("copied historical full child identity correspondence",recover.includes('same_pin(pin(next_route["archive_identity"]), old_files[relative])'));
  check("fresh251 root equals historical route15",recover.includes('root == history[-1]["logical_root"] and binding == pin(history[-1]["binding"])'));
  check("leaf copy invoked once",recover.split("self.copy_leaf(z, members, root, files)").length===2);
  check("only derived251 deleted",recover.includes('self.delete_owned(leaf, leaf_observed)')&&!recover.includes('self.delete_owned(path, observed)')&&method(code,"delete_owned").includes('path.parent == self.out / "archives"'));
  check("outer337 explicit retained path",code.includes('self.out / "original/original337.zip"')&&code.includes('"whole_original337_preserved"'));
  check("carrier physical stat continuity",recover.includes("st.st_ctime_ns")&&method(code,"finish").includes('self.archive_stats[rel]'));
  const leaf=method(code,"copy_leaf");
  check("target scope remains seven plus source report ledger",Object.keys(spec.target.products).length===7&&leaf.includes('len(selected) == 10'));
  check("historical report replay authority remains",leaf.includes('kernel.get("module_count") == 18')&&leaf.includes('kernel.get("requested_replay_count") == 18')&&leaf.includes('report.get("source_modules_sha256", {}).get(t["module"]) == t["source"]["sha256"]'));
  check("historical key recomputation literal",leaf.includes('t["toolchain"].encode("utf-8") +\n                                      content[self.olean_member()] + content[trace]'));
  check("genuine ledger entry checked",leaf.includes('ledger.get(t["module"]) == t["accepted_key"]'));
  check("recovery and historical primary kept distinct",leaf.includes('"original_primary": self.spec["historical_primary320"]')&&leaf.includes('"recovery": self.recovery'));
  check("copy-only capsule no fresh credit",leaf.includes('"new_mathematical_credit": 0, "compile": 0, "replay": 0')&&leaf.includes('"new_ledger_entries": 0'));
  check("all inherited eleven raw streams",leaf.includes('for member, raw in content.items():')&&leaf.includes('self.console_file("historical239-products.json", capsule_raw)'));
  check("new final recovery schema",method(code,"finish").includes('"p196-historical239-copy337-recovery-complete-custody-v1"'));
  check("failure keeps partial bytes",method(code,"finish").includes('"partial_bytes_preserved": True')&&code.includes('session.finish(error)'));
  check("explicit sole future clearance",code.includes('RESERVED_FIRST_COPY337_INTAKE')&&code.includes('clearance["prior_endpoint_requests"] == 0')&&code.includes('clearance["fence"] > 0'));
  check("current API attempt counters before open",method(code,"api").indexOf("self.counted(counter)")<method(code,"api").indexOf("self.opener.open")&&method(code,"parent337").indexOf('self.counted("current337_storage_transfer")')<method(code,"parent337").indexOf("self.opener.open"));
  check("finite cleanup and work guard preserved",spec.limits.work_wall_seconds===3500&&spec.limits.os_term_seconds===3590&&spec.limits.os_kill_after_seconds===10&&recover.trim().endsWith("self.tick()"));
  check("inactive binding and real current pins",activation.active===false&&activation.base_commit===null&&activation.parent_clearance===null&&activation.source_peer_git_blob===null&&equal(pin(activation.controller),pin(rows.controller.after_record))&&equal(pin(activation.spec),pin(rows.spec.after_record))&&equal(pin(activation.workflow),pin(rows.workflow.after_record)));
  check("future run and source fields NULL",["future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>activation[k]===null));
  check("workflow isolated branch and activation path",wf.includes(spec.branch)&&wf.includes(spec.workflow.packet+"/activation.json")&&!wf.includes(oldSpec.workflow.active_path));
  check("workflow exact selected code/spec/exporter SHA",["controller","spec","exporter"].every(k=>wf.includes(rows[k].after_record.sha256)));
  check("workflow original finite VM timeout and no native",wf.includes("ulimit -v 2097152")&&wf.includes("3590s python3")&&wf.includes("timeout-minutes: 90")&&!/\b(lake|lean|elan)\b/.test(wf));
  check("whole output hidden included and always uploaded",wf.includes("include-hidden-files: true")&&wf.includes("if: always()")&&wf.includes(spec.paths.output_directory+"/"));
  check("distinct upload name",wf.includes("historical239-copy337-recovery-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"));
  check("exporter only output path and marker substitutions",after("exporter")===before("exporter").replace("p196-historical239-copy-delivery-evidence",spec.paths.output_directory).replaceAll("PRIMARY320_FINAL_","COPY337_RECOVERY_FINAL_"));
  check("unchanged bounded final exporter",after("exporter").includes("LIMIT = 524288")&&after("exporter").includes("CHUNK = 16384"));
  const methods=[...code.matchAll(/^    def (\w+)\(/gm)].map(m=>m[1]);
  check("all self method calls resolve",[...code.matchAll(/self\.(\w+)\(/g)].every(m=>methods.includes(m[1])));
  return {schema:"p196-copy337-recovery-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE",checks:checks.length,passed:checks.length,rows:checks,complete_inverse_pairs:5,positioned_stages:39,unchanged_helpers:unchanged.length,provider_requests:0,archive_requests:0,native_processes:0,ref_mutations:0,python_execution:false,python_ast_execution:false,actual_recovery_success_claim:false,current337_whole_payload_unacquired:true,future_execution_bound:false,selected:Object.fromEntries(Object.entries(rows).map(([k,v])=>[k,v.after_record]))};
}
