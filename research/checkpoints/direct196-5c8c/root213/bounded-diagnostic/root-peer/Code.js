return function(I,H) {
 const rows=[],check=(name,ok)=>rows.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=I.controller,W=I.workflow,P=JSON.parse(I.plan),A=JSON.parse(I.activation);
 const py=(b,n)=>b.match(new RegExp("^def "+n+"\\([^\\n]*\\):[\\s\\S]*?(?=^(?:def |class |if __name__)|$(?![\\s\\S]))","m"))?.[0].trimEnd();
 for(const k of ["controller","workflow","plan"])check(k+" full pin",eq(H.pin(I[k]),I.pins[k]));
 for(const n of ["request","api","file_at","read_blob","download","log_record","save_local","emit","member_pin"])check(n+" literal helper",!!py(C,n)&&py(C,n)===py(I.original,n));
 check("fixed carrier",P.carrier.run===52967724502&&P.carrier.job===163995842839&&P.carrier.head==="edd7ba93cfd251efd53c49d37d1a1c9efe09f15e"&&P.carrier.artifact===18329794046&&P.carrier.bytes===3142500&&P.carrier.sha256==="9969e55d1dbf15bdc72cb102bbbc671107843e5445f9cec49c5876d3f0065bf8");
 check("original unchanged",eq(P.original,JSON.parse(I.oldPlan).original));
 check("actual artifact metadata",I.artifact.id===P.carrier.artifact&&I.artifact.size_in_bytes===P.carrier.bytes&&I.artifact.digest==="sha256:"+P.carrier.sha256&&I.artifact.workflow_run.head_sha===P.carrier.head&&!I.artifact.expired);
 check("read only",!/(method\s*=\s*["'](?:POST|PATCH|DELETE|PUT)|subprocess|Popen|os\.system|exec\(|eval\(|\/logs)/.test(C));
 check("one acquisition",C.split("data=download()").length===2&&C.includes("ARTIFACT=18329794046\n"));
 const phrases=[
 'MAX_LOG_BYTES=196608',
 'len(matches)==1',
 'embedded_pin["sha256"]==original["archive_sha256"]',
 'summary["manifest"]==manifest_pin',
 'document["recovery_head"]==HEAD',
 'document["archive"]==embedded_pin',
 'manifest["script"]==plan["capture_controls"]["script"]',
 'set(expected_metadata)<=set(verified_metadata)',
 'set(inner_names)==set(declared)',
 'sum(not item.is_dir() for item in items)==original["file_count"]',
 'actual_copies==expected_copies',
 'actual==pin3(record)',
 'copied==actual',
 'item.CRC==record["zip_crc32"]',
 'item.header_offset==record["header_offset"]',
 'sum(item.file_size for item in items)==summary["original_raw_bytes"]',
 'not stat.S_ISLNK(mode)',
 'parent is None or parent.is_dir()',
 'part not in ("",".","..")',
 'save_local(full_path,raw)==actual',
 'raw[:end].decode("utf-8",errors="strict")',
 'raw[start:].decode("utf-8",errors="strict")',
 '"offset":offset,"kind":kind,**pin(piece)',
 '"original":diagnostic["pin"]',
 'expected=frame_size(records)+visible_bytes',
 'expected<=MAX_LOG_BYTES-4096',
 'group,_,_=candidates.pop()',
 '"LOG_BYTE_BUDGET_FULL_BYTES_PRESERVED"',
 '("MANIFEST.json",manifest_raw),("RECOVERY_SUMMARY.json",summary_raw)',
 '"absence_scope":"Absent only from the verified original artifact inventory; no source-entry or native outcome inference."',
 'event["before"]==parent and event["after"]==trigger',
 '[p["sha"] for p in head["parents"]]==[parent]',
 'len(diff["files"])==1',
 'diff["files"][0]["status"]=="added"',
 'peer["status"]=="PASS_HOSTED646137_DIAGNOSTIC_REVIEW"',
 'peer["failed"]==0',
 'peer["script"]==source and peer["workflow"]==workflow_pin and peer["plan"]==PLAN_PIN',
 'raw,_=file_at(path,parent)',
 'save_local("archive/CAPTURE1_SUCCESS.zip",data)',
 'save_local("archive/HOSTED646137_ORIGINAL.zip",embedded)',
 'save_local("DIAGNOSTIC_FAILURE.json",compact(record))',
 'os.environ.get("GITHUB_RUN_ATTEMPT")=="1"',
 'os.environ.get("GITHUB_RUN_NUMBER")=="1"'
 ];for(const p of phrases)check("code obligation "+p,C.includes(p));
 check("guards before acquisition",C.indexOf("plan,source,trigger=guard()")<C.indexOf("metadata=carrier_metadata()")&&C.indexOf("metadata=carrier_metadata()")<C.indexOf("data=download()"));
 check("actual successful metadata enforced",py(C,"carrier_metadata").includes('run["conclusion"]=="success"')&&py(C,"carrier_metadata").includes('selected[0]["conclusion"]=="success"')&&py(C,"carrier_metadata").includes('artifact["digest"]=="sha256:"+DIGEST'));
 check("bounded output choices",P.limits.protocol_and_visible_log_bytes===196608&&P.limits.selected_diagnostic_bytes===65536&&P.limits.full_file_emit_limit===8192&&P.limits.large_head_bytes===2048&&P.limits.large_tail_bytes===4096);
 check("source marker identity",P.source_git_blob==="646137d668645465989a23a11863737669216e09"&&P.original.file_count===99);
 check("disabled activation",A.expected_parent===null&&A.independent_peer===null&&A.status.startsWith("UNSELECTED"));
 check("activation exact tuple",eq(A.carrier,P.carrier)&&eq(A.original,P.original)&&eq(A.io_policy,P.io_policy)&&eq(A.script,I.pins.controller)&&eq(A.workflow,I.pins.workflow)&&eq(A.plan,I.pins.plan));
 check("workflow exact bootstrap",W.includes(JSON.stringify(I.pins.controller))&&W.includes("assert identity(data)==EXPECTED"));
 check("workflow only read permissions",W.includes("contents: read")&&W.includes("actions: read")&&!W.includes(": write"));
 check("workflow calls selected script",W.includes("run: python3 -B diagnostic_original.py "+I.pins.controller.git_blob)&&W.includes("if: always()")&&W.includes("actions/upload-artifact@v4"));
 check("no original or native calls policy",P.io_policy.capture_artifact_download_requests===1&&Object.entries(P.io_policy).every(([k,v])=>k==="capture_artifact_download_requests"||(k==="automatic_retry"?v===false:v===0)));
 return {schema:"p196-root-diagnostic646-checks-v1",checks:rows,checked:rows.length,failed:rows.filter(r=>!r.ok).length,Python:"NOT_RUN",archive_acquisitions:0,native:0};
};