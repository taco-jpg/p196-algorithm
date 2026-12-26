function(I,G,H){
 const C=[],E=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),P=t=>G.textPin(t);
 const c=(id,ok,detail)=>C.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const positions=(s,t)=>{const a=[];let j=0;while((j=s.indexOf(t,j))>=0){a.push(j);j+=t.length;}return a;};
 const sub=(s,offs,a,b)=>{for(let j=offs.length-1;j>=0;j--){const q=offs[j];if(s.slice(q,q+a.length)!==a)throw Error("Invalid recorded region");s=s.slice(0,q)+b+s.slice(q+a.length);}return s;};
 for(const k of ["source","workflow"]){const d=I.inverse[k],old=I[k+"Old"],now=I[k];let f=old,r=now;c(k+":old-pin",E(P(old),d.baseline));c(k+":new-pin",E(P(now),d.result));for(const g of d.groups){c(k+":"+g.id+":before",E(P(f),g.before_stage));c(k+":"+g.id+":occurrences",E(positions(f,g.before),g.before_offsets_utf16)&&g.count===g.before_offsets_utf16.length);f=sub(f,g.before_offsets_utf16,g.before,g.after);c(k+":"+g.id+":after",E(P(f),g.after_stage));}for(const g of [...d.groups].reverse()){c(k+":"+g.id+":inverse-after",E(P(r),g.after_stage));r=sub(r,g.after_offsets_utf16,g.after,g.before);c(k+":"+g.id+":inverse-before",E(P(r),g.before_stage));}c(k+":complete-forward",f===now);c(k+":complete-inverse",r===old);}
 const D=s=>{const a=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(a.map((m,j)=>[m[1],s.slice(m.index,j+1<a.length?a[j+1].index:s.indexOf('if __name__ == "__main__":'))]));};
 const A=D(I.sourceOld),B=D(I.source);c("declaration-name-order",E(Object.keys(A),Object.keys(B)));c("declaration-count",Object.keys(B).length===9);
 for(const n of Object.keys(A).filter(n=>n!=="main"))c("unchanged-generic:"+n,A[n]===B[n],P(B[n]));
 let main=B.main;for(const g of I.inverse.source.groups.slice(-3)){c("main-literal:"+g.id,positions(main,g.after).length===1);main=main.replace(g.after,g.before);}c("main-only-three-identity-literals",main===A.main);
 c("source-group-count",I.inverse.source.groups.length===11);c("workflow-group-count",I.inverse.workflow.groups.length===8);
 const S=[
 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','resource.setrlimit(resource.RLIMIT_CORE, (0, 0))','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','raw = z.read(info)','assert len(raw) == info.file_size','assert len(data) == size and sha(data) == digest',
 'assert path in ("/git/blobs", "/git/trees")','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"','assert not out.exists()','assert current["head_sha"] == STATE["publisher_commit"]','assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
 'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1','assert original["status"] == "completed" and original["conclusion"] == "success"','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB','assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]','assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
 'assert p.scheme == "https" and p.hostname and not p.username and not p.password','with opener.open(req, timeout=45) as r:','assert len(data) <= 8 * 1024**2','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','assert rel.parts and rel.as_posix() == name.rstrip("/")','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','if origin.get("opaque_original_zip"): text = None','if pending_bytes >= 1000000 or len(pending) >= 150: flush()','status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"','status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"','finally:\n        TOKEN = None'];
 S.forEach((s,j)=>c("retained-source-guard:"+j,I.source.includes(s)&&I.sourceOld.includes(s),s));
 const W=['timeout-minutes: 30','timeout-minutes: 22','timeout-minutes: 3','timeout --signal=TERM --kill-after=30s 1260s python3','cancel-in-progress: false','actions/checkout@11d5960a326750d5838078e36cf38b85af677262','actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02','persist-credentials: false','retention-days: 90','if-no-files-found: error',"ast.parse(p.read_text(encoding='utf-8'))","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 W.forEach((s,j)=>c("retained-workflow-guard:"+j,I.workflow.includes(s)&&I.workflowOld.includes(s),s));
 c("archive-before-ZIP",I.source.indexOf("for i, offset in enumerate(range(0, len(data), PART)):")<I.source.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 c("raw-parts-forced-opaque",I.source.includes('add(path, piece, {"artifact_id": aid, "offset": offset, "opaque_original_zip": True})'));
 c("no-special-member-exceptions",!I.source.includes("native_result.zip")&&!I.source.includes("storage_journal.jsonl"));
 c("no-proof-helper-execution",!/\bsubprocess\b|\blake\b|\blean4checker\b/.test(I.source));
 c("no-manual-workflow-dispatch",!I.workflow.includes("workflow_dispatch"));
 const F=I.config;
 for(const [k,v] of [["BRANCH",F.branch],["WORKFLOW",F.workflow_path],["ORIGINAL_HEAD",F.producer.commit],["PREFIX",F.output_prefix]])c("constant:"+k,I.source.includes(k+' = "'+v+'"'));
 for(const [k,v] of [["ORIGINAL_RUN",F.producer.run],["ORIGINAL_JOB",F.producer.job]])c("constant:"+k,I.source.includes(k+" = "+v));
 c("producer-branch-literal",I.source.includes('assert original["head_branch"] == "'+F.producer.branch+'"'));c("producer-workflow-literal",I.source.includes('assert original["path"] == "'+F.producer.workflow+'"'));
 F.artifacts.forEach((a,j)=>{const d=a.digest.slice(7),label=j?"original_upload_receipt":"original_output";c("artifact-source:"+a.id,I.source.includes(`${a.id}: (${a.size_in_bytes}, "${d}", "${label}")`));const n=I.terminal.archives.find(x=>x.id===a.id);c("artifact-terminal-exact:"+a.id,n&&n.bytes===a.size_in_bytes&&n.sha256===d&&n.name===a.name&&n.state==="UNTOUCHED_RESERVED_FIRST_ORDINARY_SOURCE_COLLECTOR");});
 c("WF-source-byte-count",I.workflow.includes("assert p.stat().st_size == "+P(I.source).bytes));c("WF-source-SHA256",I.workflow.includes("== '"+P(I.source).sha256+"'"));
 c("WF-source-path-occurrences",positions(I.workflow,F.control_prefix).length===4);c("WF-branch-occurrences",positions(I.workflow,F.branch).length===2);
 c("WF-raw-workdir-occurrences",positions(I.workflow,F.work_directory).length===7);
 c("WF-receipt-artifact-name",I.workflow.includes("name: "+F.work_directory+"-receipt-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"));
 c("WF-receipt-upload-path",I.workflow.includes("path: "+"$"+"{{ runner.temp }}/"+F.work_directory+"/PUBLICATION_RECEIPT.json"));
 c("WF-receipt-final-read-path",I.workflow.includes("'"+F.work_directory+"/PUBLICATION_RECEIPT.json'"));
 c("WF-single-sparse-source",I.workflow.match(/^            \/.+$/gm)?.length===1);
 c("resources-exact",E(I.binding.resources,I.baselinePacket.resources));c("archive-caps-exact",E(I.binding.archive_caps,I.baselinePacket.archive_caps));
 c("parent-identity",I.parent.sha===F.parent.commit&&I.parent.tree.sha===F.parent.tree);c("producer-identity",I.producer.sha===F.producer.commit&&I.producer.tree.sha===F.producer.tree);
 c("producer-reviewed-parent",I.producer.parents.length===1&&I.producer.parents[0].sha===I.prepPeer.subject.candidate);
 c("baseline-executed-identity",I.baseline.sha==="b590ec7ae1fadabf360ae7cb7250d5996745eaab"&&I.baseline.tree.sha==="5294501db0dfc091c0ba1e27050d3a42ee6c616f");
 for(const [path,x] of Object.entries(I.resolution.paths))c("baseline-deployed:"+path,x.mode==="100644"&&x.type==="blob"&&x.sha===(path.endsWith(".py")?P(I.sourceOld).git_blob:P(I.workflowOld).git_blob));
 for(const n of I.resolution.nodes)c("baseline-tree:"+n.path,G.treeHash(n.entries)===n.sha);
 c("terminal-source-run",I.terminal.head===F.producer.commit&&I.terminal.tree===F.producer.tree&&I.terminal.run===F.producer.run&&I.terminal.job===F.producer.job&&I.terminal.attempt===1&&I.terminal.conclusion==="success");
 c("terminal-consumed-log",I.terminal.original_job_log.state==="CONSUMED");
 c("terminal-full-pin",E(P(I.terminalText),I.binding.terminal_notice));
 c("root-preparation-packet",E(I.prepRoot.source_packet,P(I.prepText)));c("peer-preparation-packet",E(I.prepPeer.source_packet,P(I.prepText)));
 c("genuine-prep-peer",I.prepPeer.status==="PASS_SOURCE_CONTROL_AND_CUSTODY_REVIEW_ONLY_UNEXECUTED"&&I.prepPeer.checks.count===4134&&I.prepPeer.checks.all_pass===true);
 c("expected-plan-pin",E(P(I.planText),I.prep.controls.proof_plan));
 c("target-order",E(I.plan.target_order,I.prep.targets.map(t=>t.module)));c("3-modules-10-endpoints",I.plan.target_counts.modules===3&&I.plan.target_counts.printed_endpoints===10);c("endpoint-counts",E(I.prep.targets.map(t=>t.endpoints.length),[3,6,1]));
 for(const t of I.prep.targets){const m=I.plan.modules[t.module];c("target-source:"+t.module,m.sha256===t.source.sha256&&m.bytes===t.source.bytes);c("target-endpoints:"+t.module,E(m.endpoints,t.endpoints));c("pending-target-not-in622:"+t.module,I.map[t.module]===undefined);}
 c("original622-map",I.prep.accepted_input.pairs===622&&I.prep.accepted_input.modules_sha256===P(I.mapText).sha256);
 c("complete102-descriptor-pin",E(P(I.depsText),I.prep.complete_accepted_records.descriptor));c("complete102-count",I.deps.count===102&&Object.keys(I.deps.records).length===102);
 for(const [m,r] of Object.entries(I.deps.records))c("complete-record:"+m,I.map[m]!==undefined&&E(r,I.map[m]));
 const required=new Set(),seen=new Set(),pending=new Set(I.plan.target_order),missing=[];
 const visit=m=>{if(seen.has(m))return;seen.add(m);let imports;if(pending.has(m))imports=I.plan.modules[m].imports;else if(I.map[m]){required.add(m);imports=I.map[m].imports;}else{missing.push(m);return;}for(const d of imports)if(d.startsWith("P196."))visit(d);};I.plan.target_order.forEach(visit);
 c("recursive-full102-closure",!missing.length&&E([...required].sort(),Object.keys(I.deps.records).sort()),{count:required.size,missing});
 c("pending-edge-set-exact",I.prep.same_cohort_imports.length===2&&E(I.prep.same_cohort_imports,I.deps.same_cohort_imports));
 for(const e of I.prep.same_cohort_imports)c("pending-edge-order:"+e.module,e.imports.every(m=>I.plan.target_order.indexOf(m)<I.plan.target_order.indexOf(e.module)&&I.plan.modules[e.module].imports.includes(m)));
 for(const [k,v] of Object.entries(I.binding.future))c("future-null:"+k,k==="new_mathematical_acceptance"?v===0:v===null);
 for(const [k,v] of Object.entries(I.binding.actions))c("author-zero-action:"+k,Number.isInteger(v)&&v===0);
 for(const s of I.api.generic_declarations)c("API-declaration:"+s.name,I.source.slice(s.start_utf16,s.end_utf16)===s.source&&E(P(s.source),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}));
 for(const s of I.api.spans)c("API-span:"+s.id,I.source.slice(s.start_utf16,s.end_utf16)===s.text&&E(P(s.text),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}));
 return{schema:"e8-phase-eleven-carry-sixth-source04-first-source-collector-author-checks-v1",status:C.every(x=>x.pass)?"PASS_SOURCE_ONLY_NOT_INVOKED":"BLOCKED",check_count:C.length,all_pass:C.every(x=>x.pass),checks:C};
}
