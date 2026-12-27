function reviewPrefixThreeTransport(I,H) {
  const checks=[], check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const same=(a,b)=>canon(a)===canon(b), occurrences=(s,t)=>s.split(t).length-1;
  const pin=s=>({bytes:H.bytes(s),sha256:H.sha256(s),git_blob:H.git(s)});
  const checkPin=(name,s,p)=>check(name+" complete bytes/SHA/Git",same(pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git}),pin(s));
  function pushEvent(source) {
    const lines=source.split("\n");
    const starts=lines.map((s,i)=>/^(on|"on"|'on'):\s*$/.test(s)?i:-1).filter(i=>i>=0);
    if(starts.length!==1)throw Error("Expected one top-level on mapping");
    const start=starts[0];let end=start+1;
    while(end<lines.length&&!/^[A-Za-z_][A-Za-z_0-9-]*:/.test(lines[end]))end++;
    const block=lines.slice(start+1,end).filter(s=>s.trim()&&!s.trimStart().startsWith("#"));
    if(block.some(s=>/^\s*(?:<<:|&|\*)/.test(s)))throw Error("Structural event alias");
    const events=block.filter(s=>/^  [A-Za-z_][A-Za-z_0-9-]*:/.test(s)).map(s=>s.trim().split(":")[0]);
    if(new Set(events).size!==events.length)throw Error("Duplicate event");
    const p=block.findIndex(s=>/^  push:\s*$/.test(s));
    if(p<0)return {events,branches:[],matches:false,on_block:lines.slice(start,end).join("\n")};
    let pend=p+1;while(pend<block.length&&!/^  \S/.test(block[pend]))pend++;
    const body=block.slice(p+1,pend);
    if(body.some(s=>/branches-ignore|tags/.test(s)))throw Error("Unsupported branch exclusion or tag selector");
    const b=body.findIndex(s=>/^    branches:/.test(s));
    if(b<0||body.filter(s=>/^    branches:/.test(s)).length!==1)throw Error("Missing unique branches");
    let vals=[];const inline=body[b].match(/^    branches:\s*\[([^\]]*)\]\s*$/);
    if(inline)vals=inline[1].split(",").map(s=>s.trim());
    else {
      if(!/^    branches:\s*$/.test(body[b]))throw Error("Unrecognized branch form");
      for(let i=b+1;i<body.length&&/^      - /.test(body[i]);i++)vals.push(body[i].replace(/^      - /,"").trim());
    }
    vals=vals.map(s=>s.replace(/^(['"])(.*)\1$/,"$2"));
    if(!vals.length||vals.some(s=>!/^[A-Za-z0-9_./-]+$/.test(s)))throw Error("Nonliteral branch");
    return {events,branches:vals,matches:vals.includes(I.branch),on_block:lines.slice(start,end).join("\n")};
  }
  function tuple(s,name) {
    const m=s.match(new RegExp("^"+name+" = \\(\\n([\\s\\S]*?)\\n\\)","m"));
    if(!m)throw Error("Missing tuple "+name);
    const ls=m[1].split("\n");
    if(ls.some(x=>!/^    "[^"]+",\s*$/.test(x)))throw Error("Nonliteral tuple member");
    return ls.map(x=>JSON.parse(x.trim().replace(/,$/,"")));
  }
  function constants(s) {
    return Object.fromEntries([...s.matchAll(/^([A-Z_]+) = ("[^"\n]*"|\d+)$/gm)].map(m=>[m[1],JSON.parse(m[2])]));
  }
  const a=I.actual,m=I.manifest,d=I.delta,sel=I.selection,plan=I.plan,p=I.policy,ev=I.evidence;
  check("Exact candidate and tree",a.sha==="348436efc112fe35fed2b1de98bb28cd2eb6fc4d"&&a.commit.tree.sha==="43b59d41309f1d2c885092596a1571d402bb25df");
  check("Exact ordered parents",same(a.parents.map(x=>x.sha),["730ee7120351e2c7f5f8ad9afbc6afa2bc6ec4c5","a38bbbf0cfbec9c00e7c14ac7bd59d6605f9d19a"]));
  check("Complete eleven-file actual change map",a.files.length===11&&I.files.length===11&&a.files.reduce((n,f)=>n+f.changes,0)===a.stats.total);
  check("Only three active code/workflow paths",same(m.active_files,[I.paths.exporter,I.paths.output,I.paths.native])&&a.files.filter(f=>f.filename.endsWith(".py")||f.filename.startsWith(".github/workflows/")).length===3);
  check("No source/audit/policy/reader mutation in actual map",!a.files.some(f=>/\/(?:sources|audits)\//.test(f.filename)||f.filename===I.paths.policy||f.filename===I.paths.reader));
  for(const f of I.files) {
    const af=a.files.find(x=>x.filename===f.path);
    check("Actual file binding "+f.path,!!af&&af.sha===H.git(f.content));
    if(af.status==="added"&&af.patch) {
      const body=af.patch.split("\n").filter(x=>x.startsWith("+")).map(x=>x.slice(1)).join("\n")+"\n";
      check("Complete added patch "+f.path,body===f.content);
    }
    const mp=m.files.find(x=>x.path===f.path);
    if(mp)checkPin("Manifest "+f.path,f.content,mp);
  }
  check("Manifest maps all other ten files",m.files.length===10&&m.files.every(f=>I.files.some(g=>g.path===f.path)));
  const pairs=[["exporter",I.baselines.exporter,I.exporter],["output",I.baselines.output,I.output],["native",I.baselines.native,I.native]];
  check("Exact literal group counts",same(d.derivations.map(x=>x.groups.length),[18,7,1]));
  const inverses=[];
  for(let i=0;i<pairs.length;i++){
    const [name,old,selected]=pairs[i],dr=d.derivations[i];
    checkPin(name+" baseline",old,dr.baseline);checkPin(name+" selected",selected,dr.selected);
    let s=old;
    for(const g of dr.groups) {
      check(name+"/"+g.purpose+" unique sequential span",occurrences(s,g.before)===1&&s.indexOf(g.before)===g.offset);
      s=s.replace(g.before,g.after);
    }
    let inverse=selected;
    for(const g of [...dr.groups].reverse()) {
      check(name+"/"+g.purpose+" unique inverse span",occurrences(inverse,g.after)===1);
      inverse=inverse.replace(g.after,g.before);
    }
    check(name+" complete forward identity",s===selected);
    check(name+" complete inverse identity",inverse===old);
    inverses.push({name,groups:dr.groups.length,forward:s===selected,inverse:inverse===old,baseline:pin(old),selected:pin(selected)});
  }
  const current=constants(I.exporter);
  const expected={REPO:"taco-jpg/p196-algorithm",SOURCE:I.outcome.candidate,RUN:I.outcome.run_id,JOB:I.outcome.job_id,
    ARTIFACT:I.outcome.artifact_metadata.id,NAME:I.outcome.artifact_metadata.name,SIZE:I.outcome.artifact_metadata.size_in_bytes,
    ZIP_SHA:I.outcome.artifact_metadata.digest.slice(7),READER:I.paths.reader,READER_SHA:"b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b",
    PREFIX:"b-odd-gap-eleven-stage-isolated/",AUDIT_SHA:I.note.sentinel.sha256};
  for(const [k,v] of Object.entries(expected))check("Exact literal "+k,current[k]===v);
  const texts=tuple(I.exporter,"MEMBERS"),bins=tuple(I.exporter,"BINARY_MEMBERS");
  check("Ordered text selection equals independent a38 note",same(texts,I.note.text_members)&&same(texts,sel.texts));
  check("Ordered binary selection equals independent a38 note",same(bins,I.note.binary_members)&&same(bins,sel.binaries));
  check("Unique literal paths and fixed counts",texts.length===51&&bins.length===4&&new Set([...texts,...bins]).size===55&&[...texts,...bins].every(x=>!x.startsWith("/")&&!x.split("/").includes("..")&&!x.includes("\\")));
  check("59 compact regular files",texts.length+bins.length+4===59&&sel.compact_files_including_three_API_and_writer_receipt===59);
  check("Sentinel is first exact full2 audit",texts[0]===I.note.sentinel.member&&texts[0]===sel.sentinel.member&&current.AUDIT_SHA===sel.sentinel.sha256);
  checkPin("Fresh original audit sentinel source",I.audit,sel.sentinel);
  check("Both CURRENT restoration envelopes",["original_i/restoration.json","original_three/restoration.json"].every(x=>texts.includes(x)));
  for(const layer of ["i","three","two","one","eight"])
    check("All three CURRENT "+layer+" API replies",["artifact","run","job"].every(k=>texts.includes("original_"+layer+"/"+k+".current.json")));
  check("Opaque original I is the only nested carrier",bins.filter(x=>x.endsWith(".zip")).length===1&&bins.at(-1)==="original_i/original.zip");
  check("No final acceptance or failed object",!texts.includes("acceptance.json")&&!bins.some(x=>x.includes("BFivePhysicalGap"))&&sel.final_acceptance_selected===false);
  check("Only one failed target text",texts.filter(x=>x.startsWith("targets/03_")).length===1&&texts.includes("targets/03_BFivePhysicalGap/strict-build-0.log"));
  check("Original three/global0-2 local0 identities",same(sel.passed_modules,p.target_order.slice(0,3))&&same(sel.passed_modules,I.note.passed_leaves.map(x=>x.module)));
  const wantedActions=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"];
  for(const [i,leaf] of sel.passed_leaves.entries()){
    const t=p.targets[leaf.module],old=I.note.passed_leaves[i],stem=leaf.module.split(".").at(-1),dir="targets/"+String(i).padStart(2,"0")+"_"+stem+"/";
    check("Leaf "+i+" current source/audit/endpoints",leaf.global_index===i&&leaf.local_index===0&&leaf.source_sha256===t.source_sha256&&leaf.audit_sha256===t.audit_sha256&&same(leaf.endpoints,t.endpoints)&&same(leaf,old));
    check("Leaf "+i+" complete nine original texts",leaf.text_members.length===9&&leaf.text_members.every(x=>texts.includes(x))&&texts.includes(dir+"target-0.json")&&texts.includes(dir+"AuditTarget0.lean"));
    check("Leaf "+i+" exact passed object",leaf.object_member==="payload/"+t.object&&bins.includes(leaf.object_member));
    check("Leaf "+i+" four original actions",same(leaf.actions.map(x=>x.name),wantedActions)&&leaf.actions.every(x=>x.status==="passed"&&x.exit_code===0&&texts.includes(x.log)));
  }
  check("Global03/local0 failure preserved",same(sel.failed,I.note.failed)&&sel.failed.global_index===3&&sel.failed.local_index===0&&sel.failed.accepted_object===false);
  check("Exact failed diagnostic digest",H.bytes(I.diagnostic)===sel.failed.bytes&&H.sha256(I.diagnostic)===sel.failed.sha256);
  check("Saved complete thirteen action records are unchanged",same(ev.actions,I.records.slice(3).map(x=>x.record)));
  check("Exactly twelve passed actions then one failure",ev.actions.length===13&&ev.actions.slice(0,12).every(x=>x.status==="passed"&&x.exit_code===0&&!x.wall_timeout)&&ev.actions[12].status==="failed"&&ev.actions[12].exit_code===1&&!ev.actions[12].wall_timeout);
  check("Producer failure status is required",I.exporter.includes('r["status"] == "completed" and r["conclusion"] == "failure"')&&I.exporter.includes('j["conclusion"] == "failure", "exact completed job"')&&I.outcome.run_conclusion==="failure"&&I.outcome.job_conclusion==="failure");
  check("Exact producer metadata copied into plan and selection",same(sel.artifact,I.outcome.artifact_metadata)&&same(plan.native_producer.artifact,I.outcome.artifact_metadata));
  check("Context selections retain exact independent note",same(sel.context,I.note.context));
  check("335 original context and derived338 do not assert366",sel.context.raw_original323_plus8_plus3_plusI===335&&sel.context.derived_passed_context===338&&sel.context.planned_final_context===366&&!sel.context.final_acceptance_included);
  check("Outer J plan remains31/full98/definitions3/124",same(sel.context.outer_i_plan,{fresh_modules:31,mathematical_assertions:98,definition_signatures:3,fresh_actions:124,complete_context:366}));
  check("Child-three plan remains1/full2/four",same(sel.context.current_child_three_plan,{fresh_modules:1,mathematical_assertions:2,fresh_actions:4,accepted_inputs:334,complete_context:335}));
  check("Unattempted definition-only global22 receives zero credit",p.targets[p.target_order[22]].definition_endpoints.length===3&&!sel.passed_modules.includes(p.target_order[22])&&!texts.some(x=>x.startsWith("targets/22_")));
  checkPin("Unchanged whole policy",I.policySource,plan.unchanged_native_policy);
  check("Policy bytes equal prior fc72 authority",I.policySource===I.oldPolicySource);
  check("All696 program pins unchanged",Object.keys(p.program_sha256).length===696&&same(p.program_sha256,JSON.parse(I.oldPolicySource).program_sha256));
  checkPin("Unchanged whole reader",I.reader,d.baselines[3]);
  check("Reader independently pinned in policy and exporter",p.program_sha256[I.paths.reader]===current.READER_SHA&&H.sha256(I.reader)===current.READER_SHA);
  check("Reader import leaves its main inactive",I.exporter.includes('spec_from_file_location("unchanged_artifact_reader", path)')&&I.reader.includes('if __name__ == "__main__":\n    main()'));
  check("Cross-origin redirect strips authorization",I.reader.includes('urllib.parse.urlsplit(request.full_url).netloc != urllib.parse.urlsplit(newurl).netloc')&&I.reader.includes('result.remove_header("Authorization")'));
  const requiredFragments=[
    ['repository/branch/attempt', 'need(os.environ["GITHUB_REPOSITORY"] == REPO\n         and os.environ["GITHUB_REF_NAME"] == "'+I.branch+'"\n         and os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
    ['reader before import','path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA'],
    ['fresh output','need(not out.exists(), "fresh bounded output")'],
    ['original archive identity','need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")'],
    ['fresh archive','need(not archive.exists(), "fresh original archive copy")'],
    ['unique ZIP cap','len(names) <= 10000 and len(names) == len(set(names))'],
    ['text cap','z.getinfo(full).file_size <= 1048576'],
    ['binary cap','0 < info.file_size <= 16 * 1048576'],
    ['stream cap','data = source.read(1048576)'],
    ['stream upper bound','need(total <= info.file_size, "declared input size")'],
    ['complete binary','need(total == info.file_size, "complete original input")'],
    ['exclusive binary create','dest.open("xb")'],
    ['zero action receipt','"Lean_invocations": 0,\n        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False'],
    ['declared size before cap','print("ORIGINAL_BINARY_DECLARED_SIZE "'],
    ['complete binary frame','print("ORIGINAL_BINARY_INPUT "'],
    ['text begin frame','print("BEGIN_ORIGINAL_DIAGNOSTIC "'],
    ['text end frame','print("END_ORIGINAL_DIAGNOSTIC "']
  ];
  for(const [name,fragment] of requiredFragments)check("Exporter "+name,I.exporter.includes(fragment));
  check("Metadata precedes one archive GET and payload reads",I.exporter.indexOf('meta[label] = json.loads(raw)')<I.exporter.indexOf('raw = reader.get(api + "/actions/artifacts/"')&&occurrences(I.exporter,'raw = reader.get(api + "/actions/artifacts/"')===1&&I.exporter.indexOf('complete original artifact bytes')<I.exporter.indexOf("with zipfile.ZipFile"));
  check("Only three current producer API endpoints and one archive route",I.exporter.includes('(("artifact", "/actions/artifacts/" + str(ARTIFACT)),')&&I.exporter.includes('("run", "/actions/runs/" + str(RUN)),')&&I.exporter.includes('("job", "/actions/jobs/" + str(JOB))')&&!I.exporter.includes("/logs"));
  check("No subprocess, Lean invocation or ref mutation path",!/\bsubprocess\b|os\.system|\/git\/refs|\/dispatches|\/rerun|accept\.py|run\.py|ledger\.write/.test(I.exporter));
  check("Output workflow fixed read permissions",I.output.includes("permissions:\n  contents: read\n  actions: read\n")&&!/write-all|: write\b/.test(I.output));
  check("Output workflow sole preserved concurrency",I.output.includes("concurrency:\n  group: direct196-a-post36-stage1-outputs-5c8c105226cc\n  cancel-in-progress: false")&&(I.output.match(/concurrency:/g)||[]).length===1);
  check("Exact output resources",I.output.includes("timeout-minutes: 5")&&I.output.includes("ulimit -v 2097152")&&I.output.includes("ulimit -t 300")&&I.output.includes("ulimit -c 0"));
  check("Checkout does not persist credentials",I.output.includes("fetch-depth: 1")&&I.output.includes("persist-credentials: false"));
  check("Only pinned exporter executes",I.output.includes(H.sha256(I.exporter)+"  "+I.paths.exporter)&&I.output.includes("python3 -B "+I.paths.exporter)&&!I.output.includes("lake ")&&!I.output.includes("lean "));
  check("Bounded output uploaded on failure too",I.output.includes("if: always()")&&I.output.includes("if-no-files-found: error")&&I.output.includes("retention-days: 90")&&I.output.includes("path: ${{ runner.temp }}/b-odd-gap-eleven-original-three-outputs"));
  check("Output has one job and no reusable/job override/structural alias",I.output.includes("jobs:\n  extract:")&&(I.output.match(/^  [A-Za-z_][\w-]*:\s*$/gm)||[]).filter(x=>x.trim()==="extract:").length===1&&!/^    uses:|^\s*<<:|^\s*[*&]/m.test(I.output));
  check("Actual parent workflow directory has40 unique files",I.parentDirectory.length===40&&new Set(I.parentDirectory.map(x=>x.path)).size===40&&I.parentDirectory.every(x=>x.type==="file"));
  check("Inventory path set equals actual parent directory",same(I.inventory.entries.map(x=>x.path).sort(),I.parentDirectory.map(x=>x.path).sort()));
  const workflowBindings=[],events=[];
  for(const e of I.inventory.entries) {
    const q=I.parentDirectory.find(x=>x.path===e.path);
    check("Parent directory binding "+e.path,q.sha===e.parent.git_blob&&q.size===e.parent.bytes);
    checkPin("Selected whole workflow "+e.path,e.complete_source,e.selected);
    let original=e.complete_source;
    if(e.path===I.paths.output)original=I.baselines.output;
    if(e.path===I.paths.native)original=I.baselines.native;
    check("Exact parent workflow "+e.path,H.git(original)===q.sha&&H.bytes(original)===q.size);
    const pe=pushEvent(e.complete_source);
    check("Independent branch interpretation "+e.path,same(pe.branches,e.events.branches)&&pe.matches===e.events.matches);
    workflowBindings.push({path:e.path,parent_git:q.sha,selected:pin(e.complete_source),changed:e.changed});
    events.push({path:e.path,events:pe.events,branches:pe.branches,matches:pe.matches});
  }
  check("Only output workflow matches reserved push",same(events.filter(x=>x.matches).map(x=>x.path),[I.paths.output]));
  check("Native workflow is solely manual",same(pushEvent(I.native).events,["workflow_dispatch"]));
  check("Actual workflow delta exactly two retained paths",same(a.files.filter(x=>x.filename.startsWith(".github/workflows/")).map(x=>x.filename).sort(),[I.paths.output,I.paths.native].sort()));
  check("No other parent tree content is changed by added ancestry",a.files.every(f=>m.active_files.includes(f.filename)||f.filename.startsWith(I.verificationDir+"/")));
  check("Candidate-bound owned reservation",I.reservation.id===8107834693&&I.reservation.body.includes(a.sha)&&I.reservation.body.includes(a.commit.tree.sha)&&I.reservation.body.includes(I.branch));
  check("Plan retains future custody and live gates",plan.activation_requirements.length>=8&&plan.custody_after_success.some(x=>x.includes("Independent original custody review"))&&plan.scope.new_Lean_actions===0&&plan.scope.ref_action_from_candidate===false);
  return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,inverses,workflowBindings,events,constants:current,selection:{texts,binaries:bins},policy:pin(I.policySource),reader:pin(I.reader)};
}
