function verifyOwnreceipt(input,G){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(check,condition,detail)=>checks.push({check,result:condition?"PASS":"FAIL",detail});
 const texts=input.texts;for(const [key,p]of Object.entries(input.pins))ck("complete ordinary identity "+key,eq(G.textPin(texts[key]),p),p);
 const json=k=>JSON.parse(texts[k]);
 const c=json("config"),inv=json("inverse"),api=json("api"),contract=json("contract"),term=json("producer_terminal"),reset=json("producer_reset_custody"),bt=json("baseline_terminal"),eb=json("execution_bindings"),handoff=json("producer_handoff");
 const p=texts.publisher,w=texts.workflow,op=texts.baseline_publisher,ow=texts.baseline_workflow;
 ck("fixed ROOT152 parent",c.fixed_parent.commit==="56dfd482dec20793023f53be5616e91c595fec6a"&&c.fixed_parent.tree==="1c0a784894b72a51c2ce7b62cd8c7def5497a12e",c.fixed_parent);
 ck("executed successful source collector baseline",bt.run.head_sha==="c42f5f98baddb0283b03ef2ba86f41df361ab92d"&&bt.run.id===52196506192&&bt.run.conclusion==="success"&&bt.jobs.jobs.length===1&&bt.jobs.jobs[0].id===161408131127&&bt.jobs.jobs[0].conclusion==="success",c.executed_baseline);
 ck("baseline exact controls",input.pins.baseline_publisher.git_blob==="3c68f5b3d70ee0fac319734ab501e65273128bc6"&&input.pins.baseline_workflow.git_blob==="7a2ffda9edbba06ec72fee2d6d1fdd031d8b6dbf","source01 successful collector; not a native or intake generator");
 ck("current producer exact terminal",term.candidate.commit===c.producer.commit&&term.candidate.tree===c.producer.tree&&term.run===c.producer.run&&term.job===c.producer.job&&term.attempt===1&&term.status==="SUCCESS",c.producer);
 ck("producer preserved successful job",term.jobs.jobs.length===1&&term.jobs.jobs[0].id===161471841184&&term.jobs.jobs[0].conclusion==="success",term.jobs.jobs[0]);
 ck("producer author actual runtime paths",handoff.candidate.commit===c.producer.commit&&handoff.branch===c.producer.branch&&handoff.workflow_path===c.producer.workflow,["producer handoff",c.producer.branch,c.producer.workflow]);
 ck("ownreceipt is new singleton selection",c.selected_originals.length===1&&c.selected_originals[0].id===18017722933&&eq(c.explicit_acquisition_order,[18017722933]),c.selected_originals);
 const a=c.selected_originals[0],meta=term.own_artifacts.artifacts[0];
 ck("saved actual ownreceipt metadata",term.own_artifacts.artifacts.length===1&&meta.id===a.id&&meta.name===a.name&&meta.size_in_bytes===10799&&meta.digest==="sha256:877a74cd26dad5c7e00ea59b96c7fc765e73e93e365041f5be961244d384ba0c"&&!meta.expired,meta);
 ck("ownreceipt same producer identity",meta.workflow_run.id===52216383662&&meta.workflow_run.head_sha===c.producer.commit&&meta.workflow_run.head_branch===c.producer.branch,meta.workflow_run);
 ck("selected state unrequested exclusive",a.state==="UNREQUESTED_ROOT_EXCLUSIVE",a.state);
 ck("lost original log never retry qualification",c.producer_ownlog.state==="POSSIBLY_CONSUMED_RESPONSE_LOST_NEVER_RETRY"&&reset.status===c.producer_ownlog.state&&reset.run===c.producer.run&&reset.job===c.producer.job,c.producer_ownlog);
 ck("historical unrequested terminal remains qualified",term.ownlog==="UNREQUESTED_ROOT_EXCLUSIVE"&&c.producer_ownlog.historical_terminal_note.includes("superseded"),"Historical terminal retained unchanged; reset custody supplies current state.");
 ck("ownreceipt preservation authority exact",reset.recovery_artifact.id===a.id&&reset.recovery_artifact.bytes===a.bytes&&reset.recovery_artifact.sha256===a.sha256&&reset.recovery_artifact.state==="UNREQUESTED_ROOT_EXCLUSIVE_RESERVED_FOR_FIRST_OWNRECEIPT_RECOVERY",reset.recovery_artifact);
 ck("consumed archives excluded",eq(c.excluded_originals.map(x=>x.id),[18017381244,18016951464,18016512935]),c.excluded_originals);
 for(const id of c.excluded_originals.map(x=>x.id))ck("excluded original absent from publisher "+id,!p.includes(String(id)),id);
 const generated=eval("("+texts.generator+")")(c,op,ow,G);
 ck("complete publisher regeneration",generated.publisher===p,G.textPin(p));
 ck("complete workflow regeneration",generated.workflow===w,G.textPin(w));
 for(const [kind,baseline,current,expectedGroups,expectedRegions] of [["publisher",op,p,9,12],["workflow",ow,w,5,14]]){
  const groups=inv[kind].groups;ck(kind+" exact disclosed counts",groups.length===expectedGroups&&inv[kind].region_count===expectedRegions&&groups.reduce((s,g)=>s+g.regions.length,0)===expectedRegions,[groups.length,inv[kind].region_count]);
  ck(kind+" trace regenerated independently",eq(generated.trace[kind],groups),kind);
  let s=baseline;
  for(let gi=0;gi<groups.length;gi++){
   const g=groups[gi];ck(kind+" group "+gi+" before identity",eq(G.textPin(s),g.before_pin),g.before_pin);
   for(const [ri,r]of g.regions.entries())ck(kind+" group "+gi+" forward region "+ri,s.slice(r.before_start_utf16,r.before_start_utf16+r.before.length)===r.before,{label:g.label,offset:r.before_start_utf16});
   for(const r of [...g.regions].reverse())s=s.slice(0,r.before_start_utf16)+r.after+s.slice(r.before_start_utf16+r.before.length);
   ck(kind+" group "+gi+" after identity",eq(G.textPin(s),g.after_pin),g.after_pin);
  }
  ck(kind+" full forward exact",s===current,inv.current[kind]);
  for(let gi=groups.length-1;gi>=0;gi--){
   const g=groups[gi];for(const [ri,r]of g.regions.entries())ck(kind+" group "+gi+" inverse region "+ri,s.slice(r.after_start_utf16,r.after_start_utf16+r.after.length)===r.after,{label:g.label,offset:r.after_start_utf16});
   for(const r of [...g.regions].reverse())s=s.slice(0,r.after_start_utf16)+r.before+s.slice(r.after_start_utf16+r.after.length);
   ck(kind+" group "+gi+" reverse identity",eq(G.textPin(s),g.before_pin),g.before_pin);
  }
  ck(kind+" full inverse exact",s===baseline,inv.baseline[kind]);
 }
 ck("nine complete publisher declarations",api.declarations.length===9,api.declarations.map(d=>d.name));
 for(const d of api.declarations){
  for(const [side,s]of [["baseline",op],["current",p]]){const x=d[side];ck(side+" complete declaration "+d.name,s.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin)&&x.header===d.header,x.pin);}
  ck("whole declaration preservation "+d.name,d.name==="main"?d.header==="def main():":d.whole_equal&&d.baseline.text===d.current.text,d.qualification);
 }
 ck("eight generic definitions unchanged",api.declarations.filter(x=>x.whole_equal).length===8,api.whole_unchanged_generic_declarations);
 for(const s of api.complete_spans){ck("whole unchanged span "+s.name,s.whole_equal&&s.baseline.text===s.current.text,s.current.pin);for(const [side,body]of [["baseline",op],["current",p]]){const x=s[side];ck("complete span binding "+side+" "+s.name,body.slice(x.start_utf16,x.end_utf16)===x.text&&eq(G.textPin(x.text),x.pin),x.pin);}}
 const expected='EXPECTED = {\n    18017722933: (10799, "877a74cd26dad5c7e00ea59b96c7fc765e73e93e365041f5be961244d384ba0c", "original_collector_receipt"),\n}';
 ck("exact one-entry EXPECTED dictionary",p.includes(expected),expected);
 ck("explicit Python singleton tuple",p.includes("        for aid in (18017722933,):")&&!p.includes("sorted(EXPECTED)"),api.loop_header);
 ck("singleton descriptor and tuple cover",api.explicit_selected_dictionary.current.text.trim()===expected&&contract.acquisition_cardinality===1&&eq(contract.acquisition_order,[18017722933]),contract.acquisition_order);
 const guards=[
 'if not __debug__: raise RuntimeError("Python optimization is forbidden")',
 'assert os.environ["GITHUB_REPOSITORY"] == REPO','assert os.environ["GITHUB_REF_NAME"] == BRANCH',
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert os.environ["GITHUB_JOB"] == "preserve"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert original["status"] == "completed" and original["conclusion"] == "success"',
 'assert jobs["jobs"][0]["conclusion"] == "success"',
 'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
 'assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN',
 'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) == size and sha(data) == digest',
 'assert path in ("/git/blobs", "/git/trees")',
 'assert path.startswith(("/actions/", "/git/commits/"))',
 'assert isinstance(result["sha"], str) and len(result["sha"]) == 40'
 ];
 for(const g of guards)ck("preserved executable guard "+g,p.includes(g)&&op.includes(g),g);
 for(const g of ['resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','opener.open(req, timeout=45)','r.read(8 * 1024**2 + 1)','assert len(data) <= 8 * 1024**2'])ck("unchanged resource guard "+g,p.includes(g)&&op.includes(g),g);
 const loop=api.complete_spans.find(x=>x.name==="whole_archive_loop_body").current.text;
 ck("raw archive manifest flushed before ZipFile",loop.indexOf("parts_manifest =")<loop.indexOf("            flush()")&&loop.indexOf("            flush()")<loop.indexOf("with zipfile.ZipFile"),"Raw ZIP parts and manifest precede archive interpretation.");
 ck("directory saved before size checks",loop.indexOf('"/archive_directories/"')<loop.indexOf("assert 0 < len(infos)"),"Original directory observation and flush precede guard assertions.");
 ck("all safe ordinary members preserved",loop.includes("for info in infos:")&&loop.includes("raw = z.read(info)")&&loop.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'),"No content filter.");
 for(const g of ['assert name not in names and "\\\\" not in name and "\\0" not in name','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','assert rel.parts and rel.as_posix() == name.rstrip("/")','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'])ck("safe archive path/mode "+g,p.includes(g),g);
 ck("no log endpoint call",!p.includes('"/logs"')&&!p.includes("logs_url"),"Lost-response original log is never acquired.");
 ck("no nested source or native runtime",!p.includes("subprocess")&&!p.includes("lake build")&&!p.includes("lean --")&&!p.includes("os.system"),"Only exact generic collector operations.");
 ck("workflow selected branch",w.includes("branches: ["+c.branch+"]")&&w.includes("'refs/heads/"+c.branch+"'"),c.branch);
 ck("workflow sparse checkout only current publisher",w.includes("          sparse-checkout: |\n            /"+c.publisher_path+"\n          sparse-checkout-cone-mode: false"),c.publisher_path);
 ck("workflow publisher byte/digest guards",w.includes("assert p.stat().st_size == "+G.textPin(p).bytes)&&w.includes("'"+G.textPin(p).sha256+"'"),G.textPin(p));
 ck("workflow current invocation",w.includes("timeout --signal=TERM --kill-after=30s 1260s python3 "+c.publisher_path),c.publisher_path);
 ck("workflow pinned checkout/upload actions",w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),"Exact successful baseline actions.");
 ck("workflow job limits and serialization",w.includes("timeout-minutes: 30")&&w.includes("timeout-minutes: 22")&&w.includes("cancel-in-progress: false")&&w.includes("PYTHONOPTIMIZE: '0'"),"All unchanged.");
 ck("workflow own receipt retained on failure",w.includes("if: always()")&&w.includes("if-no-files-found: error")&&w.includes("retention-days: 90"),"Unchanged ownreceipt preservation.");
 ck("workflow final success guards",w.includes('test "$PUBLISH_OUTCOME" = success')&&w.includes('test "$RECEIPT_OUTCOME" = success')&&w.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"),"No false acceptance.");
 ck("producer actual uploaded ownreceipt path",texts.producer_workflow.includes("name: e8-sixth-carry624-intake-first-diagnostic-collector01-receipt-${{ github.run_id }}-${{ github.run_attempt }}")&&texts.producer_workflow.includes("path: ${{ runner.temp }}/e8-sixth-carry624-intake-first-diagnostic-collector01/PUBLICATION_RECEIPT.json"),contract.known_producer_upload);
 ck("producer inner diagnostics not re-acquired",c.excluded_originals[0].state.startsWith("CONSUMED_FOREVER")&&c.excluded_originals[1].state.startsWith("CONSUMED_FOREVER"),"Only the previously untouched ownreceipt archive is selected.");
 ck("no successful intake or actual625 claim",c.actual625===null&&contract.actual625===null&&contract.recovered_publication===null&&!contract.native_acceptance,contract.runtime_receipt_field_checks);
 for(const b of eb.bindings)ck("exact executed canonical path "+b.key,b.entry.type==="blob"&&b.entry.mode==="100644"&&b.chain.at(-1).entry.sha===b.entry.sha,{path:b.path,git_blob:b.entry.sha,chain:b.chain});
 ck("source-only action boundary",Object.values(c.actions).every(x=>x===0)&&contract.root_exclusive.activation&&contract.root_exclusive.originals&&contract.root_exclusive.runtime&&contract.root_exclusive.refs,c.actions);
 return{schema:"p196.e8.sixth-ownreceipt-recovery.static-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS_COMPLETE_SOURCE_ONLY_CONTROLS":"FAIL",check_count:checks.length,checks};
}
