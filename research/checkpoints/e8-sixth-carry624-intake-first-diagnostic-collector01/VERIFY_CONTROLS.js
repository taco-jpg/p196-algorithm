(function verifyCollector(input,G){
  const checks=[];function ok(check,test,detail){checks.push({check,result:test?"PASS":"FAIL",detail});if(!test)throw Error(check);}
  const T=input.texts;for(const [k,p]of Object.entries(input.pins)){ok("complete text identity "+k,JSON.stringify(G.textPin(T[k]))===JSON.stringify(p),p);}
  const cfg=JSON.parse(T.config),api=JSON.parse(T.api),inv=JSON.parse(T.inverse),contract=JSON.parse(T.contract),binding=JSON.parse(T.execution_bindings),terminal=JSON.parse(T.terminal);
  const s=T.publisher,w=T.workflow,b=T.baseline_publisher,bw=T.baseline_workflow;
  ok("sole fixed ROOT151 author parent",cfg.fixed_parent.commit==="e46bcbb9418d402b3a57fd15c2abf9d7b1104299"&&cfg.fixed_parent.tree==="2dc3a18798834bf4ba24b0bca2a1a6b5cd66b601",cfg.fixed_parent);
  ok("fresh parent commit binding",binding.fixed_parent.sha===cfg.fixed_parent.commit&&binding.fixed_parent.tree.sha===cfg.fixed_parent.tree,cfg.fixed_parent);
  const baseline=binding.baseline;
  ok("actually executed successful baseline",baseline.fresh_commit.sha===cfg.baseline.head&&baseline.fresh_commit.tree.sha===cfg.baseline.tree&&baseline.run_metadata.head_sha===cfg.baseline.head&&baseline.run_metadata.id===cfg.baseline.run&&baseline.run_metadata.status==="completed"&&baseline.run_metadata.conclusion==="success"&&baseline.run_metadata.run_attempt===1,cfg.baseline);
  ok("baseline unique successful job",baseline.jobs_metadata.jobs.length===1&&baseline.jobs_metadata.jobs[0].id===cfg.baseline.job&&baseline.jobs_metadata.jobs[0].conclusion==="success",{run:cfg.baseline.run,job:cfg.baseline.job});
  ok("baseline exact executable source",baseline.publisher_binding.entry.sha===G.textPin(b).git_blob&&baseline.workflow_binding.entry.sha===G.textPin(bw).git_blob,{publisher:G.textPin(b),workflow:G.textPin(bw)});
  ok("failed producer exact terminal",terminal.candidate.commit===cfg.producer.head&&terminal.candidate.tree===cfg.producer.tree&&terminal.run===cfg.producer.run&&terminal.job===cfg.producer.job&&terminal.attempt===1&&terminal.status==="FAILURE",cfg.producer);
  ok("failed producer exact fresh commit",binding.producer.fresh_commit.sha===cfg.producer.head&&binding.producer.fresh_commit.tree.sha===cfg.producer.tree,cfg.producer);
  ok("failed producer unique job",terminal.jobs.jobs.length===1&&terminal.jobs.jobs[0].id===cfg.producer.job&&terminal.jobs.jobs[0].conclusion==="failure",terminal.jobs.jobs[0].id);
  for(const node of binding.complete_nodes)ok("canonical input tree "+node.sha,!node.truncated&&G.treeHash(node.tree)===node.sha,{entries:node.tree.length});
  const nodes=new Map(binding.complete_nodes.map(n=>[n.sha,n]));
  for(const [label,row]of [["baseline publisher",baseline.publisher_binding],["baseline workflow",baseline.workflow_binding],["producer workflow",binding.producer.workflow_binding],["producer wrapper",binding.producer.wrapper_binding],["producer plan",binding.producer.plan_binding]]){
    let sha=label.startsWith("baseline")?cfg.baseline.tree:cfg.producer.tree;
    for(const c of row.chain){ok(label+" exact path component "+c.component,c.tree===sha&&nodes.get(sha).tree.some(e=>e.path===c.component&&e.sha===c.entry.sha&&e.mode===c.entry.mode&&e.type===c.entry.type),c.entry);sha=c.entry.sha;}
    ok(label+" exact complete leaf",sha===row.entry.sha&&row.entry.type==="blob"&&row.entry.mode==="100644",row.entry);
  }
  ok("exact receipt first and metadata second",JSON.stringify(cfg.download_order)==="[18017381244,18016951464]"&&JSON.stringify(cfg.selected.map(a=>a.id))===JSON.stringify(cfg.download_order),cfg.selected);
  ok("explicit order differs from numeric order",cfg.download_order[0]>cfg.download_order[1],cfg.download_order);
  const expected=[{id:18017381244,bytes:450,sha256:"23d19e52f2f317d07eeb06540e4e9c43a997bbde49c9cad5056e20b4b3179c4a"},{id:18016951464,bytes:163424,sha256:"600d41ef0290b8ecac66ff5a68e0c367309f1fb06bfb6f363a3e0a0484dba182"}];
  for(const [i,e]of expected.entries()){
    const a=cfg.selected[i],orig=terminal.artifacts.artifacts.find(a=>a.id===e.id);
    ok("exact selected archive "+e.id,a.id===e.id&&a.bytes===e.bytes&&a.sha256===e.sha256&&a.name===orig.name&&orig.size_in_bytes===a.bytes&&orig.digest==="sha256:"+a.sha256&&!orig.expired&&orig.workflow_run.id===cfg.producer.run&&orig.workflow_run.head_sha===cfg.producer.head,a);
    ok("source exact artifact tuple "+e.id,s.includes(a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'")'),a);
  }
  ok("large incomplete archive excluded",cfg.excluded.length===1&&cfg.excluded[0].id===18016512935&&cfg.excluded[0].bytes===5669652394&&!s.includes("18016512935")&&!w.includes("18016512935"),cfg.excluded);
  for(const [name,old,now]of [["publisher",b,s],["workflow",bw,w]]){
    const family=inv[name];ok(name+" baseline inverse pin",JSON.stringify(G.textPin(old))===JSON.stringify(family.baseline),family.baseline);ok(name+" current inverse pin",JSON.stringify(G.textPin(now))===JSON.stringify(family.current),family.current);
    let text=old;
    for(const group of family.groups){
      ok(name+" forward before "+group.id,JSON.stringify(G.textPin(text))===JSON.stringify(group.before_pin),group.before_pin);
      for(const r of [...group.regions].reverse()){ok(name+" exact old region "+group.id+" "+r.before_offset_utf16,text.slice(r.before_offset_utf16,r.before_offset_utf16+r.before.length)===r.before,{before:r.before,after:r.after});text=text.slice(0,r.before_offset_utf16)+r.after+text.slice(r.before_offset_utf16+r.before.length);}
      ok(name+" forward after "+group.id,JSON.stringify(G.textPin(text))===JSON.stringify(group.after_pin),group.after_pin);
    }
    ok(name+" full forward identity",text===now,G.textPin(text));
    for(const group of [...family.groups].reverse()){for(const r of [...group.regions].reverse()){ok(name+" exact reverse region "+group.id+" "+r.after_offset_utf16,text.slice(r.after_offset_utf16,r.after_offset_utf16+r.after.length)===r.after,{before:r.before,after:r.after});text=text.slice(0,r.after_offset_utf16)+r.before+text.slice(r.after_offset_utf16+r.after.length);}}
    ok(name+" full reverse identity",text===old,G.textPin(text));
  }
  const generated=eval(T.generator)(b,bw,cfg,G);
  ok("independent complete generator publisher",generated.publisher===s,G.textPin(s));ok("independent complete generator workflow",generated.workflow===w,G.textPin(w));ok("independent complete inverse record",JSON.stringify(generated.inverse)===JSON.stringify(inv),G.textPin(T.inverse));
  ok("exact disclosed group counts",inv.publisher.groups.length===9&&inv.workflow.groups.length===5,{publisher:9,workflow:5});
  ok("exact changed region counts",inv.publisher.groups.reduce((n,g)=>n+g.regions.length,0)===12&&inv.workflow.groups.reduce((n,g)=>n+g.regions.length,0)===14,{publisher:12,workflow:14});
  function decls(text){const m=[...text.matchAll(/^(?:class|def) ([A-Za-z_]\w*)[^\n]*\n/gm)];return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:text.indexOf('\nif __name__ == "__main__":',x.index);if(end<0)end=text.length;return{name:x[1],text:text.slice(x.index,end),start:x.index,end,header:x[0].trimEnd()};});}
  const bd=decls(b),nd=decls(s);ok("complete nine top-level declarations",bd.length===9&&nd.length===9&&api.top_level_declarations.length===9,nd.map(x=>x.name));
  for(let i=0;i<nd.length;i++){const x=nd[i],a=api.top_level_declarations[i];ok("full declaration API "+x.name,a.name===x.name&&a.current.text===x.text&&a.baseline.text===bd[i].text&&a.current.start_utf16===x.start&&a.current.end_utf16===x.end&&JSON.stringify(a.current.pin)===JSON.stringify(G.textPin(x.text)),{name:x.name,pin:a.current.pin});ok("unchanged public Python signature "+x.name,x.header===bd[i].header,x.header);if(x.name!=="main")ok("complete generic body exact "+x.name,x.text===bd[i].text,G.textPin(x.text));}
  for(const x of api.complete_spans){ok("complete current span binding "+x.name,s.slice(x.current.start_utf16,x.current.end_utf16)===x.current.text&&JSON.stringify(G.textPin(x.current.text))===JSON.stringify(x.current.pin),x.current.pin);ok("complete baseline span binding "+x.name,b.slice(x.baseline.start_utf16,x.baseline.end_utf16)===x.baseline.text&&JSON.stringify(G.textPin(x.baseline.text))===JSON.stringify(x.baseline.pin),x.baseline.pin);ok("complete span preservation "+x.name,x.name==="original_failure_guards"?x.current.text.replaceAll("e8-sixth-after-carry624-intake01","e8-core02-after-crop623-intake01")===x.baseline.text:x.current.text===x.baseline.text,{identity_only_qualification:x.name==="original_failure_guards"});}
  const snippets=[
    ['debug guard','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
    ['attempt guard','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
    ['event guard','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
    ['job guard','assert os.environ["GITHUB_JOB"] == "preserve"'],
    ['unique first run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
    ['failed original status','assert original["status"] == "completed" and original["conclusion"] == "failure"'],
    ['failed original job','assert jobs["jobs"][0]["conclusion"] == "failure"'],
    ['only immutable API writes','assert path in ("/git/blobs", "/git/trees")'],
    ['artifact digest','assert a["digest"] == "sha256:" + digest'],
    ['artifact head','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD'],
    ['download bound','assert len(data) <= size'],
    ['download final identity','assert len(data) == size and sha(data) == digest'],
    ['no retry exception','raise RuntimeError("GitHub API returned status " + str(err.code)) from None'],
    ['no redirect credentials','urllib.request.Request(url, headers={"User-Agent": "e8-exact-artifact-reader"})'],
    ['opaque parts','if origin.get("opaque_original_zip"): text = None'],
    ['member count','assert 0 < len(infos) <= 10000'],
    ['expanded cap','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
    ['regular file cap','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
    ['mode and encryption','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],
    ['path traversal','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
    ['all regular members','raw = z.read(info)'],
    ['member length','assert len(raw) == info.file_size'],
    ['zero commit ref proof calls','"commit_writes": 0, "ref_writes": 0'],
    ['one CPU','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
    ['one GiB','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
    ['600 CPU seconds','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
    ['1200 wall seconds','signal.setitimer(signal.ITIMER_REAL, 1200)'],
    ['4MiB archive part','PART = 4 * 1024**2'],
    ['512MiB expansion','MAX_EXPANDED = 512 * 1024**2'],
    ['64MiB regular member','MAX_MEMBER = 64 * 1024**2'],
    ['1MiB streamed reads','b = r.read(1024**2)'],
    ['failure receipt','status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"']
  ];for(const [id,code]of snippets)ok("preserved runtime predicate "+id,b.includes(code)&&s.includes(code),code);
  const loop=api.complete_spans.find(x=>x.name==="complete_archive_loop_body").current.text;
  ok("raw bytes and manifest flushed before ZIP open",loop.indexOf("flush()")<loop.indexOf("with zipfile.ZipFile")&&loop.indexOf('OPAQUE_ORIGINAL_ARCHIVE_PRESERVED')<loop.indexOf("with zipfile.ZipFile"),{raw_before_parse:true});
  ok("directory observation flushed before size checks",loop.indexOf("flush()",loop.indexOf("directory = "))<loop.indexOf("assert 0 < len(infos)"),{directory_before_guards:true});
  ok("every safe ordinary member preserved without status filter",loop.includes('for info in infos:')&&loop.includes('raw = z.read(info)')&&loop.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,')&&!loop.includes("json.loads")&&!loop.includes("ACTUAL_UPLOAD")&&!loop.includes("packed"),{semantic_filtering:false});
  ok("no producer log endpoint",!s.includes("/logs")&&!w.includes("/logs"),{producer_log:"CONSUMED_FOREVER"});
  ok("no success intake or packed requirement",!s.includes("ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS")&&!s.includes("actual625")&&!s.includes("original_sixth_native_retried"),{receipt_preservation:"verbatim"});
  const paths=[...w.matchAll(/^            \/(research\/[^\n]+)$/gm)].map(m=>m[1]);ok("single exact sparse runtime consumer",paths.length===1&&paths[0]===cfg.controls_directory+"/publish_original_artifacts.py",paths);
  ok("workflow exact publisher bytes and digest",w.includes("p.stat().st_size == "+G.textPin(s).bytes)&&w.includes(G.textPin(s).sha256),G.textPin(s));
  for(const code of ["ast.parse(p.read_text(encoding='utf-8'))","assert p.is_file() and not p.is_symlink()","timeout --signal=TERM --kill-after=30s 1260s python3","timeout-minutes: 30","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"])ok("unchanged workflow gate "+code,bw.includes(code)&&w.includes(code),code);
  const pw=T.producer_workflow,wrapper=T.producer_wrapper,plan=JSON.parse(T.producer_plan);
  ok("exact producer workflow code binding",binding.producer.workflow_pin.git_blob===G.textPin(pw).git_blob&&binding.producer.wrapper_pin.git_blob===G.textPin(wrapper).git_blob&&binding.producer.plan_pin.git_blob===G.textPin(T.producer_plan).git_blob,binding.producer.workflow_pin);
  ok("producer wrapper selected by plan",plan.runner.sha256===G.textPin(wrapper).sha256&&plan.runner.bytes===G.textPin(wrapper).bytes,plan.runner);
  ok("producer exact ownreceipt field",pw.includes("original_sixth_native_retried=False")&&T.producer_saved_raw.includes("original_sixth_native_retried=False"),"original_sixth_native_retried=False");
  ok("producer failed metadata status preserved",pw.includes("'FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE'")&&contract.scope.producer_receipt_changed===false,contract.scope);
  ok("current consumed-log supersedes old terminal snapshot",terminal.ownlog==="UNREQUESTED_ROOT_EXCLUSIVE"&&cfg.producer_log_state==="CONSUMED_FOREVER_SAVED_ORDINARY_TEXT_ONLY"&&contract.producer_log.state===cfg.producer_log_state,contract.producer_log);
  ok("saved failure identifies child only",T.producer_saved_raw.includes("Metadata command failed: fixed-after622")&&T.producer_saved_raw.includes('line 725')&&T.producer_saved_raw.includes('line 192'),"actual inner error remains unknown");
  const actualDecls=decls(wrapper);for(const [key,name]of [["complete_command","command"],["complete_intake","intake"]])ok("full producer diagnostic function "+name,api.producer_diagnostic_api[key].text===actualDecls.find(d=>d.name===name).text,api.producer_diagnostic_api[key].pin);
  ok("saved command stderr path and exit receipt",wrapper.includes('prefix = c["evidence"] / (c["phase"] + "-" + label)')&&wrapper.includes('prefix.with_suffix(".stderr.log").open("xb")')&&wrapper.includes('write_json(prefix.with_suffix(".json"), record)')&&wrapper.includes('command(c, "fixed-after622"'),api.producer_diagnostic_api.expected_diagnostic_members);
  ok("actual producer upload includes full evidence",pw.includes("${{ runner.temp }}/e8-sixth-after-carry624-intake01/evidence/**")&&pw.includes("include-hidden-files: true"),"all safe ordinary files selected by unchanged collector");
  ok("diagnostic archive expansion remains unknown",contract.scope.actual_archive_members===null&&contract.scope.actual_child_error===null&&contract.scope.actual_successor_input===null,contract.scope);
  for(const [k,v]of Object.entries(contract.actions))ok("author authority boundary "+k,v===0,v);
  return{schema:"p196.e8.sixth-failed-intake-metadata-collector.author-static-checks.v1",status:"PASS_SOURCE_ONLY_NOT_INVOKED",check_count:checks.length,checks};
})
