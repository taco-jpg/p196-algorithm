function utf8Bytes(s) {
  const out=[];
  for (const ch of s) {
    const n=ch.codePointAt(0);
    if (n>=0xd800 && n<=0xdfff) throw Error("unpaired surrogate");
    if(n<0x80)out.push(n);
    else if(n<0x800)out.push(0xc0|(n>>>6),0x80|(n&63));
    else if(n<0x10000)out.push(0xe0|(n>>>12),0x80|((n>>>6)&63),0x80|(n&63));
    else out.push(0xf0|(n>>>18),0x80|((n>>>12)&63),0x80|((n>>>6)&63),0x80|(n&63));
  }
  return out;
}
function sha1Bytes(bytes){
  const data=bytes.slice(),bits=bytes.length*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(let n=24;n>=0;n-=8)data.push((hi>>>n)&255);
  for(let n=24;n>=0;n-=8)data.push((lo>>>n)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let pos=0;pos<data.length;pos+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++){const p=pos+4*i;w[i]=(data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3];}
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const z=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=z;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(n=>(n>>>0).toString(16).padStart(8,"0")).join("");
}
function gitIdentity(s) {
  const bytes=utf8Bytes(s);
  return {git_blob:sha1Bytes(utf8Bytes("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length};
}
function verifyFiveRowDiagnostic(input) {
 const checks=[];function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error("FAIL "+name);}
 function same(a,b){const c=x=>Array.isArray(x)?x.map(c):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,c(x[k])])):x;return JSON.stringify(c(a))===JSON.stringify(c(b));}
 const files=Object.fromEntries(input.inverse.files.map(r=>[r.path.slice(input.inverse.packet.length+1),r]));
 check("Six complete file pairs",Object.keys(files).length===6);
 let stages=0;
 for(const [name,row]of Object.entries(files)){
  check(name+": complete byte identities",same(gitIdentity(row.before.text),{git_blob:row.before.git_blob,bytes:row.before.bytes})&&same(gitIdentity(row.after.text),{git_blob:row.after.git_blob,bytes:row.after.bytes}));
  let s=row.before.text;
  for(const step of row.stages){
   check(name+": exact predecessor",same(gitIdentity(s),step.from));
   if(step.creation){check(name+": empty creation",s===""&&step.before==="");s=step.after;}
   else{check(name+": one exact positioned block",s.indexOf(step.before)===step.offsets[0]&&s.split(step.before).length===2);s=s.replace(step.before,step.after);}
   check(name+": exact successor",same(gitIdentity(s),step.to));stages++;
  }
  check(name+": whole forward",s===row.after.text);
  for(const step of [...row.stages].reverse()){
   if(step.creation){check(name+": creation inverse body",s===step.after);s="";}
   else{const at=step.offsets[0];check(name+": exact inverse span",s.slice(at,at+step.after.length)===step.after);s=s.slice(0,at)+step.before+s.slice(at+step.after.length);}
   check(name+": inverse predecessor",same(gitIdentity(s),step.from));
  }
  check(name+": whole inverse",s===row.before.text);
 }
 check("Seven whole-file stages",stages===7&&input.inverse.stage_count===7);
 check("Exact vetted pure-byte utility",gitIdentity(input.byte_utility).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const bytes=Function(input.byte_utility+";return P196RawDataBytes;")();
 const baseline=files["Baseline.lean.txt"].after.text,eager=files["EagerKey.lean.txt"].after.text;
 const controller=files["diagnose.py"].after.text,workflow=files["workflow.yml"].after.text;
 const manifest=JSON.parse(files["manifest.json"].after.text),activation=JSON.parse(files["activation.json"].after.text);
 for(const source of manifest.sources){
  const s=files[source.path].after.text,actual=bytes.rawIdentity(bytes.utf8Encode(s));
  check(source.name+": exact original SHA/Git/bytes",actual.bytes===source.bytes&&actual.sha256===source.sha256&&actual.computed_git_blob===source.computed_git_blob);
  check(source.name+": sole Std import",same((s.match(/^import .+$/gm)||[]),["import Std"]));
  check(source.name+": exact fixed cell theorem",s.includes(input.cell_statement));
  check(source.name+": full afterTail2 declarations retained",(s.match(/^(?:private )?def afterTail2/gm)||[]).length===256);
 }
 const tree=s=>s.slice(s.indexOf("private def afterTail2"),s.indexOf("/-- Exact first failing closed cell"));
 check("Whole saved afterTail2 tree bytes identical",tree(baseline)!==""&&tree(baseline)===tree(eager));
 check("Eager search contrast explicit",eager.includes("forceNat (stateKey s)")&&!baseline.includes("forceNat (stateKey s)"));
 check("No original source mutation",files["Baseline.lean.txt"].after.git_blob==="f71494dfba353bfcfab6104d17debb1ac07f2627"&&files["EagerKey.lean.txt"].after.git_blob==="0377f81cafff3e2c0c74cce2f436dd273d3e53d9");
 check("Controller self pin and manifest pin coupled",manifest.controller_source_git_blob===files["diagnose.py"].after.git_blob&&activation.manifest_git_blob===files["manifest.json"].after.git_blob);
 check("Inactive activation fields",activation.enabled===false&&activation.base_commit===null&&activation.request_id===null);
 check("Single packet-only activation trigger",workflow.match(/    paths:\n([\s\S]*?)permissions:/)[1].trim()==="- "+manifest.packet+"/activation.json");
 check("Own branch only",workflow.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&controller.includes('os.environ["GITHUB_REF"] == "refs/heads/" + EXPECTED["branch"]'));
 check("Attempt one only",workflow.includes("if: github.run_attempt == 1")&&controller.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 check("Explicit activation changes only two paths",workflow.includes("changed <= {activation_path, workflow_path}")&&workflow.includes('parent == activation["base_commit"]'));
 check("Four exact inputs pinned before first command",Object.entries(input.workflow_pins).every(([name,pin])=>workflow.includes(JSON.stringify(name)+": "+JSON.stringify(pin))));
 check("AST parse is deferred to the workflow before import",workflow.includes('ast.parse(raw.decode("utf-8"), filename=name)')&&!controller.includes("import diagnose"));
 check("All pinned inputs retained before toolchain install",workflow.indexOf('(output / "inputs" / name).write_bytes(raw)')<workflow.indexOf("toolchain install"));
 check("Lean4.19 and exact compiler line pinned",manifest.toolchain==="leanprover/lean4:v4.19.0"&&manifest.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&controller.includes('read_text().strip() == EXPECTED["compiler_version"]'));
 check("Exact70CPU90wall8GiB per source",same([manifest.limits.source_cpu_seconds,manifest.limits.source_wall_seconds,manifest.limits.virtual_memory_bytes],[70,90,8589934592]));
 check("CPU and address-space limits enforced in child",controller.includes("resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))")&&controller.includes("resource.setrlimit(resource.RLIMIT_AS, (memory, memory))")&&controller.includes("preexec_fn=limits"));
 check("Default stack measured but not changed",controller.includes("resource.getrlimit(resource.RLIMIT_STACK)")&&!controller.includes("setrlimit(resource.RLIMIT_STACK")&&!workflow.includes("ulimit -s"));
 check("Exact -j1 source command",controller.includes('["elan", "run", EXPECTED["toolchain"], "lean", "-j1", str(local)]'));
 check("No output object arguments",!controller.includes('"-o"')&&!controller.includes('"-i"')&&controller.includes('observation["unexpected_output_paths"] == []'));
 check("No project import environment",controller.includes('("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")')&&controller.includes('env.pop(name, None)'));
 check("Outer240-second controller ceiling",manifest.limits.controller_wall_seconds===240&&workflow.includes("timeout --kill-after=10s 240 python3 -B"));
 check("Owned process session",controller.includes("start_new_session=True"));
 check("Source wait uses absolute90-second deadline",controller.includes("process.wait(timeout=max(0.0, start + wall_seconds - time.monotonic()))"));
 check("Cleanup also covers surviving descendants after leader exit",controller.includes("residual = leader_finished and group_exists(process.pid)")&&controller.includes("if group_exists(process.pid):\n                    try:\n                        os.killpg(process.pid, signal.SIGKILL)"));
 check("Cleanup in finally before log hashing",controller.indexOf("finally:\n            run_elapsed")<controller.indexOf('"log": file_record(path)')&&controller.includes('process.wait(timeout=max(0.01, deadline - time.monotonic()))'));
 check("External interruption kills owned group",controller.includes("def interrupt(signum, _frame):\n    if ACTIVE is not None:")&&controller.includes("os.killpg(ACTIVE.pid, signal.SIGKILL)"));
 check("Logs are full merged direct files",controller.includes('with path.open("wb") as log:')&&controller.includes("stdout=log")&&controller.includes("stderr=subprocess.STDOUT")&&!controller.includes("subprocess.PIPE"));
 check("Observed exit codes remain actual",controller.includes('"returncode": process.returncode if process else None')&&controller.includes('result["termination_signal"] = -result["returncode"]'));
 check("Timeout is an observed exception only",controller.includes("except subprocess.TimeoutExpired:\n                timed_out = True")&&!controller.includes("OUT_OF_MEMORY")&&!controller.includes("stack overflow cause"));
 check("Both ordinary failures still collected",!controller.includes('assert observation["returncode"] == 0')&&controller.includes('report["cases"].append(observation)')&&controller.includes('assert len(report["cases"]) == 2'));
 check("Collection is not theorem or global acceptance",controller.includes('"theorem_acceptance": False, "global_p196_acceptance": False')&&controller.includes("Collection completion is not theorem acceptance"));
 check("Partial interrupted report retained",controller.includes('report["status"] = "DIAGNOSTIC_INCOMPLETE"')&&controller.includes("finally:\n        save_report(report)"));
 check("No source-output mutation hidden",controller.includes('observation["source_after"] == observation["source_before"]')&&controller.includes('"Unexpected output objects/files retained"'));
 check("Exact49152 and8MiB export",manifest.raw_export.chunk_bytes===49152&&manifest.raw_export.max_file_bytes===8388608&&controller.includes("stream.read(49152)"));
 check("Lossless export keeps raw and ASCII identities",controller.includes('"raw": record_bytes(raw)')&&controller.includes('"transport": record_bytes(encoded)')&&controller.includes('"json_reserialized": False'));
 check("Oversize files remain complete artifacts",controller.includes('"status": "ARTIFACT_ONLY"')&&controller.includes('"complete_artifact_retained": True')&&!controller.includes("unlink("));
 check("Missing logs are explicit",controller.includes('"status": "UNAVAILABLE_NOT_CREATED"'));
 check("Full raw/report/version/both logs selected",same(manifest.raw_export.files,["report.json","version.log","baseline.log","eager.log","toolchain-install.log"]));
 check("Upload always preserves every output",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("if-no-files-found: error"));
 check("No parent artifacts or proof replay",same(manifest.parent_artifacts,[])&&manifest.accepted_proof_replays===0&&!workflow.includes("download-artifact")&&!controller.includes("tools/verify.py")&&!controller.includes("lake build"));
 check("No registry or canonical configuration write",!controller.includes("registry.json")&&!controller.includes("kernel-replay-ok")&&!workflow.includes("/lean/"));
 check("Only read permission",workflow.includes("contents: read")&&!workflow.includes("contents: write")&&!workflow.includes("actions: write"));
 check("No workflow dispatch or broader triggers",!workflow.includes("workflow_dispatch")&&!workflow.includes("pull_request")&&!workflow.includes("schedule:"));
 check("No source execution by author",same(input.actions,{python_execution:false,lean_execution:false,provider_acquisition:false,ref_mutation:false,new_census:false}));
 return {schema:"p196-five-row-key-diagnostic-author-checks-v1",status:"PASS_SOURCE_ONLY",count:checks.length,checks,scope:{sources:2,Std_only:true,file_pairs:6,stages:7,positions:7,parent_artifacts:0,accepted_replays:0,theorem_acceptance:false},actions:input.actions,limitation:"Source/literal/interface checks only. Python AST, process behavior, Lean outcomes and workflow execution remain unexecuted; root owns full review and activation."};
}
