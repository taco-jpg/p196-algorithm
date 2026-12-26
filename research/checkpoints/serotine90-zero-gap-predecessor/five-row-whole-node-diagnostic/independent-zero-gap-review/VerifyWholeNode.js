function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}
function pyConstants(source){
  const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
  for(let i=0;i<ms.length;i++){
    const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();
    out[m[1]]=JSON.parse(raw);
  }
  return out;
}
function splitHeader(header){
  const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);
  if(!lead)throw Error("Missing theorem");
  const names=[];let i=lead[0].length;
  while(i<header.length){
    while(/\s/.test(header[i]||""))i++;
    if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim()};
    if(header[i]!=="(")throw Error("Unexpected binder "+i);
    const start=++i;let depth=1;
    for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
    if(depth)throw Error("Unbalanced binder");
    const body=header.slice(start,i-1),colon=body.indexOf(":");
    if(colon<1)throw Error("Missing binder type");
    names.push(...body.slice(0,colon).trim().split(/\s+/));
  }
  throw Error("No theorem result");
}
function runPair(before,after,stages){
  let f=before;
  for(const s of stages){
    if(gitBlob(f)!==s.before_git_blob)throw Error("Stage before "+s.label);
    if(s.occurrences!==s.positions.length)throw Error("Stage count "+s.label);
    for(const p of [...s.positions].reverse()){
      if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("Stage old "+s.label);
      f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);
    }
    if(gitBlob(f)!==s.after_git_blob)throw Error("Stage after "+s.label);
  }
  if(f!==after)throw Error("Full forward");
  let b=after;
  for(const s of [...stages].reverse()){
    if(gitBlob(b)!==s.after_git_blob)throw Error("Reverse before");
    const delta=s.new_text.length-s.old_text.length,positions=s.positions.map((p,i)=>p+i*delta);
    for(const p of [...positions].reverse()){
      if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("Inverse new "+s.label);
      b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);
    }
    if(gitBlob(b)!==s.before_git_blob)throw Error("Reverse after");
  }
  if(b!==before)throw Error("Full inverse");
  return true;
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}

function reviewWholeNode(I) {
 const checks=[];
 function ok(name,pass,evidence){if(!pass)throw new Error("FAIL "+name);checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});}
 function eq(name,a,b){ok(name,JSON.stringify(a)===JSON.stringify(b));}
 function count(s,n){return s.split(n).length-1;}
 function decl(s,m){const start=s.indexOf(m);if(start<0)throw new Error("missing "+m);const x=s.indexOf("\n\n",start),end=x<0?s.length:x;return{start,end,body:s.slice(start,end)};}
 function tree(s){const start=s.indexOf("private def afterTail2_"),m="def afterTail2 : StateTree := afterTail2_root\n",end=s.indexOf(m,start)+m.length;if(start<0||end<m.length)throw new Error("tree");return{start,end,body:s.slice(start,end)};}
 function expected(s){const start=s.indexOf("EXPECTED = ")+11,end=s.indexOf("\nPACKET = ",start);return JSON.parse(s.slice(start,end).replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true").replace(/\bNone\b/g,"null"));}
 const pins={old_baseline:"f71494dfba353bfcfab6104d17debb1ac07f2627",old_eager:"0377f81cafff3e2c0c74cce2f436dd273d3e53d9",baseline:"acb0108522ebaf3535c37e67cfef29a1b4128aa7",eager:"2cae396564280dd4db310df50b2361b55e9dfa47",old_controller:"013bbdbb9c6cccc597a8ebdd0cd77598be188ecd",controller:"e5c24cd10422f77edeeb47627b1fc95c410508a9",manifest:"8ec9cce292676b208604e3c319c159922154756e",original_certificate:"0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b",original246_report:"9b1415840a584bee5bb59bf51b34d50593063bf7",original246_evidence:"c70d1094353f08ec9569f1951ce140397424eeb7",workflow:"c954e1c663d1e4a71f4b030d8c111f3fb1654985",old_workflow:"863040cf75436ec5ec5608ed83d17ac84f8469fe",activation:"d828354404089bb3982a949bbc26974bc1a6cc54",inverse:"eb5438d40960b4c949d92d9b3ad00fcad1ebf8c5"};
 for(const[k,p]of Object.entries(pins))ok("exact input identity "+k,gitBlob(I[k])===p);
 const vectors=[["","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"],["abc","ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"],["abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq","248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"]];
 for(const[s,h]of vectors)ok("ordinary SHA256 vector "+s.length,sha256Text(s)===h);
 const raw=JSON.parse(I.original246_report),obs=JSON.parse(I.original246_evidence);
 ok("actual246 raw report SHA256",sha256Text(I.original246_report)===obs.raw_files["report.json"].sha256);
 eq("actual246 two observations",raw.cases.map(x=>x.name),["baseline","eager"]);
 for(let i=0;i<2;i++){
  const c=raw.cases[i];
  ok("actual246 literal exit0 "+c.name,c.returncode===0&&c.lean_exit_zero===true&&!c.wall_timeout&&c.exception===null);
  ok("actual246 source unchanged "+c.name,c.source_before.computed_git_blob===pins["old_"+c.name]&&JSON.stringify(c.source_before)===JSON.stringify(c.source_after));
  ok("actual246 no theorem credit "+c.name,c.theorem_acceptance===false);
  ok("actual246 owned cleanup "+c.name,c.cleanup.parent_reaped&&c.cleanup.group_absent&&!c.cleanup.residual_group_after_leader_exit);
  eq("actual246 measured duration "+c.name,c.run_elapsed_seconds,obs.observations[i].run_elapsed_seconds);
 }
 ok("prior outcomes establish no repair",obs.status==="BOTH_ISOLATED_SOURCES_COMPILE_ORIGINAL_FAILURE_NOT_REPRODUCED"&&obs.full_certificate_accepted===false);
 const t=tree(I.original_certificate),td=decl(I.original_certificate,"private def afterTail1_rootLRLLRLLRL :"),tp=decl(I.original_certificate,"private theorem tail_2_afterTail1_rootLRLLRLLRL_ok :");
 eq("complete target tree84404 bytes",utf8(t.body).length,84404);
 ok("complete tree component identity",gitBlob(t.body)==="0a8c13406a4812e4fa7691aff70db5450632d3a6");
 eq("original private proof starts35029",I.original_certificate.slice(0,tp.start).split("\n").length,35029);
 eq("original private proof ends35043",I.original_certificate.slice(0,tp.end).split("\n").length,35043);
 eq("all four literal cell obligations",count(tp.body,"by apply cellCheck_from_columns afterTail2 17 keepAll"),4);
 eq("all four kernel decide terms",count(tp.body,"<;> decide +kernel"),4);
 for(const k of ["baseline","eager"]){
  const s=I[k],old=I["old_"+k],nt=tree(s),ot=tree(old);
  eq("unchanged full earlier prefix "+k,s.slice(0,nt.end),old.slice(0,ot.end));
  eq("exact whole target tree "+k,nt.body,t.body);
  eq("exact original private definition "+k,decl(s,"private def afterTail1_rootLRLLRLLRL :").body,td.body);
  eq("exact original full private theorem "+k,decl(s,"private theorem tail_2_afterTail1_rootLRLLRLLRL_ok :").body,tp.body);
  ok("direct public alias "+k,s.includes("theorem diagnostic_complete_first_failing_node :\n    allStates (cellCheck afterTail2 17 keepAll) afterTail1_rootLRLLRLLRL = true := by\n  exact tail_2_afterTail1_rootLRLLRLLRL_ok"));
  ok("public alias axiom print "+k,count(s,"#print axioms diagnostic_complete_first_failing_node")===1);
  ok("old isolated suffix removed "+k,!s.includes("diagnostic_first_failing_cell"));
  eq("Std-only import "+k,[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),["Std"]);
  ok("no source proof bypass "+k,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\b/m.test(s));
 }
 const cur=expected(I.controller),old=expected(I.old_controller),mf=JSON.parse(I.manifest);
 eq("manifest controller pin",mf.controller_source_git_blob,pins.controller);delete mf.controller_source_git_blob;
 eq("manifest exact EXPECTED",mf,cur);
 eq("complete unchanged resource map",cur.limits,old.limits);
 eq("complete unchanged raw export map",cur.raw_export,old.raw_export);
 for(const row of cur.sources)ok("source byte/Git/SHA256 "+row.name,utf8(I[row.name]).length===row.bytes&&gitBlob(I[row.name])===row.computed_git_blob&&sha256Text(I[row.name])===row.sha256);
 eq("original module relative path",cur.module_relative_path,"P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.lean");
 eq("70CPU90wall8GiB limits",[cur.limits.source_cpu_seconds,cur.limits.source_wall_seconds,cur.limits.virtual_memory_bytes],[70,90,8589934592]);
 ok("no parent/proof/outputobject request",cur.parent_artifacts.length===0&&cur.accepted_proof_replays===0&&cur.project_acceptance===false&&cur.output_objects_requested===false);
 const fnNames=[...I.controller.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 eq("eight controller functions",fnNames,["record_bytes","file_record","save_report","group_exists","interrupt","observe","export_raw_files","main"]);
 for(const n of fnNames.filter(n=>n!=="main"))eq("unchanged complete function "+n,pyfn(I.controller,n),pyfn(I.old_controller,n));
 const oldMain=pyfn(I.old_controller,"main"),main=pyfn(I.controller,"main");
 const reps=[
 ['local = case_dir / "Diagnostic.lean"','local = case_dir / EXPECTED["module_relative_path"]\n            local.parent.mkdir(parents=True)'],
 ['"lean", "-j1", str(local)','"lean", "-j1", "--root=" + str(case_dir), str(local)'],
 ['p.relative_to(case_dir).as_posix() for p in case_dir.rglob("*") if p != local','p.relative_to(case_dir).as_posix() for p in case_dir.rglob("*")\n                if p not in (local, local.parent, local.parent.parent)']];
 let z=oldMain;for(const[a,b]of reps){ok("unique intended main edit "+a,count(z,a)===1);z=z.replace(a,b);}eq("main only three scoped edits",z,main);

 const observe=pyfn(I.controller,"observe"),interrupt=pyfn(I.controller,"interrupt"),exporter=pyfn(I.controller,"export_raw_files");
 ok("fresh owned nested case directories",main.includes("assert not case_dir.exists()\n            case_dir.mkdir()")&&main.includes("local.parent.mkdir(parents=True)"));
 ok("exact explicit --root command",main.includes('"lean", "-j1", "--root=" + str(case_dir), str(local)'));
 ok("owned process group",observe.includes("start_new_session=True")&&observe.includes("ACTIVE = process"));
 ok("CPU and address-space hard/soft caps",observe.includes("resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))")&&observe.includes("resource.setrlimit(resource.RLIMIT_AS, (memory, memory))"));
 ok("default stack unchanged",!I.controller.includes("setrlimit(resource.RLIMIT_STACK")&&observe.includes("resource.getrlimit(resource.RLIMIT_STACK)"));
 ok("single thread environment",observe.includes('env["LEAN_NUM_THREADS"] = "1"'));
 ok("inherited Lean lookup paths cleared",observe.includes('for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):'));
 ok("wall deadline includes spawn elapsed",observe.includes("start + wall_seconds - time.monotonic()"));
 ok("cleanup independent of leader exit",observe.includes("residual = leader_finished and group_exists(process.pid)")&&observe.includes("if group_exists(process.pid):"));
 ok("owned group kill and bounded cleanup",observe.includes("os.killpg(process.pid, signal.SIGKILL)")&&observe.includes('cleanup_start + EXPECTED["limits"]["cleanup_wall_seconds"]'));
 ok("cleanup precedes flushed log identity",observe.indexOf("ACTIVE = None")<observe.indexOf("log.flush()")&&observe.indexOf("os.fsync(log.fileno())")<observe.indexOf('"log": file_record(path)'));
 ok("interrupt kills active group",interrupt.includes("os.killpg(ACTIVE.pid, signal.SIGKILL)")&&interrupt.includes("raise KeyboardInterrupt"));
 ok("actual return/signal/time preserved",observe.includes('"returncode": process.returncode if process else None')&&observe.includes('result["termination_signal"] = -result["returncode"]')&&observe.includes('"wall_timeout": timed_out')&&observe.includes('"run_elapsed_seconds": run_elapsed'));
 ok("observation saved before postchecks",main.indexOf('report["cases"].append(observation)')<main.indexOf('assert observation["source_after"] == observation["source_before"]'));
 ok("source records never assert acceptance",main.includes('observation["theorem_acceptance"] = False')&&main.includes('"global_p196_acceptance": False'));
 ok("partial report saved in finally",main.includes('finally:\n        save_report(report)'));
 ok("raw bytes exported without reserialization",exporter.includes('"json_reserialized": False')&&exporter.includes("raw = stream.read(49152)")&&exporter.includes("encoded = base64.b64encode(raw)"));
 ok("oversize files artifact-only",exporter.includes('"status": "ARTIFACT_ONLY"')&&exporter.includes('"complete_artifact_retained": True'));
 ok("missing file status explicit",exporter.includes('"status": "UNAVAILABLE_NOT_CREATED"'));
 ok("collection code differs from compiler verdict",main.includes('return 0 if report["collection_complete"] else 1')&&main.includes('observation["lean_exit_zero"] = observation["returncode"] == 0'));
 ok("exceptions record honest incomplete cause",main.includes('report["status"] = "DIAGNOSTIC_INCOMPLETE"')&&main.includes('report["error"] = {"type": type(error).__name__, "message": str(error)}'));
 const wf=I.workflow,act=JSON.parse(I.activation);
 eq("inert activation exact manifest",act.manifest_git_blob,pins.manifest);
 ok("activation still disabled and unbound",act.enabled===false&&act.base_commit===null&&act.request_id===null);
 ok("one activation-only workflow filter",wf.includes("    paths:\n      - "+cur.packet+"/activation.json\npermissions:"));
 ok("read-only workflow and no automatic cancellation",wf.includes("permissions:\n  contents: read")&&wf.includes("cancel-in-progress: false"));
 ok("attempt1 workflow and environment",wf.includes("if: github.run_attempt == 1")&&wf.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 ok("exact parent binding and activation-required owned path set",wf.includes('assert head == os.environ["GITHUB_SHA"] and parent == activation["base_commit"]')&&wf.includes("assert activation_path in changed and changed <= {activation_path, workflow_path}"));
 ok("job wall10 unchanged",wf.includes("timeout-minutes: 10")&&I.old_workflow.includes("timeout-minutes: 10"));
 ok("outer240 guard unchanged",wf.includes("timeout --kill-after=10s 240 python3 -B "+cur.packet+"/diagnose.py"));
 ok("memory8GiB/default-stack workflow",wf.includes("ulimit -v 8388608")&&!/ulimit\s+-s|RLIMIT_STACK/.test(wf));
 ok("four exact selected input pins",wf.includes('"diagnose.py": "'+pins.controller+'"')&&wf.includes('"manifest.json": "'+pins.manifest+'"')&&wf.includes('"Baseline.lean.txt": "'+pins.baseline+'"')&&wf.includes('"EagerKey.lean.txt": "'+pins.eager+'"'));
 ok("sparse packet/workflow/instructions closure",wf.includes("/"+cur.packet+"/")&&wf.includes("/"+cur.workflow_path)&&wf.includes("/AGENTS.md")&&wf.includes("**/AGENTS.md")&&wf.includes("fetch-depth: 2"));
 ok("complete observations always uploaded",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("if-no-files-found: error")&&wf.includes("retention-days: 30"));
 ok("pinned exact4.19 toolchain",wf.includes("ELAN_TOOLCHAIN: leanprover/lean4:v4.19.0")&&wf.includes('"$HOME/.elan/bin/elan" toolchain install leanprover/lean4:v4.19.0'));
 ok("no full-project verifier/replay/archive command",!/tools\/verify\.py|lake build|download-artifact|actions\/download-artifact/.test(wf));

 const officialPins={shell:"ba106b5349e17f088c70394170a03d230685b459",path:"e393495859defb9e768103225f7003b00fc82a72",private_names:"230eb015df2537745d73957b4458b7b0f2cef61c"};
 for(const[k,p]of Object.entries(officialPins))ok("official4.19 source identity "+k,gitBlob(I.official[k])===p);
 ok("official --root feeds main module",I.official.shell.includes('main_module_name = module_name_of_file(mod_fn, root_dir, /* optional */ !olean_fn && !c_output)'));
 ok("official module name strips root and extension",I.official.path.includes("let fnameSuffix := fname.toString.drop rootDir.toString.length")&&I.official.path.includes('let modNameStr := FilePath.mk fnameSuffix |>.withExtension ""'));
 ok("official private prefix uses main module",I.official.private_names.includes("Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 eq("derived original module name",cur.module_relative_path.replace(/\.lean$/,"").replaceAll("/","."),"P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates");
 const inv=JSON.parse(I.inverse);
 eq("six file inverse",inv.pairs.length,6);
 const files={"diagnose.py":I.controller,"workflow.yml":I.workflow,"manifest.json":I.manifest,"activation.json":I.activation,"Baseline.lean.txt":I.baseline,"EagerKey.lean.txt":I.eager};
 const knownBefore={"diagnose.py":I.old_controller,"workflow.yml":I.old_workflow,"Baseline.lean.txt":I.old_baseline,"EagerKey.lean.txt":I.old_eager};
 let stages=0,positions=0;const journal=[];
 function identify(s){return{bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)};}
 function substitute(s,a,b,n){if(a.length===0)throw new Error("unexpected empty span");eq("literal stage occurrence count",count(s,a),n);return s.split(a).join(b);}
 for(const pair of inv.pairs){
  let before=files[pair.name];eq("whole after identity "+pair.name,identify(before),pair.after);
  for(const st of [...pair.stages].reverse())before=substitute(before,st.after,st.before,st.occurrences);
  eq("whole reverse identity "+pair.name,identify(before),pair.before);
  if(knownBefore[pair.name]!==undefined)eq("actual selected before body "+pair.name,before,knownBefore[pair.name]);
  let after=before;const pj=[];
  for(const st of pair.stages){
   const ps=[];let p=0;while((p=after.indexOf(st.before,p))!==-1){ps.push(p);p+=st.before.length;}
   const bh=gitBlob(after);after=substitute(after,st.before,st.after,st.occurrences);
   pj.push({before_git_blob:bh,after_git_blob:gitBlob(after),positions:ps,old_text:st.before,new_text:st.after});
   stages++;positions+=ps.length;
  }
  eq("whole forward literal result "+pair.name,after,files[pair.name]);
  journal.push({name:pair.name,before:pair.before,after:pair.after,stages:pj});
 }
 eq("all15 inverse stages",stages,15);
 eq("all25 literal positions",positions,25);
 eq("inverse exact original target definition",inv.exact_tree,td.body+"\n");
 eq("inverse exact original target theorem",inv.exact_theorem,tp.body+"\n");
 ok("no new execution by reviewer",I.scope.native_execution===false&&I.scope.provider_acquisition===false&&I.scope.archive_acquisition===false&&I.scope.ref_mutation===false&&I.scope.source_mutation===false);
 return {schema:"p196-whole-node-diagnostic-independent-result-v1",status:"PASS_SOURCE_ONLY_RUNTIME_PENDING",checks_passed:checks.length,checks_failed:0,selected:pins,tree_identity:identify(t.body),target_definition:identify(td.body),target_theorem:identify(tp.body),historical246:{baseline_returncode:raw.cases[0].returncode,eager_returncode:raw.cases[1].returncode,baseline_seconds:raw.cases[0].run_elapsed_seconds,eager_seconds:raw.cases[1].run_elapsed_seconds,repair_established:false},inverse:{files:6,stages,positions,journal},scope:I.scope,checks};
}
return reviewWholeNode(input);
