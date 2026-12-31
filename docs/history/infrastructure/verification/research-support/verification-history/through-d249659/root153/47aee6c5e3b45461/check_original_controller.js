"use strict";
/* Reproducible distinct controller review. No Python, shell, Lean, network, or ref operation. */
  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}


function review(I) {
  const rows=[];
  const ck=(id,ok,evidence)=>rows.push({id,passed:!!ok,evidence});
  const j=JSON.parse;
  const stable=x=>JSON.stringify(x && typeof x==="object" ? (Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))) : x);
  const eq=(a,b)=>stable(a)===stable(b);
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const exact=(id,s,p)=>{const q=pin(s);for(const k of ["bytes","sha256","git_blob"])ck(id+"."+k,q[k]===p[k],{expected:p[k],actual:q[k]});};
  const has=(id,s,parts)=>parts.forEach((p,n)=>ck(id+"."+n,s.includes(p),p));
  const P=j(I.packet_text),A=j(I.activation_text),F=I.files,AF=I.author_files;
  exact("packet",I.packet_text,{bytes:20203,sha256:"b626b03ddb78d1f2b50e1559b10bfa3a2c2ebf1c906a8ba324fba0531394f722",git_blob:"51a03c72ad8f4c3d9c90b3642c288a346f266a3d"});
  exact("activation",I.activation_text,{bytes:35242,sha256:"4f5db70edb75865fa676af190c63aa0100f507c07a7ae67dcf79f2ac212eaa40",git_blob:"31406cf8282ceecea48c453373936fbfdf82cec7"});
  ck("execution.input-count",P.files.length===56 && Object.keys(F).length===56,Object.keys(F).length);
  ck("execution.unique-inputs",new Set(P.files.map(r=>r.path)).size===56);
  for(const r of P.files){ck("input.exists."+r.path,typeof F[r.path]==="string"); if(typeof F[r.path]==="string")exact("input."+r.path,F[r.path],r);ck("input.mode."+r.path,r.mode==="100644");}
  for(const [name,p] of Object.entries(P.author_evidence))exact("author."+name,name==="maintenance_activation.detached.json"?I.activation_text:AF[name],p);
  const Q=j(F["SOURCE_PLAN.json"]),O=j(F["ORIGINAL_SOURCE_PLAN.json"]);
  exact("original.plan",F["ORIGINAL_SOURCE_PLAN.json"],Q.base_source_plan);
  ck("providers22.literal",eq(Q.providers,O.providers)&&Object.keys(Q.providers).length===22);
  ck("providers22.order",eq(Q.provider_build_order,O.topological_order.filter(m=>m in O.providers)));
  ck("source-counts",Q.node_count===25&&Q.project_import_edges===29&&Q.targets.length===3);
  const strip=s=>{
    let out="",i=0,depth=0;
    while(i<s.length){
      if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}
      else if(s.slice(i,i+2)==="/-"){depth++;i+=2;}
      else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}
      else if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;}else if(s[i++]==='"')break;}}
      else out+=s[i++];
    }
    return out;
  };
  const imports=s=>[...strip(s).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const banned=/(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/m;
  const meta=/set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern/m;
  const G={},seen=new Set(),std=new Set(["Lean","Std"]);
  let providerBytes=0;
  for(const m of Q.provider_build_order){
    const r=Q.providers[m],p="source/"+m.replaceAll(".","/")+".lean.txt",s=F[p];
    exact("provider-source."+m,s,r.source);G[m]=imports(s);
    ck("provider-imports."+m,eq(G[m],r.imports));
    ck("provider-order."+m,G[m].every(x=>std.has(x)||seen.has(x)));seen.add(m);
    ck("provider-lexical."+m,!banned.test(strip(s))&&!meta.test(strip(s)));
    providerBytes+=pin(s).bytes;
  }
  ck("provider-byte-total",providerBytes===557776,providerBytes);
  const expectedSources=["46e4b8b79620644f5e981787599049f26875683c","092900c3fe86bd68ec4d91112a65ebcad634fae0","002416e3d382d77d80e515dd44c75b620343dcfb"];
  const expectedNames=["TerminalPrefixCylinderAncestry","TerminalNineGrowingCylinders","TerminalGrowingSixthExclusion"].map(m=>"P196.DigitCarry."+m);
  ck("target-order",eq(Q.targets.map(t=>t.module),expectedNames));
  ck("target-selected-sources",eq(Q.targets.map(t=>t.source.git_blob),expectedSources));
  ck("target-full-counts",eq(Q.targets.map(t=>t.full_type_assertions),[5,3,2]));
  const stages=["strict_compile","official_same_object_replay","imported_axiom_audit","full_literal_audit"];
  for(const t of Q.targets){
    ck("target-gates."+t.module,eq(t.required_stage_order,stages)&&t.predicate_bodies===0);
    for(const k of ["source","imported_audit","full_audit"]){
      const r=t[k],s=F[r.archive_path];exact("target."+t.module+"."+k,s,r);
      ck("target-imports."+t.module+"."+k,eq(imports(s),r.imports));
      ck("target-query-lines."+t.module+"."+k,eq(s.split("\n").filter(l=>l.trimStart().startsWith("#")),r.commands));
      ck("target-query-count."+t.module+"."+k,r.queries.length===t.full_type_assertions);
      ck("target-lexical."+t.module+"."+k,!banned.test(strip(s))&&!meta.test(strip(s)));
      if(k==="source")G[t.module]=imports(s);
      if(k==="full_audit")ck("target-examples."+t.module,[...s.matchAll(/^example(?:\s|\{|\()/gm)].length===t.full_type_assertions);
    }
    ck("target-order-imports."+t.module,G[t.module].every(m=>std.has(m)||seen.has(m)));seen.add(t.module);
  }
  const reach=new Set();function visit(m){if(std.has(m)||reach.has(m))return;reach.add(m);(G[m]||[]).forEach(visit);}visit(expectedNames[2]);
  ck("minimal25",reach.size===25&&Object.keys(G).every(m=>reach.has(m)),{nodes:reach.size});
  ck("edges29",Object.values(G).reduce((n,a)=>n+a.filter(x=>x in G).length,0)===29);
  const Reviews=j(F["SOURCE_REVIEWS.json"]);ck("three-completed-source-peers",Reviews.records.length===3);
  Reviews.records.forEach((r,i)=>{
    const t=Q.targets[i];ck("peer-same-scope."+i,r.module===t.module&&eq(r.source,t.source)&&eq(r.full_audit,t.full_audit)&&eq(r.imported_audit,t.imported_audit)&&r.observed_checks[1]===0);
    for(const k of ["map","report"])exact("peer-binding."+i+"."+k,F[r[k].path],r[k]);
  });
  ck("activation-identity",A.repository==="taco-jpg/p196-algorithm"&&A.ref==="refs/heads/research/direct196-terminal-three-5c8c");
  ck("activation-original-uninvoked-mode",A.mode==="maintenance_only"&&A.independent_control_review===null);
  ck("activation-forward-base",A.base_commit===P.base_commit&&eq(A.parents,[P.base_commit])&&A.event_before===P.base_commit);
  ck("activation-path-count",Object.keys(A.reviewed_files).length===57&&A.delta.length===57);
  ck("activation-unique-delta",new Set(A.delta.map(r=>r.path)).size===57);
  ck("activation-generated-empty",eq(A.reviewed_generated_outputs,{}));
  ck("activation-no-self-pin",!Object.keys(A).some(k=>["commit","sha","candidate_commit","future_commit","manifest_sha"].includes(k)));
  for(const [path,p] of Object.entries(A.reviewed_files)){
    const relative=path===A.workflow?"workflow.yml.txt":path.slice(A.packet.length+1),s=F[relative];
    ck("activation-exact-file."+path,!!s&&eq(pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob})&&p.mode==="100644");
    const d=A.delta.find(r=>r.path===path);ck("activation-delta."+path,!!d&&d.old===null&&eq(d.new,{mode:p.mode,git_blob:p.git_blob}));
  }
  const Policy=j(F["POLICY_BASELINE.json"]);
  ck("literal-policy-inventory",eq(Policy.unchanged_policy_files,A.unchanged_policy_files));
  const M=I.git_metadata,T=M.trees;
  ck("base-commit-tree",M.base.sha===P.base_commit&&M.base.tree.sha===P.base_tree);
  ck("candidate-detached-commit",M.candidate.sha==="8c8ed49a963110c5422b713c4888c06e065bf7aa"&&M.candidate.tree.sha===T.candidate.sha&&eq(M.candidate.parents.map(p=>p.sha),[P.base_commit]));
  ck("candidate-detached-pointer",M.candidate.message.split("\n").filter(l=>l.startsWith("Terminal-CI-Manifest: ")).join("")==="Terminal-CI-Manifest: "+pin(I.activation_text).git_blob);
  const tuples=t=>Object.fromEntries(t.tree.map(r=>[r.path,{mode:r.mode,type:r.type,sha:r.sha}]));
  for(const [prefix,only] of [["",[".github","research"]],["research",["checkpoints"]],["research/checkpoints",["direct196-5c8c"]],["research/checkpoints/direct196-5c8c",["terminal-three-ci"]],[".github",["workflows"]],[".github/workflows",["p196-terminal-three.yml"]]]){
    const b=tuples(T["base"+(prefix?"/"+prefix:"")]),c=tuples(T["candidate"+(prefix?"/"+prefix:"")]);
    const changes=[...new Set([...Object.keys(b),...Object.keys(c)])].filter(k=>!eq(b[k],c[k])).sort();
    ck("tree.only-reviewed-descendants."+prefix,eq(changes,only.slice().sort()),changes);
  }
  const leaves=T["candidate/packet"].tree.filter(r=>r.type==="blob");
  ck("tree56-complete",!T["candidate/packet"].truncated&&leaves.length===56);
  for(const p of P.files){const r=leaves.find(x=>x.path===p.path);ck("tree-leaf."+p.path,!!r&&r.mode==="100644"&&r.sha===p.git_blob&&r.size===p.bytes);}
  for(const [p,r] of Object.entries(A.unchanged_policy_files)){
    const item=p==="AGENTS.md"?T.base.tree.find(x=>x.path===p):p.startsWith("tools/")?T["base/tools"].tree.find(x=>x.path===p.slice(6)):T["base/.github/workflows"].tree.find(x=>x.path===p.slice(".github/workflows/".length));
    ck("policy-original-tree."+p,!!item&&item.mode===r.mode&&item.sha===r.git_blob&&item.size===r.bytes);
  }
  const W=F["workflow.yml.txt"],N=F["run_native.py"],C=F["native_common.py"],B=F["guard.py"],D=F["maintenance.py"];
  for(const [file,digest] of [["native_common.py",pin(C).sha256],["guard.py",pin(B).sha256],["maintenance.py",pin(D).sha256],["run_native.py",pin(N).sha256]])ck("workflow-exact-code."+file,W.includes('"'+file+'":"'+digest+'"'));
  has("workflow-contract",W,["contents: read","actions: read","cancel-in-progress: false","fetch-depth: 1","persist-credentials: false","timeout-minutes: 60","timeout-minutes: 215","timeout-minutes: 205","needs.maintenance.result == 'success'","needs.maintenance.outputs.native_ready == 'true'","artifact-ids: \u0024{{ needs.maintenance.outputs.artifact_id }}","TERMINAL_MAINTENANCE_SHA256: \u0024{{ needs.maintenance.outputs.receipt_sha256 }}"]);
  ck("workflow-only-push",!/\b(workflow_dispatch|workflow_run|pull_request|schedule)\s*:/.test(W));
  ck("workflow-no-write-permission",!/\b(contents|actions)\s*:\s*write/.test(W));
  for(const [name,row] of Object.entries(Policy.actions))ck("action-immutable."+name,W.includes("actions/"+name+"@"+row.object.sha)&&/^[a-f0-9]{40}$/.test(row.object.sha));
  ck("workflow-two-checkout-and-three-exports",(W.match(/uses: actions\/checkout@/g)||[]).length===2&&(W.match(/uses: actions\/upload-artifact@/g)||[]).length===3);
  has("guard-contract",B,['GITHUB_RUN_ATTEMPT") == "1"','GITHUB_EVENT_NAME") == "push"','event["before"] == activation["event_before"]','and not event.get("deleted") and not event.get("forced")','activation["parents"] == parents and len(parents) == 1','review.get("status") == "PASS"','HEX40.fullmatch(review.get("map", ""))','sorted(actual_names) == sorted(expected_names)','old.get(path) == row["old"] and new.get(path) == row["new"]','git(root, "ls-files", "--others", "--exclude-standard", "-z")']);
  has("maintenance-contract",D,['MAX_SECONDS = 2400','remaining > 5','min(1200, remaining-5)','ast.parse((root/path).read_bytes()','catalog.OUTPUTS','catalog.OBSOLETE_OUTPUTS','--fetch-missing','unittest','research_catalog.py','audit_checkpoints.py','audit_preservation.py','check_documentation_language.py','"tools/verify.py", "--changed", activation["base_commit"]','building 0 module(s); auditing 0 project(s)','"GENERATED_PATCH_REQUIRES_REVIEW_NATIVE_BLOCKED"','elif activation["mode"] == "native":','"PASS_NATIVE_READY"']);
  ck("maintenance-native-readiness-exact",D.includes('ready = result["status"] == "PASS_NATIVE_READY"')&&D.includes('native_ready=')&&D.includes('receipt_sha256='));
  ck("unchanged-verify-zero-scope-no-lake",I.unchanged_verify_source.includes('if targets is not None and not targets:')&&I.unchanged_verify_source.includes('if REPORT_PATH:\n    REPORT["compiler_version"]')&&!D.includes("--report-json"));
  has("supervisor-limits",C,['"memory_bytes": 8 * 1024**3','"cpu_seconds": 1200','"wall_seconds": 1200','"stack_bytes": 64 * 1024**2','"output_file_bytes": 64 * 1024**2','"cpu_count": 1','os.sched_setaffinity(0, {self.cpu})','resource.RLIMIT_AS','resource.RLIMIT_CPU','resource.RLIMIT_STACK','resource.RLIMIT_FSIZE','os.wait4','SIGKILL_REMAINING_GROUP','"measured_wall_overrun"','"measured_cpu_overrun"','"protected_input_changed"','"FAILED_QUERY_VALIDATION"','observed == expected','set(values) <= ALLOWED_AXIOMS']);
  has("runner-authority",N,['activation["mode"] == "native"','os.environ.get("TERMINAL_MAINTENANCE_SHA256")','maintenance_result["activation_blob"] == binding["manifest"]["git_blob"]','maintenance_result["generated_changes"] == []','maintenance_result["all_required_checks_passed"] is True','plan["providers"] == original["providers"]','require(not root.exists()','unknown_prior_runs_untouched']);
  has("runner-budgets",N,['RUNTIME_SECONDS = 1200','COLD_CACHE_TOTAL_SECONDS = 7200','TARGET_TOTAL_SECONDS = 1200','RUNNER_TOTAL_SECONDS = 12000','"-j1", "-s65536", "-DElab.async=false"','"-DwarningAsError=true", "-DautoImplicit=false"','"LEAN_NUM_THREADS": "1"','min(deadline, time.monotonic_ns() + RUNTIME_SECONDS*10**9)','supervisor.stage_deadline = min(deadline, time.monotonic_ns() + TARGET_TOTAL_SECONDS*10**9)']);
  ck("runtime-direct-integration",N.includes('toolchain, checker, official, runtime_before = restore(')&&!N.includes('subprocess.run')&&!N.includes('"restore_runtime.py",'));
  has("runner-gates-preservation",N,['[str(checker), module]','require(object_identity(target) == object_pin, "Object changed during official replay")','require(object_identity(target) == object_pin, "Object changed during imported audit")','require(object_identity(target) == object_pin, "Object changed during full literal audit")','if not integrity_errors:','len(selected) == 4 and all(row["status"] == "PASS" for row in selected)','component["accepted"] = True','"old_provider_replay_invocations": 0','"old_provider_standalone_axiom_audits": 0','"new_theorem_credit_from_cache": 0','"canonical_pool_admission"] = False','"artifact_still_required": True','"provider_binary_exported": False','"runtime_binary_exported": False']);
  const RP=j(I.runtime_distinct_peer_text);ck("runtime-distinct-reuse",RP.selected_helper===pin(F["restore_runtime.py"]).git_blob&&RP.checks.passed===17&&RP.checks.failed===0&&RP.status==="PASS_SOURCE_REVIEW_NO_OPEN_HELPER_FINDING");
  const OM=j(F["runtime/OFFICIAL_LEAN_MANIFEST.json"]);
  ck("official-inventory4617",OM.files.length===4617);
  ck("official-file-types",OM.files.filter(x=>x.type==="file").length===4605&&OM.files.filter(x=>x.type==="symlink").length===12);
  for(const p of ["bin/lean","lib/lean/libleanshared.so","lib/lean/libleanshared_1.so","lib/lean/libInit_shared.so"])ck("critical-protected-regular."+p,OM.files.some(x=>x.path===p&&x.type==="file"));
  const old=AF["preserved/workflow_receipt_key.original.yml.txt"],replacement="TERMINAL_a53d5e68b7e436c6b8af1751a0af5d9ac5058696d5a1b1ac2abc7c5f76ea8147256";
  ck("workflow-author-exact-one-repair",old.split(replacement).length===2&&old.replace(replacement,"TERMINAL_MAINTENANCE_SHA256")===W&&W.replace("TERMINAL_MAINTENANCE_SHA256",replacement)===old);
  const neg=j(AF["preserved/workflow_receipt_key.negative_check.json"]),pos=j(AF["preparation_checks.json"]);
  ck("author-negative-preserved",neg.passed===237&&neg.failed===1&&pos.passed===238&&pos.failed===0);
  ck("preparation-no-execution",P.actual_preparation.python_parsing===false&&P.actual_preparation.runtime_restoration===false&&P.actual_preparation.dependency_builds===0&&P.actual_preparation.new_native_actions===0&&P.actual_preparation.ref_mutations===0&&P.actual_preparation.host_probes===0);
  const native={...A,mode:"native",independent_control_review:{status:"PASS",map:"0123456789abcdef0123456789abcdef01234567"},activation_scope:"Required maintenance first; native only after unchanged PASS_NATIVE_READY."};
  ck("conditional-manifest-only-three-fields",eq(Object.keys(A).filter(k=>!eq(A[k],native[k])).sort(),["activation_scope","independent_control_review","mode"]));
  ck("conditional-tree-literal",eq(native.reviewed_files,A.reviewed_files)&&eq(native.delta,A.delta)&&eq(native.unchanged_policy_files,A.unchanged_policy_files));
  ck("conditional-no-native-before-maintenance",W.includes("needs.maintenance.outputs.native_ready == 'true'")&&N.includes('maintenance_result["status"] == "PASS_NATIVE_READY"'));
  const passed=rows.filter(r=>r.passed).length,failed=rows.length-passed;
  return {schema:"p196.terminal.ci.distinct-controller-peer.checks.v1",status:failed?"FINDING":"PASS_STATIC_CONTROLLER_BINDINGS",passed,failed,rows,qualifications:I.scope,execution:{javascript_checks_executed:true,python_parsing_executed:false,native_actions:0,provider_proof_replays:0,ref_mutations:0}};
}
if(typeof module!=="undefined")module.exports={review};
