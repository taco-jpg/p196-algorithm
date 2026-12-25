function validateOriginal32Packet(input) {
function utf8(s){const out=[];for(const ch of s){let cp=ch.codePointAt(0);if(cp>=0xd800&&cp<=0xdfff)cp=0xfffd;if(cp<0x80)out.push(cp);else if(cp<0x800)out.push(0xc0|(cp>>>6),0x80|(cp&63));else if(cp<0x10000)out.push(0xe0|(cp>>>12),0x80|((cp>>>6)&63),0x80|(cp&63));else out.push(0xf0|(cp>>>18),0x80|((cp>>>12)&63),0x80|((cp>>>6)&63),0x80|(cp&63));}return new Uint8Array(out);}
function sha256(value){const bytes=typeof value==="string"?utf8(value):value;const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const n=Math.ceil((bytes.length+9)/64)*64,data=new Uint8Array(n);data.set(bytes);data[bytes.length]=128;let bits=bytes.length*8;for(let i=0;i<8;i++){data[n-1-i]=bits%256;bits=Math.floor(bits/256);}const w=new Uint32Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<n;off+=64){for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const s1=R(e,6)^R(e,11)^R(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=R(a,2)^R(a,13)^R(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}
const stable = (function stable(x){const normalize=v=>Array.isArray(v)?v.map(normalize):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,normalize(v[k])])):v;return JSON.stringify(normalize(x),null,2)+"\n";});
const validate = (function validateOriginal32(input, sha256, utf8, stable) {
  const checks = [];
  function check(name, ok, detail) { checks.push({name, pass:Boolean(ok), ...(detail===undefined?{}:{detail})}); }
  const same=(a,b)=>stable(a)===stable(b);
  const keys=x=>Object.keys(x).sort();
  const imports=text=>Array.from(text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
  const rec=new Map(input.receipts.map(r=>[r.path,r]));
  const at=path=>JSON.parse(rec.get(path).text);
  const marker="/p196_exact461_completion32/";
  const member=path=>{if(!path.includes(marker))throw Error("Nonoriginal path");return path.split(marker)[1];};
  check("original_joblog_hash_and_bytes",sha256(input.joblog.text)===input.joblog.sha256&&utf8(input.joblog.text).length===input.joblog.bytes);
  const lines=input.joblog.text.split("\n").map(l=>l.replace(/^\uFEFF?(?:\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z) /,""));
  const advertised=new Map(),frames=new Map();let active=null;
  for(const line of lines){
    let m=line.match(/^RECEIPT_SHA256 ([0-9a-f]{64}) (.+)$/);
    if(m){check("unique_advertised:"+m[2],!advertised.has(m[2]));advertised.set(m[2],m[1]);continue;}
    m=line.match(/^BEGIN_FULL_RECEIPT (.+)$/);
    if(m){if(active)throw Error("Nested receipt");active={path:m[1],lines:[]};continue;}
    m=line.match(/^END_FULL_RECEIPT (.+)$/);
    if(m){if(!active||active.path!==m[1])throw Error("Frame boundary");const raw=active.lines.join("\n")+"\n";check("frame_hash:"+m[1],sha256(raw)===advertised.get(m[1]));check("frame_published_bytes:"+m[1],rec.has(m[1])&&rec.get(m[1]).text===raw);frames.set(m[1],raw);active=null;continue;}
    if(active)active.lines.push(line);
  }
  check("seventeen_complete_original_frames",!active&&frames.size===17&&advertised.size===17&&rec.size===17);
  for(const r of input.receipts)check("published_receipt_pin:"+r.path,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);
  check("core461_pin",sha256(input.core461_text)===input.core461_sha256);
  check("core470_pin",sha256(input.core470_text)===input.core470_sha256);
  check("frozen_manifest_pin",sha256(input.manifest_text)===input.manifest_sha256);
  check("frozen_registry_pin",sha256(input.registry_text)===input.registry_sha256);
  const prior=JSON.parse(input.core461_text).pairs,core=JSON.parse(input.core470_text).pairs;
  const manifest=JSON.parse(input.manifest_text),registry=JSON.parse(input.registry_text).Completion32;
  const gate=at("new_target_gate/receipt.json"),intake=at("intake.json"),prep=at("prepare_status.json"),reuse=at("reuse_prepare_status.json"),stat=at("static_review_validation.json");
  check("ordered_original461_prefix",prior.length===461&&core.length===470&&same(prior,core.slice(0,461)));
  check("prior_modules_unique",new Set(prior.map(x=>x.module)).size===461);
  check("whole_original_gate_failed_preserved",gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&gate.p196_decided===false);
  check("gate_original_scope",gate.accepted_object_pairs_unchanged===461&&gate.new_objects_checked===9&&gate.endpoint_audits_checked===21&&gate.targets.length===33&&gate.requested_endpoint_audits===63);
  check("zero_accepted_gate_builds_replays",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0);
  check("exact461_runtime_intake",intake.status==="EXACT461_REUSED_ZERO_PROOF_EXECUTION"&&intake.reused_pair_count===461&&intake.observed_core_sha256===input.core461_sha256);
  check("exact_intake_code_and_config",intake.controller_sha256===input.expected_intake_pins.adapter_sha256&&intake.cohort_binding_sha256===input.expected_intake_pins.config_sha256&&intake.original_bindings_sha256===input.expected_intake_pins.original_bindings_sha256);
  check("intake_zero_proof_operations",["accepted_source_compilations","accepted_object_replays","endpoint_audits_executed","new_object_replays","new_source_compilations"].every(k=>intake[k]===0));
  check("prepare_receipt_links",prep.status==="PREPARED_NO_PROOF_EXECUTION"&&prep.exact_reused_pairs===461&&prep.accepted_to_compile===0&&prep.accepted_replays===0&&prep.new_modules===33&&prep.new_endpoints===63&&prep.plan_sha256===gate.plan_sha256&&prep.intake_receipt_sha256===rec.get("intake.json").sha256);
  check("reuse_receipt_links",reuse.status==="PREPARED_NO_PROOF_EXECUTION"&&reuse.exact_reused_pairs===461&&reuse.accepted_manifest_sha256===intake.accepted_manifest_sha256&&reuse.intake_receipt_sha256===rec.get("intake.json").sha256&&reuse.object_replays===0&&reuse.source_compilations===0&&reuse.endpoint_audits_executed===0);
  check("actual_hosted_static_pass",stat.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&stat.accepted_pairs===461&&stat.new_modules===33&&stat.endpoints===63&&stat.source_files===176&&stat.intake_files===794&&stat.proof_execution===false);
  check("hosted_static_pins",stat.controller_sha256===input.expected_control_pins["completion32_runner.py"].sha256&&stat.control_manifest_sha256===input.expected_control_pins["control_manifest.json"].sha256&&stat.validator_sha256===input.expected_control_pins["validate_static.py"].sha256&&stat.workflow_sha256===input.expected_control_pins["workflow.yml"].sha256);
  check("manifest_registry_gate_order",same(manifest.targets.map(r=>r.module),registry.modules)&&same(registry.modules,gate.requested_new_modules)&&same(gate.requested_new_modules,gate.targets.map(t=>t.module)));
  check("registry_all63_endpoints",registry.endpoints.length===63&&same(registry.endpoints,manifest.targets.flatMap(t=>t.endpoints))&&same(keys(registry.endpoint_modules),[...registry.endpoints].sort()));
  const accepted=new Map(prior.map(r=>[r.module,r])),newRows=[],failed=[],blocked=[],allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  let audits=0;
  for(let i=0;i<gate.targets.length;i++){
    const t=gate.targets[i],row=manifest.targets[i],tag=t.module;
    check("frozen_target_binding:"+tag,t.module===row.module&&t.source_sha256===row.source_sha256&&same(t.endpoints,row.endpoints)&&!prior.some(x=>x.module===tag));
    check("registered_endpoint_owners:"+tag,row.endpoints.every(e=>registry.endpoint_modules[e]===tag));
    const missing=row.imports.filter(d=>d.startsWith("P196.")&&!accepted.has(d));
    if(t.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){
      blocked.push(tag);check("exact_blocked_dependencies:"+tag,missing.length>0&&same(missing,t.missing_imports)&&t.builder_receipt===undefined);continue;
    }
    check("ready_dependencies:"+tag,missing.length===0);
    const rp=member(t.builder_receipt),rr=rec.get(rp),r=JSON.parse(rr.text);
    check("builder_receipt_link:"+tag,rr.sha256===t.builder_receipt_sha256&&r.module===tag&&r.source_sha256===row.source_sha256);
    check("pinned_tools:"+tag,r.lean_sha256===intake.lean_sha256&&r.checker_sha256===intake.checker_sha256);
    if(t.status==="FAILED_NOT_ACCEPTED"){
      failed.push(tag);check("failed_excluded:"+tag,r.passed===false&&!core.some(x=>x.module===tag));
      const log=input.failure_logs.find(x=>x.module===tag),compile=r.steps.find(x=>x.name==="compile");
      check("failed_compile_log_exact:"+tag,!!compile&&compile.exit_code!==0&&sha256(log.text)===compile.log_sha256&&sha256(log.text)===log.sha256&&utf8(log.text).length===log.bytes);continue;
    }
    check("individual_pass_status:"+tag,t.status==="PASSED"&&r.passed===true&&r.source_unchanged===true&&r.axiom_audit_passed===true);
    const snapshot=input.source_snapshots.find(x=>x.module===tag);
    check("exact_successful_source:"+tag,sha256(snapshot.text)===row.source_sha256&&utf8(snapshot.text).length===row.source_utf8_bytes&&same(imports(snapshot.text),row.imports));
    check("compile_same_object_replay_receipts:"+tag,same(r.steps.map(x=>x.name),["compile","official_kernel_replay"])&&r.steps.every(x=>x.exit_code===0)&&r.olean_sha256===t.object_sha256);
    const compile=r.steps[0],replay=r.steps[1];
    check("exact_compile_and_replay_target:"+tag,compile.command.at(-1)===r.source&&member(r.source)==="lean/"+row.target_source_path&&compile.command[compile.command.indexOf("-o")+1]===r.source.replace(/\.lean$/,".olean")&&replay.command.at(-1)===tag);
    check("registered_compile_axioms:"+tag,same(keys(r.axioms),[...row.endpoints].sort())&&Object.values(r.axioms).every(a=>a.every(x=>allowed.has(x))));
    check("imported_endpoint_audit:"+tag,t.imported_endpoint_audit.exit_code===0&&t.imported_endpoint_audit.error_class===null&&t.imported_endpoint_audit.command.at(-1).endsWith("/"+tag.replaceAll(".","_")+"_audit.lean")&&same(keys(t.imported_endpoint_axioms),[...row.endpoints].sort())&&Object.values(t.imported_endpoint_axioms).every(a=>a.every(x=>allowed.has(x))));
    audits+=row.endpoints.length;
    const pair={module:tag,source_sha256:row.source_sha256,object_sha256:t.object_sha256,imports:row.imports};
    newRows.push(pair);accepted.set(tag,pair);
    const ledger=input.root_new_ledger.find(x=>x.module===tag);
    check("root_ledger_independent_match:"+tag,ledger&&same(pair,Object.fromEntries(["module","source_sha256","object_sha256","imports"].map(k=>[k,ledger[k]])))&&ledger.builder_receipt_sha256===rr.sha256&&same(ledger.imported_endpoint_axioms,t.imported_endpoint_axioms));
  }
  check("exact_partition_and_audits",newRows.length===9&&audits===21&&failed.length===3&&blocked.length===21&&same(failed,gate.failed_modules)&&same(blocked,gate.blocked_modules));
  check("exact470_ordered_extension",same(core,[...prior,...newRows])&&new Set(core.map(x=>x.module)).size===470);
  check("root_review_partition_match",same(newRows.map(x=>x.module),input.root_review.accepted_new_modules)&&same(failed,input.root_review.failed_modules)&&same(blocked,input.root_review.blocked_modules));
  check("no_review_proof_intake_archive_object_calls",[input.proof_processes,input.intake_calls,input.archive_reads,input.object_reads].every(x=>x===0));
  return {schema:"p196-original32-independent-receipt-validation/v1",status:checks.every(c=>c.pass)?"PASS_ORIGINAL_STDOUT_AND_FROZEN_SOURCE_BINDINGS":"FAILED",checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),results:checks,counts:{original_receipts:frames.size,prior:prior.length,new_passes:newRows.length,imported_audits:audits,failed:failed.length,blocked:blocked.length,accepted:core.length},new_pairs:newRows,execution_context:"CLOUD_V8_DATA_ONLY",local_zip_verification:"NOT_EXECUTED_NATIVE_OFFLINE",compiler_calls:0,checker_calls:0,intake_calls:0,object_member_reads:0,new_workflow_log_transfers:0};
});
return validate(input, sha256, utf8, stable);
}
