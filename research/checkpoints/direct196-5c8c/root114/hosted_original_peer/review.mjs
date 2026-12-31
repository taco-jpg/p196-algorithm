function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





"use strict";
// Static, read-only review of the ORIGINAL root112 activation proposal.
// No candidate Python, Git, restoration, maintenance, compiler, or checker is run.
// The previously authored custody inventory and source-peer adapter are pinned
// as inputs only; this is not an independent review of those own contributions.
function review(I) {
  const checks=[], findings=[];
  const need=(ok,name,detail=null)=>{checks.push({name,passed:!!ok,detail});return !!ok;};
  const byTag=Object.fromEntries(I.index.bindings.map(x=>[x.tag,x]));
  const get=tag=>{const r=byTag[tag];if(!r||typeof I.bodies[r.git_blob]!=="string")throw Error("Missing exact input "+tag);return I.bodies[r.git_blob];};
  const json=tag=>JSON.parse(get(tag));
  const exact=(body,r)=>{const p=pin(body);return p.bytes===r.bytes&&p.sha256===r.sha256&&p.blob===(r.git_blob||r.blob||r.sha);};
  const one=(s,x)=>s.split(x).length-1;
  need(I.index.input_count===168 && I.index.bindings.length===168,"168 exact input bindings");
  for(const r of I.index.bindings)need(exact(I.bodies[r.git_blob],r),"whole text identity: "+r.tag);
  need(exact(JSON.stringify(I.observations,null,2)+"\n",I.index.api_observations),"complete retained API-observation bundle");
  for(const o of I.observations.observations)need(exact(o.body,o),"API response text identity: "+o.name);
  const obs=Object.fromEntries(I.observations.observations.map(o=>[o.name,JSON.parse(o.body)]));
  const cap=json("capsule"), rec=json("activation_recipe"), pol=json("selected/hosted/activation_policy.json");
  const C=json("selected/controls/config.json"), wf=get("workflow");
  const expected="2070efd879970cd4e04887d9aef4466422bb8532";
  need(rec.expected_parent===expected && pol.expected_branch_head===expected,"single expected parent is exact2070");
  need(rec.single_parent_required===true&&rec.additional_parent_shas.length===0,"recipe permits only one parent");
  need(pol.repository==="taco-jpg/p196-algorithm"&&pol.branch==="research/direct196-overflow-binary-code","fixed repository and existing branch");
  need(obs.branch_ref.object.sha===expected,"observed branch tip equals expected parent; not a future lease");
  need(obs.base_commit.sha===expected&&obs.base_commit.tree.sha===rec.base_tree_sha,"exact parent commit and tree");
  need(cap.actual_prepared_manifest===null&&cap.actual_readiness===null&&cap.actual_native_result===null,"no prepared or native result imputed");
  need(cap.native_actions===0&&cap.ref_mutations===0,"original capsule declares no native or ref action");
  need(cap.existing_accepted_providers===124&&cap.graph_nodes===126&&cap.new_required_actions===8,"exact two-target124/126 eight-action scope");
  const wanted=["P196.Direct196Overflow.BTwoFourteenTwelveSixReturn","P196.Direct196Overflow.BTenFifteenZeroFourth"];
  need(JSON.stringify(C.targets.map(t=>t.module))===JSON.stringify(wanted)&&JSON.stringify(pol.new_targets)===JSON.stringify(wanted),"exact ordered target selection");
  const targets=[
    {module:wanted[0],source:"7dd73de081bf608591a00154b26892dc5bf5a8b7",audit:"be15980f1ab0cdb9995fd16726e2fe9e930eecc7",full:2,pred:2},
    {module:wanted[1],source:"84e795f844560c4a20881f6337787d6c19d6d458",audit:"e725e6cf97fd529864fa5f4dd348400e43339bda",full:3,pred:0}
  ];
  for(let i=0;i<2;i++){const t=C.targets[i],p=targets[i];
    need((t.source.git_blob||t.source.blob)===p.source&&(t.audit.git_blob||t.audit.blob)===p.audit,"selected source/audit unchanged: "+p.module);
    need(t.full_theorem_assertions===p.full&&t.definition_signatures===p.pred&&t.definition_body_assertions===p.pred,"full-type and predicate counts: "+p.module);
  }
  need(C.full_theorem_assertions===5&&C.definition_signatures===2&&C.definition_body_assertions===2&&C.axiom_endpoint_count===7,"aggregate full5/pred2/seven endpoints");
  need(C.limits.seconds_per_action===1200&&C.limits.address_space_bytes===8589934592&&C.limits.threads===1,"original action limits1200s/8GiB/thread1");
  need(pol.limits.cpu_count===1&&pol.limits.seconds_per_action===1200&&pol.limits.address_space_bytes===8589934592,"one hosted CPU and unchanged resource contract");
  need(C.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&C.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&C.runtime.toolchain==="leanprover/lean4:v4.19.0","exact original compiler/checker/toolchain identities");
  need(pol.unknown_execution.session===8810&&pol.unknown_execution.status==="HOST_LOSS_UNKNOWN"&&pol.unknown_execution.read_or_resume===false,"8810 remains unknown and unaccessed");
  need(C.accepted_proof_replays===0&&C.hosted_execution.accepted_provider_replays===0&&C.hosted_execution.accepted_provider_rebuilds===0,"no accepted-provider proof execution authorized");
  const entries=rec.tree_entries;
  need(entries.length===48&&new Set(entries.map(e=>e.path)).size===48&&cap.files.length===48,"exact48 distinct proposed repository leaves");
  for(const r of cap.files){const e=entries.find(e=>e.path===r.repository_path);
    need(!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===r.git_blob,"recipe path/mode/blob binding: "+r.relative_path);
  }
  const chunks=get("activation_diff").split(/^diff --git /m).slice(1);
  need(chunks.length===48,"exact diff contains48 new-file chunks");
  const decoded={};
  for(const chunk of chunks){const ls=chunk.split("\n"),m=ls[0].match(/^a\/(.+) b\/(.+)$/);
    if(!m)throw Error("Unexpected diff header");
    const path=m[2],h=ls.findIndex(x=>x.startsWith("@@ "));
    const e=entries.find(e=>e.path===path),mode=ls.find(x=>x.startsWith("new file mode "))?.slice(14);
    let noNL=false,out=[];for(const line of ls.slice(h+1)){if(line==="\\ No newline at end of file"){noNL=true;continue;}if(line==="")continue;if(!line.startsWith("+"))throw Error("Not a literal add-only diff");out.push(line.slice(1));}
    const body=out.join("\n")+(noNL?"":"\n");decoded[path]=body;
    need(m[1]===path&&h>=0&&mode==="100644"&&!!e&&pin(body).blob===e.sha,"exact add-only diff reconstruction: "+path);
  }
  const guard=get("selected/hosted/guard_activation.py");
  for(const [label,s]of [
    ["fixed event","assert os.environ['GITHUB_EVENT_NAME']=='push'"],
    ["fixed ref","assert os.environ['GITHUB_REF']=='refs/heads/'+p['branch']"],
    ["first attempt","assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"],
    ["exact before","assert event['before']==p['expected_branch_head']"],
    ["exact after","event['after']==os.environ['GITHUB_SHA']"],
    ["no forced push","event.get('forced') is False"],
    ["no deletion","event.get('deleted') is False"],
    ["single parent","git('show','-s','--format=%P','HEAD').split()==[p['expected_branch_head']]"],
    ["complete changed path set","assert changed==allowed"],
    ["clean checkout","assert git('status','--porcelain')==''"],
    ["content pin verification","exact(q.read_bytes(),row)"],
    ["policy digest","hashlib.sha256(raw).hexdigest()==sys.argv[1]"]
  ])need(guard.includes(s),"guard: "+label);
  const template=get("selected/hosted/workflow.template.yml");
  need(wf===template.replace("__POLICY_SHA256__",pin(get("selected/hosted/activation_policy.json")).sha256),"selected workflow exactly expands pinned template");
  need(wf.includes("branches: [research/direct196-overflow-binary-code]")&&wf.includes("on:\n  push:"),"workflow fixed push branch");
  need(!/workflow_dispatch:|pull_request:|pull_request_target:|schedule:|workflow_call:/.test(wf),"no alternative workflow events");
  need(wf.includes("contents: read")&&wf.includes("actions: read")&&!/^\s+\w[\w-]*:\s+write\s*$/m.test(wf),"read-only declared token permissions");
  need(wf.includes("cancel-in-progress: false")&&wf.includes("group: direct196-5c8c-hosted-native"),"serial noncancelling native concurrency");
  need(wf.includes("runs-on: ubuntu-24.04")&&wf.includes("timeout-minutes: 240"),"fixed runner and bounded whole job");
  need(wf.includes("fetch-depth: 2")&&wf.includes("persist-credentials: false"),"parent available; checkout credentials not persisted");
  const uses=[...wf.matchAll(/\buses:\s*([^\s]+)/g)].map(m=>m[1]);
  need(JSON.stringify(uses)===JSON.stringify(["actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"]),"only two immutable external actions");
  need(get("repository/checkout_action").includes("using: node20")&&get("repository/upload_action").includes("using: 'node20'"),"whole official pinned action metadata inspected");
  need(!/continue-on-error:|strategy:|matrix:/.test(wf),"no parallel matrix or continue-on-error bypass");
  need(wf.includes("GITHUB_TOKEN: "+String.fromCharCode(36)+"{{ github.token }}")&&one(wf,"GITHUB_TOKEN:")===1,"repository token injected only in one restoration step");
  need(wf.includes("retention-days: 90")&&wf.includes("compression-level: 0")&&one(wf,"if: always()")===2,"bounded evidence collection and upload always attempted");
  const inventory=json("selected/hosted/workflow_trigger_inventory.json"), listed=obs.base_workflows_list;
  need(inventory.workflow_count===101&&inventory.workflows.length===101&&listed.length===101,"all101 existing workflow declarations enumerated at exact parent");
  let pushes=0,match=0;
  for(const r of inventory.workflows){const body=get("existing_workflow/"+r.name),entry=listed.find(x=>x.name===r.name);
    need(entry?.sha===r.sha&&body.startsWith(r.head),"existing workflow whole body, header, parent-tree join: "+r.name);
    const header=r.head,pm=header.match(/^  push:[ \t]*$/m);
    if(!pm)continue;pushes++;
    const bm=header.match(/^    branches:[ \t]*(\[[^\n]*\])?[ \t]*$/m);if(!bm)throw Error("Unbounded existing push branch header "+r.name);
    let bs;if(bm[1])bs=bm[1].slice(1,-1).split(",").map(x=>x.trim().replace(/^['"]|['"]$/g,""));
    else{const rem=header.slice(bm.index+bm[0].length);bs=[];for(const line of rem.split("\n")){if(!line.trim())continue;const m=line.match(/^[ \t]{6}-[ \t]+([^#]+?)[ \t]*$/);if(!m)break;bs.push(m[1].trim().replace(/^['"]|['"]$/g,""));}}
    need(bs.length>0&&bs.every(x=>!/[*!?[\]{}]/.test(x)),"literal branch filters exclude wildcards: "+r.name);
    if(bs.includes(pol.branch))match++;
  }
  need(pushes===99&&match===0,"no existing push workflow selects this research branch");
  need(get("repository/retirement_base")===get("repository/retirement_main")&&get("repository/retirement_main").includes("if: "+String.fromCharCode(36)+"{{ false }}"),"retirement workflow job remains explicitly disabled at both observed snapshots");
  const runner=get("selected/controls/run_pair.py"),oldRunner=get("selected/reference/runner.original.py");
  const gate=s=>s.slice(s.indexOf("    try:\n     text=action('strict-build'"),s.indexOf("    except BaseException"));
  need(gate(runner).length>0&&gate(runner)===gate(oldRunner),"literal original four-gate and acceptance-registration body");
  const common=get("selected/controls/common.py"),oldCommon=get("selected/reference/common.original.py");
  need(common.slice(common.indexOf("def check_inputs("))===oldCommon.slice(oldCommon.indexOf("def check_inputs(")),"literal repeated-input verifier body");
  need(runner.includes("for index in range(2):")&&runner.includes("successful_proof_actions=8"),"only the two selected targets may register eight actions");
  need(runner.includes("wall=1200")&&runner.includes("'-j1','-DwarningAsError=true'"),"strict action resources and warning discipline literal");
  const util=get("selected/controls/reference_gate_utility.py");
  need(pin(util).blob==="deed45c8ca9bcf6ae7815250c20e8e7b1945c673","original gate utility unchanged");
  const stage=get("selected/hosted/run_stage.py"),collect=get("selected/hosted/collect_evidence.py");
  need(stage.includes("os.sched_setaffinity")&&stage.includes("os.sched_getaffinity"),"hosted stage binds one actual allowed CPU");
  need(collect.includes("for name in [\'accepted.json\',\'completion.json\']:")&&collect.includes("else None")&&collect.includes("acceptance_not_inferred_from_object_existence=True"),"evidence collector retains individual and completion states separately");
  const maintenance=get("selected/hosted/maintenance_check.py");
  need(!wf.includes("maintenance_check.py"),"original sparse workflow claims no actual maintenance execution");
  need(maintenance.includes("'--changed',base")&&!maintenance.includes("--report-json"),"original maintenance uses zero-target-compatible verifier invocation");
  need(maintenance.includes("'unittest','discover','-s','tools','-p','test_*.py'")&&maintenance.includes("'audit_checkpoints'")&&maintenance.includes("'audit_preservation'")&&maintenance.includes("'check_documentation_language'"),"original maintenance script lists unchanged repository gates");
  need(maintenance.includes("if dirty:")&&maintenance.includes("raise RuntimeError('Catalog or maintenance generated changes require review"),"dirty generated catalog requires review and resealing");
  need([...maintenance.matchAll(/\[[\'"]git[\'"],[\'"]([^\'"]+)[\'"]/g)].every(m=>!["add","commit","push","update-ref","reset"].includes(m[1])),"maintenance performs no staging, commit, push, or reset");
  const catalog=get("repository/base_catalog"),verify=get("repository/base_verify"),audit=get("repository/audit_checkpoints");
  need(catalog.includes("OUTPUTS = (")&&catalog.includes("import lean_source")&&catalog.includes("import source_coverage"),"catalog OUTPUTS obtained by importing original tools directory module");
  need(catalog.includes("active = {p for p in paths if p.endswith('.lean')}")&&catalog.includes("if active != registered:"),"exact all-Lean registry rule establishes F01");
  const rawLean=entries.filter(e=>e.path.endsWith(".lean"));
  need(rawLean.length===4&&rawLean.every(e=>e.path.startsWith("research/")),"four unregistered research Lean leaves confirmed");
  findings.push({id:"F01",severity:"BLOCKER",subject:"Raw research .lean leaves fail the unchanged catalog registry",evidence:{paths:rawLean.map(e=>e.path),catalog_git:byTag["repository/base_catalog"].git_blob,lines:"955-982"},required_successor:"Archive source/audit leaves as .lean.txt with exact repository-to-owned-stage mappings; preserve every Lean byte and original capsule."});
  need(!guard.includes("ls-tree")&&!guard.includes("100644")&&guard.includes("(repo/p['workflow_path']).read_text()"),"missing Git-mode and raw-workflow binding establishes F02");
  findings.push({id:"F02",severity:"BLOCKER_FOR_EXACT_TREE_CLAIM",subject:"Guard checks payload bytes and path names but not Git modes; workflow read_text normalizes line endings",evidence:{guard_git:byTag["selected/hosted/guard_activation.py"].git_blob,lines:"19-26"},required_successor:"Compare exact git ls-tree path/mode/blob entries and workflow raw bytes against the reviewed policy/recipe, preserving original controls."});
  const pm=json("selected/hosted/payload_manifest.json");
  need(pm.schema==="p196.two-independent-hosted.exact-payload-manifest.v1"&&pm.owned_files.length===31&&pm.referenced_files.length===78&&!["files","entries","sources","source_files"].some(k=>k in pm),"unsupported custom manifest field shape");
  need(audit.includes('"manifest" in Path(p).name.lower()')&&!audit.includes(pm.schema)&&!audit.includes("owned_files")&&audit.includes('schema = "unsupported"')&&audit.includes('"needs-schema-review", "failed", "generated-not-rerun"'),"unchanged checkpoint audit rejects unsupported custom manifest schema");
  findings.push({id:"F03",severity:"BLOCKER",subject:"The custom hosted payload_manifest.json is unsupported by the unchanged checkpoint audit",evidence:{manifest_git:byTag["selected/hosted/payload_manifest.json"].git_blob,audit_git:byTag["repository/audit_checkpoints"].git_blob,lines:"2435-2440,2540-2555,2584-2641,3154-3179"},required_successor:"Preserve the custom runtime specification as an explicitly archived payload; add supported schema1 entries for actual repository leaves, with separate validated stage mapping and no self-cycle."});
  need(verify.includes('if REPORT_PATH:\n    REPORT["compiler_version"] = subprocess.run(')&&verify.indexOf('["lake", "env", "lean", "--version"]')<verify.indexOf("if targets is not None and not targets:"),"report-json invokes compiler version before empty-target branch");
  need(verify.includes('if targets is not None and not targets:\n    r = subprocess.CompletedProcess([], 0, "", "")')&&verify.includes("if todo_mods:")&&verify.includes("if audit_projects is not None and name not in audit_projects: continue"),"plain changed-only empty selection requires no Lean/checker invocation");
  need(audit.includes('role="transported-file"')&&audit.includes('value.get("schema") == 1')&&audit.includes('_digest(row.get("git_blob_sha1"), 40)'),"supported schema1 transport validates actual repository-root paths and all three pins");
  const aaec=json("repository/parent_aaec_manifest");
  need(audit.includes("declared, current_files = [dict(ledger)], files")&&aaec.schema==="p196.prefix3_reports.no_ref_input.v1","AAEC retained ledger does not require speculative output-commit fetch");
  need(I.observations.log_tool_schema.name==="mcp__codex_apps__github_fetch_workflow_job_logs"&&I.observations.log_tool_schema.description.includes("content: string")&&I.observations.job_logs_read===0,"decoded job-log interface inspected without reading job logs");
  return {schema:"p196.root113.original-activation-review.actual-static-checks.v1",status:"REVIEW_COMPLETE_BLOCKERS_PRESENT",passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,findings,findings_count:findings.length,accepted_provider_compilations:0,accepted_provider_replays:0,native_actions:0,repository_checks_executed:0,ref_mutations:0,workflow_activations:0,own_contributions_independently_reviewed:false};
}

