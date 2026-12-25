// Data-only source and metadata validator. It contains no Lean or mathematical search execution.
function utf8(s){return Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function sha256(s){
const b=utf8(s),n=b.length;
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
b.push(128);while(b.length%64!==56)b.push(0);
const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;
for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);
for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);
const R=(x,k)=>(x>>>k)|(x<<(32-k));
for(let off=0;off<b.length;off+=64){
const w=new Array(64);
for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2],a=R(x,7)^R(x,18)^(x>>>3),c=R(y,17)^R(y,19)^(y>>>10);w[t]=(w[t-16]+a+w[t-7]+c)>>>0;}
let [a,c,d,e,f,g,h,i]=H;
for(let t=0;t<64;t++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0;const t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
H=H.map((v,j)=>(v+[a,c,d,e,f,g,h,i][j])>>>0);
}return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
"use strict";
function stripLeanCommentsAndStrings(text) {
  let out = "", depth = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], n = text[i + 1];
    if (depth) {
      if (c === "/" && n === "-") { depth++; out += "  "; i++; }
      else if (c === "-" && n === "/") { depth--; out += "  "; i++; }
      else out += c === "\n" ? "\n" : " ";
    } else if (quoted) {
      out += c === "\n" ? "\n" : " ";
      if (escaped) escaped = false;
      else if (c === "\\") escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === "/" && n === "-") { depth = 1; out += "  "; i++; }
    else if (c === "-" && n === "-") {
      while (i < text.length && text[i] !== "\n") { out += " "; i++; }
      if (i < text.length) out += "\n";
    } else if (c === '"') { quoted = true; out += " "; }
    else out += c;
  }
  if (depth || quoted) throw new Error("Unterminated Lean comment or string");
  return out;
}

function validate444Recovery(x) {
 const checks=[];
 const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const tuple=r=>({imports:r.imports,module:r.module,object_sha256:r.object_sha256,source_sha256:r.source_sha256});
 const byModule=a=>a.map(tuple).sort((a,b)=>a.module<b.module?-1:a.module>b.module?1:0);
 const input=JSON.parse(x.inputs),m=JSON.parse(x.manifest),core=JSON.parse(x.core),old=JSON.parse(x.old_core),expected=JSON.parse(x.expected444),inc=JSON.parse(x.increment5);
 const gate=JSON.parse(x.receipts["new_target_gate/receipt.json"]),rr=JSON.parse(x.root_review),binding=JSON.parse(x.original_bindings);
 const source=JSON.parse(x.source_binding),intake=JSON.parse(x.intake_binding),sourceReview=JSON.parse(x.control_bodies["source_interface_review.json"]);
 check("candidate commit",x.actual_commit.sha==="4a3e223d01191f8e9a2f9ef9a4b4da64aaf553ac");
 check("candidate actual tree",x.actual_commit.tree.sha==="8ba8d33585a7f2c949831056a1f305ee1cc2bfd6");
 check("candidate sole parent",eq(x.actual_commit.parents.map(p=>p.sha),["0735a0e0842eaec43538fdec5b6328d4ebc64714"]));
 check("nine current manifest inputs",m.files.length===9&&m.file_count===9);
 let bytes=0;
 for(const r of m.files){
   const raw=x.current_files[r.relative_path];check("current file pin "+r.relative_path,typeof raw==="string"&&sha256(raw)===r.sha256&&utf8(raw).length===r.utf8_bytes);
   bytes+=utf8(raw).length;
   if(r.relative_path!=="workflow.yml"){
     const e=x.current_tree.tree.find(e=>e.path===r.relative_path);
     check("actual current tree "+r.relative_path,!!e&&e.type==="blob"&&e.sha===r.git_blob_sha&&e.size===r.utf8_bytes);
   }
 }
 check("exact nine-file bytes",bytes===468553&&bytes===m.total_utf8_bytes);
 check("actual workflow path read",x.actual_workflow_exact===true);
 check("inputs pin",sha256(x.inputs)==="25b32eeac5d662789858603470d75add87dc91b3497c6ec14ee9e42abb6ba4ff");
 check("program pin",sha256(x.program)==="f35186e83c8e32adaeaab77f86080aa5e56c9dfa0c3c0ed8a1a81224f15626ed");
 check("workflow pin",sha256(x.workflow)==="7e0335dc9e4dcaf2bb3844e6e10a02cf11bc5ce6c4d60909231d3cf27ffc1e93");
 check("baseline program pin",sha256(x.baseline_program)==="d1d35bc1782c9f8deb372d417d51f08d977f5f0c868526e956901881a3a233a3");
 check("baseline workflow pin",sha256(x.baseline_workflow)==="3012b1ab822a6e353f864f75d88c518294b8f9205d18c0c95e32680faef3e3d5");
 const baselineReport=JSON.parse(x.baseline_report);
 check("baseline actual metadata pass",baselineReport.status==="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY"&&baselineReport.script_sha256===sha256(x.baseline_program)&&baselineReport.compiler_calls===0&&baselineReport.intake_calls===0);
 const normalized=x.baseline_program.replaceAll("439","__TARGET__").replaceAll("426","439").replaceAll("__TARGET__","444").replaceAll("original29","original30").replaceAll("completion29","completion30");
 check("exact identifier-only program successor",normalized===x.program);
 let wf=x.baseline_workflow;
 for(const r of x.workflow_transforms){check("workflow transformation occurrences "+r.before,wf.split(r.before).length-1===r.occurrences);wf=wf.split(r.before).join(r.after);}
 check("exact thirteen-transform workflow",x.workflow_transforms.length===13&&wf===x.workflow);
 check("original identity",input.original_run===51755670342&&input.original_job===159998735818&&input.original_head==="087ab42e9cfe8e149ffb5c77b600f11ef0cd8bd8");
 check("original archive exact",eq(input.artifact,{bytes:357648625,id:17837690759,sha256:"19c9151f5f01b8bed53e0539bc19ebd223f6921de4ee858c317af9e716d2d7b9"}));
 check("member counts remain unobserved",input.expected_counts.zip_members===null&&input.expected_counts.prior_history_members===null);
 check("original gate exact",sha256(x.receipts["new_target_gate/receipt.json"])===input.original_gate_sha256&&input.original_gate_sha256==="59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024");
 check("original partition",gate.targets.length===36&&gate.requested_endpoint_audits===68&&gate.new_objects_checked===5&&gate.endpoint_audits_checked===11&&gate.failed_modules.length===9&&gate.blocked_modules.length===22&&gate.accepted_object_pairs_unchanged===439);
 check("old proof execution absent",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0);
 check("Root original review pin",sha256(x.root_review)==="ff43470d5cc4430c3b44c8459be72b6411550ca13a89be301c12c5dfa23b24b7"&&rr.status==="ACCEPT_5_ORIGINAL_PASSES_EXACT444_UNION"&&rr.new_objects===5&&rr.endpoint_audits===11&&rr.accepted_union===444);
 check("core439 pin",sha256(x.old_core)===input.accepted439_core_sha256&&old.pairs.length===439);
 check("core444 pin",sha256(x.core)===input.accepted444_core_sha256&&sha256(x.core)==="98d054e45e981c1632920c326552ed9fae2e47a426c2eedbd01d184c5781c205");
 check("exact ordered old439 prefix",eq(core.pairs.slice(0,439),old.pairs));
 check("exact ordered original five increment",eq(core.pairs.slice(439).map(tuple),inc.map(tuple))&&inc.length===5);
 check("444 unique modules",core.pairs.length===444&&new Set(core.pairs.map(r=>r.module)).size===444);
 check("all Root444 tuples with ordered imports",expected.length===444&&eq(byModule(core.pairs),byModule(expected)));
 check("Root444 expected pin",sha256(x.expected444)===input.root_expected444_pairs_sha256);
 check("new five original target order",eq(inc.map(r=>r.module),gate.targets.filter(r=>r.status==="PASSED").map(r=>r.module)));
 check("full source binding pin",sha256(x.source_binding)==="dd32019fa4a55c0c3b5fb23551acd6c147d20114903894af01856c694f0ef5a4");
 check("full intake binding pin",sha256(x.intake_binding)==="a476c7c8bf71260ea8fa0ef7e8843d2b04b0d8728822b562e0c8417ae480b3f4");
 check("source identity and count",source.source_commit==="b8564636841ec2179f752f78686f480c374dacac"&&source.actual_tree_file_readbacks.length===117);
 check("intake identity and count",intake.commit==="5c9cdd304cc9a556044387bdf12b47512fff70c5"&&intake.files.length===698);
 const derived={};
 for(const r of source.actual_tree_file_readbacks){derived["published_sources/"+r.relative_path]={bytes:r.utf8_bytes,sha256:r.sha256};}
 for(const r of intake.files){derived["published_intake/"+r.relative_path]={bytes:r.bytes,sha256:r.sha256};}
 check("twenty-seven original controls",Object.keys(x.control_bodies).length===27);
 for(const [p,raw]of Object.entries(x.control_bodies)){derived["published_controls/"+p]={bytes:utf8(raw).length,sha256:sha256(raw)};}
 check("842 distinct independently derived publication pins",Object.keys(derived).length===842&&Object.keys(input.expected_published_files).length===842);
 for(const [p,pin]of Object.entries(derived)){check("published pin "+p,eq(pin,input.expected_published_files[p]));}
 const groups=Object.keys(derived).reduce((a,p)=>(a[p.split("/")[0]]=(a[p.split("/")[0]]||0)+1,a),{});
 check("exact publication partitions",groups.published_sources===117&&groups.published_intake===698&&groups.published_controls===27);
 const receipts=Object.entries(x.receipts);
 check("nineteen complete original receipt texts",receipts.length===19&&Object.keys(input.original_receipt_pins).length===19);
 for(const [p,raw]of receipts){
   const pin={bytes:utf8(raw).length,sha256:sha256(raw)};
   check("original receipt "+p,eq(pin,input.original_receipt_pins[p]));
 }
 let audits=0;
 for(const row of gate.targets){
   const selected=sourceReview.source_bindings.find(r=>r.module===row.module);
   check("original selected source "+row.module,!!selected&&selected.source_sha256===row.source_sha256&&eq(selected.endpoints,row.endpoints));
   if(row.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){check("blocked not accepted "+row.module,!core.pairs.some(r=>r.module===row.module));continue;}
   const marker="/p196_exact439_completion30/",member=row.builder_receipt.split(marker)[1];
   const raw=x.receipts[member],r=JSON.parse(raw);
   check("builder receipt join "+row.module,sha256(raw)===row.builder_receipt_sha256&&r.module===row.module&&r.source_sha256===row.source_sha256&&r.source_unchanged===true);
   if(row.status==="PASSED"){
     const current=inc.find(t=>t.module===row.module);
     check("new tuple follows original success "+row.module,!!current&&current.source_sha256===r.source_sha256&&current.object_sha256===r.olean_sha256&&eq(current.imports,selected.imports)&&r.passed===true&&r.axiom_audit_passed===true&&r.steps.every(t=>t.exit_code===0));
     check("original imported endpoint audit "+row.module,row.imported_endpoint_audit.exit_code===0&&eq(Object.keys(row.imported_endpoint_axioms).sort(),row.endpoints.slice().sort()));
     audits+=row.endpoints.length;
   }else{check("actual failed not accepted "+row.module,row.status==="FAILED_NOT_ACCEPTED"&&r.passed===false&&!core.pairs.some(r=>r.module===row.module));}
 }
 check("eleven original imported endpoint audits",audits===11);
 check("original context bindings pin",sha256(x.original_bindings)==="468376e96f59b4362a09818b335c8e25b332c414acd8638bdcd16b51452f2b8e");
 check("original context preserves failure lists",eq(binding.failed_modules,gate.failed_modules)&&eq(binding.blocked_modules,gate.blocked_modules));
 check("custody remains offline and unclaimed",binding.original_zip_crc==="PENDING_OFFLINE_MATERIALIZATION"&&binding.original30_library_file_id===null&&input.prior_custody.original_transfer_calls===1);
 const imports=(x.program.match(/^(?:import|from) .+$/gm)||[]);
 check("recovery imports only six stdlib packages",eq(imports,["import argparse","import hashlib","import json","from pathlib import Path, PurePosixPath","import stat","import zipfile"]));
 check("no subprocess or runtime proof dispatch",!/\b(?:subprocess|importlib|os\.system|Popen|exec\s*\(|eval\s*\()\b/.test(x.program));
 check("object and cache members excluded",x.program.includes('not name.endswith((".olean", ".ilean", ".pyc"))')&&x.program.includes('"__pycache__" not in PurePosixPath(name).parts'));
 check("exact prior manifest projection retained",x.program.includes('projection == core["pairs"]')&&x.program.includes('inputs["accepted439_core_sha256"]'));
 check("archive validation before ZIP parse",x.program.indexOf('file_digest(archive_path) == spec["sha256"]')<x.program.indexOf("zipfile.ZipFile(archive_path)"));
 check("member safety checks retained",["Duplicate ZIP names","Encrypted ZIP member","ZIP symlink","Oversized metadata member","Metadata byte budget exceeded"].every(t=>x.program.includes(t)));
 check("failure report rethrows",x.program.includes('report.update({"status":"FAILED_METADATA_RECOVERY"')&&x.program.includes('emit_json(output/"report.json", report)\n        raise'));
 check("static is first executable workflow step",x.workflow.indexOf("Validate the exact data-only recovery program")<x.workflow.indexOf("Read the pinned original archive once"));
 check("one pinned downloader call",x.workflow.split("module.download_artifact(").length===2);
 check("one recovery CLI",x.workflow.split('python3 "$P196_PACKET/recover_metadata.py"').length===2);
 check("pipeline propagates failure",x.workflow.includes("set -euo pipefail")&&x.workflow.includes('2>&1 | tee "$RUNNER_TEMP/p196_accepted444_metadata_execution.log"'));
 check("always preservation and upload",x.workflow.split("if: always()").length===3&&x.workflow.includes("if-no-files-found: error"));
 check("full metadata framing",["RECEIPT_SHA256 ","RECEIPT_UTF8_BYTES ","BEGIN_FULL_RECEIPT ","END_FULL_RECEIPT "].every(t=>x.workflow.includes(t)));
 check("read-only GitHub permissions",x.workflow.includes("permissions:\n  contents: read\n  actions: read"));
 check("fresh finite branch",x.workflow.includes("research/ffba-accepted444-metadata-recovery-20261224")&&x.workflow.includes("cancel-in-progress: false"));
 check("branch absence read",x.branch_absent===true);
 check("pinned helper exact in current tree",sha256(x.downloader)==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"&&x.helper_present===true);
 check("helper main guarded",x.downloader.includes('if __name__ == "__main__":\n    raise SystemExit(main())'));
 return {schema:"p196-accepted444-independent-source-data-validation/v1",status:"PASS_CLOUD_SOURCE_AND_DATA_RUNTIME_PENDING",
   check_count:checks.length,checks,all_checks_pass:true,publication_pin_count:842,receipt_count:19,accepted_tuple_count:444,
   original_partition:{prior:439,passed:5,audits:11,failed:9,blocked:22},
   program_execution:false,native_ast_executed:false,native_yaml_executed:false,
   compiler_calls:0,checker_calls:0,prepare_calls:0,read_intake_calls:0,artifact_downloads:0,numeric_queries:0,ref_mutations:0,
   current_hosted_metadata_runtime:"PENDING",current_original_object_crc:"NOT_CLAIMED"};
}
