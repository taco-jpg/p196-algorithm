function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function reviewTask16Receiver(B,H) {
  const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
  const eq=(x,y)=>JSON.stringify(sorted(x))===JSON.stringify(sorted(y)),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]),J=k=>JSON.parse(B[k]);
  const program=B.receiver,validator=B.validator,workflow=B.workflow,delta=J("delta"),plan=J("plan"),contract=J("contract"),bindings=J("functions"),caseData=J("case"),provider=caseData.providers[0],authority=J("authority"),records=J("stageBindings"),result=J("originalResult"),staticInput=J("staticInput"),recovery=J("recovery"),binding=J("actualBinding");
  ck("current.source.actual.binding",binding.source_core==="15e9c46605993eb726b2900c5f449265e07c95a2"&&binding.current_review_report_source_commit===binding.source_core&&binding.source_identity_binding_pending===false);
  ck("current.source.author.excluded",binding.source_author==="V1 /root/v1_minimal_review"&&binding.source_author_excluded===true&&binding.current_independent_controls_required===2);
  for(const [name,text,key] of [["receiver",program,"receiver_pin"],["validator",validator,"validator_pin"],["workflow",workflow,"workflow_pin"],["prepared.plan",B.plan,"prepared_plan_pin"]])ck("whole.pin."+name,pin(text,binding[key])&&pin(text,contract[key]));
  ck("receiver.whole.baseline",pin(B.baselineReceiver,delta.receiver.baseline));ck("receiver.whole.current",pin(program,delta.receiver.current));
  ck("receiver.exact16.frames",delta.receiver.replacements.length===16);
  const apply=(old,next,frames,label)=>{let f=old,r=next;for(const [i,x]of frames.entries()){ck(label+".forward.count."+i,f.split(x.before).length-1===x.count);f=f.split(x.before).join(x.after);}ck(label+".forward.whole",f===next);for(const [i,x]of [...frames].reverse().entries()){ck(label+".inverse.count."+i,r.split(x.after).length-1===x.count);r=r.split(x.after).join(x.before);}ck(label+".inverse.whole",r===old);};
  apply(B.baselineReceiver,program,delta.receiver.replacements,"receiver");
  ck("workflow.exact2.frames",delta.workflow.replacements.length===2);apply(B.baselineWorkflow,workflow,delta.workflow.replacements,"workflow");
  const split=s=>{const m=[...s.matchAll(/^(?:def|class) (\w+)\b/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));};
  const old=split(B.baselineReceiver),now=split(program);ck("full.function.inventory26",Object.keys(now).length===26&&eq(Object.keys(now),Object.keys(old))&&bindings.receiver_block_count===26);
  for(const row of bindings.receiver_blocks){ck("block.before."+row.name,pin(old[row.name],row.before));ck("block.after."+row.name,pin(now[row.name],row.after));ck("block.literal.status."+row.name,(old[row.name]===now[row.name])===row.whole_literal);}
  ck("full.literal.blocks22",bindings.receiver_blocks.filter(x=>x.whole_literal).length===22);
  ck("validator.whole.literal14690",H(validator).bytes===14690&&pin(validator,delta.validator)&&pin(validator,bindings.validator_pin));
  const at=B.nativeController.indexOf("    def stage(self,index,kind,target):"),end=B.nativeController.indexOf("\n    def ",at+4);
  ck("actual.native.stage.extraction",at>=0&&end>at&&B.nativeController.slice(at,end+1)===B.stage);
  ck("native.stage.literal5290",H(B.stage).bytes===5290&&pin(B.stage,bindings.stage_pin)&&pin(B.stage,records.original_stage.extracted_pin));
  ck("native.controller.original.pin",pin(B.nativeController,authority.source_packet));
  ck("prepared.plan.unarmed",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
  ck("fixed.root.branch",plan.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&plan.owner==="Root95"&&plan.source_author===contract.author);
  ck("no.original.or.native.author.actions",authority.original_archive_requests===0&&authority.original_parser_invocations===0&&authority.native_processes===0&&authority.accepted_proof_replays===0);
  ck("exact.data.only.limits",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true);
  ck("exact.group.provider.endpoint.members",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===2&&plan.selected_member_count===10&&caseData.providers.length===1&&caseData.selected_member_count===10);
  ck("case.file.pin",pin(B.case,plan.cases[0].pin)&&pin(B.case,binding.current_case_pin));
  ck("only.accepted.Task16",provider.module==="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"&&eq(plan.module_order,[provider.module])&&provider.original_target_index===1);
  ck("case.original.identity",caseData.original.run_id===52229843513&&caseData.original.job_id===161514930156&&caseData.original.run_attempt===1&&caseData.original.head==="38a676a75b266fde3f19d72efe302870facc50cc");
  ck("case.original.artifact",caseData.original.artifact_id===18023991399&&caseData.original.zip_bytes===8740182&&caseData.original.zip_sha256==="b39580c49a5060e9922faa4d1220c55f0895511b0fcab5166ae9005eb1a70dc6");
  ck("case.original.bundle",caseData.original.tar_bytes===8756790&&caseData.original.tar_sha256==="90ecb0a9782c5b267524429ede95b83aaf34221671f1055c2b2774b3116b54cc"&&caseData.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
  ck("original.latches.remain.closed",caseData.original_terminal_latch==="CLOSED_SPENT1"&&caseData.saved_parser_latch==="CLOSED_SPENT1");
  ck("archive.single.unrequested.owner",caseData.archive_latch.owner==="Root95"&&caseData.archive_latch.state==="UNREQUESTED0"&&caseData.archive_latch.requests===0&&caseData.archive_latch.maximum_requests===1);
  ck("saved.result.valid.partial",result.checks_passed===166&&result.checks_failed===0&&result.transcript_valid===true&&result.full_cohort_native_acceptance===false&&result.accepted_module_count===1&&result.accepted_endpoint_count===2);
  ck("complete.original.partition",eq(caseData.original_partition,result.partition)&&eq(caseData.original_accepted_records,result.accepted)&&caseData.full_cohort_acceptance_present===false&&caseData.original_conclusion==="failure");
  ck("original.recovery.closed",recovery.log_requests===1&&recovery.parser_executions===1&&recovery.archive_requests===0&&recovery.log_channel_closed&&recovery.parser_channel_closed);
  ck("source.packet.exact65194",caseData.original_source_packet_commit==="65194f8a1a949a994deab4d84d8315c98649cb70");
  ck("whole.frozen.scope.bytes",B.scope===B.originalScope&&pin(B.scope,caseData.original_scope_pin));
  ck("whole.frozen.scope.values",eq(caseData.original_scope,JSON.parse(B.scope))&&eq(caseData.original_scope,staticInput.scope));
  ck("whole122.context.membership",caseData.original_old_module_count===122&&Object.keys(caseData.expected_old_objects).length===122&&eq(Object.keys(caseData.expected_old_objects).sort(),Object.keys(staticInput.expectedOldObjects).sort()));
  for(const module of Object.keys(caseData.expected_old_objects))ck("original.object."+module,eq(caseData.expected_old_objects[module],staticInput.expectedOldObjects[module]));
  ck("accepted.record.literal",eq(provider.accepted_record,result.accepted[0])&&provider.accepted_key===null&&provider.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  ck("exact.accepted.object",provider.object.bytes===930080&&provider.object.sha256==="ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34");
  ck("full.accepted.type.maps",eq(provider.full_type,staticInput.fullTypes.modules[0])&&provider.endpoints.length===2&&eq(provider.endpoints,result.accepted[0].endpoints));
  ck("exact.accepted.source",B.source===B.sourceAuthority&&pin(B.source,provider.source));
  ck("exact.accepted.audit",B.audit===B.auditAuthority&&pin(B.audit,provider.audit));
  ck("original.context.sha",caseData.dependency_context_sha256==="d7c5197359656b0651b9d6b8e2f23b66aebef4b38d8140edc7bdc8d2ed462958"&&caseData.dependency_context_sha256===provider.accepted_record.dependency_context_sha256);

  ck("strict.original.runtime",eq(caseData.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&caseData.runtime.address_space_limit_bytes===8589934592&&caseData.runtime.max_native_wall_seconds===1200);
  ck("official.checker",caseData.runtime.checker_sha256===staticInput.expectedCheckerSha256&&caseData.runtime.checker_sha256===provider.accepted_record.checker.sha256);
  ck("official.lean",caseData.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  ck("three.current.receipt.records",provider.saved_stage_records.length===3&&records.serialized_record_pins.length===3&&records.accepted_receipts.length===3);
  const receiptPins=[];
  for(const [i,kind]of ["compile","replay","audit"].entries()){
    const marker=result.stages[i],{name,...receipt}=marker,held=provider.saved_stage_records[i],serialized=JSON.stringify(sorted(receipt),null,2)+"\n";
    ck("receipt.original.marker."+kind,marker.module===provider.module&&marker.kind===kind&&marker.status==="PASS"&&marker.name==="01-"+kind);
    ck("receipt.whole.current.equals.saved."+kind,eq(held,receipt)&&!Object.hasOwn(held,"name"));
    ck("receipt.full.keys."+kind,eq(Object.keys(held).sort(),[...records.saved_stage_record_keys].sort()));
    ck("receipt.exact.json.pin."+kind,pin(serialized,records.serialized_record_pins[i])&&H(serialized).sha256===provider.accepted_record.stage_receipts[i].sha256);
    ck("receipt.command.literal."+kind,eq(held.command,marker.command));
    ck("receipt.direct.dependencies."+kind,eq(held.direct_dependency_bindings,Object.fromEntries(provider.imports.map(dep=>[dep,caseData.expected_old_objects[dep]]))));
    ck("receipt.clean.stage."+kind,held.returncode===0&&held.failure===null&&held.warning_seen===false&&held.timed_out===false&&held.interrupted===false);
    ck("receipt.whole.original.source.map."+kind,eq(held.source_hashes_before,Object.fromEntries(caseData.original_scope.targets.map(t=>[t.module,t.source_sha256])))&&eq(held.source_hashes_before,held.source_hashes_after));
    receiptPins.push({name,...H(serialized)});
  }
  ck("receipt.binding.saved.complete",eq(records.bindings,result.stage_record_bindings.slice(0,3)));
  ck("receipt.accepted.hash.list",eq(records.accepted_receipts,provider.accepted_record.stage_receipts));
  ck("three.per.provider.expressions",program.split('"original_stage_receipts": 3 * len(verified)').length-1===2);
  ck("batch.total.three",program.includes('"original_stage_receipts": 3,\n        "received_original_requests"'));
  const acceptedBytes=H(JSON.stringify(sorted(provider.accepted_record),null,2)+"\n").bytes,known=provider.source.bytes+provider.audit.bytes+provider.object.bytes+acceptedBytes+receiptPins.reduce((n,p)=>n+p.bytes,0);
  ck("selected.nonshared.total",known===953197&&known===authority.caps.known_selected_nonshared_bytes);
  ck("selected.aggregate.exact",caseData.limits.max_selected_total_bytes===known+3*1048576&&caseData.limits.max_selected_total_bytes===4098925);
  ck("measured.archive.bounds",caseData.limits.max_zip_bytes===caseData.original.zip_bytes&&caseData.limits.max_tar_gzip_bytes===caseData.original.tar_bytes&&caseData.limits.max_object_bytes===provider.object.bytes);
  ck("uncompressed.bounds",caseData.limits.max_zip_uncompressed_bytes===caseData.original.tar_bytes&&caseData.limits.max_total_uncompressed_bytes===134217728&&caseData.limits.max_tar_members===4096&&caseData.limits.max_zip_members===32);
  const expectedPaths={source:"actual-target-files/"+provider.module.replaceAll(".","/")+".lean",object:"actual-target-files/"+provider.module.replaceAll(".","/")+".olean",audit:"original-target-inputs/"+provider.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+provider.module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
  ck("seven.exact.accepted.member.roles",eq(provider.member_paths,expectedPaths));
  ck("three.exact.shared.members",eq(caseData.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
  ck("ten.unique.selected.members",new Set([...Object.values(provider.member_paths),...Object.values(caseData.shared_member_paths)]).size===10);
  for(const [file,p]of Object.entries(plan.input_pins))ck("prepared.full.input."+file,pin(B.files[file],p));
  ck("literal.validator.real.git.authority",H(validator).git_blob===B.baselineValidatorGit);
  const rchecks=[
    ["only.three.Git.mutations",'method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")'],
    ["original.archive.only.fixed.ids","ORIGINAL_IDS = ((52229843513, 18023991399),)"],
    ["single.archive.request",'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:'],
    ["persisted.spent.before.request",'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})'],
    ["batch.one.request",'require(STATE["original_download_requests"] <= 1, "Batch original request cap")'],
    ["no.repeat.process",'require(not OUT.exists() and not OUT.is_symlink(), "Existing receiving directory; no retry")'],
    ["retain.partial.bytes",'saved.flush()'],
    ["authenticated.zip.bytes",'len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]'],
    ["authenticated.tar.bytes",'len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]'],
    ["complete.selected.validation",'verified = validator.validate_original_members(case, members)'],
    ["validation.precedes.publication","members, verified, work = receive(case, validator)\n            parent = publish_group(config, case, members, verified, work, parent)"],
    ["published.immutable.Git.origins",'"format": "immutable-git-members"'],
    ["group.v2.literal",'"schema": "p196-verified-original-modules-receiving-v2"'],
    ["parent.ref.integrity",'[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'],
    ["current.full.reports",'"Current report full pin"'],
    ["current.source.identity",'report["source_commit"] == source'],
    ["distinct.non.author.controls",'require(len(reviewers) == 2, "Distinct Root and independent controls")'],
    ["exclude.current.author",'report["reviewer"] != "V1 /root/v1_minimal_review"'],
    ["concurrent.workflow.exclusion",'require(not (ROOT / relative(name)).exists(), "Another native/receiving workflow is still active")'],
    ["original.logs.closed",'case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'],
    ["six.activation.fields",'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'],
    ["original.failures.not.promoted",'"original_partition": case["original_partition"]'],
    ["failure.custody.retained",'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"']
  ];
  for(const [name,text]of rchecks)ck("receiver.guard."+name,program.includes(text));
  ck("one.persisted.latch.order",program.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<program.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'));
  ck("anonymous.signed.redirect",program.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&program.includes('not parsed.username and not parsed.password'));
  ck("no.native.or.ref.execution",!program.includes("subprocess.Popen")&&!program.includes("subprocess.run")&&!program.includes("os.system")&&!program.includes('"git/refs')&&!program.includes('"actions/jobs/'));
  ck("only.git.subprocesses",(program.match(/subprocess\.check_output/g)||[]).length===2&&program.includes('["git", "show"')&&program.includes('["git", "rev-parse", "HEAD"]'));
  ck("literal.strict.validator",validator.includes('stage["command"] == command')&&validator.includes('stage["object_hashes_after"] == after')&&validator.includes('set(context["dependencies"]) == set(case["expected_old_objects"])')&&validator.includes('stage == saved[0]'));
  ck("validator.no.executed.runtime",!validator.includes("subprocess")&&!validator.includes("urllib")&&!validator.includes("exec("));
  ck("original.replay.not.requested",plan.accepted_proof_replays===0&&program.includes('"accepted_proof_processes": 0'));
  ck("earlier.receiver.forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-native122-two.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
  ck("complete.forbidden.workflow.binding",eq(plan.forbidden_active_workflows,contract.forbidden_active_workflows));
  ck("workflow.push.branch",workflow.includes("on:\n  push:\n    branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]"));
  ck("workflow.bounded.no.cancel",workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 12")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600"));
  ck("workflow.syntax.before.original",workflow.indexOf("python3 -m py_compile")<workflow.indexOf("python3 -u"));
  ck("workflow.always.custody",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("retention-days: 90"));
  ck("workflow.no.native.binary",!workflow.includes("lake build")&&!workflow.includes("lean4checker")&&!workflow.includes("git push"));
  return {status:"PASS",checks_passed:checks.length,checks_failed:0,checks,receiptPins,selected_nonshared_bytes:known,receiver_blocks:26,literal_receiver_blocks:22};
}

function checkReceiverReport(report,B,H) {
  const c=JSON.parse(B.contract),checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  for(const key of c.required_report_fields)ck("required."+key,Object.hasOwn(report,key));
  ck("schema",report.schema===c.report_schema);ck("status",report.status==="PASS");
  ck("current.source",report.source_commit==="15e9c46605993eb726b2900c5f449265e07c95a2");
  ck("non.author",typeof report.reviewer==="string"&&report.reviewer!==c.author);
  ck("positive.current.checks",report.checks_passed>0&&report.checks_failed===0);
  for(const [field,role]of [["receiver_sha256","receiver"],["validator_sha256","validator"],["workflow_sha256","workflow"],["prepared_plan_sha256","plan"]])ck(field,report[field]===H(B[role]).sha256);
  ck("substantive.findings",report.findings.length>=12&&report.findings_count===report.findings.length);
  ck("zero.original.execution",Object.values(report.operations).every(v=>v===0));
  return {checks_passed:checks.length,checks_failed:0,checks};
}
const REFERENCES=[
  {
    "role": "receiver",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/receive_originals.py",
    "bytes": 32843,
    "sha256": "643a7d3c0476b9268ca197f27972873a02dd25a707b218348d85d02272e39f37",
    "git_blob": "53f19fae5f974e4d22e98d244cdf4a3d5dae5b13"
  },
  {
    "role": "validator",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/validate_originals.py",
    "bytes": 14690,
    "sha256": "782317c559491a5fa97397cc79f037e96d630809b496661c2a4e5eef309a8eeb",
    "git_blob": "a8167954ca8451bdab4cc1f75341918e0f822349"
  },
  {
    "role": "stage",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/NativeGate.stage.py.txt",
    "bytes": 5290,
    "sha256": "70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",
    "git_blob": "c42ff67d89c91817eccde743721f1a97c8fcdb7d"
  },
  {
    "role": "workflow",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/workflow_candidate.yml.txt",
    "bytes": 1810,
    "sha256": "6ce631ca53491fae2dda8d51392d4017a7a4510f759d8758809446694b096a08",
    "git_blob": "afeb3729a4f2dd3e7e55fa6b60ae1c988b391a73"
  },
  {
    "role": "delta",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/CONTROL_DELTA.json",
    "bytes": 5627,
    "sha256": "15d4c8ff936b6d917a0cc88ca2a235515653a8222de89e43bf185bd456a7c74a",
    "git_blob": "4d34a6313c8e59bfaece1e32f52cd36756ce20e0"
  },
  {
    "role": "plan",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/RECEIVE_PLAN.json",
    "bytes": 5296,
    "sha256": "6cac11bcc42d3bb8c1490149faa8779e736ef69e2118d0a0dba8eda267895828",
    "git_blob": "db8a354701d63c0c2ae2639d619d1d758f7317e7"
  },
  {
    "role": "contract",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/REVIEW_CONTRACT.json",
    "bytes": 4601,
    "sha256": "42b8c71f7596adf2b749a7d41727f369bd56f986b9d0212fe5d569e6c1d8039f",
    "git_blob": "07bbbf26b3dabee38af2256ff146b90a51d50388"
  },
  {
    "role": "functions",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/FUNCTION_BINDINGS.json",
    "bytes": 13196,
    "sha256": "fa198fe1d221454d9f1336d1e94991b157dbd4408b0954b499dd2e3c35bd4ec9",
    "git_blob": "2469687f2526db29bee6a04e9a0feeb96c302187"
  },
  {
    "role": "authority",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/INPUT_AUTHORITY.json",
    "bytes": 9668,
    "sha256": "c32fd40d35836d5b389676d05c7393f58a5a4af5294cf4d850a6ce06810f4c11",
    "git_blob": "a80e4cd32314779ca4f51dbe48bc648b8a55536f"
  },
  {
    "role": "stageBindings",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/STAGE_RECORD_BINDINGS.json",
    "bytes": 4397,
    "sha256": "74e0113d368a65d3e8ca8f9a360eb038f3189e051a571fb806ba4c41d8b340c3",
    "git_blob": "bd479ffb2d7b48d0dca488ef3ef4606542ca3efe"
  },
  {
    "role": "case",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/cases/run-52229843513/CASE.json",
    "bytes": 71517,
    "sha256": "a45f231465a761ac2ae910b58a4a0d2090daeb6eb4c6092b3fd611bb21b3068e",
    "git_blob": "c75ff8a61f52166392c3a5366590786635ee98a1"
  },
  {
    "role": "scope",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/cases/run-52229843513/ORIGINAL_SCOPE.json",
    "bytes": 21461,
    "sha256": "637f52a1d7505feda7d8fa8bec75e3d8268e20015d67cb8909fdf9c5729c171b",
    "git_blob": "65b149888eabbd9f60fe6ebe78b3601956c3c700"
  },
  {
    "role": "source",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/cases/run-52229843513/sources/OneSixHighThirdIncomingBound.lean.txt",
    "bytes": 9292,
    "sha256": "da8fe0ef9a934ec6567ed4deebd746c4828b7c9595543fe7a657bf0c731f353c",
    "git_blob": "8fe0dbff216d9a2a97768cdc50a6e756c04ae15e"
  },
  {
    "role": "audit",
    "commit": "15e9c46605993eb726b2900c5f449265e07c95a2",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/cases/run-52229843513/audits/OneSixHighThirdIncomingBound.lean.txt",
    "bytes": 1204,
    "sha256": "5ca02dc1033a66eb74e8723a50c41add4816dcaa2c338efe0876fb564b86a5fb",
    "git_blob": "eec62273e0100cb46a47aa7c3ef69f09e203cc1f"
  },
  {
    "role": "originalResult",
    "commit": "5c7810f318212de6b41be858fc4132f6d1aca79e",
    "path": "research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/RESULT.json",
    "bytes": 35918,
    "sha256": "7106cc1f44b7f388e3ab819c667f38cee3edfcc8cfca0e7ce4e61d3d8c6cac64",
    "git_blob": "520a1d0be860f38e8206d683e06769087be24a6e"
  },
  {
    "role": "staticInput",
    "commit": "5c7810f318212de6b41be858fc4132f6d1aca79e",
    "path": "research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/PARSER_INPUT_STATIC.json",
    "bytes": 78961,
    "sha256": "4a87152aa906c2b778f462ef1938caeb9966967d358ba7e487d94fc8f1fa106a",
    "git_blob": "f5d59921ce695eae4ad13c51bd89500eed76d8a8"
  },
  {
    "role": "recovery",
    "commit": "5c7810f318212de6b41be858fc4132f6d1aca79e",
    "path": "research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/RECOVERY.json",
    "bytes": 7293,
    "sha256": "35e4b0453f4bb7d583d915f9e4fd25fc5bb1d50ede2c45247852ea651df4f958",
    "git_blob": "6f577d6fb2d65204fc4ac5de0acb1f748a6bd073"
  },
  {
    "role": "originalScope",
    "commit": "5c7810f318212de6b41be858fc4132f6d1aca79e",
    "path": "research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/FROZEN_SCOPE.json",
    "bytes": 21461,
    "sha256": "637f52a1d7505feda7d8fa8bec75e3d8268e20015d67cb8909fdf9c5729c171b",
    "git_blob": "65b149888eabbd9f60fe6ebe78b3601956c3c700"
  },
  {
    "role": "baselineReceiver",
    "commit": "83bcc030a61f0104e9604da3b3dce11f9b2cfecf",
    "path": "research/checkpoints/serotine95-receive-native122-two-original/receive_originals.py",
    "bytes": 32863,
    "sha256": "7af97b040c6f37f3e3080005a1c94b7d16cabf9fa25123bc51570b5cfa012f4d",
    "git_blob": "8ce77827ebf269a49eafc7251f2054347c535149"
  },
  {
    "role": "baselineWorkflow",
    "commit": "83bcc030a61f0104e9604da3b3dce11f9b2cfecf",
    "path": "research/checkpoints/serotine95-receive-native122-two-original/workflow_candidate.yml.txt",
    "bytes": 1814,
    "sha256": "a550032df9b2817eab469f4f6f1e743bbeb67d513a02e18ff2b51481767e3426",
    "git_blob": "1a9b159e0ea7d52d8e54de6cafc26fc9e6a328fe"
  },
  {
    "role": "actualBinding",
    "commit": "7d6cecfdfabef2f0e084f11ad43690d02dc82ff6",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/binding/ACTUAL_SOURCE_BINDING.json",
    "bytes": 16164,
    "sha256": "1ed8173bce0775eac6ae9eb45352a04c486782140411a8004a1fe6a1757ff592",
    "git_blob": "112e05632dc6bd4536ab17f0eb5c4bb887215b60"
  },
  {
    "role": "authorReceipt",
    "commit": "500c44bcb8a08a1d5fa535968f90d1a537fdd281",
    "path": "research/checkpoints/serotine95-receive-task16-binary-original/PUBLICATION_READBACK.json",
    "bytes": 34385,
    "sha256": "0f49757ced44540cd869862566732a4839d7bda31ed5baa5878d3d7a72177ede",
    "git_blob": "ea895e45bc68ce3b4a32fc687ac2281045593517"
  },
  {
    "role": "sourceAuthority",
    "commit": "31142d47cb053264f0baf435107dcfe16ec932f3",
    "path": "research/checkpoints/actual196-one-six-high-third-binary-proof-repair/sources/OneSixHighThirdIncomingBound.lean.txt",
    "bytes": 9292,
    "sha256": "da8fe0ef9a934ec6567ed4deebd746c4828b7c9595543fe7a657bf0c731f353c",
    "git_blob": "8fe0dbff216d9a2a97768cdc50a6e756c04ae15e"
  },
  {
    "role": "auditAuthority",
    "commit": "c5de7bedfc04f42525c383222aef38fa60c7c1ad",
    "path": "research/checkpoints/actual196-one-six-high-third-axiom-print-adapter/sources/ImportedAudit.lean.txt",
    "bytes": 1204,
    "sha256": "5ca02dc1033a66eb74e8723a50c41add4816dcaa2c338efe0876fb564b86a5fb",
    "git_blob": "eec62273e0100cb46a47aa7c3ef69f09e203cc1f"
  },
  {
    "role": "nativeController",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/prepare_next_history_gate.py",
    "bytes": 182034,
    "sha256": "5ddf3d720cac5d778f08ec1bfed2b8a130e5ddc8fdb92616478faebbf2923d39",
    "git_blob": "09c600aa1da3515ca10b6fd263bb0e75ed73f90a"
  }
];
const FILE_ROLES={
  "receiver": "receive_originals.py",
  "validator": "validate_originals.py",
  "stage": "NativeGate.stage.py.txt",
  "workflow": "workflow_candidate.yml.txt",
  "delta": "CONTROL_DELTA.json",
  "plan": "RECEIVE_PLAN.json",
  "contract": "REVIEW_CONTRACT.json",
  "functions": "FUNCTION_BINDINGS.json",
  "authority": "INPUT_AUTHORITY.json",
  "stageBindings": "STAGE_RECORD_BINDINGS.json",
  "case": "cases/run-52229843513/CASE.json",
  "scope": "cases/run-52229843513/ORIGINAL_SCOPE.json",
  "source": "cases/run-52229843513/sources/OneSixHighThirdIncomingBound.lean.txt",
  "audit": "cases/run-52229843513/audits/OneSixHighThirdIncomingBound.lean.txt"
};
export function verifyTask16ReceiverPacket(bodies,report) {
  const referenceChecks=REFERENCES.map(ref=>{
    const raw=bodies[ref.role];
    if(typeof raw!=="string")throw Error("Missing complete ordinary input "+ref.role);
    const p=H(raw);
    if(["bytes","sha256","git_blob"].some(k=>p[k]!==ref[k]))throw Error("Ordinary reference mismatch "+ref.role);
    return {role:ref.role,...p,pass:true};
  });
  const B={...bodies,files:Object.fromEntries(Object.entries(FILE_ROLES).map(([role,file])=>[file,bodies[role]])),
    baselineValidatorGit:"a8167954ca8451bdab4cc1f75341918e0f822349"};
  const source=reviewTask16Receiver(B,H),contract=checkReceiverReport(report,B,H);
  if(source.checks_passed!==365||source.checks_failed||contract.checks_passed!==21||contract.checks_failed)throw Error("Unexpected control totals");
  return {source,contract,referenceChecks};
}
