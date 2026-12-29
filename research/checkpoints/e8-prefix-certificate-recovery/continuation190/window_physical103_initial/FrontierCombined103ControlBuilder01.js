function buildCombined103Controls(input,U) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const same=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
  const checks=[];
  const check=(label,pass)=>checks.push({label,pass:!!pass});
  const once=(body,before,after)=>{
    if(!before || body.split(before).length!==2) throw new Error("Non-unique exact control replacement");
    return body.replace(before,after);
  };
  const serial=x=>JSON.stringify(x,null,2)+"\n";
  const base=input.base, restore=input.restore, rows=input.rows, preflight=input.preflight;
  check("baseline plan bytes match exact immutable pin",same(U.textPin(base.plan_text),base.plan_pin));
  check("baseline workflow bytes match exact immutable pin",same(U.textPin(base.workflow_text),base.workflow_pin));
  check("baseline bootstrap bytes match exact immutable pin",same(U.textPin(base.bootstrap_text),base.bootstrap_pin));
  check("baseline plan uses exact pretty2 terminal-LF serialization",serial(base.plan)===base.plan_text);
  check("restore103 complete body matches immutable pin",same(U.textPin(restore.text),restore.pin));
  check("restore103 has103 modules206 files61690799 bytes",restore.value.module_count===103&&restore.value.file_count===206&&restore.value.total_bytes===61690799);
  check("restore contains no raw or packed transports",restore.value.raw_part_objects===0&&restore.value.packed_transport_objects===0);
  check("selected six rows match closed selection",same(rows,input.selection.rows)&&rows.length===6);
  check("selected eighteen endpoints match closed selection",rows.reduce((n,x)=>n+x.endpoints.length,0)===18);
  check("first three source rows remain byte-identical",JSON.stringify(rows.slice(0,3))===JSON.stringify(base.plan.groups.prefixconsequences01));
  check("appended three rows equal exact physical handoff",JSON.stringify(rows.slice(3))===JSON.stringify(input.physical_handoff.rows));
  check("selected six sources are not accepted restore targets",rows.every(x=>!restore.value.dependency_order.includes(x.module)));
  check("physical clock e5c is excluded",!rows.some(x=>x.source_pin.git_blob==="e5c195760f7b617b075fdd676a8288b175b4a1a0"));
  check("combined source-import graph has eight edges",preflight.exact_source_import_edges.length===8);
  const order=new Map(rows.map((x,i)=>[x.module,i]));
  const admitted=new Set(restore.value.dependency_order);
  check("all new direct imports close over accepted or earlier same-cohort providers",preflight.exact_source_import_edges.every(e=>admitted.has(e.provider)||(order.has(e.provider)&&order.get(e.provider)<order.get(e.consumer))));
  check("exactly two source edges are pending within this same cohort",preflight.exact_source_import_edges.filter(e=>order.has(e.provider)).length===2);
  const plan=clone(base.plan);
  plan.restore_plan={git_blob_sha:restore.pin.git_blob,bytes:restore.pin.bytes,sha256:restore.pin.sha256};
  plan.restored_modules=103; plan.restored_files=206; plan.restored_bytes=restore.value.total_bytes;
  plan.groups={[preflight.native_group]:clone(rows)};
  plan.activation_preflight=clone(preflight);
  const fields=["restore_plan","restored_modules","restored_files","restored_bytes","groups","activation_preflight"];
  const edits=fields.map(field=>({field,before:clone(base.plan[field]),after:clone(plan[field])}));
  const actual=Object.keys(plan).filter(k=>!same(plan[k],base.plan[k]));
  check("exactly six plan fields change",same(actual.slice().sort(),fields.slice().sort()));
  const restored=clone(plan); for(const e of edits)restored[e.field]=clone(e.before);
  const plan_text=serial(plan),plan_pin=U.textPin(plan_text);
  check("whole six-field plan inverse is byte exact",serial(restored)===base.plan_text);
  check("runtime gate controller axiom policy and limits are unchanged",["runtime","gate","controller","allowed_axioms","limits"].every(k=>same(plan[k],base.plan[k])));
  check("accepted replay compile and original requests remain zero",plan.accepted_old_compile===0&&plan.accepted_old_replay===0&&plan.original_artifact_requests===0);
  check("no restoration cache or partial99 descriptor is introduced",!Object.hasOwn(plan,"restore_cache"));
  check("source_checkpoint provenance remains current Root-reported ancestry",plan.source_checkpoint===base.plan.source_checkpoint&&plan.source_checkpoint==="a96e3f284a3f9f5ab2c2d4af08965f59eec132ab");
  const oldControlLine=base.bootstrap_text.split("\n").find(x=>x.startsWith("CONTROL_PINS_JSON="));
  const prefix="CONTROL_PINS_JSON=r'''";
  if(!oldControlLine || !oldControlLine.startsWith(prefix)||!oldControlLine.endsWith("'''"))throw new Error("Unexpected control pin serialization");
  const oldControlPins=JSON.parse(oldControlLine.slice(prefix.length,-3));
  const newControlPins=clone(oldControlPins);
  newControlPins["plan.json"]={git_blob_sha:plan_pin.git_blob,bytes:plan_pin.bytes,sha256:plan_pin.sha256};
  const newControlLine=prefix+JSON.stringify(newControlPins)+"'''";
  const bootstrap_text=once(base.bootstrap_text,oldControlLine,newControlLine);
  const bootstrap_pin=U.textPin(bootstrap_text);
  check("standalone bootstrap whole descriptor inverse is exact",once(bootstrap_text,newControlLine,oldControlLine)===base.bootstrap_text);
  check("bootstrap controller and gate pin descriptors remain exact",same(newControlPins["controller.py"],oldControlPins["controller.py"])&&same(newControlPins["gate.py"],oldControlPins["gate.py"]));
  check("bootstrap controller and gate equal selected plan",same(newControlPins["controller.py"],plan.controller)&&same(newControlPins["gate.py"],plan.gate));
  const wfEdits=[
    {label:"independent noncancelling concurrency",before:"group: e8-root190-prefix-consequences01-exclusive",after:"group: "+preflight.independent_concurrency_group},
    {label:"single combined cohort",before:"cohort: [prefixconsequences01]",after:"cohort: ["+preflight.native_group+"]"},
    {label:"environment plan hash",before:"P196_PLAN_SHA256: '"+base.plan_pin.sha256+"'",after:"P196_PLAN_SHA256: '"+plan_pin.sha256+"'"},
    {label:"embedded exact plan descriptor",before:oldControlLine,after:newControlLine}
  ];
  let workflow_text=base.workflow_text;
  for(const e of wfEdits)workflow_text=once(workflow_text,e.before,e.after);
  let inverse=workflow_text;
  for(const e of wfEdits.slice().reverse())inverse=once(inverse,e.after,e.before);
  const workflow_pin=U.textPin(workflow_text);
  check("whole four-edit workflow inverse is byte exact",inverse===base.workflow_text);
  const start=workflow_text.indexOf("          #!/usr/bin/env python3\n");
  const end=workflow_text.indexOf("          PY\n",start);
  if(start<0||end<start)throw new Error("Missing exact embedded bootstrap");
  const embedded=workflow_text.slice(start,end).split("\n").map(x=>x===""?"":x.slice(10)).join("\n");
  check("embedded bootstrap equals complete standalone body",embedded===bootstrap_text);
  check("one native cohort and maxparallel1 remain explicit",Object.keys(plan.groups).length===1&&workflow_text.includes("max-parallel: 1")&&workflow_text.includes("cohort: [prefixphysical01]"));
  check("concurrency does not cancel active D5 or D6",workflow_text.includes("group: e8-root190-prefix-physical01-exclusive\n  cancel-in-progress: false"));
  const timeouts=workflow_text.match(/timeout-minutes: \d+/g);
  check("all existing infrastructure timeouts remain unchanged",same(timeouts,base.workflow_text.match(/timeout-minutes: \d+/g))&&same(timeouts,["timeout-minutes: 245","timeout-minutes: 65","timeout-minutes: 75","timeout-minutes: 90","timeout-minutes: 5","timeout-minutes: 3"]));
  check("all three controller commands remain unchanged",same(workflow_text.match(/python3 "\$P196_ROOT\/controls\/controller.py"[^\n]+/g),base.workflow_text.match(/python3 "\$P196_ROOT\/controls\/controller.py"[^\n]+/g)));
  check("oneCPU eightGiB1200CPU1260wall remain exact",plan.limits.proof_cpus===1&&plan.limits.proof_threads===1&&plan.limits.address_space_bytes===8589934592&&plan.limits.cpu_seconds===1200&&plan.limits.wall_seconds===1260);
  check("primary quota and response caps are unchanged",["PRIMARY_QUOTA_MAX_WAIT=3600","PRIMARY_QUOTA_MAX_RETRIES=2","PRIMARY_QUOTA_SLEEP_CHUNK=60","PRIMARY_QUOTA_ERROR_CAP=4096","API_RESPONSE_CAP=1048576"].every(x=>bootstrap_text.includes(x)&&base.bootstrap_text.includes(x)));
  check("terminal evidence and quota backups remain unchanged",workflow_text.slice(workflow_text.indexOf("      - name: Retain complete new evidence backup"))===base.workflow_text.slice(base.workflow_text.indexOf("      - name: Retain complete new evidence backup")));
  check("workflow preserves exact repository branch and permissions",workflow_text.slice(0,workflow_text.indexOf("concurrency:"))===base.workflow_text.slice(0,base.workflow_text.indexOf("concurrency:")));
  const response_upper=4*Math.ceil(plan_pin.bytes/3)+12288;
  check("new raw plan response remains below original1MiB cap",response_upper<1048576&&plan_pin.bytes<524288);
  check("source entries preserve all six original identities",same(preflight.required_activation_source_entries,rows.map(x=>({path:x.relative,mode:"100644",type:"blob",sha:x.source_pin.git_blob}))));
  check("current admission and pending source status remain distinct",preflight.new_theorem_credit===0&&preflight.actual_native_invocations===0&&preflight.execution_ownership.owner==="Root");
  return {
    schema:"p196.frontier.combined103.control-build.v1",group:preflight.native_group,
    plan,plan_text,plan_pin,workflow_text,workflow_pin,bootstrap_text,bootstrap_pin,
    whole_inverses:{
      plan:{field_count:6,edits,serialization:"pretty2+terminalLF",exact:serial(restored)===base.plan_text},
      workflow:{edit_count:4,edits:wfEdits,exact:inverse===base.workflow_text},
      bootstrap:{descriptor_count:1,before:oldControlLine,after:newControlLine,exact:once(bootstrap_text,newControlLine,oldControlLine)===base.bootstrap_text}
    },checks,response_upper,
    source_changes:0,native_calls:0,accepted_proof_repeat:0,original_requests:0,ref_mutations:0
  };
}
