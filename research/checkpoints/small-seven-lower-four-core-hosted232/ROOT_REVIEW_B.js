function review232B(){
const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
const parse=eval("("+load("root516_python_data_literal_parser_code")+")"),f=load("root232_controller_files"),d=load("root232_control_descriptor"),checks=load("root232_root_current_control_checks");
const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root232_root_current_control_checks",checks);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1,fp=p=>H.fingerprint(f[p]);
const inp=JSON.parse(f["INPUT_BINDINGS.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),g=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),m=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),q=JSON.parse(f["QUERY_INVENTORY.json"]);
for(const [path,label]of [["EXACT_METADATA_DELTA.json","current metadata"],["LATE_231_PEER_EXACT_DELTA.json","late231 join"]]){
 for(const doc of JSON.parse(f[path]).documents){
  const before=JSON.parse(f[doc.before_path]),after=JSON.parse(f[doc.after_path]),x=JSON.parse(f[doc.before_path]);let ok=eq(fp(doc.before_path),doc.before_pin)&&eq(fp(doc.after_path),doc.after_pin);
  for(const op of doc.operations){const has=Object.hasOwn(x,op.key);if(op.kind==="add"){ok=ok&&!has;x[op.key]=op.after;}else if(op.kind==="replace"){ok=ok&&has&&same(x[op.key],op.before);x[op.key]=op.after;}else if(op.kind==="delete"||op.kind==="remove"){ok=ok&&has&&same(x[op.key],op.before);delete x[op.key];}else throw Error("Unknown metadata kind");}
  ok=ok&&same(Object.fromEntries(doc.after_key_order.map(k=>[k,x[k]])),after);
  const y=JSON.parse(f[doc.after_path]);for(const op of [...doc.operations].reverse()){if(op.kind==="add"){ok=ok&&same(y[op.key],op.after);delete y[op.key];}else if(op.kind==="replace"){ok=ok&&same(y[op.key],op.after);y[op.key]=op.before;}else y[op.key]=op.before;}
  ok=ok&&same(Object.fromEntries(doc.before_key_order.map(k=>[k,y[k]])),before);ck(label+":"+doc.id,ok);
 }
}
const match=f["HOSTED_RUNNER.py"].match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/);if(!match)throw Error("Missing targets");const targets=parse(match[1].trim()),t=targets[0];store("root232_exact_target_specs",targets);
ck("sole232 new target",targets.length===1&&t.module==="OneEightLow111SmallSevenLowerFour");
for(const name of ["source_imports","audit_imports","source_commands","audit_commands","source_queries","audit_queries","literal_declarations"])ck("complete query join:"+name,same(t[name],q[name]));
ck("source unchanged original reviewed pin",eq(fp(d.operative.source.path),d.operative.source)&&t.source_git_sha1===d.operative.source.git_blob_sha1&&same(t.source_pin,[d.operative.source.bytes,d.operative.source.sha256]));
ck("audit unchanged complete reviewed pin",eq(fp(d.operative.audit.path),d.operative.audit)&&t.audit_git_sha1===d.operative.audit.git_blob_sha1&&same(t.audit_pin,[d.operative.audit.bytes,d.operative.audit.sha256]));
ck("Cap135/18 source peer exact original",f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===load("root232_current_source_review_raw"));
ck("Uniform509/16 current231 control peer exact original",f["reference/derivation231/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]===load("root231_current_control_review_raw"));
for(const [kind,path]of [["source",d.operative.source.path],["audit",d.operative.audit.path]])ck(kind+" actual ordered commands",same(f[path].split("\n").filter(l=>/^#(?:check|print axioms) /.test(l)),q[kind+"_commands"]));
ck("public and full literal18/17 eight outputs",same(q.public_arities,[18,17])&&same(q.full_literal_arities,[18,17])&&q.ordered_outputs===8);
ck("allowed axioms exact",same(q.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
const base=load("root231_controller_files"),bm=JSON.parse(base["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),bg=JSON.parse(base["SOURCE_IMPORT_CLOSURE.json"]);
ck("all52 historical identities exact unchanged",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===base["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
ck("all36 original object rows exact unchanged",same(m.objects,bm.objects));
ck("all36 original import rows exact unchanged",same(m.accepted_imports,bm.accepted_imports)&&same(g.accepted_imports,bg.accepted_imports));
const objs=Array.isArray(m.objects)?m.objects:Object.values(m.objects);
ck("36providers72parts81937768bytes",objs.length===36&&objs.reduce((n,o)=>n+o.parts.length,0)===72&&objs.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768);
ck("count joins52/36/36/36/36/36",same(Object.values(inp.count_joins),[52,36,36,36,36,36]));
ck("sole direct accepted228",same(g.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(m.target_order,[t.module]));
const seen=new Set(),ordered=new Set();let top=true;for(const mod of g.topological_order){for(const dep of g.accepted_imports[mod]??[])if(dep!=="Std"&&!ordered.has(dep))top=false;ordered.add(mod);}
const visit=x=>{if(x==="Std"||seen.has(x))return;seen.add(x);for(const y of g.accepted_imports[x]??[])visit(y);};g.direct_imports.forEach(visit);
ck("all36 reachable minimal topological closure",top&&seen.size===36&&g.topological_order.length===36&&g.topological_order.every(x=>seen.has(x)));
ck("no failed231 or sibling dependency",g.topological_order.every(x=>!["OneEightLow111MatchedEightSecondSuccessor","OneEightLow111UpperTwelvePositiveReturn","OneEightLow111SmallFourFiniteExit","OneEightLow111SmallThreeTripleNineExit","OneEightLow111FiveThirteenNineSuccessor"].includes(x)));
ck("actual228 original receipt and admission",f["accepted228/LEAN_VERIFICATION.redacted.json"]===load("root228r1t2_actual_receipt_raw")&&fp("accepted228/ROOT_COMPONENT_ADMISSION.json").git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5");
ck("disabled and no copied current authority",a.enabled===false&&a.task===null&&a.approved_task_id===null&&a.current_control_review_pin===null&&Object.values(inp.authority).every(v=>v===null));
ck("actual required797 actor",a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797&&a.required_actual_actor.fence===null);
ck("600s8GiB1CPU bounds unchanged",inp.resources.cpu_seconds===600&&inp.resources.wall_seconds===600&&inp.resources.memory_bytes===8589934592&&inp.resources.cpu_count===1&&same(a.limits,inp.resources));
ck("owned branch and activation-only trigger",f["HOSTED_WORKFLOW.yml.txt"].includes("branches:\n      - p196-custody/f86-v163-recovery\n    paths:\n      - "+inp.proposed_root+"/ACTIVATION.json"));
ck("no workflow write permissions14/13 bounds",f["HOSTED_WORKFLOW.yml.txt"].includes("permissions: {}")&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 14")&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 13"));
ck("reviewed transport b4 baseline",JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]).actual_executed_baseline.preparation==="b4c01d10969fdb29dc44b62874eb674b1fdd73a7");
ck("unknown exact total never fabricated",a.prior_accounting.all_column50_seconds===null&&JSON.stringify(a.prior_accounting).includes("INTERRUPTED_UNKNOWN")&&JSON.stringify(a.prior_accounting).includes("UNQUANTIFIED"));
store("root232_root_review_inputs",{inputs:inp,activation:a,queries:q,target:t});return{checks:checks.length,failed:checks.filter(x=>!x.pass)};
}