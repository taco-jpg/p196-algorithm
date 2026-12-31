import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
function review(F,pin){
 const checks=[],norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob}),stable=o=>Array.isArray(o)?o.map(stable):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,stable(o[k])])):o;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const check=(x,name)=>{checks.push({check:name,passed:!!x});if(!x)throw Error(name);};
 const j=p=>JSON.parse(F[p]),exact=(text,p,name)=>check(eq(norm(pin(text)),norm(p)),name);
 const P=j("input/providers.json"),P0=j("input/base140.json"),OLD=j("input/original84.json"),P120=j("input/baseline120.json"),PORT=j("input/portable136.json"),origins=j("input/provider_origins.json").providers;
 const G=j("input/dependency_graph.json"),plan=j("input/source_graph_plan.json"),authorPlan=j("input/repair_packet/dependency_plan.json"),name="P196.Direct196Overflow.BSixteenSevenZero";
 check(Object.keys(P.providers).length===125&&P.topological_order.length===125&&new Set(P.topological_order).size===125,"125 unique providers");
 check(eq(P.providers,authorPlan.providers)&&eq(P.topological_order,authorPlan.topological_order),"literal selected author provider inventory and order");
 for(const[n,p]of Object.entries(P.providers)){
  check(eq(p,P0.providers[n]),"whole base140 provider record "+n);
  check(eq(p.imports,PORT.providers[n].imports)&&eq(p.imports,origins[n].imports)&&eq(p.imports,G[n]),"whole provider import join "+n);
  for(const k of["source","object"])check(eq(norm(p[k]),norm(PORT.providers[n][k]))&&eq(norm(p[k]),norm(origins[n][k])),"exact installed-origin pin "+n+" "+k);
 }
 for(const[n,p]of Object.entries(P120.providers))check(eq(p,P.providers[n]),"whole baseline120 record "+n);
 const missing=Object.keys(OLD.providers).filter(n=>!P.providers[n]);
 check(eq(missing,["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]),"only unused Agent107 excluded from original84");
 for(const[n,p]of Object.entries(OLD.providers))if(P.providers[n])check(eq(p,P.providers[n]),"whole active original83 record "+n);
 check(eq(P.runtime,OLD.runtime)&&eq(P.limits,OLD.limits)&&eq(P.allowed_axioms,OLD.allowed_axioms),"original runtime limits and allowed axioms");
 check(eq(P.standard_imports,["Lean","Std"])&&eq(plan.standard_runtime_roots,["Lean","Std"]),"explicit Lean/Std runtime roots");
 const seen=new Set();for(const n of P.topological_order){check(P.providers[n].imports.every(d=>d==="Std"||seen.has(d)),"provider topological order "+n);seen.add(n);}
 const need=new Set(),visit=n=>{if(["Lean","Std"].includes(n)||need.has(n))return;check(n in G,"closure node "+n);need.add(n);G[n].forEach(visit);};visit(name);
 check(need.size===126&&Object.keys(G).length===126&&Object.keys(G).every(n=>need.has(n)),"minimal125/126 graph");
 check(eq(plan.graph,G)&&eq(plan.provider_order,P.topological_order)&&eq(plan.target_order,[name]),"complete graph plan agrees");
 check(eq(plan.historical_boundaries,{original84:84,active_original84:83,excluded_original_modules:missing,additional_historical:42,inherited_scoped_native_providers:0,original_historical_gate_count:3,historical_wall_seconds:1210,new_fourth_historical_gate_imputed:false,canonical_adoption_imputed:false}),"83 active originals plus42 historical and zero scoped native");
 const extras=Object.keys(P.providers).filter(n=>!P120.providers[n]);check(extras.length===5,"exact five historical additions");
 for(const n of extras){
  const p=P.providers[n],e=p.evidence;exact(F["input/historical_gates/"+e.gate.git_blob+".json"],e.gate,"whole original historical gate "+n);
  const actions=e.actions.map(a=>a.original_action||a);
  check(actions.length===3&&actions.every(a=>a.exit_code===0&&!a.wall_timeout),"three successful original historical actions "+n);
  check(actions.every(a=>a.limits.wall_seconds===1210&&a.limits.cpu_seconds===1200&&a.limits.address_space_bytes===8589934592&&a.limits.threads===1),"literal historical gate caps "+n);
  check(eq(norm(e.original_state.source),norm(p.source))&&eq(norm(e.original_state.object),norm(p.object)),"historical gate exact source/object tuple "+n);
  check(e.same_object===true&&e.original_gate_count===3&&e.fourth_gate_imputed===false&&e.canonical_adoption_imputed===false,"historical qualification not upgraded "+n);
 }
 const original=j("input/original_packet/path_map.json"),repair=j("input/repair_packet/path_map.json"),peer=j("peers/1670/path_map.json"),report=j("peers/1670/review.json");
 check(original.files.length===31&&repair.files.length===13,"all44 original and repair payloads");
 for(const[k,m]of[["original",original],["repair",repair]])for(const e of m.files)exact(F["input/"+k+"_packet/"+e.path],e,"whole "+k+" packet body "+e.path);
 check(peer.files.length===8,"complete eight-body independent peer");
 for(const e of peer.files)exact(F["peers/1670/"+e.path],e,"whole Root peer body "+e.path);
 check(peer.reviewer==="/root"&&report.reviewer==="/root"&&peer.candidate_author===report.candidate_author&&peer.candidate_author==="/root/issue_frontier"&&report.candidate_authorship===false,"separate source author and reviewer roles");
 check(eq(peer.static_checks,{passed:213,failed:0})&&eq(report.executed_static_checks,peer.static_checks)&&report.checks.length===213&&report.checks.every(c=>c.passed),"completed213/0 source peer bound without rerun");
 check(report.mathematical_assessment_count===13&&report.mathematical_assessments.length===13&&report.mathematical_assessments.every(x=>x.status.startsWith("PASS"))&&eq(report.new_findings,[]),"13 completed mathematical/API assessments retained");
 check(peer.whole_inputs_checked===44&&report.complete_payloads_checked===44&&report.native_actions===0&&report.accepted_dependency_builds===0&&report.accepted_dependency_replays===0,"whole peer scope and source-only boundary");
 const src=F["input/repair_packet/source/BSixteenSevenZero.lean.txt"],aud=F["input/repair_packet/audit/BSixteenSevenZero.full5.audit.lean.txt"];
 exact(src,peer.source,"peer selected source");exact(aud,peer.audit,"peer selected audit");check(eq(norm(peer.source),norm(report.source))&&eq(norm(peer.audit),norm(report.audit)),"report selected bytes");
 check(pin(src).blob==="e5429c357bc82ca86110b07ae172ed7d2c331872"&&pin(aud).blob==="d8722036e6cea6e508fce7ae2ec5d3b83bd8f4ad","exact selected source and unchanged full5 audit");
 const imports=s=>[...s.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 check(eq(imports(src),["Lean","P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext"])&&eq(imports(src),G[name])&&eq(imports(aud),[name]),"selected target/audit import closure");
 const ns="Direct196Overflow.BSixteenSevenZero",qual=x=>x.replace(/^_root_\./,""),theorems=[...src.matchAll(/^theorem (\w+)/gm)].map(x=>ns+"."+x[1]),defs=[...src.matchAll(/^def (\w+)/gm)].map(x=>x[1]);
 const endpoints=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>qual(x[1])),full=[...aud.matchAll(/#check\s*\(\s*([A-Za-z0-9_.]+)\s*:/g)].map(x=>qual(x[1]));
 check(theorems.length===5&&defs.length===0&&eq(theorems,endpoints(src))&&eq(theorems,endpoints(aud))&&eq(theorems,full)&&eq(theorems,report.axiom_endpoints),"five full annotated types and five endpoint prints, no predicates");
 check(!/^example\b/m.test(aud)&&!aud.includes(":= rfl"),"full5 audit form has no predicate-body slots");
 const fix=j("input/repair_packet/repair.json"),old=F["input/original_packet/source/BSixteenSevenZero.lean.txt"];
 let fwd=old;check(fix.edits.length===3,"three exact source repair edits");for(const e of fix.edits){check(fwd.split(e.old).length===2,"source repair unique forward");fwd=fwd.replace(e.old,e.new);}check(fwd===src,"source repair full forward equality");
 let inv=src;for(const e of [...fix.edits].reverse()){check(inv.split(e.new).length===2,"source repair unique inverse");inv=inv.replace(e.new,e.old);}check(inv===old,"source repair full inverse equality");
 check(aud===F["input/original_packet/audit/BSixteenSevenZero.full5.audit.lean.txt"],"entire original full5 audit literal");
 const pub="theorem actual_two_zero_seventeen_impossible";check(old.slice(old.indexOf(pub))===src.slice(src.indexOf(pub)),"entire public five-theorem suffix literal");
 check(eq(norm(report.resolved_original_finding),norm(peer.files.find(x=>x.path==="initial_finding.json"))),"original private-name finding preserved");
 check(fix.donor.source_git===P.providers["P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext"].source.git_blob&&fix.donor.new_proof_credit===0,"private donor original source and zero new credit");
 const delta=j("input/control_derivation.json");
 for(const[key,a,b]of[["common_changes","reference/common.original.template.py","controls/common.template.py"],["portable_authority_changes","reference/portable_authority.original.py","controls/portable_authority.py"],["runner_changes","reference/runner.original.py","controls/run_sixteen_seven_zero.py"]]){
  let v=F[a];for(const e of delta[key]){check(v.split(e.before).length===2,"unique controller forward "+key);v=v.replace(e.before,e.after);}check(v===F[b],"whole controller forward "+key);
  v=F[b];for(const e of [...delta[key]].reverse()){check(v.split(e.after).length===2,"unique controller inverse "+key);v=v.replace(e.after,e.before);}check(v===F[a],"whole controller inverse "+key);
 }
 for(const[path,entries,a,b]of[["input/preparation_derivation.json","changes","reference/prepare.f1thin.py","prepare_recovery.py"],["input/readiness_adapter_derivation.json","preflight_changes","reference/preflight.f1thin.py","preflight.py"],["input/readiness_adapter_derivation.json","seal_changes","reference/seal.f1thin.py","seal_controls.py"]]){
  const d=j(path);let v=F[a];for(const e of d[entries]){check(v.split(e.before).length-1===e.count,"explicit pure adapter forward count "+b);v=v.split(e.before).join(e.after);}check(v===F[b],"whole pure adapter forward "+b);
  v=F[b];for(const e of [...d[entries]].reverse()){check(v.split(e.after).length-1===e.count,"explicit pure adapter inverse count "+b);v=v.split(e.after).join(e.before);}check(v===F[a],"whole pure adapter inverse "+b);
 }
 const block=s=>s.slice(s.indexOf("    try:\n     text=action"),s.indexOf("    except BaseException")),runner=F["controls/run_sixteen_seven_zero.py"],bp=pin(block(runner));
 check(block(runner)===block(F["reference/runner.original.py"])&&bp.bytes===1458&&bp.sha256==="3508e51453611ea336e8895c48b7e5e51f28bb26488411caf0eb9e4f8296b07d","literal original four-gate acceptance block");
 check(pin(F["controls/reference_gate_utility.py"]).blob==="deed45c8ca9bcf6ae7815250c20e8e7b1945c673"&&pin(F["controls/baseline120_authority.py"]).blob==="34d64bc706fdd15e83ae575e452e30949262e59e","literal utility and baseline120 authority");
 check(F["controls/common.template.py"].includes("x.removeprefix('_root_.')")&&F["controls/common.template.py"].includes("checked==theorem+defs and examples==[]"),"root-qualified full5 annotated audit adapter");
 check(F["prepare_recovery.py"].includes("retained={} # This exact125 closure has no scoped native supplier.")&&!F["prepare_recovery.py"].includes("current_16138/")&&!F["prepare_recovery.py"].includes("input/source_packet/"),"no unrelated F1thin or16138 input capture retained");
 check(F["prepare_and_seal.py"].includes('for filename in ("prepare_recovery.py","preflight.py","seal_controls.py")')&&!F["prepare_and_seal.py"].includes("run_sixteen_seven_zero"),"pure entry never launches native runner");
 for(const path of["prepare_recovery.py","preflight.py","seal_controls.py","prepare_and_seal.py","controls/source_peer.py"])check(!/\b(?:subprocess|exec_command|os\.system|os\.popen)\b/.test(F[path]),"pure Python no process dispatch "+path);
 check(runner.includes("lock_path=W.parent/'native_lane.lock'")&&runner.includes("LEAN_PATH=str(R/'lib')")&&runner.includes("assert not ap.exists() and not (R/'attempts').exists()"),"shared lane lock, single private library, fresh attempt");
 check(F["seal_controls.py"].includes('for f in r["checked_files"]+r["checked_objects"]')&&F["seal_controls.py"].includes('==(125,126,5,0,5)'),"seal requires actual readiness and exact125 objects");
 return{schema:"p196.sixteen-seven125.cloud-control-review.v1",status:"PASS_CLOUD_CONTROLS_HOST_PREPARATION_PENDING",passed:checks.length,failed:0,checks,providers:125,p196_graph_nodes:126,standard_roots:["Lean","Std"],full_theorems:5,predicate_bodies:0,axiom_endpoints:5,source_peer_map:"4e418bb5727e743f86ff0b1340433fd144cd165d",source_peer_reruns:0,new_math_review_performed:false,complete_four_gate_block:norm(bp),python_execution_claimed:false,host_materialization_claimed:false,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,limitations:"Byte, recorded-authority, graph, endpoint and control-derivation checks only. Root must execute the pure Python preparation over actual local bytes and obtain a fresh readiness/manifest before launching."};
}

const root=path.dirname(fileURLToPath(import.meta.url));
const wanted=JSON.parse(fs.readFileSync(path.join(root,"cloud_checked_inputs.json"),"utf8"));
function nativePin(text){const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};}
const files={};
for(const e of wanted.files){const b=fs.readFileSync(path.join(root,e.relative_path),"utf8"),p=nativePin(b);if(p.bytes!==e.bytes||p.sha256!==e.sha256||p.blob!==e.git_blob)throw Error("identity "+e.relative_path);files[e.relative_path]=b;}
console.log(JSON.stringify(review(files,nativePin),null,2));
