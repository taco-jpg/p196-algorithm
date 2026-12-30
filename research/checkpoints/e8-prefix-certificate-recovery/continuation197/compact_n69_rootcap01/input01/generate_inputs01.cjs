"use strict";
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const vm = require("vm");
const root = path.resolve(process.argv[2]);
const control = JSON.parse(fs.readFileSync(path.join(root, "CONTROL.json"), "utf8"));
const out = path.join(root, "outputs");
function need(ok, why) { if (!ok) throw new Error(why); }
function pin(raw) {
  return {git_blob:crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex"),
    bytes:raw.length,sha256:crypto.createHash("sha256").update(raw).digest("hex")};
}
function json(name, data) {
  const file=path.join(out,name), raw=Buffer.from(JSON.stringify(data,null,2)+"\n");
  const fd=fs.openSync(file,"wx");try{fs.writeFileSync(fd,raw);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
  return pin(raw);
}
function exact(a,b) { return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256; }
function input(name) {
  const row=control.inputs[name],raw=fs.readFileSync(path.join(root,"inputs",row.name));
  need(exact(pin(raw),row.pin),"input identity "+name);return raw;
}
need(control.generation_attempt_id==="n69-u0-r32-root-cap-inputs-original01","wrong generation");
need(control.case.n===69&&control.case.u===0&&control.case.laps===1&&control.case.selectMassThreeCycle===false,"wrong case");
need(JSON.stringify(control.positive_filters)==='["fixed_r32_root_center_and_ports"]',"wrong positive application");
need(control.closure.kind==="original_fixed_return_after_80_steps"&&
  control.closure.hard_final_equality===true&&control.closure.all_original_flags===80&&
  control.closure.return_selectors===0,"wrong original fixed return");
const original=input("encoder_base").toString("utf8"), observed=input("encoder_selected").toString("utf8");
const inverse=JSON.parse(input("encoder_inverse").toString("utf8"));
let reverted=observed;
for(const edit of [...inverse.patches].reverse()){
  need(reverted.split(edit.after).length===2,"inverse region");
  reverted=reverted.replace(edit.after,edit.before);
}
need(reverted===original,"whole selected-encoder inverse");
const spec=control.root_cap_constraints;
need(spec.kind==="fixed_r32_root_center_and_ports"&&spec.cap_width===32&&
  JSON.stringify(spec.center_rows)==="[[0,9,16,9,0],[10,6,6,10],[0,13,13,0],[10,4,8,4,10]]"&&
  JSON.stringify(spec.root_ports)==="[[1,0,1],[0,1,0],[1,0,9],[0,1,0]]"&&
  spec.observation_count===80&&spec.extra_sat_variables===0&&spec.extra_arithmetic_nodes===0,"root-cap policy");
const ports=JSON.parse(input("ports").toString("utf8"));
need(ports.length===80,"port count");
fs.mkdirSync(out,{recursive:true});
json("GENERATION_ENTERED.json",{generation_attempt_id:control.generation_attempt_id,
  call:"compactCycleCNF(69,0,ports,1,false)",maximum_calls:1,entered_ms:Date.now(),
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions},
  encoder:control.inputs.encoder_selected.pin,solver_calls:0});
const encode=vm.runInNewContext("("+observed+")",Object.create(null),{timeout:1000});
const started=Date.now();
const x=encode(69,0,ports,1,false);
const generation_ms=Date.now()-started;
need(x.n===69&&x.u===0&&x.laps===1&&x.selectedFilters.length===0,"encoder case");
const rc=x.rootCapApplication;
need(rc&&rc.schema==="p196.compact.n69.root-cap-observations.v1"&&
  rc.capWidth===spec.cap_width&&JSON.stringify(rc.centerRows)===JSON.stringify(spec.center_rows)&&
  JSON.stringify(rc.rootPorts)===JSON.stringify(spec.root_ports),"exact root specification");
need(rc.observedBeforeOriginalStep===true&&rc.observedBeforeOriginalDigitEdit===true&&
  rc.hardFinalEquality===true&&rc.allMass===true,"original observation and closure semantics");
need(x.initialHalf.length===35&&x.initialHalf.every((r,i)=>r.length===5&&r.every((l,j)=>l===2+5*i+j)),"odd initial half");
need(x.lapHalves.length===2&&x.lapHalves.every(h=>h.length===35&&h.every(r=>r.length===5)),"lap arrays");
need(JSON.stringify(x.lapHalves[0])===JSON.stringify(x.initialHalf),"initial checkpoint");
need(x.stageMeta.length===80&&x.stageMeta.every((r,t)=>r.t===t&&r.width===[68,68,69,69][t%4]),"width schedule");
const transitionVariables=x.stageMeta[79].variables, transitionCount=x.stageMeta[79].clauses;
need(Number.isSafeInteger(transitionVariables)&&transitionVariables>=176&&
  Number.isSafeInteger(transitionCount)&&transitionCount>0&&transitionCount<=x.clauses.length,"transition boundary");
const originalCount=rc.originalPrefix.clauses;
need(Number.isSafeInteger(originalCount)&&originalCount>=transitionCount&&originalCount<=x.clauses.length&&
  rc.originalPrefix.variables===transitionVariables&&x.variables===transitionVariables&&
  rc.originalPrefix.nodes===x.nodes.length&&rc.addedVariables===0&&rc.addedNodes===0,"original prefix and no new variables/nodes");
function signed(lit){return Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=transitionVariables;}
for(const h of x.lapHalves)for(const b of h)for(const lit of b)need(signed(lit),"signed checkpoint literal");
const applicationClauses=[];
function appClause(c){
  const xs=[...new Set(c)];
  if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;
  applicationClauses.push(xs.filter(x=>x!==-1));
}
for(let i=0;i<35;i++)for(let j=0;j<5;j++){
  appClause([-x.initialHalf[i][j],x.lapHalves[1][i][j]]);
  appClause([x.initialHalf[i][j],-x.lapHalves[1][i][j]]);
}
need(JSON.stringify(x.clauses.slice(transitionCount,originalCount))===JSON.stringify(applicationClauses)&&
  originalCount===transitionCount+applicationClauses.length,"unchanged complete original fixed-return suffix");
need(rc.observations.length===80,"complete original root observations");
const rootUnits=[],rootClauses=[];
let coefficientCalls=0,carryCalls=0,delayCalls=0;
function rootUnit(lit){
  need(signed(lit),"signed root unit");
  rootUnits.push(lit);
  const xs=[...new Set([lit])];
  if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;
  rootClauses.push(xs.filter(x=>x!==-1));
}
for(let t=0;t<80;t++){
  const r=rc.observations[t],phase=t%4,center=spec.center_rows[phase],port=spec.root_ports[phase],W=[69,68,68,69][phase];
  need(r.t===t&&r.phase===phase&&r.sourceWidth===W&&
    JSON.stringify(r.cuts)===JSON.stringify([32,W-32])&&r.middle.length===center.length&&
    r.middle.every(b=>b.length===5&&b.every(signed)),"pre-step center geometry");
  need(r.normalizationCarries.length===W+1&&r.normalizationCarries.every(signed)&&
    r.normalizationCarries[0]===(ports[t][0]?1:-1)&&
    JSON.stringify(r.carryLiterals)===JSON.stringify([r.normalizationCarries[32],r.normalizationCarries[W-32]]),"actual normalization carry observations");
  for(let i=0;i<center.length;i++)for(let j=0;j<5;j++){
    rootUnit((center[i]&(1<<j))?r.middle[i][j]:-r.middle[i][j]);coefficientCalls++;
  }
  for(let side=0;side<2;side++){rootUnit(port[side]?r.carryLiterals[side]:-r.carryLiterals[side]);carryCalls++;}
  if(phase===0||phase===2){
    need(r.delay.kind==="normalized_digit"&&r.delay.index===(phase===0?32:W-32)&&
      r.delay.literals.length===4&&r.delay.literals.every(signed),"pre-edit normalized delay");
    for(let j=0;j<4;j++){rootUnit((port[2]&(1<<j))?r.delay.literals[j]:-r.delay.literals[j]);delayCalls++;}
  }else need(r.delay.kind==="constant_zero"&&r.delay.index===null&&
    r.delay.literals.length===0&&r.delay.value===0&&port[2]===0,"odd phase zero delay");
}
const initialRow=x.initialHalf.concat(x.initialHalf.slice(0,34).reverse());
need(JSON.stringify(rc.observations[0].middle)===JSON.stringify(initialRow.slice(32,37)),"odd initial center joins original variables");
const rawPinCalls={coefficientBits:coefficientCalls,carryBits:carryCalls,delayBits:delayCalls,total:rootUnits.length};
need(JSON.stringify(rc.unitLiterals)===JSON.stringify(rootUnits)&&
  JSON.stringify(rc.rawPinCalls)===JSON.stringify(rawPinCalls),"all raw signed root pin calls");
need(rc.simplifiedSuffixClauses===rootClauses.length&&
  JSON.stringify(x.clauses.slice(originalCount))===JSON.stringify(rootClauses),"complete root-only unit suffix");
const rootBodyPin=pin(Buffer.from(rootClauses.map(c=>c.join(" ")+" 0\n").join(""),"ascii"));
const finalCount=x.clauses.length, hist={};
let literals=0, maximum=0, bodyBytes=0, transitionBodyBytes=0, originalBodyBytes=0;
for(let i=0;i<finalCount;i++){
  const c=x.clauses[i];need(Array.isArray(c),"clause");hist[c.length]=(hist[c.length]||0)+1;
  for(const lit of c){
    need(Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=x.variables,"literal");
    if(i<transitionCount)need(Math.abs(lit)<=transitionVariables,"nontransition variable in transition prefix");
    literals++;maximum=Math.max(maximum,Math.abs(lit));
  }
  const length=(c.join(" ")+" 0\n").length;bodyBytes+=length;
  if(i<transitionCount)transitionBodyBytes+=length;
  if(i<originalCount)originalBodyBytes+=length;
}
const baseHeader="p cnf "+transitionVariables+" "+transitionCount+"\n";
const originalHeader="p cnf "+rc.originalPrefix.variables+" "+originalCount+"\n";
const finalHeader="p cnf "+x.variables+" "+finalCount+"\n";
const totalBytes=finalHeader.length+bodyBytes;
need(totalBytes<=100*1024*1024,"bounded DIMACS output");
const baseBytes=baseHeader.length+transitionBodyBytes;
const bg=crypto.createHash("sha1").update("blob "+baseBytes+"\0").update(baseHeader);
const bs=crypto.createHash("sha256").update(baseHeader);
const originalBytes=originalHeader.length+originalBodyBytes;
const og=crypto.createHash("sha1").update("blob "+originalBytes+"\0").update(originalHeader);
const os256=crypto.createHash("sha256").update(originalHeader);
const fg=crypto.createHash("sha1").update("blob "+totalBytes+"\0");
const fs256=crypto.createHash("sha256");
const fd=fs.openSync(path.join(out,"instance.cnf"),"wx");
let written=0, originalPin=null;
function write(s){const b=Buffer.from(s,"ascii");let off=0;while(off<b.length){const n=fs.writeSync(fd,b,off,b.length-off);need(n>0,"short write");off+=n;}fg.update(b);fs256.update(b);written+=b.length;}
try{
  write(finalHeader);
  function writeClauses(lo,hi,transition,oldPrefix){
    let chunk="";
    function flush(){
      if(!chunk)return;
      if(transition){bg.update(chunk);bs.update(chunk);}
      if(oldPrefix){og.update(chunk);os256.update(chunk);}
      write(chunk);chunk="";
    }
    for(let i=lo;i<hi;i++){
      chunk+=x.clauses[i].join(" ")+" 0\n";
      if(chunk.length>=65536)flush();
    }
    flush();
  }
  writeClauses(0,transitionCount,true,true);
  writeClauses(transitionCount,originalCount,false,true);
  originalPin={git_blob:og.digest("hex"),bytes:originalBytes,sha256:os256.digest("hex")};
  writeClauses(originalCount,finalCount,false,false);
  fs.fsyncSync(fd);
}finally{fs.closeSync(fd);}
need(written===totalBytes,"written bytes");
const cnfPin={git_blob:fg.digest("hex"),bytes:written,sha256:fs256.digest("hex")};
const basePin={git_blob:bg.digest("hex"),bytes:baseBytes,sha256:bs.digest("hex")};
const prep={
  schema:"p196.n69-root-cap.preparation01.v1",status:"GENERATED_AWAITING_INDEPENDENT_FILE_READBACK",
  generation_attempt_id:control.generation_attempt_id,solver_attempt_id:control.solver_attempt_id,
  selected_call:control.case,encoder:control.inputs.encoder_selected.pin,encoder_base:control.inputs.encoder_base.pin,
  encoder_inverse:control.inputs.encoder_inverse.pin,
  original_donor_binding:{ports_pin:control.inputs.ports.pin,selected_ports:ports,chronology:"Original u0 ports[t%80] for all80 steps."},
  original_map:control.inputs.original_map.pin,
  generated_instance:{cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,
    transition_variables:transitionVariables,transition_clauses:transitionCount,
    literal_count:literals,maximum_variable:maximum,clause_length_histogram:hist,
    initialHalf:x.initialHalf,lapHalves:x.lapHalves,stageMeta:x.stageMeta,selectedFilters:[],
    application_clauses:applicationClauses,transition_only_cnf_pin:basePin,
    original_complete_prefix_pin:originalPin,original_complete_prefix_variables:rc.originalPrefix.variables,
    original_complete_prefix_clauses:originalCount,original_complete_prefix_header:originalHeader,
    root_cap_application:{...rc,unit_clauses:rootClauses,clause_body_pin:rootBodyPin,
      original_prefix_hashed_before_suffix:true},
    initial_half_coefficients:35,mirror:"half ++ reverse(half.take34); exactly one central coefficient",
    original_step_widths_period4:[68,68,69,69],original_source_widths_period4:[69,68,68,69],checkpoints:[0,80],
    closure:"All80 original compatibility flags and complete C80=C0. All mass classes; fixed r32 center/carry/delay conditions at every pre-step row. No claim of a donor or decimal witness.",
    closure_kind:"original_fixed_return_after_80_steps",hard_final_equality:true,
    positive_filters:control.positive_filters},
  generation_ms,encoder_calls:1,solver_calls:0,native_proof_calls:0,
  previous_consumed_preparation:control.previous_consumed_preparation,
  previous_consumed_case:control.previous_consumed_case,
  ordinary_git_cnf_created:false,
  validation_contract:"Before any separate solver, independently read every DIMACS line; verify the original transition-only prefix, the complete original fixed-return prefix with its own header, and every appended root unit. Preserve all80 signed pre-step middle/carry/delay observations and every raw pin, including simplified constants. All numeric prefix/output identities are observed in this sole generation; no prior n64 CNF is an arithmetic input. SAT later requires a complete model, every clause, both signed checkpoint rows, the unchanged original80-step map and actual root observations, then the original Lean checker. Derived prefix/body pins are not separate files or ordinary Git objects.",
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions}
};
json("PREPARATION.json",prep);
json("GENERATION_RETURNED.json",{status:"ENCODER_RETURNED_ONCE",generation_ms,cnf_pin:cnfPin,
  variables:x.variables,clauses:finalCount,literals,
  transition_variables:transitionVariables,transition_clauses:transitionCount,
  application_clause_count:applicationClauses.length,hard_final_equality:true,
  original_complete_prefix_pin:originalPin,original_complete_prefix_variables:rc.originalPrefix.variables,
  original_complete_prefix_clauses:originalCount,root_clause_count:rootClauses.length,
  root_clause_body_pin:rootBodyPin,root_observation_count:rc.observations.length,
  raw_pin_calls:rawPinCalls,extra_root_variables:0,extra_root_nodes:0});
console.log(JSON.stringify({status:"ENCODER_RETURNED_ONCE",cnf_pin:cnfPin,variables:x.variables,clauses:finalCount}));
