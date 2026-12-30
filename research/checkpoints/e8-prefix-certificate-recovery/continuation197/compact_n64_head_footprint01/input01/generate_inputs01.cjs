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
need(control.generation_attempt_id==="n64-u0-six-return-exact-head-inputs-original01","wrong generation");
need(control.case.n===64&&control.case.u===0&&control.case.laps===6&&control.case.selectMassThreeCycle===false,"wrong case");
need(JSON.stringify(control.positive_filters)==="[]","unexpected positive filters");
need(control.closure.kind==="selected_return_to_initial_lap_boundary"&&
  JSON.stringify(control.closure.period_choices)==="[1,2,3,4,5,6]"&&
  control.closure.hard_final_equality===false,"wrong return selection");
const original=input("encoder_base").toString("utf8"), observed=input("encoder_selected").toString("utf8");
const inverse=JSON.parse(input("encoder_inverse").toString("utf8"));
let reverted=observed;
for(const edit of [...inverse.patches].reverse()){
  need(reverted.split(edit.after).length===2,"inverse region");
  reverted=reverted.replace(edit.after,edit.before);
}
need(reverted===original,"whole selected-encoder inverse");
const headSpec=JSON.parse(input("head_metadata").toString("utf8"));
need(exact(headSpec.canonical_source_pin,control.inputs.encoder_selected.pin),"head specification encoder");
need(headSpec.canonical_heads.length===80&&headSpec.allowed_heads.length===80,"head specification rows");
need(control.head_constraints.kind==="all480_original_pre_step_heads"&&control.head_constraints.extra_sat_variables===0,"head policy");
const prior=control.original_complete_prefix;
need(prior.variables===799139&&prior.clauses===2746358&&prior.cnf_pin.git_blob==="38da33b58c715e91723633a068b34cf2fff82991","original complete prefix authority");
const ports=JSON.parse(input("ports").toString("utf8"));
need(ports.length===80,"port count");
fs.mkdirSync(out,{recursive:true});
json("GENERATION_ENTERED.json",{generation_attempt_id:control.generation_attempt_id,
  call:"compactReturnChoiceCNF(64,0,ports,6,false)",maximum_calls:1,entered_ms:Date.now(),
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions},
  encoder:control.inputs.encoder_selected.pin,solver_calls:0});
const encode=vm.runInNewContext("("+observed+")",Object.create(null),{timeout:1000});
const started=Date.now();
const x=encode(64,0,ports,6,false);
const generation_ms=Date.now()-started;
need(x.n===64&&x.u===0&&x.laps===6&&x.selectedFilters.length===0,"encoder case");
need(x.closureKind==="selected_return_to_initial_lap_boundary"&&x.hardFinalEqualityRequired===false,"closure metadata");
const hc=x.headConstraints;
need(hc&&JSON.stringify(hc.canonicalHeads)===JSON.stringify(headSpec.canonical_heads)&&
  JSON.stringify(hc.allowedHeads)===JSON.stringify(headSpec.allowed_heads),"exact allowed head rows");
need(hc.start.variables===prior.variables&&hc.start.clauses===prior.clauses&&
  hc.end.variables===prior.variables&&hc.end.clauses===x.clauses.length&&x.variables===prior.variables,"no new head variables and exact original boundary");
const originalCount=hc.start.clauses;
need(x.initialHalf.length===32&&x.initialHalf.every((r,i)=>r.length===5&&r.every((l,j)=>l===2+5*i+j)),"initial half");
need(x.lapHalves.length===7&&x.lapHalves.every(h=>h.length===32&&h.every(r=>r.length===5)),"lap arrays");
need(JSON.stringify(x.lapHalves[0])===JSON.stringify(x.initialHalf),"initial checkpoint");
need(x.stageMeta.length===480&&x.stageMeta.every((r,t)=>r.t===t&&r.width===[63,63,64,64][t%4]),"width schedule");
const transitionVariables=x.stageMeta[479].variables, transitionCount=x.stageMeta[479].clauses;
need(Number.isSafeInteger(transitionVariables)&&transitionVariables>=161&&
  Number.isSafeInteger(transitionCount)&&transitionCount>0&&transitionCount<=x.clauses.length,"transition boundary");
need(x.variables===transitionVariables+6&&x.returnSelectors.length===6&&
  x.returnSelectors.every((r,i)=>r.k===i+1&&r.selector===transitionVariables+i+1),"six fresh return selectors");
for(const h of x.lapHalves)for(const b of h)for(const lit of b)
  need(Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=transitionVariables,"signed checkpoint literal");
need(transitionVariables===prior.transition_variables&&transitionCount===prior.transition_clauses&&
  JSON.stringify(x.returnSelectors)===JSON.stringify(prior.returnSelectors),"original transition and selector identities");
need(hc.observations.length===480&&hc.observations.every((r,t)=>r.t===t&&r.bits.length===5&&
  r.bits.every(l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=transitionVariables)),"signed480 pre-step head observations");
for(let j=0;j<6;j++)need(JSON.stringify(hc.observations[80*j].bits)===JSON.stringify(x.lapHalves[j][0]),"lap head checkpoint join");
const applicationClauses=[];
function appClause(c){
  const xs=[...new Set(c)];
  if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;
  applicationClauses.push(xs.filter(x=>x!==-1));
}
for(const {k,selector} of x.returnSelectors){
  for(let i=0;i<32;i++)for(let j=0;j<5;j++){
    appClause([-selector,-x.initialHalf[i][j],x.lapHalves[k][i][j]]);
    appClause([-selector,x.initialHalf[i][j],-x.lapHalves[k][i][j]]);
  }
}
appClause(x.returnSelectors.map(r=>r.selector));
need(JSON.stringify(x.clauses.slice(transitionCount,originalCount))===JSON.stringify(applicationClauses),"unchanged complete return-selector suffix");
const headClauses=[];
function headClause(c){
  const xs=[...new Set(c)];
  if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;
  headClauses.push(xs.filter(x=>x!==-1));
}
let offeredHeadClauses=0;
for(const {t,bits} of hc.observations){
  const allowed=headSpec.allowed_heads[t%80];
  need((allowed.length===1||allowed.length===2)&&allowed.every(v=>Number.isInteger(v)&&v>=0&&v<=18),"allowed head domain");
  if(allowed.length===1){
    for(let j=0;j<5;j++){offeredHeadClauses++;headClause([(allowed[0]&(1<<j))?bits[j]:-bits[j]]);}
  }else{
    for(let value=0;value<32;value++){
      if(allowed.includes(value))continue;
      offeredHeadClauses++;headClause(bits.map((lit,j)=>(value&(1<<j))?-lit:lit));
    }
  }
}
need(offeredHeadClauses===3000&&JSON.stringify(x.clauses.slice(originalCount))===JSON.stringify(headClauses),"complete exact head-only suffix");
const headBodyPin=pin(Buffer.from(headClauses.map(c=>c.join(" ")+" 0\n").join(""),"ascii"));
const finalCount=x.clauses.length, hist={};
let literals=0, maximum=0, bodyBytes=0, transitionBodyBytes=0, originalBodyBytes=0;
for(let i=0;i<finalCount;i++){
  const c=x.clauses[i];need(Array.isArray(c),"clause");hist[c.length]=(hist[c.length]||0)+1;
  for(const lit of c){
    need(Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=x.variables,"literal");
    if(i<transitionCount)need(Math.abs(lit)<=transitionVariables,"selector in transition prefix");
    literals++;maximum=Math.max(maximum,Math.abs(lit));
  }
  const length=(c.join(" ")+" 0\n").length;bodyBytes+=length;
  if(i<transitionCount)transitionBodyBytes+=length;
  if(i<originalCount)originalBodyBytes+=length;
}
const baseHeader="p cnf "+transitionVariables+" "+transitionCount+"\n";
const originalHeader="p cnf "+prior.variables+" "+originalCount+"\n";
const finalHeader="p cnf "+x.variables+" "+finalCount+"\n";
const totalBytes=finalHeader.length+bodyBytes;
need(totalBytes<=100*1024*1024,"bounded DIMACS output");
const baseBytes=baseHeader.length+transitionBodyBytes;
const bg=crypto.createHash("sha1").update("blob "+baseBytes+"\0").update(baseHeader);
const bs=crypto.createHash("sha256").update(baseHeader);
const originalBytes=originalHeader.length+originalBodyBytes;
need(originalBytes===prior.cnf_pin.bytes,"original full prefix byte count");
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
  need(exact(originalPin,prior.cnf_pin),"complete original DIMACS prefix identity before head suffix");
  writeClauses(originalCount,finalCount,false,false);
  fs.fsyncSync(fd);
}finally{fs.closeSync(fd);}
need(written===totalBytes,"written bytes");
const cnfPin={git_blob:fg.digest("hex"),bytes:written,sha256:fs256.digest("hex")};
const basePin={git_blob:bg.digest("hex"),bytes:baseBytes,sha256:bs.digest("hex")};
need(exact(basePin,prior.transition_only_cnf_pin),"original transition-only prefix identity");
const prep={
  schema:"p196.n64-exact-head.preparation01.v1",status:"GENERATED_AWAITING_INDEPENDENT_FILE_READBACK",
  generation_attempt_id:control.generation_attempt_id,solver_attempt_id:control.solver_attempt_id,
  selected_call:control.case,encoder:control.inputs.encoder_selected.pin,encoder_base:control.inputs.encoder_base.pin,
  encoder_inverse:control.inputs.encoder_inverse.pin,head_specification:control.inputs.head_metadata.pin,
  original_donor_binding:{ports_pin:control.inputs.ports.pin,selected_ports:ports,chronology:"Original u0 ports[t%80] for all480 steps."},
  original_map:control.inputs.original_map.pin,
  generated_instance:{cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,
    transition_variables:transitionVariables,transition_clauses:transitionCount,
    literal_count:literals,maximum_variable:maximum,clause_length_histogram:hist,
    initialHalf:x.initialHalf,lapHalves:x.lapHalves,stageMeta:x.stageMeta,selectedFilters:[],
    returnSelectors:x.returnSelectors,return_selector_clause:x.returnSelectors.map(r=>r.selector),
    application_clauses:applicationClauses,transition_only_cnf_pin:basePin,
    original_complete_prefix_pin:originalPin,original_complete_prefix_variables:prior.variables,
    original_complete_prefix_clauses:originalCount,original_complete_prefix_header:originalHeader,
    head_constraints:{specification:control.inputs.head_metadata.pin,canonical_heads:hc.canonicalHeads,
      allowed_heads:hc.allowedHeads,observations:hc.observations,start:hc.start,end:hc.end,
      offered_clause_calls:offeredHeadClauses,clauses:headClauses,clause_count:headClauses.length,
      clause_body_pin:headBodyPin,extra_sat_variables:0,original_prefix_verified_before_suffix:true},
    initial_half_coefficients:32,mirror:"half ++ reverse half; no central singleton",
    original_step_widths_period4:[63,63,64,64],checkpoints:[0,80,160,240,320,400,480],
    closure:"At least one selected C_k=C_0 for1<=k<=6. All480 flags remain. No forced C_6=C_0 or mass/branch filter; all480 pre-step heads obey the exact allowed unions.",
    closure_kind:x.closureKind,hard_final_equality:false,positive_filters:[]},
  generation_ms,encoder_calls:1,solver_calls:0,native_proof_calls:0,
  previous_consumed_preparation:control.previous_consumed_preparation,
  previous_consumed_case:control.previous_consumed_case,
  ordinary_git_cnf_created:false,
  validation_contract:"Before any separate solver, independently read every DIMACS line; verify the complete original799139/2746358 prefix using its original header, the original transition-only prefix, and every appended head clause. Preserve all480 signed pre-step head observations and allowed values. SAT later requires every clause, a complete model, all seven signed checkpoints, six original80-step maps, all actual allowed heads and a selected actual C_k=C_0 before the unchanged original Lean checker. Derived prefix/body pins are not separate files or ordinary Git objects.",
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions}
};
json("PREPARATION.json",prep);
json("GENERATION_RETURNED.json",{status:"ENCODER_RETURNED_ONCE",generation_ms,cnf_pin:cnfPin,
  variables:x.variables,clauses:finalCount,literals,
  transition_variables:transitionVariables,transition_clauses:transitionCount,
  return_selectors:x.returnSelectors,return_selector_clause:x.returnSelectors.map(r=>r.selector),
  application_clause_count:applicationClauses.length,hard_final_equality:false,
  original_complete_prefix_pin:originalPin,original_complete_prefix_variables:prior.variables,
  original_complete_prefix_clauses:originalCount,head_clause_count:headClauses.length,
  head_clause_body_pin:headBodyPin,head_observation_count:hc.observations.length,
  head_specification:control.inputs.head_metadata.pin,extra_head_variables:0});
console.log(JSON.stringify({status:"ENCODER_RETURNED_ONCE",cnf_pin:cnfPin,variables:x.variables,clauses:finalCount}));
