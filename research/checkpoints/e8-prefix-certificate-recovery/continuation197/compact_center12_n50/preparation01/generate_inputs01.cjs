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
function same(a,b){
  if(a===b)return true;
  if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;
  if(Array.isArray(a)&&a.length!==b.length)return false;
  const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();
  return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&same(a[k],b[k]));
}
const generationAttempt="n50-u0-three-lap-center12-head6-inputs-original01";
const solverAttempt="n50-u0-three-lap-center12-head6-cadical-original01";
const selectedCall={n:50,u:0,laps:3,selectMassThreeCycle:false};
const centerPeriod=[[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]];
const sourceWidths=[50,49,49,50],outputWidths=[49,49,50,50];
const positiveFilters=[{state_time:25,coefficient_index:0,value:6}];
const centerFilter={time_start:0,time_end:240,middle_start:24,source_widths_period4:sourceWidths,period_values:centerPeriod};
const closure={kind:"three_lap_center12_head6_return",hard_final_equality:true,intermediate_distinct:true,all_original_flags:240};
need(control.generation_attempt_id===generationAttempt&&control.solver_attempt_id===solverAttempt,"wrong fresh attempts");
need(same(control.case,selectedCall),"wrong case");
need(same(control.positive_filters,positiveFilters),"wrong actual head filter");
need(same(control.center_filter,centerFilter),"wrong every-state middle filter");
need(same(control.requested_bit_pin_counts,{center:1810,head:5,total:1815})&&control.positive_filter_unit_clause_count===null,"requested pins versus unknown clauses");
need(same(control.closure,closure),"wrong original return contract");
const original=input("encoder_base").toString("utf8"),observed=input("encoder_selected").toString("utf8");
const inverse=JSON.parse(input("encoder_inverse").toString("utf8"));
need(exact(inverse.base,control.inputs.encoder_base.pin)&&exact(inverse.selected,control.inputs.encoder_selected.pin),"inverse source pins");
let reverted=observed;
for(const edit of [...inverse.patches].reverse()){
  need(typeof edit.before==="string"&&typeof edit.after==="string"&&reverted.split(edit.after).length===2,"inverse region");
  reverted=reverted.replace(edit.after,edit.before);
}
need(reverted===original,"whole selected-encoder inverse");
const ports=JSON.parse(input("ports").toString("utf8"));
need(ports.length===80,"port count");
input("original_map");input("renderer");
fs.mkdirSync(out,{recursive:true});
json("GENERATION_ENTERED.json",{generation_attempt_id:generationAttempt,
  call:"compactCycleCNF(50,0,ports,3,false)",maximum_calls:1,entered_ms:Date.now(),
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions},
  encoder:control.inputs.encoder_selected.pin,solver_calls:0});
const encode=vm.runInNewContext("("+observed+")",Object.create(null),{timeout:1000});
const started=Date.now();
const x=encode(50,0,ports,3,false);
const generation_ms=Date.now()-started;
need(x.n===50&&x.u===0&&x.laps===3,"encoder case");
const selectedFilters=["actual middle rows at every time0..240 follow exact12-phase center; all mass classes","actual C25[0]=6"];
need(JSON.stringify(x.selectedFilters)===JSON.stringify(selectedFilters),"selected conditions");
need(x.initialHalf.length===25&&x.initialHalf.every((r,i)=>r.length===5&&r.every((l,j)=>l===2+5*i+j)),"initial half");
need(x.lapHalves.length===4&&x.lapHalves.every(h=>h.length===25&&h.every(r=>r.length===5)),"lap arrays");
need(JSON.stringify(x.lapHalves[0])===JSON.stringify(x.initialHalf),"initial checkpoint");
need(x.stageMeta.length===240&&x.stageMeta.every((r,t)=>r.t===t&&r.width===outputWidths[t%4]),"output width schedule");
const app=x.centerApplication;
need(app.schema==="p196.compact-center12-head6-cap-parametric.original01"&&app.n===50&&app.u===0&&app.laps===3&&app.all_mass===true&&app.middle_start===24&&app.time_start===0&&app.time_end===240&&app.hard_final_return===true,"application");
need(JSON.stringify(app.source_widths_period4)===JSON.stringify(sourceWidths)&&JSON.stringify(app.center_period)===JSON.stringify(centerPeriod),"center data");
const op=app.originalPrefix,prefixVariables=op.variables,prefixCount=op.clauses;
need(Number.isSafeInteger(prefixVariables)&&prefixVariables>=126&&prefixVariables===x.variables&&prefixVariables===x.stageMeta[239].variables,"no added application variables");
need(Number.isSafeInteger(prefixCount)&&prefixCount>=x.stageMeta[239].clauses&&prefixCount<=x.clauses.length,"original prefix boundary");
need(Number.isSafeInteger(op.nodes)&&op.nodes===x.nodes.length&&op.nodes===prefixVariables-126,"no added application nodes");
for(const [i,node]of x.nodes.entries())need(node.z===127+i&&["and","xor"].includes(node.op)&&Number.isSafeInteger(node.a)&&Number.isSafeInteger(node.b)&&1<Math.abs(node.a)&&Math.abs(node.a)<node.z&&1<Math.abs(node.b)&&Math.abs(node.b)<node.z&&node.a<node.b&&node.a!==-node.b,"original signed-node ledger");
need(x.stateRows.length===241,"all original states");
for(const [t,row]of x.stateRows.entries()){
  need(Array.isArray(row)&&row.length===sourceWidths[t%4],"state width");
  for(const [i,bits]of row.entries()){
    need(Array.isArray(bits)&&bits.length===5&&bits.every(l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=prefixVariables),"signed state bits");
    need(JSON.stringify(bits)===JSON.stringify(row[row.length-1-i]),"state symmetry");
  }
}
for(let k=0;k<4;k++){
  const h=x.lapHalves[k],row=h.concat(h.slice().reverse());
  need(JSON.stringify(x.stateRows[80*k])===JSON.stringify(row),"original signed checkpoint/state join");
}
need(same(app.head_filter,{state_time:25,coefficient_index:0,value:6,signed_bits:x.stateRows[25][0]}),"exact row25/index0 head join");
function normalized(c){const xs=[...new Set(c)];return xs.includes(1)||xs.some(v=>xs.includes(-v))?null:xs.filter(v=>v!==-1);}
function append(a,c){const n=normalized(c);if(n!==null)a.push(n);}
const originalReturn=[];
for(let i=0;i<25;i++)for(let j=0;j<5;j++){const a=x.initialHalf[i][j],b=x.lapHalves[3][i][j];append(originalReturn,[-a,b]);append(originalReturn,[a,-b]);}
need(JSON.stringify(x.clauses.slice(x.stageMeta[239].clauses,prefixCount))===JSON.stringify(originalReturn),"unchanged original C240 hard return");
const initialClauses=[[1]];
for(const bits of x.initialHalf){initialClauses.push([-bits[4],-bits[3]],[-bits[4],-bits[2]],[-bits[4],-bits[1],-bits[0]]);}
need(JSON.stringify(x.clauses.slice(0,initialClauses.length))===JSON.stringify(initialClauses),"unchanged original initial domain");
const applicationClauses=[],middleBindings=[];
let requestedCenterPins=0;
for(let t=0;t<=240;t++){
  const values=centerPeriod[t%12],bitRows=x.stateRows[t].slice(24,24+values.length);
  need(x.stateRows[t].length-values.length===48,"exact physical middle offset");
  middleBindings.push({state_time:t,row_width:x.stateRows[t].length,middle_start:24,values,bit_rows:bitRows});
  for(let i=0;i<values.length;i++)for(let j=0;j<5;j++){
    append(applicationClauses,[(values[i]&(1<<j))?bitRows[i][j]:-bitRows[i][j]]);requestedCenterPins++;
  }
}
const centerClauseCount=applicationClauses.length;
const headBinding={state_time:25,row_width:49,coefficient_index:0,value:6,bit_values_little_endian:[0,1,1,0,0],signed_bits:x.stateRows[25][0]};
for(let j=0;j<5;j++)append(applicationClauses,[headBinding.bit_values_little_endian[j]?headBinding.signed_bits[j]:-headBinding.signed_bits[j]]);
const headClauseCount=applicationClauses.length-centerClauseCount;
need(requestedCenterPins===1810&&middleBindings.length===241&&headBinding.signed_bits.length===5,"complete center/head bit sites");
need(JSON.stringify(x.clauses.slice(prefixCount))===JSON.stringify(applicationClauses),"complete ordered center/head suffix");
const finalCount=x.clauses.length, hist={};
let literals=0, maximum=0, bodyBytes=0, prefixBodyBytes=0;
for(let i=0;i<finalCount;i++){
  const c=x.clauses[i];need(Array.isArray(c),"clause");hist[c.length]=(hist[c.length]||0)+1;
  for(const lit of c){
    need(Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=x.variables,"literal");
    if(i<prefixCount)need(Math.abs(lit)<=prefixVariables,"selector in transition prefix");
    literals++;maximum=Math.max(maximum,Math.abs(lit));
  }
  const length=(c.join(" ")+" 0\n").length;bodyBytes+=length;
  if(i<prefixCount)prefixBodyBytes+=length;
}
const baseHeader="p cnf "+prefixVariables+" "+prefixCount+"\n";
const finalHeader="p cnf "+x.variables+" "+finalCount+"\n";
const totalBytes=finalHeader.length+bodyBytes;
need(totalBytes<=100*1024*1024,"bounded DIMACS output");
const baseBytes=baseHeader.length+prefixBodyBytes;
const bg=crypto.createHash("sha1").update("blob "+baseBytes+"\0").update(baseHeader);
const bs=crypto.createHash("sha256").update(baseHeader);
const fg=crypto.createHash("sha1").update("blob "+totalBytes+"\0");
const fs256=crypto.createHash("sha256");
const fd=fs.openSync(path.join(out,"instance.cnf"),"wx");
let written=0;
function write(s){const b=Buffer.from(s,"ascii");let off=0;while(off<b.length){const n=fs.writeSync(fd,b,off,b.length-off);need(n>0,"short write");off+=n;}fg.update(b);fs256.update(b);written+=b.length;}
try{
  write(finalHeader);
  function writeClauses(lo,hi,transition){
    let chunk="";
    function flush(){
      if(!chunk)return;
      if(transition){bg.update(chunk);bs.update(chunk);}
      write(chunk);chunk="";
    }
    for(let i=lo;i<hi;i++){
      chunk+=x.clauses[i].join(" ")+" 0\n";
      if(chunk.length>=65536)flush();
    }
    flush();
  }
  writeClauses(0,prefixCount,true);
  writeClauses(prefixCount,finalCount,false);
  fs.fsyncSync(fd);
}finally{fs.closeSync(fd);}
need(written===totalBytes,"written bytes");
const cnfPin={git_blob:fg.digest("hex"),bytes:written,sha256:fs256.digest("hex")};
const basePin={git_blob:bg.digest("hex"),bytes:baseBytes,sha256:bs.digest("hex")};
const prep={
 schema:"p196.n50-center12-head6.preparation01.v1",status:"GENERATED_AWAITING_INDEPENDENT_FILE_READBACK",
 generation_attempt_id:generationAttempt,solver_attempt_id:solverAttempt,
 selected_call:control.case,encoder:control.inputs.encoder_selected.pin,encoder_base:control.inputs.encoder_base.pin,
 encoder_inverse:control.inputs.encoder_inverse.pin,original_map:control.inputs.original_map.pin,renderer:control.inputs.renderer.pin,
 source_inverse_document:inverse,whole_source_inverse_verified:true,
 original_donor_binding:{ports_pin:control.inputs.ports.pin,selected_ports:ports,chronology:"Original u0 ports[t%80] for all240 steps."},
 generated_instance:{
 cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,literal_count:literals,maximum_variable:maximum,clause_length_histogram:hist,
 initialHalf:x.initialHalf,lapHalves:x.lapHalves,stateRows:x.stateRows,stageMeta:x.stageMeta,
 selectedFilters:x.selectedFilters,positive_filters:positiveFilters,center_filter:centerFilter,checkpoints:[0,80,160,240],
 original_step_widths_period4:outputWidths,source_state_widths_period4:sourceWidths,centerApplication:app,hard_final_equality:true,
 original_node_count:x.nodes.length,middle_bindings:middleBindings,head_binding:headBinding,
 requested_bit_pin_counts:{center:1810,head:5,total:1815},
 emitted_application_clause_counts:{center:centerClauseCount,head:headClauseCount,total:applicationClauses.length},
 original_return_clauses:originalReturn,original_initial_clauses:initialClauses,application_clauses:applicationClauses,
 original_prefix_cnf_pin:basePin,initial_half_coefficients:25,mirror:"half ++ reverse half at lap checkpoints; original phase widths50/49 elsewhere"
 },
 generation_ms,encoder_calls:1,solver_calls:0,native_proof_calls:0,ordinary_git_cnf_created:false,
 previous_consumed_preparation:control.previous_consumed_preparation,previous_consumed_case:control.previous_consumed_case,
 validation_contract:"Independent complete DIMACS/prefix readback, original C240 hard return, all241 actual middle signed-bit bindings and exact C25[0] five-bit suffix. Any later SAT candidate requires total model/every clause, all original240 transitions/flags, all241 middle rows, actual C25[0]=6, exact final return and both intermediate inequalities before literal Lean verification.",
 runtime:{execPath:process.execPath,version:process.version,versions:process.versions}
};
json("PREPARATION.json",prep);
json("GENERATION_RETURNED.json",{status:"ENCODER_RETURNED_ONCE",generation_ms,cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,literals,original_prefix:op,application_clause_count:applicationClauses.length,emitted_application_clause_counts:prep.generated_instance.emitted_application_clause_counts,requested_bit_pin_counts:prep.generated_instance.requested_bit_pin_counts,middle_state_count:241,head_binding:headBinding,added_variables:0,added_nodes:0,hard_final_equality:true,intermediate_distinct:true});
console.log(JSON.stringify({status:"ENCODER_RETURNED_ONCE",cnf_pin:cnfPin,variables:x.variables,clauses:finalCount}));
