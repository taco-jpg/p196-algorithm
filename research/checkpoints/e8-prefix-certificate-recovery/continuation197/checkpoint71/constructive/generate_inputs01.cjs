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
need(control.generation_attempt_id==="n48-u0-two-lap-distinct-inputs-original01","wrong generation");
need(control.case.n===48&&control.case.u===0&&control.case.laps===2&&control.case.selectMassThreeCycle===false,"wrong case");
need(JSON.stringify(control.positive_filters)==="[]","unexpected positive filters");
need(control.closure.kind==="distinct_two_lap_return"&&control.closure.hard_final_equality===true&&control.closure.intermediate_distinct===true&&control.closure.all_original_flags===160,"wrong return contract");
const original=input("encoder_base").toString("utf8"), observed=input("encoder_selected").toString("utf8");
const inverse=JSON.parse(input("encoder_inverse").toString("utf8"));
let reverted=observed;
for(const edit of [...inverse.patches].reverse()){
  need(reverted.split(edit.after).length===2,"inverse region");
  reverted=reverted.replace(edit.after,edit.before);
}
need(reverted===original,"whole selected-encoder inverse");
const ports=JSON.parse(input("ports").toString("utf8"));
need(ports.length===80,"port count");
fs.mkdirSync(out,{recursive:true});
json("GENERATION_ENTERED.json",{generation_attempt_id:control.generation_attempt_id,
  call:"compactCycleCNF(48,0,ports,2,false)",maximum_calls:1,entered_ms:Date.now(),
  runtime:{execPath:process.execPath,version:process.version,versions:process.versions},
  encoder:control.inputs.encoder_selected.pin,solver_calls:0});
const encode=vm.runInNewContext("("+observed+")",Object.create(null),{timeout:1000});
const started=Date.now();
const x=encode(48,0,ports,2,false);
const generation_ms=Date.now()-started;
need(x.n===48&&x.u===0&&x.laps===2,"encoder case");
need(JSON.stringify(x.selectedFilters)===JSON.stringify(["C80 differs from C0; actual center otherwise unconstrained"]),"selected condition");
need(x.initialHalf.length===24&&x.initialHalf.every((r,i)=>r.length===5&&r.every((l,j)=>l===2+5*i+j)),"initial half");
need(x.lapHalves.length===3&&x.lapHalves.every(h=>h.length===24&&h.every(r=>r.length===5)),"lap arrays");
need(JSON.stringify(x.lapHalves[0])===JSON.stringify(x.initialHalf),"initial checkpoint");
need(x.stageMeta.length===160&&x.stageMeta.every((r,t)=>r.t===t&&r.width===[47,47,48,48][t%4]),"width schedule");
const app=x.twoLapApplication;
need(app.schema==="p196.compact-two-lap48.original01"&&app.n===48&&app.u===0&&app.laps===2&&app.all_mass===true&&app.center_filter===null&&app.hard_final_return===true&&app.intermediate_return===false&&app.require_intermediate_distinct===true,"application");
const op=app.originalPrefix,prefixVariables=op.variables,prefixCount=op.clauses;
need(prefixVariables===x.stageMeta[159].variables&&Number.isSafeInteger(prefixCount)&&prefixCount>=x.stageMeta[159].clauses&&op.nodes<=x.nodes.length,"original prefix boundary");
for(const h of x.lapHalves)for(const b of h)for(const lit of b)need(Number.isSafeInteger(lit)&&lit!==0&&Math.abs(lit)<=prefixVariables,"signed checkpoint");
function normalized(c){const xs=[...new Set(c)];return xs.includes(1)||xs.some(v=>xs.includes(-v))?null:xs.filter(v=>v!==-1);}
function append(a,c){const n=normalized(c);if(n!==null)a.push(n);}
const originalReturn=[];
for(let i=0;i<24;i++)for(let j=0;j<5;j++){const a=x.initialHalf[i][j],b=x.lapHalves[2][i][j];append(originalReturn,[-a,b]);append(originalReturn,[a,-b]);}
need(JSON.stringify(x.clauses.slice(x.stageMeta[159].clauses,prefixCount))===JSON.stringify(originalReturn),"unchanged original final return");
const comparison=x.nodes.slice(op.nodes),byPair=new Map();
for(const n of x.nodes.slice(0,op.nodes))if(n.op==="xor")byPair.set(n.a+":"+n.b,n);
const reused=new Map(),applicationClauses=[];let freshIndex=0;
function expectedXor(a,b){
 if(a===-1)return b;if(b===-1)return a;if(a===1)return -b;if(b===1)return -a;if(a===b)return -1;if(a===-b)return 1;
 if(a>b)[a,b]=[b,a];const key=a+":"+b;
 if(byPair.has(key)){const n=byPair.get(key);if(n.z<=prefixVariables)reused.set(n.z,{...n,clause_indices:[]});return n.z;}
 const n=comparison[freshIndex++];need(n&&n.op==="xor"&&n.a===a&&n.b===b&&n.z===prefixVariables+freshIndex,"new XOR node");
 byPair.set(key,n);append(applicationClauses,[-a,-b,-n.z]);append(applicationClauses,[a,b,-n.z]);append(applicationClauses,[a,-b,n.z]);append(applicationClauses,[-a,b,n.z]);return n.z;
}
const differences=[];for(let i=0;i<24;i++)for(let j=0;j<5;j++)differences.push(expectedXor(x.initialHalf[i][j],x.lapHalves[1][i][j]));
need(JSON.stringify(differences)===JSON.stringify(app.differenceTerms)&&freshIndex===comparison.length&&x.variables===prefixVariables+comparison.length,"complete XOR application");
append(applicationClauses,differences);
need(JSON.stringify(x.clauses.slice(prefixCount))===JSON.stringify(applicationClauses),"complete nonreturn suffix");
const wanted=new Map();
for(const n of reused.values())for(const [i,c]of[[-n.a,-n.b,-n.z],[n.a,n.b,-n.z],[n.a,-n.b,n.z],[-n.a,n.b,n.z]].entries()){const key=c.join(",");if(!wanted.has(key))wanted.set(key,[]);wanted.get(key).push([n,i]);}
for(let i=0;i<prefixCount;i++){const entries=wanted.get(x.clauses[i].join(","));if(entries)for(const[n,j]of entries)if(n.clause_indices[j]===undefined)n.clause_indices[j]=i;}
for(const n of reused.values())need(n.clause_indices.length===4&&Array.from({length:4},(_,i)=>Number.isSafeInteger(n.clause_indices[i])&&n.clause_indices[i]>=0&&n.clause_indices[i]<prefixCount).every(Boolean),"original reused XOR clauses");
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
 schema:"p196.n48-two-lap.preparation01.v1",status:"GENERATED_AWAITING_INDEPENDENT_FILE_READBACK",
 generation_attempt_id:control.generation_attempt_id,solver_attempt_id:control.solver_attempt_id,
 selected_call:control.case,encoder:control.inputs.encoder_selected.pin,encoder_base:control.inputs.encoder_base.pin,
 encoder_inverse:control.inputs.encoder_inverse.pin,original_map:control.inputs.original_map.pin,renderer:control.inputs.renderer.pin,
 original_donor_binding:{ports_pin:control.inputs.ports.pin,selected_ports:ports,chronology:"Original u0 ports[t%80] for all160 steps."},
 generated_instance:{cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,literal_count:literals,maximum_variable:maximum,clause_length_histogram:hist,
 initialHalf:x.initialHalf,lapHalves:x.lapHalves,stageMeta:x.stageMeta,selectedFilters:x.selectedFilters,positive_filters:[],checkpoints:[0,80,160],
 original_step_widths_period4:[47,47,48,48],twoLapApplication:app,hard_final_equality:true,
 comparison_nodes:comparison,reused_comparison_nodes:[...reused.values()].sort((a,b)=>a.z-b.z),
 original_return_clauses:originalReturn,application_clauses:applicationClauses,original_prefix_cnf_pin:basePin,
 initial_half_coefficients:24,mirror:"half ++ reverse half; no central singleton"},
 generation_ms,encoder_calls:1,solver_calls:0,native_proof_calls:0,ordinary_git_cnf_created:false,
 previous_consumed_preparation:control.previous_consumed_preparation,previous_consumed_case:control.previous_consumed_case,
 validation_contract:"Complete independent DIMACS readback, original hard-return prefix and exact XOR suffix. A later SAT candidate requires all clauses, complete model, three checkpoint rows, both original80-step maps, every160 compatibility flag, C160=C0 and C80!=C0 before kernel Lean verification.",
 runtime:{execPath:process.execPath,version:process.version,versions:process.versions}
};
json("PREPARATION.json",prep);
json("GENERATION_RETURNED.json",{status:"ENCODER_RETURNED_ONCE",generation_ms,cnf_pin:cnfPin,variables:x.variables,clauses:finalCount,literals,original_prefix:op,comparison_nodes:comparison.length,reused_comparison_nodes:reused.size,application_clause_count:applicationClauses.length,hard_final_equality:true,intermediate_distinct:true});
console.log(JSON.stringify({status:"ENCODER_RETURNED_ONCE",cnf_pin:cnfPin,variables:x.variables,clauses:finalCount}));
