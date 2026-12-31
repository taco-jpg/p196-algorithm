"use strict";
// Calls the exact original compactMap function three times, only after model validation.
const fs=require("fs");
const crypto=require("crypto");
const assert=require("assert");
const ORIGINAL_MAP_PIN={"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"};
const DONOR_PORTS=[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]];
function pinBytes(raw){
 const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw,"utf8");
 return {git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),
  bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};
}
function compactMap(C0, ports) {
  let C=C0.slice(), carryFailures=0, delayFailures=0, firstFailure=80;
  for(let t=0;t<80;t++){
    const [lo,hi,delay]=ports[t];
    const D=new Array(C.length);
    let carry=lo;
    for(let i=0;i<C.length;i++){const v=C[i]+carry;D[i]=v%10;carry=Math.floor(v/10);}
    let ok=true;
    if(carry!==hi){carryFailures++;ok=false;}
    if(t%4===0&&D[0]!==delay){delayFailures++;ok=false;}
    if(!ok&&firstFailure===80)firstFailure=t;
    if(t%4===0)D.shift();else if(t%2===0)D.push(delay);
    C=new Array(D.length);
    for(let i=0;i<D.length;i++)C[i]=D[i]+D[D.length-1-i];
  }
  return {C,carryFailures,delayFailures,firstFailure,ok:carryFailures===0&&delayFailures===0};
}

function readJSON(filename){const raw=fs.readFileSync(filename);return {value:JSON.parse(raw.toString("utf8")),pin:pinBytes(raw)};}
function check(candidateFile,validationFile,contractFile){
 const candidate=readJSON(candidateFile),validation=readJSON(validationFile),contract=readJSON(contractFile);
 const c=candidate.value,v=validation.value,k=contract.value;
 assert.strictEqual(k.schema,"p196.local-factor.contract.v1");
 assert.strictEqual(k.status,"QUALIFIED_INPUT_SOURCE");
 assert.deepStrictEqual(pinBytes(fs.readFileSync(__filename)),k.sources.mapChecker);
 assert.deepStrictEqual(c.contract,contract.pin);assert.deepStrictEqual(v.contract,contract.pin);
 assert.deepStrictEqual(v.candidate,candidate.pin);assert.deepStrictEqual(v.sourceFiles,k.sources);
 assert.strictEqual(c.schema,"p196.local-factor.candidate.v1");
 assert.strictEqual(c.status,"VERIFIED_TOTAL_MODEL_LINKS_AND_SCALAR_TRACE_AWAITING_ORIGINAL_MAP_READBACK");
 assert.strictEqual(v.status,"TOTAL_MODEL_EVERY_CLAUSE_FULL_LINKS_SCALAR_TRACE_PASS");
 assert.deepStrictEqual(c.sourcePins.originalMap,ORIGINAL_MAP_PIN);
 assert.deepStrictEqual(k.suppliers.originalMap,ORIGINAL_MAP_PIN);
 assert.strictEqual(c.config.u,0);assert.strictEqual(c.config.period,240);
 assert(Number.isSafeInteger(c.config.depth)&&c.config.depth>=1&&c.config.depth<=256);
 assert(Array.isArray(c.all241_rows)&&c.all241_rows.length===241);
 assert(Array.isArray(c.all240_flags)&&c.all240_flags.length===240);
 assert(c.all240_flags.every((f,t)=>f.t===t&&f.carry===true&&f.delay===true&&f.ok===true));
 for(const row of c.all241_rows)assert(Array.isArray(row)&&row.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=18));
 assert.deepStrictEqual(c.checkpoints,[0,80,160,240].map(t=>({t,row:c.all241_rows[t]})));
 assert.deepStrictEqual(c.all241_rows[0],c.all241_rows[240]);
 const calls=[];
 for(let lap=0;lap<3;lap++){
   const start=c.all241_rows[80*lap];
   const result=compactMap(start,DONOR_PORTS);
   assert.strictEqual(result.ok,true);assert.strictEqual(result.carryFailures,0);
   assert.strictEqual(result.delayFailures,0);assert.strictEqual(result.firstFailure,80);
   assert.deepStrictEqual(result.C,c.all241_rows[80*(lap+1)]);
   calls.push({lap,source_time:80*lap,target_time:80*(lap+1),result});
 }
 return {schema:"p196.local-factor.original-map-readback.v1",status:"THREE_ORIGINAL80_MAPS_MATCH",
   candidate:candidate.pin,model_validation:validation.pin,contract:contract.pin,
   original_map:ORIGINAL_MAP_PIN,map_checker_source:pinBytes(fs.readFileSync(__filename)),
   original_map_calls:3,solver_calls:0,native_calls:0,calls};
}
function main(args){
 if(args.length!==4)throw Error("Usage: node local_factor_original_map_check.cjs CANDIDATE.json MODEL_VALIDATION.json CONTRACT.json NEW_MAP_READBACK.json");
 const report=check(args[0],args[1],args[2]),raw=JSON.stringify(report,null,2)+"\n";
 fs.writeFileSync(args[3],raw,{flag:"wx"});
 process.stdout.write(JSON.stringify({status:report.status,map_readback:pinBytes(raw),original_map_calls:3})+"\n");
}
module.exports={check};
if(require.main===module){try{main(process.argv.slice(2));}catch(e){process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;}}
