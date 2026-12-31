"use strict";
// Source-only preparation. This module never launches a solver or a proof process.
// Profiles and columns are ordered exterior to interior; time is exactly Fin 240.
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const SOURCES = {
  "originalEncoder": {
    "git_blob": "142f72f5136450cf9b83c9b158374949b106e5fa",
    "bytes": 3928,
    "sha256": "77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"
  },
  "originalMap": {
    "git_blob": "3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8",
    "bytes": 2659,
    "sha256": "6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"
  },
  "donorPorts": {
    "git_blob": "f11a3e71e70cce35020e5bf55aada6f1f578d31a",
    "bytes": 642,
    "sha256": "e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"
  },
  "transfer112": {
    "git_blob": "7fedbfc765179d34d5cfc79f588f02b4148b89b3",
    "bytes": 20941,
    "sha256": "7f18eba3f70d5c8db97215e96b71fdaa58ded36610990ed71702cd05befb2ed2"
  },
  "groups113": {
    "git_blob": "bb53672c1b07626091f6b36a367bc625e2d9e890",
    "bytes": 18164,
    "sha256": "4d2e9b8294504c09f9b7e24ab3174aa6d5a115f050ad05250cf243ac4fb399af"
  },
  "recurrence115": {
    "git_blob": "86be1eab703c065825400a4e743263fec69409c1",
    "bytes": 9344,
    "sha256": "d7f96b1cfff967d9c3dff5680c43349aec1e77f2e8694c518f84856d529d1d3c"
  },
  "finiteCycle": {
    "git_blob": "6d0bc0b84341673c4cecc8a0c10949d0c720fc88",
    "bytes": 7751,
    "sha256": "e1c053381286c89e948fae204cebb89cd584671f914c69366bcdfa002d3dcb8b"
  },
  "terminalPorts": {
    "git_blob": "b8d72ecad630187dce7d0ad5412ad4e48847555d",
    "bytes": 6612,
    "sha256": "42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"
  },
  "terminalInner": {
    "git_blob": "1d8613b45d594a9cb5b038012754b1d46a15867c",
    "bytes": 8854,
    "sha256": "6b9150b7df647353f953db1e8b6d74d603c3f57228d41e7e6847756bfcbc3984"
  },
  "compactCheck": {
    "git_blob": "19dcdb4fb9271027e10d1f5d404f9959a9a091ca",
    "bytes": 3095,
    "sha256": "02803638ee53a5968507190a67f1aee12b700a776ace4a30fb04173c18db1c04"
  },
  "originalStep": {
    "git_blob": "d2c888cec5a9411b836893703f92c9a27cf2b0f2",
    "bytes": 4820,
    "sha256": "ece11bd7ad2b56e7d148554a22bb16d006280de7c55a4e7231d06c7b759964f4"
  },
  "originalPort": {
    "git_blob": "8f3609eb62cc4fafe97bfe652914bc92d337d4fd",
    "bytes": 3565,
    "sha256": "33c236ea7c75c95deb8aed399ca1999705a7c11aa21a404d74d8f650652ff976"
  }
};
const DONOR_PORTS = [[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]];
const TERMINAL_ROWS = [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]];
function pinBytes(raw) {
  const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw,"utf8");
  return {git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),
    bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};
}
function validateConfig(c) {
  if(!c||Object.getPrototypeOf(c)!==Object.prototype)throw Error("Configuration must be an object");
  const keys=["schema","attempt_id","depth","u","period","terminal_family","scope_receipt"];
  if(Object.keys(c).some(k=>!keys.includes(k))||keys.some(k=>!(k in c)))throw Error("Unexpected configuration fields");
  if(c.schema!=="p196.local-factor.config.v1"||c.u!==0||c.period!==240||
    c.terminal_family!==SOURCES.terminalPorts.git_blob)throw Error("Unsupported original instance");
  if(!Number.isSafeInteger(c.depth)||c.depth<1||c.depth>256)throw Error("Depth must be in 1..256");
  if(typeof c.attempt_id!=="string"||!/^[a-z0-9][a-z0-9-]{5,127}$/.test(c.attempt_id))throw Error("Invalid attempt identifier");
  if(c.scope_receipt!==null&&(!c.scope_receipt||typeof c.scope_receipt.git_blob!=="string"))throw Error("Invalid scope receipt");
}
function terminalPort(t,e) {
  switch(t%12) {
    case 0:return [e,0,4+e];case 1:return [0,0,0];case 2:return [e,1,6-e];
    case 3:return [0,1,0];case 4:return [e,0,5+e];case 5:return [1,1,0];
    case 6:return [e,0,8-e];case 7:return [1,1,0];case 8:return [e,0,2+e];
    case 9:return [1,0,0];case 10:return [e,1,2-e];default:return [0,0,0];
  }
}
function encodeLocalFactor(config) {
validateConfig(config);
const depth=config.depth,period=240;
let variables=1;const clauses=[[1]],memo=new Map(),nodes=[];const fresh=()=>++variables;
const add=c=>{const xs=[...new Set(c)];if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;clauses.push(xs.filter(x=>x!==-1));};
const and=(a,b)=>{if(a===-1||b===-1||a===-b)return -1;if(a===1)return b;if(b===1||a===b)return a;if(a>b)[a,b]=[b,a];const k="a:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);nodes.push({z,op:"and",a,b});return z;};
const or=(a,b)=>-and(-a,-b);
const xor=(a,b)=>{if(a===-1)return b;if(b===-1)return a;if(a===1)return -b;if(b===1)return -a;if(a===b)return -1;if(a===-b)return 1;if(a>b)[a,b]=[b,a];const k="x:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-a,-b,-z]);add([a,b,-z]);add([a,-b,z]);add([-a,b,z]);nodes.push({z,op:"xor",a,b});return z;};
const bits=(x,k)=>Array.from({length:k},(_,i)=>(x&(1<<i))?1:-1);const equal=(a,b)=>{add([-a,b]);add([a,-b]);};const pin=(a,b)=>add([b?a:-a]);
const normDigit=(q,cin)=>{let c=cin;const z=q.map(v=>{const x=xor(v,c);c=and(v,c);return x;});const cout=or(z[4],and(z[3],or(z[2],z[1])));return {d:[z[0],xor(z[1],cout),xor(z[2],and(cout,-z[1])),xor(z[3],and(cout,or(z[1],z[2])))],c:cout};};
const sumDigits=(a,b)=>{if(a.every((v,i)=>v===b[i]))return [-1,...a];let c=-1;const q=[];for(let i=0;i<4;i++){const x=xor(a[i],b[i]);q.push(xor(x,c));c=or(and(a[i],b[i]),and(x,c));}q.push(c);return q;};
const eqWord=(a,b)=>{if(a.length!==b.length)throw Error("Word-width mismatch");for(let i=0;i<a.length;i++)equal(a[i],b[i]);};
const select=(e,a,b)=>a===b?(a?1:-1):(a===0?e:-e);
const E=Array.from({length:period},fresh);
const profiles=[Array.from({length:period},(_,t)=>{
  const [lo,hi,d]=DONOR_PORTS[t%80];return {lo:lo?1:-1,hi:hi?1:-1,delay:bits(d,4)};
})];
for(let j=1;j<depth;j++){
  const row=[];
  for(let t=0;t<period;t++){
    const lo=fresh(),hi=fresh(),delay=t%2===0?Array.from({length:4},fresh):bits(0,4);
    if(t%2===0){add([-delay[3],-delay[2]]);add([-delay[3],-delay[1]]);}
    row.push({lo,hi,delay});
  }
  profiles.push(row);
}
profiles.push(Array.from({length:period},(_,t)=>{
  const a=terminalPort(t,0),b=terminalPort(t,1),e=E[t];
  return {lo:select(e,a[0],b[0]),hi:select(e,a[1],b[1]),
    delay:Array.from({length:4},(_,k)=>select(e,(a[2]>>k)&1,(b[2]>>k)&1))};
}));
const columns=[];
for(let j=0;j<depth;j++){
  const row=[];
  for(let t=0;t<period;t++){
    const q=Array.from({length:5},fresh);
    add([-q[4],-q[3]]);add([-q[4],-q[2]]);add([-q[4],-q[1],-q[0]]);
    row.push(q);
  }
  columns.push(row);
}
const primaryLast=variables;
const domainEnd={clauses:clauses.length,nodes:nodes.length,variables};
const cells=[];
for(let j=0;j<depth;j++)for(let t=0;t<period;t++){
  const p=profiles[j][t],q=profiles[j+1][t],x=columns[j][t],y=columns[j][(t+1)%period];
  const before={clauses:clauses.length,nodes:nodes.length,variables};
  const L=normDigit(x,p.lo),H=normDigit(x,q.hi);
  equal(L.c,q.lo);equal(H.c,p.hi);
  if(t%4===0){eqWord(p.delay,L.d);eqWord(y,sumDigits(H.d,q.delay));}
  else if(t%2===0){eqWord(q.delay,H.d);eqWord(y,sumDigits(L.d,p.delay));}
  else eqWord(y,sumDigits(L.d,H.d));
  cells.push({layer:j,t,before,after:{clauses:clauses.length,nodes:nodes.length,variables}});
}
const choices=[];
for(let j=0;j<depth;j++){
  const layer=[];
  for(let b=0;b<60;b++){
    const t2=(4*b+2)%240,t3=(t2+1)%240,t0=(t2+2)%240,t1=(t2+3)%240;
    layer.push([profiles[j][t2].lo,xor(profiles[j][t3].hi,profiles[j+1][t3].lo),
      profiles[j][t0].lo,xor(profiles[j][t1].hi,profiles[j+1][t1].lo)]);
  }
  choices.push(layer);
}
const histogram={};let literals=0;
for(const c of clauses){literals+=c.length;histogram[c.length]=(histogram[c.length]||0)+1;}
return {
  clauses,
  encoding:{
    schema:"p196.local-factor.encoding.v1",config,sourcePins:SOURCES,
    ordering:{profiles:"exterior-to-interior; final profile is terminal",
      columns:"exterior-to-interior; same next-time column entry",
      choices:"M2+2*O3+4*M0+8*O1; groups start 2,6,...,238",
      terminalBits:"all240 retained; odd bits are physically unused"},
    dimensions:{depth,period,groups:60,choicesPerGroup:16,initialWidth:2*depth+2,
      widthSchedule:[2*depth+2,2*depth+1,2*depth+1,2*depth+2]},
    selectedFilters:[],terminalRows:TERMINAL_ROWS,donorPorts:DONOR_PORTS,
    terminalBits:E,profiles,columns,choices,primaryLast,domainEnd,cells,nodes,
    counts:{variables,clauses:clauses.length,literals,histogram},
    cnf:null,encoderSource:null,configurationFile:null
  }
};
}
function main(argv) {
  if(argv.length!==2)throw Error("Usage: node local_factor_cnf.cjs CONFIG.json NEW_OUTPUT_DIRECTORY");
  const [configPath,output]=argv,configRaw=fs.readFileSync(configPath);
  const config=JSON.parse(configRaw.toString("utf8"));validateConfig(config);
  if(fs.existsSync(output))throw Error("Output directory must not exist");
  const built=encodeLocalFactor(config),e=built.encoding;
  const dimacs="p cnf "+e.counts.variables+" "+e.counts.clauses+"\n"+
    built.clauses.map(c=>(c.length?c.join(" ")+" ":"")+"0\n").join("");
  e.cnf=pinBytes(dimacs);e.encoderSource=pinBytes(fs.readFileSync(__filename));
  e.configurationFile=pinBytes(configRaw);
  const encoded=JSON.stringify(e)+"\n";
  fs.mkdirSync(output,{recursive:false});
  fs.writeFileSync(path.join(output,"INPUT.cnf"),dimacs,{flag:"wx"});
  fs.writeFileSync(path.join(output,"ENCODING.json"),encoded,{flag:"wx"});
  fs.writeFileSync(path.join(output,"CONFIG.json"),configRaw,{flag:"wx"});
  const result={schema:"p196.local-factor.generation-result.v1",status:"GENERATED_AWAITING_INDEPENDENT_READBACK",
    attempt_id:config.attempt_id,encoder_calls:1,solver_calls:0,native_calls:0,
    files:{cnf:e.cnf,encoding:pinBytes(encoded),config:e.configurationFile},counts:e.counts};
  fs.writeFileSync(path.join(output,"RESULT.json"),JSON.stringify(result,null,2)+"\n",{flag:"wx"});
  process.stdout.write(JSON.stringify(result)+"\n");
}
module.exports={encodeLocalFactor,validateConfig,terminalPort,pinBytes,SOURCES,DONOR_PORTS,TERMINAL_ROWS};
if(require.main===module){try{main(process.argv.slice(2));}catch(e){process.stderr.write(String(e.stack||e)+"\n");process.exitCode=1;}}
