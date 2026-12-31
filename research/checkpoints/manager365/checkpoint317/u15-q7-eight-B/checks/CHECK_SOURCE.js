"use strict";
const H=(function(){

function utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}
function pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}
function hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("")}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}
return {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8("blob "+b.length+"\0").concat(b))}}};

})();
const P=(function(){
 function mask(s){
  let out=s.split(""),b=0,line=false,str=false;
  for(let i=0;i<s.length;i++){
   if(line){if(s[i]==="\n")line=false;else out[i]=" ";continue;}
   if(b){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";b--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(str){if(s[i]==="\\"&&i+1<s.length){out[i]=out[i+1]=" ";i++;}else if(s[i]==='"'){out[i]=" ";str=false;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(s.slice(i,i+2)==="--"){out[i]=out[i+1]=" ";line=true;i++;}
   else if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";b=1;i++;}
   else if(s[i]==='"'){out[i]=" ";str=true;}
  }
  if(b||str)throw Error("Unterminated bounded lexical input");return out.join("");
 }
 function top(s,needle,start=0){
  let depth=0;const z=mask(s);
  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;
   if("([{".includes(z[i]))depth++;else if(")]}".includes(z[i]))depth--;
   if(depth<0)throw Error("Unbalanced top-level input");
  }return -1;
 }
 function args(b){
  const z=mask(b),a=[];let i=0;
  while(i<z.length){if(/\s/.test(z[i])){i++;continue;}
   if(!"({[".includes(z[i]))throw Error("Unexpected binder: "+z.slice(i,i+25));
   let start=i,depth=0;do{if("({[".includes(z[i]))depth++;else if(")}]".includes(z[i]))depth--;i++;if(i>z.length)throw Error("Unclosed binder");}while(depth);
   const group=z.slice(start+1,i-1),colon=top(group,":");
   if(colon<0)throw Error("Unnamed bounded binder "+group);
   a.push(...group.slice(0,colon).trim().split(/\s+/).filter(Boolean));
  }return a;
 }
 function scan(s){
  const z=mask(s),ns=/^namespace ([^\s]+)$/m.exec(z)?.[1];
  if(!ns)throw Error("No owner namespace");
  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  return marks.map((d,i)=>{
   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;
   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));
   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,":=");
   if(pos<0)throw Error("Missing declaration assignment "+d[3]);
   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];
   const rest=header.slice(intro.length),colon=top(rest,":");
   if(colon<0)throw Error("Missing return type "+d[3]);
   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);
   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+"."+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};
  });
 }

return {mask,top,args,scan};
})();
const A=(function audits(s,P){
 const out=[],qs=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 for(const m of s.matchAll(/^example\b/gm)){
  const rest=s.slice(m.index+7);
  const end=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|section\b|end\b|import\b)/m.exec(rest);
  const block=rest.slice(0,end?end.index:rest.length).trim();
  const marks=[...block.matchAll(/:=\s*by\b/g)], mark=marks[marks.length-1];
  if(!mark)throw Error("Missing final proof boundary at "+m.index);
  const header=block.slice(0,mark.index).trim(), colon=P.top(header,":");
  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);
  const opens=[...prefix.matchAll(/^open\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),
     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});
 }
 if(out.length!==qs.length)throw Error("Assertion/query counts differ");return out;
});
const F=(function fields(s){
 const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if("([{".includes(str[i]))depth++;else if(")]}".includes(str[i]))depth--;else if(str[i]===","&&depth===0)return i;}return -1;};
 function split(x){x=x.trim();if(x.startsWith("∃")){const c=comma(x);if(c<0)throw Error("existential boundary");return x.slice(1,c).trim().split(/\s+/).map(name=>({kind:"witness",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]==="∧"&&d===0)return [{kind:"fact",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:"fact",text:x}];}return split(z);
});
const pins={
  "SOURCE": {
    "bytes": 8857,
    "sha256": "db253e9aaff77b9705a8a50c1bfb7b1013b4d9444250d01dd592e439b50bdaf8",
    "git_blob": "f0ba70caeac071dd3c24d59a742307913030bf47"
  },
  "PUBLIC": {
    "bytes": 3144,
    "sha256": "f9e02ccad93679db31fd4b12b829f2b8ea00d4e821ad0d5cddcfad7c7865856d",
    "git_blob": "1ead438efceb7fc34bfb71b58b16344af7c41668"
  },
  "FULL": {
    "bytes": 325362,
    "sha256": "5f6adc82e3c6caa3b98660c0bbe64a372d9ba2edcad2577e137fa424bc9366e7",
    "git_blob": "49d2e69166199316f1946a597b74de30c673ec01"
  },
  "API": {
    "bytes": 57243,
    "sha256": "b0970a551d216f881ae92725d006d0ee113ad526f1fd04843c4c76de4d50bc92",
    "git_blob": "ddc257e13a07ac92ae628abb9e52d87cde50ea39"
  },
  "INVERSE": {
    "bytes": 18394,
    "sha256": "2044f000913c321705fb917e4ecf3300bb0ee34867a43391cd2ce221564c7f23",
    "git_blob": "5f4225edd8659dadf213b598909fc13be81d6f8c"
  },
  "SUPPLY": {
    "bytes": 16634,
    "sha256": "65326284173cca389a1ce57372412f732c7ed9c9dcc1d29889e28be9a0cc134e",
    "git_blob": "24bd00b3efb378d7a983f796348ce3b4ebdbce94"
  },
  "ARGUMENT": {
    "bytes": 4160,
    "sha256": "a3ce5067646932e51ba07ab646f84852dfccc10ee0695b5335f4032b6ec1c76c",
    "git_blob": "85f66e13b58dc65ad03304afbb575f3b06f5e4a2"
  },
  "PARENT_SOURCE": {
    "bytes": 8209,
    "sha256": "f5517ca64537e6d8e6febdb1757f7f6e6c59f7863507f1459ba7cc2ca85ef990",
    "git_blob": "dd9ccaad52304578b9094bf4b0a997838baf4cf2"
  },
  "PARENT_PUBLIC": {
    "bytes": 3038,
    "sha256": "1ee17545392764dd0d184de1744ac7aa72aa7d146033fb37e59a26ad5d4e1d91",
    "git_blob": "f20a8c22905a4c909891d232f0ee0a5d886cb0f8"
  },
  "PARENT_FULL": {
    "bytes": 322217,
    "sha256": "6b6569a4d92fac3207738e15b2e3e41359fe7451c449c97050131ae3d32c8c2c",
    "git_blob": "91b1a5bc5435dc910724cd378afe822edc1384d2"
  },
  "ACTUAL_PARENT": {
    "bytes": 41149,
    "sha256": "9cc484c3fb82dbce885588a8ebcccb776c53464a778219c5c6d4acaa298682b6",
    "git_blob": "df12028384f25455b920226c9429e3a3a2251206"
  },
  "INCOMING_OWNER": {
    "bytes": 5217,
    "sha256": "ca9227d846fc4733c5148c20533dfcc891097d90a67dec24ee8948d34e72117e",
    "git_blob": "ea92e468931fd9d7908256835b60e8335e41ea65"
  },
  "STEP_OWNER": {
    "bytes": 12831,
    "sha256": "adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147",
    "git_blob": "618e22904cdfe5b1c7b977622368ec87ecc10c6d"
  },
  "PORTS_OWNER": {
    "bytes": 29916,
    "sha256": "9e9941d7e2fb6427bf2fba3f19807611bb65a45a08dafb716d337321b683709c",
    "git_blob": "756988e7c8a31e55ba1504d68dd4301acc6c54d4"
  },
  "SYSTEM_OWNER": {
    "bytes": 35961,
    "sha256": "452c5e7d76a7dd7bbe2a970aa5c1b30c18aaf624c640bd5e7b4d98b9fc5d004c",
    "git_blob": "d69310daf476c952e87fba3d1a15b2b35293538a"
  },
  "FOUNDATION": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "GENERATOR": {
    "bytes": 994,
    "sha256": "648b9318c19bfc2f8a6a7786715329463728fa21dc6bc27104d77ca977cff46d",
    "git_blob": "76b12a71682d2aacbb7a094af87c16a6cb21ada9"
  },
  "PARENT_PEER": {
    "bytes": 1289,
    "sha256": "67721d059e42ef7d1470d0ce142c2dc0ed781d3efb2cd020a9fff1f29aa853d6",
    "git_blob": "2f4351ff0dd87871fc4e65e1f1a38b26aebbf3b7"
  },
  "PARENT_PEER_RECEIPT": {
    "bytes": 1135,
    "sha256": "7b6f74fa88cae399c00261932604443d1c56aae4561877fe04fe1268b9282f46",
    "git_blob": "f707d101a1030461677214ce685acd9def0811dc"
  }
};

return function check(input){
 const checks=[];
 const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean);
 function strip(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let n=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;else if(s[i]===")")n--;if(n===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
 const names=Object.keys(pins);for(const n of names){add("input-present:"+n,typeof input[n]==="string");if(typeof input[n]!=="string")return {checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};eq("identity:"+n,H.ident(input[n]),pins[n]);}
 const ds=scan(input.SOURCE),pub=ds.filter(x=>!x.private),parent=scan(input.PARENT_SOURCE),api=JSON.parse(input.API),inverse=JSON.parse(input.INVERSE),supply=JSON.parse(input.SUPPLY);
 const audits=A(input.FULL,P),publicAudits=A(input.PUBLIC,P),parentAudits=A(input.PARENT_FULL,P);
 const generator=Function(input.GENERATOR)();
 const opens=input.SOURCE.slice(0,input.SOURCE.indexOf("private def")).split("\n").filter(s=>s.startsWith("open "));
 const generated=pub.map(d=>({...d,opens,source:pins.SOURCE,module:api.module}));
 eq("public-names",pub.map(d=>d.name),["EightEightPredecessorCases","eight_eight_accepted_predecessor"]);
 eq("public-arities",pub.map(d=>d.args.length),[2,13]);
 eq("public-full-example-count",publicAudits.length,2);
 eq("public-full-argument-count",publicAudits.reduce((n,x)=>n+x.args.length,0),15);
 eq("combined-example-count",audits.length,239);
 eq("combined-argument-count",audits.reduce((n,x)=>n+x.args.length,0),1851);
 const bodyAudit=x=>{const z=norm(x.proof);return z==="exact Iff.rfl"||z==="exact rfl"||z.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(z);};
 eq("combined-full-predicate-body-count",audits.filter(bodyAudit).length,131);
 eq("parent-audit-example-count",parentAudits.length,237);
 eq("parent-audit-argument-count",parentAudits.reduce((n,x)=>n+x.args.length,0),1836);
 eq("parent-audit-full-body-count",parentAudits.filter(bodyAudit).length,130);
 eq("generated-public-audit",input.PUBLIC,"import "+api.module+"\n\n"+generator.section(generated));
 eq("generated-combined-audit",input.FULL,"import "+api.module+"\n"+input.PARENT_FULL+"\n\n"+generator.section(generated));
 for(let i=0;i<pub.length;i++){
  const d=pub[i],a=publicAudits[i],full=audits[parentAudits.length+i];
  eq("public-API-header:"+d.name,api.public[i].header,d.header);
  eq("public-API-body:"+d.name,api.public[i].body,d.body);
  eq("public-API-full-declaration:"+d.name,api.public[i].full_declaration,d.declaration);
  eq("public-binders:"+d.name,a.binders,d.binders);
  eq("public-query:"+d.name,a.query,d.qualified);
  add("own-namespace-before-example:"+d.name,a.opens.includes(d.namespace));
  eq("public-combined-example:"+d.name,a.block,full.block);
  eq("public-combined-query:"+d.name,a.query,full.query);
  if(d.kind==="def"){eq("full-predicate-body:"+d.name,norm(a.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));eq("body-proof:"+d.name,a.proof,"exact Iff.rfl");}
  else {eq("full-theorem-type:"+d.name,a.type,d.type);eq("exact-all-binder-call:"+d.name,norm(a.proof),norm("exact "+d.qualified+" "+d.args.join(" ")));}
 }
 eq("all-inherited-full-contracts-literal",audits.slice(0,parentAudits.length).map(x=>x.block),parentAudits.map(x=>x.block));
 eq("all-inherited-queries-literal",audits.slice(0,parentAudits.length).map(x=>x.query),parentAudits.map(x=>x.query));
 eq("source-direct-import",[...input.SOURCE.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEightEightUpstreamPorts"]);
 add("autoImplicit-false",/^set_option autoImplicit false$/m.test(input.SOURCE));
 add("async-false",/^set_option Elab.async false$/m.test(input.SOURCE));
 add("no-sorry-axiom-native-decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(P.mask(input.SOURCE)));
 add("no-reserved-prefix-binder",!/\b(?:have|let|intro|fun)\s+prefix\b|\(prefix\s*:/.test(P.mask(input.SOURCE)));
 add("no-new-canonical-or-existential",!/\bCanonical\b|∃/.test(P.mask(input.SOURCE)));
 add("no-new-first-return-choice",!/\bobtain\b|\bchoose\b/.test(P.mask(input.SOURCE)));
 add("no-ground-rw-decide-sequence",!/\bdecide\b/.test(P.mask(input.SOURCE)));
 const ports=scan(input.PORTS_OWNER),system=scan(input.SYSTEM_OWNER),incoming=scan(input.INCOMING_OWNER),step=scan(input.STEP_OWNER),actual=scan(input.ACTUAL_PARENT);
 for(const name of ["Cell","actual_ng_cell"]){eq("literal-equation-helper-from-owner:"+name,ds.find(x=>x.name===name).declaration,ports.find(x=>x.name===name).declaration);eq("literal-helper-from-parent:"+name,ds.find(x=>x.name===name).declaration,parent.find(x=>x.name===name).declaration);}
 for(const item of api.used_imported_contracts){const a=audits[item.full_example_index_1-1];eq("used-imported-full-contract:"+item.query,{binders:a.binders,args:a.args,type:a.type,proof:a.proof,query:a.query},{binders:item.binders,args:item.args,type:item.type,proof:item.proof,query:item.query});}
 const field=(decl,part="body")=>F(P.mask(decl[part]));
 const context={
  entry:field(system.find(x=>x.name==="EightEntryPorts")),
  system:field(system.find(x=>x.name==="EightEntrySystem")),
  incoming:field(incoming.find(x=>x.name==="EightAcceptedIncoming")),
  accepted:field(incoming.find(x=>x.name==="eight_entry_accepted_high_fifth"),"type"),
  upstream:field(parent.find(x=>x.name==="EightEightUpstreamData")),
  phase:field(actual.find(x=>x.name==="TenEightAllLowReturnPhaseAt"))
 };
 eq("exact-destructure-counts",Object.fromEntries(Object.entries(context).map(([k,v])=>[k,v.length])),{entry:24,system:16,incoming:8,accepted:14,upstream:32,phase:91});
 eq("entry-derived-q5-zero",norm(context.entry[9].text),"carry q 5 = 0");
 eq("system-derived-room",norm(context.system[0].text),"8 < L");
 eq("accepted-B-cut4",context.accepted.slice(3,6).map(x=>norm(x.text)),["carry b 4 = 1","carry b (L - 4) = 0","a 4 = 9"]);
 eq("upstream-a6-a7-a8",[10,11,18].map(i=>norm(context.upstream[i].text)),["a 6 = 3","a 7 = 9","a 8 = 10"]);
 eq("ports-a5",norm(field(ports.find(x=>x.name==="EightFifteenEightPorts"))[2].text),"a 5 = 16");
 for(const x of api.context_destructures)eq("API-full-context:"+x.name,x.fields,context[x.name]);
 const theorem=pub[1],oldMarker=theorem.binders.lastIndexOf("(old :"),oldType=theorem.binders.slice(oldMarker+6,-1).trim();
 const resultParts=F(P.mask(theorem.type)),oldParts=F(P.mask(oldType));
 eq("entire-old-result-first",norm(strip(resultParts[0].text)),norm(strip(oldType)));
 eq("entire-dd9-result-inside-old",norm(strip(oldParts[0].text)),norm(parent.find(x=>x.name==="eight_eight_upstream").type));
 eq("old-retained-join",norm(oldParts[1].text),"GrowingTenJoin L (carry q 5) a r u");
 eq("old-retained-incoming",norm(oldParts[2].text),"EightAcceptedIncoming L a b");
 add("retain-old-by-constructor",theorem.body.includes("refine ⟨old, ?_⟩"));
 add("derive-join-zero-internally",theorem.body.includes("simpa only [ql5] using old.2.1"));
 add("existing-high-fifth-called-once",(theorem.body.match(/\beight_entry_accepted_high_fifth\b/g)||[]).length===1);
 for(let i=4;i<=8;i++){
  add("same-B-full-map-cell:"+i,theorem.body.includes("have c"+i+" := actual_ng_cell L b "+i+" ab terminal (by omega)"));
  add("same-B-output-map:"+i,theorem.body.includes("rw [mapB "+i+" (by omega)] at c"+i));
  add("true-reflected-cut:"+i,theorem.body.includes("(carry b "+(i+1)+") (carry b (L - "+(i+1)+")) at c"+i));
 }
 const calls=ds.find(x=>x.name==="five_cells");
 eq("symbolic-splits-only",[...calls.body.matchAll(/\bby_cases ([^\n]+)/g)].map(x=>x[1]),["edge : b 4 = 9","small : b 7 < 10"]);
 add("no-fixture-search-or-lookup",!/\b(lookupC|wordCode|Finset|range|List\.range)\b/.test(P.mask(input.SOURCE)));
 const predicate=pub[0];
 eq("predicate-bound-names",predicate.args,["L","b"]);
 add("predicate-no-other-row",!/\b(a|r|u|v|q|h|p|g|W|P)\b/.test(P.mask(predicate.body)));
 const preds=F(P.mask(predicate.body));
 eq("common-three-cuts",preds.slice(0,3).map(x=>norm(x.text)),["carry b 6 = 0","carry b (L - 5) = 0","carry b (L - 7) = 1"]);
 const branches=strip(preds[3].text).split(" ∨\n").map(strip);
 eq("three-correlated-branches",branches.length,3);
 const rows=[
  {coeff:[4,8,1,9,15],alpha:[1,0,0,0,0,1],beta:[0,0,0,1,1,0]},
  {coeff:[4,8,1,14,14],alpha:[1,0,0,0,1,1],beta:[0,0,0,1,1,1]},
  {coeff:[9,7,11,14,4],alpha:[1,1,0,1,1,0],beta:[0,0,1,1,0,1]}
 ];
 const target=[9,16,3,9,10];
 rows.forEach((row,k)=>{
  for(let j=0;j<5;j++){const x=row.coeff[j],l=row.alpha[j],h=row.beta[j],lo=row.alpha[j+1],bi=row.beta[j+1];add("displayed-derived-family-equations:"+(k+1)+":"+(j+4),lo===Math.floor((x+l)/10)&&h===Math.floor((x+bi)/10)&&target[j]+10*(lo+h)===2*x+l+bi);}
  const expected=[...row.coeff.map((x,j)=>"b "+(j+4)+" = "+x),...[5,7,8,9].map(j=>"carry b "+j+" = "+row.alpha[j-4]),...[6,8,9].map(j=>"carry b (L - "+j+") = "+row.beta[j-4])];
  eq("complete-correlated-branch-fields:"+(k+1),F(branches[k]).map(x=>norm(x.text)),expected);
 });
 const entryActual=actual.find(x=>x.name==="retain_same_ten_eight_all_low_return");
 eq("Original9-full-binders",supply.original_nine.binders,entryActual.binders);
 eq("Original9-argument-count",entryActual.args.length,9);
 eq("Original9-exact-full-declaration",supply.original_nine.declaration,entryActual.declaration);
 eq("complete-phase-body",supply.phase.full_body,actual.find(x=>x.name==="TenEightAllLowReturnPhaseAt").body);
 for(const f of supply.phase.relevant_fields)eq("actual-phase-field:"+f.index,{kind:f.kind,text:f.text},context.phase[f.index-1]);
 eq("same-actual-step-definition",supply.actual_earlier_contract.declaration,step.find(x=>x.name==="SameNongrowingFourStep").declaration);
 add("existing-B-witness-position",context.phase[80].kind==="witness"&&context.phase[80].text==="b"&&context.phase[81].kind==="witness"&&context.phase[81].text==="K");
 add("existing-B-incoming-guard",context.phase[86].text.includes("EightAcceptedIncoming L (columnSum a L) (columnSum b K)"));
 add("existing-full-C-map-retained",context.phase[85].text.includes("SameNongrowingFourStep ((t - 9) - 1) K b c H"));
 add("same-existing-return-retained",parent.find(x=>x.name==="EightEightUpstreamData").body.includes("∀ returnIndex, FirstGReturn P g 7 returnIndex →"));
 function patch(s,p,forward){const before=forward?p.before:p.after,after=forward?p.after:p.before;if(s.slice(p.offset,p.offset+before.length)!==before)throw Error("Inverse span mismatch");return s.slice(0,p.offset)+after+s.slice(p.offset+before.length);}
 for(const [i,a]of inverse.additions.entries()){const body=i===0?input.SOURCE:input.PUBLIC;eq("addition-forward:"+a.path,patch("",a.operation,true),body);eq("addition-reverse:"+a.path,patch(body,a.operation,false),"");eq("addition-after-identity:"+a.path,a.after,H.ident(body));}
 let forward=input.PARENT_FULL;for(const p of inverse.full_audit.operations)forward=patch(forward,p,true);
 let backward=input.FULL;for(const p of inverse.full_audit.operations.slice().reverse())backward=patch(backward,p,false);
 eq("whole-full-audit-forward",forward,input.FULL);eq("whole-full-audit-reverse",backward,input.PARENT_FULL);
 const peer=JSON.parse(input.PARENT_PEER),receipt=JSON.parse(input.PARENT_PEER_RECEIPT);
 eq("later-parent-peer-source",peer.source,pins.PARENT_SOURCE);
 eq("later-parent-peer-status",peer.status,"PASS_SOURCE_API_ONLY_UNCOMPILED");
 eq("later-parent-peer-checks",peer.checks,{total:449,passed:449,failed:0});
 add("later-peer-remains-source-only",peer.execution.native===0&&peer.execution.admission===0);
 eq("later-peer-supply-join",supply.later_parent_peer.decision,pins.PARENT_PEER);
 add("scope-open-qualified",input.ARGUMENT.includes("q7=8 remains open")&&input.ARGUMENT.includes("not assert that one of the three local necessary families has a complete"));
 eq("API-no-execution",api.source_claims,{native:0,parser:0,provider_replay:0,enumeration:0,admission:0});
 return {schema:"p196.390.q7-eight.existing-B-predecessor.source-data-checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED":"AUTHOR_CHECK_FAILURE",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"These are reproducible JS source/DATA comparisons plus checks of the three symbolically derived displayed scalar rows. They are not Lean parsing, elaboration, kernel verification, classifier enumeration, whole-word construction or an independent peer."};
};
