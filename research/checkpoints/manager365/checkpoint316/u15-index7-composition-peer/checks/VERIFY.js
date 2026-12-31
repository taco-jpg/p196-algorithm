"use strict";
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
const H=(function(){

function utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}
function pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}
function hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("")}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}
return {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8("blob "+b.length+"\0").concat(b))}}};

})();
const F=(function fields(s){
 const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if("([{".includes(str[i]))depth++;else if(")]}".includes(str[i]))depth--;else if(str[i]===","&&depth===0)return i;}return -1;};
 function split(x){x=x.trim();if(x.startsWith("∃")){const c=comma(x);if(c<0)throw Error("existential boundary");return x.slice(1,c).trim().split(/\s+/).map(name=>({kind:"witness",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]==="∧"&&d===0)return [{kind:"fact",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:"fact",text:x}];}return split(z);
});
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
function verify(R){
 const checks=[];
 const ck=(name,value,evidence)=>checks.push({name,pass:!!value,...(evidence===undefined?{}:{evidence})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const identEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean),json=k=>JSON.parse(R[k].body),imports=s=>[...P.mask(s).matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
 const B=scan(R.base.body),M=scan(R.mixed.body),D=scan(R["base:references/PARENT_ACTUAL.lean"].body);
 const BA=json("baseAPI"),MA=json("mixed:FULL_API.json"),BI=json("base:EXACT_ADDITIVE_INVERSE.json"),MI=json("mixed:EXACT_INVERSE.json");
 const bmap=new Map(B.map(x=>[x.name,x])),mmap=new Map(M.map(x=>[x.name,x])),dmap=new Map(D.map(x=>[x.name,x]));
 const sourcePins={base:"7670008e4e2bb002c5d816153091fd35765b6526",mixed:"df12028384f25455b920226c9429e3a3a2251206",baseAPI:"900697603bd2aa2825194e451a95f3060a24f5af",baseFull:"8a729e3f549deede76236a3cdbb0c0c11c0cb0c3","mixed:FULL_API.json":"20b4a6792c13c113d1bd6a13fd36c5d7c71e359b","mixed:FULL_235_1813_129.lean":"1d8617da34c5404102a52bf08a419553ae810c06","mixed:EXACT_INVERSE.json":"66c5d477c3577a28581bb3bdf4ceede4c413f29d"};
 const unique=new Map();
 for(const[label,r]of Object.entries(R)){
  const old=unique.get(r.identity.git_blob);
  if(old)ck("literal alias "+label,old.body===r.body);
  else{ck("identity "+label,identEq(H.ident(r.body),r.identity));unique.set(r.identity.git_blob,r);}
 }
 for(const[k,sha]of Object.entries(sourcePins))ck("operative pin "+k,R[k].identity.git_blob===sha);
 for(const [pack,key]of[["base","baseComplete"],["mixed","mixedComplete"],["carry","carryComplete"]]){
  const c=json(key);ck(pack+" whole member count",c.record_count===undefined||c.record_count===c.records.length);
  ck(pack+" whole embedded records rejoined",c.records.every(x=>{const r=R[pack+":"+x.path];return r&&r.body===x.body&&identEq(r.identity,x.identity||x);}),{count:c.records.length});
 }
 ck("base original receipt joins historical complete",identEq(json("baseReceipt").complete,R.baseComplete.identity));
 ck("mixed original receipt joins selected complete",identEq(json("mixedReceipt").complete,R.mixedComplete.identity));
 ck("selected API source bindings",identEq(BA.selected_source,R.base.identity)&&identEq(MA.selected_source,R.mixed.identity));
 ck("base public inventory",B.length===6&&B.reduce((s,d)=>s+d.arity,0)===48&&B.filter(d=>d.kind==="def").length===3);
 ck("successor public inventory",M.length===12&&M.reduce((s,d)=>s+d.arity,0)===96&&M.filter(d=>d.kind==="def").length===6);
 for(const[label,api,ds,r]of[["base",BA,B,R.base],["mixed",MA,M,R.mixed]]){
  ck(label+" API public order",same(api.public.map(x=>x.qualified),ds.map(x=>x.qualified)));
  for(let i=0;i<ds.length;i++){const d=ds[i],a=api.public[i];
   ck(label+" API exact header "+d.name,a.header===d.header);
   ck(label+" API exact declaration/body "+d.name,a.body===d.body&&a.declaration===d.declaration);
   ck(label+" API full arguments "+d.name,a.binders===d.binders&&same(a.args,d.args)&&a.arity===d.arity&&a.type===d.type);
   ck(label+" API source "+d.name,identEq(a.source,r.identity));
  }
 }
 const ownerRecords=[
 "base:references/P196/Direct196Nongrowth/TwoEntryTenEightFifteenEightPorts.lean",
 "base:references/P196/Direct196Nongrowth/TwoEntryTenEightFirstExitCore.lean",
 "base:references/P196/Direct196Nongrowth/TwoEntryTenOneExitReturnCore.lean",
 "base:references/P196/Direct196Nongrowth/TwoEntryTenOneThreeReturnCore.lean",
 "base:references/P196/Direct196Nongrowth/TwoEntryPostReturnCarryCore.lean",
 "mixed:owners/MIXED_SOURCE.lean"];
 const owners=new Map(),decls=new Map();
 for(const k of ownerRecords){const r=R[k],ds=scan(r.body);owners.set(r.identity.git_blob,{...r,ds});for(const d of ds)decls.set(d.qualified,d);}
 const used=[...BA.used_defining_declarations,...MA.used_mixed_declarations];
 for(const d of used){const o=owners.get(d.source.git_blob),actual=o?.ds.find(x=>x.qualified===d.qualified);
  ck("imported owner "+d.qualified,!!actual&&identEq(o.identity,d.source));
  ck("imported complete header "+d.qualified,actual?.header===d.header&&same(actual?.args,d.args)&&actual?.type===d.type);
  ck("imported complete body "+d.qualified,actual?.body===d.body&&actual?.declaration===d.declaration);
 }
 const AP={
 basePublic:A(R["base:audits/FULL_PUBLIC_6_48.lean"].body,P),
 baseAdded:A(R["base:audits/ADDITIONAL_IMPORTED_6_48.lean"].body,P),
 baseFull:A(R.baseFull.body,P),
 mixedPublic:A(R["mixed:PUBLIC_FULL_12_96.lean"].body,P),
 mixedDelta:A(R["mixed:ADDED_PUBLIC_6_48.lean"].body,P),
 mixedAdded:A(R["mixed:ADDED_IMPORTED_6_43.lean"].body,P),
 mixedFull:A(R["mixed:FULL_235_1813_129.lean"].body,P)
 };
 const bodyAudit=x=>{const s=norm(x.proof);return s==="exact Iff.rfl"||s==="exact rfl"||s.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(s);};
 const totals={basePublic:[6,48,3],baseAdded:[6,48,4],baseFull:[223,1722,121],mixedPublic:[12,96,6],mixedDelta:[6,48,3],mixedAdded:[6,43,5],mixedFull:[235,1813,129]};
 for(const[k,v]of Object.entries(AP))ck("audit complete inventory "+k,same([v.length,v.reduce((s,x)=>s+x.args.length,0),v.filter(bodyAudit).length],totals[k]),totals[k]);
 function auditMatch(label,as,ds){
  ck(label+" exact ordered axiom coverage",same(as.map(x=>x.query),ds.map(x=>x.qualified)));
  for(let i=0;i<ds.length;i++){const d=ds[i],a=as[i];const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
   ck(label+" full binder/type "+d.name,norm(a.binders)===norm(d.binders)&&same(a.args,d.args)&&norm(a.type)===norm(type));
   ck(label+" exact proof call/body audit "+d.name,norm(a.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
   ck(label+" own namespace before assertion "+d.name,a.opens.includes(d.namespace));
  }
 }
 auditMatch("base public",AP.basePublic,B);
 auditMatch("base imported",AP.baseAdded,BA.used_defining_declarations.filter(x=>/TwoEntryTenOne(?:Exit|Three)ReturnCore\./.test(x.qualified)));
 auditMatch("mixed public",AP.mixedPublic,M);
 auditMatch("mixed delta",AP.mixedDelta,M.slice(6));
 auditMatch("mixed imported",AP.mixedAdded,MA.used_mixed_declarations);
 const contractsEqual=(xs,ys)=>xs.length===ys.length&&xs.every((x,i)=>x.block===ys[i].block&&x.query===ys[i].query);
 ck("base full public six exactly retained",contractsEqual(AP.baseFull.slice(-6),AP.basePublic));
 ck("base full imported six exactly retained",contractsEqual(AP.baseFull.slice(-12,-6),AP.baseAdded));
 ck("successor first 223 contracts and queries literal",contractsEqual(AP.mixedFull.slice(0,223),AP.baseFull));
 ck("successor whole base full-audit byte prefix",R["mixed:FULL_235_1813_129.lean"].body.startsWith(R.baseFull.body));
 ck("successor added imported six exact",contractsEqual(AP.mixedFull.slice(223,229),AP.mixedAdded));
 ck("successor added public six exact",contractsEqual(AP.mixedFull.slice(229),AP.mixedDelta));
 ck("mixed public first six literal",contractsEqual(AP.mixedPublic.slice(0,6),AP.basePublic));
 ck("base current full audit/API operative pins",identEq(BA.audits.full,R.baseFull.identity)&&identEq(MA.full_parent.corrected_full_audit,R.baseFull.identity)&&identEq(MA.full_parent.corrected_api,R.baseAPI.identity));
 ck("mixed full audit/API pin",identEq(MA.audits.full,R["mixed:FULL_235_1813_129.lean"].identity));
 for(const d of B){const e=mmap.get(d.name);ck("unchanged whole base declaration "+d.name,d.declaration===e.declaration);}
 ck("one additional direct import",same(imports(R.mixed.body),[...imports(R.base.body),"P196.Direct196Nongrowth.TwoEntryTenOneMixedReturnCore"]));
 ck("exactly two source spans",MI.source.ordered_spans.length===2);
 let forward=R.base.body;
 for(const [i,o]of MI.source.ordered_spans.entries()){
  ck("forward span preimage "+i,forward.slice(o.offset,o.offset+o.before.length)===o.before);
  forward=forward.slice(0,o.offset)+o.after+forward.slice(o.offset+o.before.length);
 }
 ck("whole forward source inverse",forward===R.mixed.body);
 const rev=MI.source.ordered_spans.slice().reverse().map(o=>({offset:o.offset,before:o.after,after:o.before}));
 let backward=R.mixed.body;for(const[i,o]of rev.entries()){ck("inverse span preimage "+i,backward.slice(o.offset,o.offset+o.before.length)===o.before);backward=backward.slice(0,o.offset)+o.after+backward.slice(o.offset+o.before.length);}
 ck("whole backward source inverse",backward===R.base.body);
 const oldEndpoint=dmap.get("retain_same_ten_eight_residual");
 for(const d of [bmap.get("retain_same_ten_eight_residual_return"),mmap.get("retain_same_ten_eight_all_low_return")]){
  ck("original nine exact "+d.name,d.binders===oldEndpoint.binders&&d.arity===9);
 }
 ck("base source-only additive inverse original source literal",BI.source.body===R.base.body);
 for(const[k,oldName,newName]of[["pointwise","TenEightResidualPhaseAt","TenEightResidualReturnPhaseAt"],["endpoint","ActualTenEightResidualHistory","ActualTenEightResidualReturnHistory"]]){
  const old=dmap.get(oldName),now=bmap.get(newName),inv=BI[k];
  ck("base full "+k+" body reconstruction",inv.old===old.body&&now.body===inv.new_prefix+old.body+"\n"+inv.new_tail);
 }
 function pattern(d){return(/rcases\s+(?:history|selected)\s+with\s*⟨([^]*?)⟩/.exec(P.mask(d.body))||[])[1]?.split(",").map(x=>x.trim());}
 function returned(d){const b=P.mask(d.body),i=b.lastIndexOf("exact ⟨");return b.slice(i+7,b.indexOf("⟩",i)).split(",").map(x=>x.trim());}
 const phases=[
  ["base pointwise",dmap.get("TenEightResidualPhaseAt"),bmap.get("TenEightResidualReturnPhaseAt"),bmap.get("enrich_same_ten_eight_residual_return"),87,89,"retained","returns"],
  ["base endpoint",dmap.get("ActualTenEightResidualHistory"),bmap.get("ActualTenEightResidualReturnHistory"),bmap.get("retain_same_ten_eight_residual_return"),35,37,"parent","enrich"],
  ["mixed pointwise",bmap.get("TenEightResidualReturnPhaseAt"),mmap.get("TenEightAllLowReturnPhaseAt"),mmap.get("enrich_same_ten_eight_all_low_return"),89,91,"retained","allReturns"],
  ["mixed endpoint",bmap.get("ActualTenEightResidualReturnHistory"),mmap.get("ActualTenEightAllLowReturnHistory"),mmap.get("retain_same_ten_eight_all_low_return"),37,39,"parent","enrich"]
 ];
 for(const[label,old,now,proof,nOld,nNew,front,last]of phases){
  const fs=F(P.mask(old.body)),ns=F(P.mask(now.body)),pt=pattern(proof),rt=returned(proof);
  ck(label+" exact field arities",fs.length===nOld&&ns.length===nNew&&pt.length===nOld&&rt.length===nNew);
  ck(label+" whole parent first",norm(ns[0].text)===old.name+" "+old.args.join(" "));
  ck(label+" all old fields literal after prefix",ns.slice(1,-1).every((f,i)=>f.kind===fs[i].kind&&norm(f.text)===norm(fs[i].text)));
  ck(label+" one retained witness destructure", [...P.mask(proof.body).matchAll(/\brcases\s+(?:history|selected)\s+with\b/g)].length===1);
  ck(label+" constructor retains every input in order",same(rt,[front,...pt,last]));
  ck(label+" SAME nested witness names",same(fs.filter(x=>x.kind==="witness").map(x=>x.text),ns.filter(x=>x.kind==="witness").map(x=>x.text)));
 }
 const count=(s,v)=>s.split(v).length-1;
 ck("base original endpoint called once",count(bmap.get("retain_same_ten_eight_residual_return").body,"retain_same_ten_eight_residual t P d p g ht old fourth start")===1);
 ck("mixed original endpoint called once",count(mmap.get("retain_same_ten_eight_all_low_return").body,"retain_same_ten_eight_residual_return t P d p g ht old fourth start")===1);
 for(const[name,ds,core]of[["base",bmap,"eight_low_return_from_ports"],["mixed",mmap,"eight_all_low_return_from_ports"]]){
  const d=ds.get(name==="base"?"enrich_same_ten_eight_residual_return":"enrich_same_ten_eight_all_low_return");
  ck(name+" actual same map extraction",norm(d.body).includes("have system := (eight q8).1 have selected := residual q8 u15 q68"));
  ck(name+" exact existing rows passed once",norm(d.body).includes(core+" L W P (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g system selected"));
 }
 const raw=bmap.get("eight_low_return_from_ports"),mixedRaw=mmap.get("eight_all_low_return_from_ports");
 const port=decls.get("Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts.EightFifteenEightPorts");
 const portFields=F(P.mask(port.body));
 for(const[label,d]of[["base",raw],["mixed",mixedRaw]]){
  const rc=(/rcases\s+(?:ports|selectedPorts)\s+with\s*⟨([^]*?)⟩/.exec(P.mask(d.body))||[])[1]?.split(",").map(x=>x.trim());
  ck(label+" complete 36-field port extraction",portFields.length===36&&rc?.length===36&&rc.at(-2)==="modes"&&rc.at(-1)==="offsets");
  ck(label+" room internally derived before supplier",norm(d.body).includes("have lower := system.1 have width := system.2.1 have room : 8 < W := by omega have ctx := system.2.2.1"));
  ck(label+" SAME offset rewrite",norm(d.body).includes("have sameFirst : FirstGReturn P g 7 returnIndex := by simpa only [four] using first"));
 }
 ck("zero and three generic classifiers each called once",count(raw.body,"zero_back_low_exit_following_nine W P q h p g 7 ctx room")===1&&count(raw.body,"three_low_following_return W P q h p g 7 ctx room")===1);
 ck("mixed generic classifier called once",count(mixedRaw.body,"mixed_low_following_return W P q h p g 7 ctx room")===1);
 ck("mixed full base raw result retained",norm(mixedRaw.body).includes("have old := eight_low_return_from_ports L W P a r u v q h p g system ports")&&norm(mixedRaw.body).includes("refine ⟨old.1, old.2.1, old.2.2, mixedFull, mixedReturn, ?_⟩"));
 ck("no new return existence claim",![raw,mixedRaw].some(d=>/\bClassical\.choose\b|\bchoose\b|\bobtain\s+.*∃/.test(P.mask(d.body))));
 ck("zero state exact real ports",norm(raw.body).includes("exact ⟨exited.1.1, Or.inl qSeven, ql8, qb7, hl8, hZero, pl8, pZero⟩")&&norm(raw.body).includes("exact ⟨exited.1.1, Or.inr qEight, ql8, qb7, hl8, hb0, pl8, pb0⟩"));
 ck("three state exact real ports",norm(raw.body).includes("exact ⟨exited.1.1, qSeven', gThree, ql8, qb7, hl8, hOne, pl8, pOne⟩"));
 ck("mixed state retains the true shared scalar equation",norm(mixedRaw.body).includes("exact ⟨exited.1.1, qSeven', selected.2, ql8, qb7, hl8, pl8, gexpr⟩"));
 ck("base true reflected carry bounds use actual admissible h/p",norm(raw.body).includes("carry_bounded h P ah.2.2.1 (P - 8) (by omega)")&&norm(raw.body).includes("carry_bounded p P ap.2.2.1 (P - 8) (by omega)"));
 ck("same supplied PostReturn retained at7 and arbitrary offset",count(raw.body,"same_post_return W P q h p g 7 returnIndex ctx first")===1&&count(raw.body,"same_post_return W P q h p g (3 + k) returnIndex ctx first")===1);
 const postOld=decls.get("Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return"),postNew=scan(R.postReturnSelected.body).find(d=>d.name==="same_post_return");
 ck("historical PostReturn interface equals selected proof repair",postOld.header===postNew.header);
 const retained=A(BA.retained_post_return.complete_body_assertion+"\n#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.RetainedPostReturn\n",P)[0];
 ck("retained PostReturn audit has complete selected theorem result",norm(retained.type)===norm("Direct196Nongrowth.TwoEntryActualTenContinuation.RetainedPostReturn W P q h p g j r ↔ ("+postNew.type+")")&&R.baseFull.body.includes(BA.retained_post_return.complete_body_assertion));
 ck("mixed retained return projection exactly same index",norm(mixedRaw.body).includes("have following := (mixedFull selected).2 exact following.2.2.2.2.2 returnIndex first"));
 const cx=scan(R.growing.body).find(d=>d.name==="SameGrowingCoupledContext"),cy=scan(R.coupled.body).find(d=>d.name==="SameCoupledContext"),es=decls.get("Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntrySystem");
 ck("same growing context genuine width and map",norm(cx.body).startsWith("P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧")&&norm(cx.body).includes("SameCoupledContext P h p g"));
 ck("h/p admissibility projections genuine",norm(cy.body).startsWith("Admissible P h ∧ Admissible P p ∧"));
 ck("input system sufficient room and same context",norm(es.body).startsWith("8 < L ∧ W = L + 1 ∧ SameGrowingCoupledContext W P q h p g ∧"));
 for(const[label,source]of[["base",R.base.body],["mixed",R.mixed.body]]){
  ck(label+" strict source options literal",source.includes("set_option autoImplicit false\nset_option Elab.async false"));
  ck(label+" no added bypass or reserved-prefix binder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.mask(source))&&!/\b(?:have|let)\s+prefix\s*:|\(\s*prefix\s*:/.test(P.mask(source)));
  ck(label+" no opaque decide or rw/decide sequence",!/\bdecide\b/.test(P.mask(source)));
 }
 const carry=json("carry:DECISION.json"),generic=json("genericDecision"),receipt=json("genericReceipt");
 ck("closed carry delta exact selected binding",carry.selected.index7_audit===R.baseFull.identity.git_blob&&carry.selected.index7_api===R.baseAPI.identity.git_blob&&carry.checks.passed===37&&carry.mathematical_source_changed===false);
 ck("closed mixed supplier exact source dependency",generic.selected.raw===R["mixed:owners/MIXED_SOURCE.lean"].identity.git_blob&&generic.selected.full_audit==="8177f85cf976e34ce5c589d3dacc779f90dc914d"&&generic.selected.api==="766db1f1f0008176fda219a810079103cfc12880");
 ck("closed mixed reviewer receipt exact locator",identEq(receipt.decision,R.genericDecision.identity)&&receipt.complete.git_blob==="9084cac1b7391d38c126a7a38ceaae962d7003ed");
 ck("pre-locator author dependency is not silently rewritten",MA.mixed_supplier_review.raw===generic.selected.raw&&MA.mixed_supplier_review.native_acceptance===false&&!MA.mixed_supplier_review.decision);
 return {schema:"p196.390.column7.combined.independent-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),record_bindings:Object.keys(R).length,unique_literal_records:unique.size,audit_inventory:totals,source_execution:{Lean:0,host:0,native:0,provider:0,ref:0},scope:"Independent text, literal identity, public contract, constructor and dependency checks; mathematical implications are separately reviewed, no Lean elaboration claim."};
}
return verify;
