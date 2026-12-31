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
function verify(R){
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const id=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return{...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean),js=k=>JSON.parse(R[k].body),count=(s,x)=>s.split(x).length-1;
 for(const[k,r]of Object.entries(R))ck("identity "+k,id(H.ident(r.body),r.identity));
 const ds=scan(R.source.body),pub=ds.filter(x=>!x.private),api=js("api"),inv=js("inverse");
 const data=pub.find(x=>x.name==="EightEightUpstreamData"),thm=pub.find(x=>x.name==="eight_eight_upstream");
 const owner=scan(R.helperOwner.body);
 ck("exact new module import",R.source.body.startsWith("import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualReturns\n"));
 ck("exact single direct import",[...R.source.body.matchAll(/^import /gm)].length===1);
 ck("public2/23/1",pub.length===2&&pub.reduce((s,d)=>s+d.arity,0)===23&&pub.filter(d=>d.kind==="def").length===1);
 ck("private helper count",ds.filter(x=>x.private).length===2);
 for(const d of ds.filter(x=>x.private)){const o=owner.find(x=>x.name===d.name);ck("literal helper "+d.name,!!o&&d.declaration===o.declaration);}
 ck("no generic classifier implementation copy",!/\b(?:zero_back_low_exit_following_nine|mixed_low_following_return|three_low_following_return)\b/.test(P.mask(R.source.body)));
 for(const d of pub){const a=api.public.find(x=>x.name===d.name);
  ck("API full header "+d.name,a?.header===d.header);
  ck("API full args/result "+d.name,eq(a?.args,d.args)&&a?.binders===d.binders&&a?.type===d.type);
  ck("API full body/declaration "+d.name,a?.body===d.body&&a?.declaration===d.declaration);
 }
 ck("32 complete data fields",F(P.mask(data.body)).length===32);
 const returned=(/refine ⟨q78,([^]*?)⟩/.exec(P.mask(thm.body))||[])[1];
 ck("32 output constructor fields",returned&&("q78,"+returned).split(",").length===32);
 ck("whole supplied record first",norm(thm.body).startsWith("by refine ⟨old, ?_⟩ intro q78"));
 ck("no extra caller premise",eq(thm.args,["L","W","P","a","r","u","v","q","h","p","g","old"]));
 ck("full supplied input",norm(thm.binders).includes("(old : EightEntrySystem L W P a r u v q h p g ∧ EightFifteenEightPorts L W P a r u v q h p g ∧ EightAllLowReturnData W P q h p g)"));
 ck("full supplied result",norm(thm.type)==="(EightEntrySystem L W P a r u v q h p g ∧ EightFifteenEightPorts L W P a r u v q h p g ∧ EightAllLowReturnData W P q h p g) ∧ (q 7 = 8 → EightEightUpstreamData L W P a r u v q h p g)");
 ck("same zero-following record consumed",norm(thm.body).includes("have chosen := returns.1.1 (Or.inl q78) have zero := chosen.1 have following := chosen.2"));
 const system=scan(R.systemOwner.body).find(x=>x.name==="EightEntrySystem"),ports=owner.find(x=>x.name==="EightFifteenEightPorts"),follow=scan(R.zeroOwner.body).find(x=>x.name==="LowExitFollowingNine");
 const pats=[["system",system,16],["ports",ports,36],["followingCopy",follow,16]];
 for(const[n,d,k]of pats){const m=new RegExp("rcases "+n+" with\\s*⟨([^]*?)⟩").exec(P.mask(thm.body));ck(n+" exact extraction arity",m&&m[1].split(",").length===k,{expected:k,defining_fields:n==="followingCopy"?16:F(P.mask(d.body)).length});}
 ck("true v7 map extracted once",count(thm.body,"actual_ng_cell W v 7 av endV (by omega)")===1&&count(thm.body,"rw [mapV 7 (by omega)] at vc7")===1);
 ck("true reflected v7 inlet retained",norm(thm.body).includes("rw [q78, vl7, vb7] at vc7")&&norm(thm.body).includes("loBit, backBit, low, back, eq"));
 ck("actual reflected bit bounds",norm(thm.body).includes("have rb8bit := cbr (W - 8) (by omega)")&&norm(thm.body).includes("have ub8bit := cbu (W - 8) (by omega)"));
 ck("v7 forced14 with true cuts",norm(thm.body).includes("have seventhV : v 7 = 14 ∧ carry v 8 = 1 ∧ carry v (W - 8) = 0"));
 ck("u7 forced7 and reflected0",norm(thm.body).includes("have seventhU : u 7 = 7 ∧ carry u (W - 8) = 0"));
 ck("r7 forced13 and reflected0",norm(thm.body).includes("have seventhR : r 7 = 13 ∧ carry r (W - 8) = 0"));
 ck("retained r13 lookahead called once",count(thm.body,":= r13 r713")===1);
 ck("original q8 pair both arms retained before proof",norm(thm.body).includes("(q 8 = 1 ∧ carry q 9 = 0 ∧ carry q (W - 8) = 0) ∨ (q 8 = 10 ∧ carry q 9 = 1 ∧ carry q (W - 8) = 1)"));
 for(const[x,y,end,low,back]of[["r","u","endR","rl8","rb8"],["u","v","endU","ul8","ub8"],["v","q","endV","vl8","vb8"]]){
  ck("true full "+x+"8 cell",count(thm.body,"actual_ng_cell W "+x+" 8 a"+x+" "+end+" (by omega)")===1);
  ck("same "+x+"8 map",thm.body.includes("rw [map"+x.toUpperCase()+" 8 (by omega)] at "+x+"c8"));
  ck("same "+x+"8 cuts",norm(thm.body).includes("change Cell ("+x+" 8) ("+y+" 8) (carry "+x+" 8) (carry "+x+" (W - 8)) (carry "+x+" 9) (carry "+x+" (W - 9)) at "+x+"c8"));
  ck("derived "+x+"8 inlets only",thm.body.includes("rw ["+low+", "+back+"] at "+x+"c8"));
 }
 ck("q8=1 contradiction has both intermediate zero rows",norm(thm.body).includes("have vZero : v 8 = 0 := by omega have uZero : u 8 = 0 := by omega omega"));
 ck("retained q8=10 tuple",norm(thm.body).includes("q 8 = 10 ∧ r 8 = 0 ∧ u 8 = 2 ∧ v 8 = 4 ∧"));
 ck("true growing a8 equation",count(thm.body,"next_column_overflow_interior a L 8 (by omega) (by omega)")===1&&thm.body.includes("aa.2.2.2.1 endA")&&thm.body.includes("rw [mapA 8 (by omega)] at eqA"));
 ck("growing reflected index exact",thm.body.includes("have reflectedIndex : L - 8 + 1 = L - 7 := by omega"));
 ck("true a8 reflected recurrence",thm.body.includes("folded_carry_transition a L 8 (by omega) aa.2.2.2.1")&&thm.body.includes("have nextReflectedIndex : L - 1 - 8 = L - 9 := by omega")&&thm.body.includes("rw [ab8] at backA"));
 ck("a8/carry9 forced10/1",norm(thm.body).includes("have eighthA : a 8 = 10 ∧ carry a 9 = 1 := by omega"));
 ck("SAME first return and full PostReturn projected",norm(thm.body).includes("intro returnIndex first have kept := returns.1.2.2.1 returnIndex first exact ⟨kept.1, kept.2.1 (Or.inl q78)⟩"));
 ck("data keeps full following-state predicates",norm(data.body).startsWith("q 7 = 8 ∧ ZeroBackLowExit W P q h p g 7 ∧ LowExitFollowingNine W P q h p g 7 ∧"));
 ck("data keeps full SAME return clause",norm(data.body).endsWith("(∀ returnIndex, FirstGReturn P g 7 returnIndex → RetainedPostReturn W P q h p g 7 returnIndex ∧ 9 ≤ returnIndex)"));
 const audits={public:A(R.public.body,P),full:A(R.full.body,P),parent:A(R.parentFull.body,P)};
 const bodyAudit=x=>{const p=norm(x.proof);return p==="exact Iff.rfl"||p==="exact rfl"||p.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(p);};
 for(const[k,expected]of[["public",[2,23,1]],["full",[237,1836,130]],["parent",[235,1813,129]]]){const a=audits[k];ck(k+" full counts",eq([a.length,a.reduce((s,x)=>s+x.args.length,0),a.filter(bodyAudit).length],expected),expected);}
 for(let i=0;i<pub.length;i++){const d=pub[i],a=audits.public[i];
  ck("public audit query "+d.name,a.query===d.qualified);
  ck("public audit full binders "+d.name,norm(a.binders)===norm(d.binders)&&eq(a.args,d.args));
  ck("public audit complete result "+d.name,norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  ck("public audit exact call/body "+d.name,norm(a.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public own namespace opened "+d.name,a.opens.includes(d.namespace));
 }
 ck("all235 original assertions literal",audits.parent.every((x,i)=>x.block===audits.full[i].block&&x.query===audits.full[i].query));
 ck("two added assertions literal",audits.public.every((x,i)=>x.block===audits.full[i+235].block&&x.query===audits.full[i+235].query));
 for(const x of api.used_imported_contracts){const a=audits.parent[x.index];ck("full imported API "+x.qualified,a.query===x.qualified&&a.binders===x.assertion.binders&&a.type===x.assertion.type&&a.proof===x.assertion.proof&&eq(a.args,x.assertion.args));}
 ck("source-addition inverse body exact",inv.source_addition.body===R.source.body&&id(inv.source_addition.identity,R.source.identity));
 ck("public audit inverse body exact",inv.public_audit_addition.body===R.public.body&&id(inv.public_audit_addition.identity,R.public.identity));
 const f=inv.full_audit_transformation;
 ck("whole full-audit forward exact",f.prefix+R.parentFull.body+f.suffix===R.full.body);
 ck("whole full-audit reverse exact",R.full.body.startsWith(f.prefix)&&R.full.body.endsWith(f.suffix)&&R.full.body.slice(f.prefix.length,R.full.body.length-f.suffix.length)===R.parentFull.body);
 ck("whole parent source frozen",id(inv.source_parent_unchanged,R.parentSource.identity));
 ck("original ports source frozen",id(inv.original_ports_source_unchanged,R.helperOwner.identity));
 ck("literal helper inverse",R.source.body.includes(inv.helper_literal)&&R.helperOwner.body.includes(inv.helper_literal));
 ck("strict source options",R.source.body.includes("set_option autoImplicit false\nset_option Elab.async false"));
 ck("no new source bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(P.mask(R.source.body)));
 ck("no reserved prefix binder",!/\b(?:have|let)\s+prefix\s*:|\(\s*prefix\s*:/.test(P.mask(R.source.body)));
 ck("no ground rw/decide hazard",!/\bdecide\b/.test(P.mask(R.source.body)));
 ck("no new actual witness or lookup",!/\b(?:Classical\.choose|choose|lookupC|lookup|native_decide)\b/.test(P.mask(thm.body)));
 return{schema:"p196.390.q7-eight.author-data-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),qualification:"Cloud JS text, complete type/body, identity and finite inverse checks only. No Lean parsing/elaboration, native proof or finite enumeration.",source_only:true};
}
return verify;
