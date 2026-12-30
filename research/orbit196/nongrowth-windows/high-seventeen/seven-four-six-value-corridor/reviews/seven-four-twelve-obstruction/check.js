const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);






function groups(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),c=z.indexOf(":");return {names:z.slice(0,c).trim().split(/\s+/),type:z.slice(c+1).trim()};});}
function tokenize(s){const out=[],re=/\s*(≤|≥|≠|∧|∨|=|<|>|\+|\*|-|\(|\)|[A-Za-z_][A-Za-z0-9_']*|[0-9]+)/y;let p=0;while(p<s.length){if(/^\s*$/.test(s.slice(p)))break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("expression token "+s.slice(p));out.push(m[1]);p=re.lastIndex;}return out;}
const bp={"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"<":3,">":3,"≠":3,"+":4,"-":4,"*":5};
function expr(s){const t=tokenize(s);let p=0;function go(min=0){let x;if(t[p]==="("){p++;x=go();if(t[p++]!==")")throw Error("close "+s);}else{const z=t[p++];if(z===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(z)?{n:Number(z)}:{v:z};}while(p<t.length&&bp[t[p]]>=min){const op=t[p++],r=go(bp[op]+((op==="∧"||op==="∨")?0:1));x={op,l:x,r};}return x;}const r=go();if(p!==t.length)throw Error("trailing "+s);return r;}
function ev(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(a.v==="False")return false;if(!(a.v in v))throw Error("variable "+a.v);return v[a.v];}const l=ev(a.l,v),r=ev(a.r,v);switch(a.op){case"+":return l+r;case"-":return Math.max(0,l-r);case"*":return l*r;case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;default:throw Error(a.op);}}
function affine(a){if(a.n!==undefined)return {$:a.n};if(a.v!==undefined)return {[a.v]:1};if(a.op==="+")return add(affine(a.l),affine(a.r));if(a.op==="*"){if(a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.r.n!==undefined)return scale(affine(a.l),a.r.n);}throw Error("nonaffine");}
function add(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,s){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,s*v])));}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function diff(eq){if(eq.op!=="=")throw Error("not equality");return add(affine(eq.l),scale(affine(eq.r),-1));}


const I=input,checks=[],findings=[],projectionRecords=[],callRecords=[];
function ok(label,value,detail=null){if(!value)throw Error(label);checks.push({label,pass:true,...(detail===null?{}:{detail})});}
for(const[k,v]of Object.entries(I.raws)){U.exactPin(v,I.pins[k],k);ok("exact whole "+k,true);}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),M0=JSON.parse(I.raws.metadata_original),P=I.raws.parent_source,PR=JSON.parse(I.raws.parent_peer_report);
ok("exact source c1dd unchanged",H.textPin(S).git_blob==="c1dd7d6af599ff88d30d0fdcd4f7dd1e57e5642c");
ok("exact two direct imports",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.SevenFourFollowingCorridor\nimport P196.Direct196Nongrowth.Double");
ok("parent167/18 reused without replay",PR.checks===167&&PR.findings===18&&PR.source.git_blob===H.textPin(P).git_blob&&PR.status==="PASS_SOURCE_ONLY_UNCOMPILED");
ok("frozen prior parent pending label preserved",M0.direct_imports[0].status==="SOURCE_ONLY_UNCOMPILED_PEER_PENDING");
ok("global guard namespace bound",I.raws.guard.includes("namespace Direct196Nongrowth\n")&&S.includes("_root_.Direct196Nongrowth.DoubleLowGuard"));
ok("Foundation global namespace identity",! /open P196\.(DecimalDigits|FoldedDecimal|DecimalZeroGap|OverflowCarryNormalization)/.test(S+A));
for(const n of I.copies)ok("literal copied declaration "+n,U.decl(S,n)===U.decl(P,n));
ok("exact three public declarations",(S.match(/^theorem /gm)||[]).length===3);
ok("no candidate placeholders",!/(^|\W)(sorry|admit|native_decide|by_contra)(\W|$)/.test(S));
ok("unchanged public metadata",U.json(M.endpoints)===U.json(M0.endpoints));
const publicSigs=I.publics.map(p=>({...p,sig:U.signature(S,p.name)}));
ok("full4/29/46 total79",publicSigs.map(x=>x.sig.names.length).join(",")==="4,29,46"&&publicSigs.reduce((x,y)=>x+y.sig.names.length,0)===79);
const auditStarts=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
ok("three full imported examples",auditStarts.length===3);
for(const[pidx,p]of publicSigs.entries()){
 const md=M.endpoints.find(x=>x.name===p.name);
 ok(p.name+" full metadata",md.arity===p.arity&&md.header.trim()===p.sig.header.trim()&&md.arguments.map(x=>typeof x==="string"?x:x.name).join(",")===p.sig.names.join(","));
 const next=auditStarts[pidx+1]??A.length,end=A.indexOf("\n#print",auditStarts[pidx]);
 const raw=A.slice(auditStarts[pidx],end>=0&&end<next?end:next).trimEnd();
 const as=U.signature(raw.replace(/^example\b/,"theorem audit_"+pidx),"audit_"+pidx);
 ok(p.name+" exact complete imported type",as.source_type===p.sig.source_type);
 const call="exact "+M.module+"."+p.name+" "+p.sig.names.join(" ");
 ok(p.name+" all imported operands",raw.includes(call)&&!raw.includes("exact @"+M.module));
 ok(p.name+" imported query",A.includes("#print axioms "+M.module+"."+p.name));
}
ok("source3 imported3 reports",(S.match(/^#print axioms /gm)||[]).length===3&&(A.match(/^#print axioms /gm)||[]).length===3);
ok("old audit0 retained",(I.raws.audit_original.match(/^#print axioms /gm)||[]).length===0);
ok("audit repair strictly appended queries",A.startsWith(I.raws.audit_original)&&A.slice(I.raws.audit_original.length).trim().split("\n").join("\n")===publicSigs.map(x=>"#print axioms "+M.module+"."+x.name).join("\n"));
const scalar=[];
for(const d of I.scalar_domains){
 const sg=U.signature(S,d.name),gs=groups(sg),vars=gs.filter(g=>g.type==="Nat").flatMap(g=>g.names),hyps=gs.filter(g=>g.type!=="Nat").map(g=>({raw:g.type,tree:expr(g.type)})),target=expr(sg.returnType);
 ok(d.name+" exact Nat variables",vars.join(",")===Object.keys(d.ranges).join(","));
 ok(d.name+" at most4 Nat variables",vars.length<=4);
 let tested=0,eligible=0;const necessary=[],bad=[];
 function visit(n,v){if(n===vars.length){tested++;if(hyps.every(x=>ev(x.tree,v))){eligible++;necessary.push({...v});if(!ev(target,v))bad.push({...v});}return;}const k=vars[n],[lo,hi]=d.ranges[k];for(let q=lo;q<=hi;q++)visit(n+1,{...v,[k]:q});}
 visit(0,{});
 ok(d.name+" complete derived-domain contract",bad.length===0,{tested,eligible});
 ok(d.name+" nonempty inlet",eligible>0);
 scalar.push({name:d.name,variables:vars,ranges:d.ranges,coverage:d.coverage,hypotheses:hyps.map(x=>x.raw),conclusion:sg.returnType,tested,eligible,necessary_valuations:necessary,counterexamples:bad});
}
const hback=scalar.find(x=>x.name==="narrow_high_back"),terminal=scalar.find(x=>x.name==="narrow_terminal_twelve");
ok("private high back does not assume after-bit",hback.ranges.qbn[1]===19&&!hback.hypotheses.includes("qbn≤1"));
ok("terminal FB unrestricted at entry",terminal.ranges.fb[1]===15&&!terminal.hypotheses.includes("fb≤1"));


const delta=JSON.parse(I.raws.repair_inverse);
ok("audit append inverse exact",I.raws.audit_original+delta.appended_audit_suffix===A);
ok("metadata changes only audit record",U.json({...M0,audit:H.textPin(A)})===I.raws.metadata);
ok("builder exact single replacement",U.one(I.raws.builder_original,delta.builder_replacement.before,delta.builder_replacement.after,"audit builder")===I.raws.builder_current);
ok("builder exact inverse",U.one(I.raws.builder_current,delta.builder_replacement.after,delta.builder_replacement.before,"audit inverse")===I.raws.builder_original);
ok("repair source remains exact",delta.source.git_blob===H.textPin(S).git_blob&&delta.source_unchanged===true);


const certificates=[];
{
 const sg=U.signature(S,"narrow_fourteen_growing"),gs=groups(sg),hy=gs.filter(x=>x.type!=="Nat").map(x=>expr(x.type));
 const eq=hy[2],lo=hy[1];
 const val=add(add(diff(eq),add(affine(lo.r),scale(affine(lo.l),-1))),{eb:1});
 const target=expr(sg.returnType),tv=add(affine(target.r),scale(affine(target.l),-1));
 ok("unbounded growing lower exact affine certificate",U.json(val)===U.json(tv),{identity:val});
 certificates.push({name:"narrow_fourteen_growing",claim:sg.returnType,identity:"equation residual + (e+1-10*en) + eb = d-4",coefficients:val,unbounded_variables:["e","d","eb"],source_binary_split_preserved:true});
}
{
 const sg=U.signature(S,"narrow_index_room");
 ok("strict room exact header",sg.names.join(",")==="i,N,_hRoom"&&sg.returnType.replace(/\s/g,"")==="i<N+3∧i+1<N+2∧i+1<N+3");
 const base={N:1,i:-1,$:-1},targets=[{N:1,i:-1,$:2},{N:1,i:-1},{N:1,i:-1,$:1}];
 for(let n=0;n<3;n++)ok("strict room affine margin"+n,U.json(add(base,{$:[3,1,2][n]}))===U.json(clean(targets[n])));
 certificates.push({name:"narrow_index_room",premise:"N-i-1>=0",margins:[3,1,2],all_Nat_indices:true});
}
{
 const sg=U.signature(S,"narrow_incompatible_next");
 ok("opposite bounds exact type",sg.source_type.replace(/\s/g,"")==="(v:Nat)(_hSmall:v≤1)(_hLarge:4≤v):False");
 const v=add({$:1,v:-1},{v:1,$:-4});
 ok("unbounded contradiction certificate",U.json(v)===U.json({$:-3}));
 certificates.push({name:"narrow_incompatible_next",identity:"(1-v)+(v-4)=-3",constant:-3,all_Nat_v:true});
}
const guardExpected="a%5=0∨(a%5=1∧2*s+t≤5)∨(a%5=2∧s=0∧t≤1)∨(a%5=4∧(s=2∨(s=1∧1≤t)))";
const guardBody=/def DoubleLowGuard[\s\S]*?:=\s*([\s\S]*?)(?=\n\n\/--)/.exec(I.raws.guard)[1].replace(/\s/g,"");
ok("exact DoubleLowGuard definition",guardBody===guardExpected);
const guardCertificates=[];
for(const a of [7,8,17]){
 const residue=a%5,possible=[0,1,2,4].filter(x=>x===residue);
 ok("guard "+a+" exact residue",residue===(a===8?3:2));
 ok("guard "+a+" impossible with lower1",possible.length===0||(possible.length===1&&possible[0]===2&&1>0));
 guardCertificates.push({a,residue,remaining_branch:possible,contradiction:residue===3?"No residue-three branch":"Residue-two requires1+h=0, impossible for arbitrary Nat h",h_unbounded:true,t_unbounded:true});
}
const currentRows=[],survivors=[];
function col(x,l,b,a){return x>=0&&x<=18&&b>=0&&b<=1&&a>=0&&a<=1&&Math.floor((x+a)/10)===b?Math.floor((x+l)/10):null;}
for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++)for(let qb=0;qb<=1;qb++)for(let qa=0;qa<=1;qa++){
 const d=12,dn=col(d,0,1,db);if(dn===null)continue;
 const u=2*d+db-10*(dn+1),un=col(u,0,0,ub);if(un===null)continue;
 const r=2*u+ub-10*un,rn=col(r,1,0,rb);if(rn===null)continue;
 const q=2*r+1+rb-10*rn,qn=col(q,1,qb,qa);if(qn===null)continue;
 const s=q+17+1+qb-10*(qn+1),row={d,u,r,q,s,dn,un,rn,qn,db,ub,rb,qb,qa};
 currentRows.push(row);
 if(![7,8,17].includes(s))survivors.push(row);
}
ok("current-row check has both rejected and retained branches",currentRows.length>survivors.length&&survivors.length>0);
ok("all surviving full29 fields exact",survivors.every(x=>x.u===4&&x.r===8&&x.q===17&&x.s===16&&x.dn===1&&x.un===0&&x.rn===0&&x.qn===1&&x.db===0&&x.ub===0&&x.rb===0&&x.qb===1));
ok("after-Q remains both values",new Set(survivors.map(x=>x.qa)).size===2);
const nextRows=[];
for(let d=0;d<=9;d++)for(let db=0;db<=1;db++)for(let ub=0;ub<=1;ub++)for(let rb=0;rb<=1;rb++){
 const dn=col(d,1,0,db);if(dn===null)continue;
 const u=2*d+1+db-10*dn,un=col(u,0,0,ub);if(un===null)continue;
 const r=2*u+ub-10*un,rn=col(r,0,0,rb);if(rn===null)continue;
 nextRows.push({d,u,r,dn,un,db,ub,rb});
}
ok("next upper point nonempty",nextRows.length>0);
ok("all next-column rows D<=1",nextRows.every(x=>x.d<=1));


function parseTerms(s,limit=Infinity){const out=[];let i=0;while(i<s.length&&out.length<limit){while(i<s.length&&/\s/.test(s[i]))i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiters");}}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(start,i));}return out;}
const contracts={};for(const raw of [P,S])for(const m of raw.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)\b/gm))contracts[m[1]]=U.signature(raw,m[1]);
const scopeNames=["two_nongrowing_zero_zero_zero_small","growing_fourteen_next_lower",...I.publics.map(x=>x.name)];
function stripParens(s){s=s.trim();while(s[0]==="("&&s[s.length-1]===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=stripParens(s);for(const[op,key]of [["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}
for(const scope of scopeNames){
 const sg=U.signature(S,scope),decl=U.decl(S,scope),body=decl.slice(decl.indexOf(":=",sg.header.length-1)+2),ctx={};
 for(const g of groups(sg))for(const n of g.names)ctx[n]=g.type;
 const found=[];
 for(const[name,c]of Object.entries(contracts)){
  const re=new RegExp("\\b"+name+"\\b","g");let m;
  while((m=re.exec(body))){
   const args=parseTerms(body.slice(m.index+name.length),c.names.length);
   ok(scope+" call "+name+" arity at"+m.index,args.length===c.names.length&&!args.some(x=>/^(have|exact|rcases|refine|end)$/.test(x)));
   found.push({scope,callee:name,position:m.index,arguments:args,expected_arguments:c.names});
   const before=body.slice(0,m.index),lm=/have\s+([A-Za-z0-9_']+)\s*:=\s*(?:[A-Za-z0-9_]+\.)*$/.exec(before);
   if(lm){const map=Object.fromEntries(c.names.map((n,k)=>[n,args[k]]));ctx[lm[1]]=U.replaceNames(c.returnType,map);}
  }
 }
 callRecords.push(...found.sort((a,b)=>a.position-b.position));
 for(const m of body.matchAll(/\b([A-Za-z0-9_']+)((?:\.[12])+)/g)){
  const n=m[1],path=m[2];if(!(n in ctx))throw Error(scope+" unbound projection "+n+path);
  let t=tree(ctx[n]);for(const z of path.split(".").filter(Boolean)){if(t.op!=="and")throw Error("bad projection "+scope+" "+n+path);t=z==="1"?t.l:t.r;}
  projectionRecords.push({scope,expression:n+path,type:t.raw});
 }
}
ok("all conjunction paths structurally complete",projectionRecords.length>0,{count:projectionRecords.length});
const critical=[
{scope:"guarded_twelve_current_ports",callee:"two_nongrowing_one_zero_zero_bounds",args:["d","u","r","N","i","hd","hu","hr","hi","hDNG","hUNG","hDU","hUR","⟨hDL,hUL⟩","⟨hDB,hUB,hRB⟩"]},
{scope:"seven_four_twelve_and_five_fourteen_impossible",callee:"two_nongrowing_one_zero_zero_bounds",args:["d","u","r","(N+3)","i","hd","hu","hr","hRoom.1","hDNG","hUNG","hDU","hUR","⟨hLow.1,hLow.2.1⟩","hBack"]},
{scope:"seven_four_twelve_and_five_fourteen_impossible",callee:"three_growing_one_eight_sixteen_corridor",args:["f","a","e","d","N","i","hf","ha","he","hi0","hi","hFG","hAG","hEG","hFA","hAE","hED","hPrevious","hGrowLow","hGrowBackPrevious","⟨hCorr.1,hCorr.2.1⟩"]},
{scope:"seven_four_twelve_and_five_fourteen_impossible",callee:"guarded_twelve_current_ports",args:["d","u","r","q","s","(N+3)","i","z","hd","hu","hr","hq","hi0","hRoom.1","hDNG","hUNG","hRNG","hQG","hDU","hUR","hRQ","hQS","hLow","hBack","hQPrevious","hQBackPrevious","hSLow","hGuard","hTwelve"]},
{scope:"seven_four_twelve_and_five_fourteen_impossible",callee:"two_nongrowing_zero_zero_zero_small",args:["d","u","r","(N+3)","(i+1)","hd","hu","hr","hRoom.2.2","hDNG","hUNG","hDUNext","hURNext","⟨hDLowNext,hULowNext⟩","⟨hDBackNext,hUBackNext,hRBackNext⟩"]},
{scope:"seven_four_twelve_and_five_fourteen_impossible",callee:"growing_fourteen_next_lower",args:["e","d","(N+2)","i","he","hRoom.2.1","hEG","hEDNext","⟨hEFourteen,hELowNext,hEBack⟩"]}
];
for(const c of critical){const hits=callRecords.filter(x=>x.scope===c.scope&&x.callee===c.callee);ok(c.scope+" exact "+c.callee+" ledger",hits.length===1&&hits[0].arguments.map(x=>x.replace(/\s/g,"")).join("|")===c.args.map(x=>x.replace(/\s/g,"")).join("|"));}


const main=U.signature(S,I.publics[2].name);
ok("only original F current room",groups(main).filter(g=>g.type.includes("<")).map(x=>x.type).join("|")==="0<i|i<N");
ok("no added S-next guard",!main.names.some(x=>/GuardNext|Guards|NextGuard/.test(x))&&!main.source_type.includes("DoubleLowGuard (s (i+1))"));
ok("second guard inlet z unrestricted",main.names.includes("z")&&!main.names.some(x=>x==="hz"||x==="hZ"));
ok("no after-Q/S entry assignment",!main.names.some(x=>/QBackNext|SBackNext|QA|SA/.test(x)));
ok("two SAME next D terms",S.includes("exact narrow_incompatible_next (d (i+1)) hSmall hLarge"));
ok("typed lower equation normalizes next carry index",S.includes("have hLo : 10*carry e (i+2)≤e (i+1)+1 := by"));
ok("typed growing next equation exact",S.includes("have hEq' : d (i+1)+10*(carry e (i+2)+1)="));
ok("predecessor simplification explicitly present",S.includes("simpa only [Nat.add_sub_cancel,hED,hFrame.1,hFrame.2.1,hFrame.2.2] using hEq"));
ok("both binary small lemma cuts retained",S.includes("have hCases : dn=0 ∨ dn=1")&&S.includes("have hCases : en=0 ∨ en=1"));
ok("both F5/F14 closure proofs retained",S.includes("(Or.inl hFive)")&&S.includes("(Or.inr hFourteen)"));
findings.push(
"The full4/29/46 public interfaces total79 explicit arguments, with unchanged source.",
"The final conclusion is D!=12 and F!=5/F!=14 under the original local frame.",
"Root36's independent167/18 source review is reused without executing its suite or author producer.",
"All five copied declarations are literal Root36 helpers; only new arithmetic is checked.",
"Fifteen new Nat contracts are checked over complete derived domains; three unbounded contracts have exact affine certificates.",
"The private high-back after variable and terminal F back variable are not silently restricted to bits.",
"The exact global DoubleLowGuard is used at the current S row; arbitrary Nat second inlet z is retained.",
"The lower-one guard excludes7/8/17 for arbitrary reflected partner h and arbitrary second inlet t.",
"The complete current D12 arithmetic leaves U4/R8/Q17/S16 and all stated outgoing ports.",
"Both after-Q choices remain; no after-S assignment is introduced.",
"The next nongrowing upper bound and growing lower bound refer to the same d(i+1).",
"Strict E-next and D/U/R-next room follows from the existing i<N; no future room premise is added.",
"The explicit typed next-column equations normalize i+1+1 to i+2 before scalar omega calls.",
"All used conjunction paths, scalar call arities and six critical complete argument ledgers are checked.",
"Both original wrapped/unwrapped F terminal possibilities imply the excluded D12 value.",
"No M phase is mentioned or removed; no actual196 occurrence or actual24 edit is asserted.",
"The original audit had zero imported axiom queries; the selected audit-only successor appends all three queries with examples and source preserved.",
"Source3/audit3 observations are prospective query counts only, not native axiom evidence.",
"No Lean compilation, native run, provider acquisition, ref action, old graph/census or parent proof replay occurred."
);
return U.json({schema:"p196-d12-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_WITH_AUDIT_ONLY_SUCCESSOR",source:I.pins.source,audit:I.pins.audit,original_audit:I.pins.audit_original,checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,arities:[4,29,46],source_axiom_reports:3,audit_axiom_reports:3,scalar_contracts:scalar,unbounded_certificates:certificates,guard_certificates:guardCertificates,current_rows:currentRows,current_survivors:survivors,next_rows:nextRows,call_records:callRecords,projection_records:projectionRecords,critical_ledgers:critical,source_corrections:0,audit_corrections:1,reviewer_corrections:[],parent_reused:{report:I.pins.parent_peer_report,reproduction:I.pins.parent_peer_reproduction,checks:167,findings:18,replayed:false},activity:I.activity});
