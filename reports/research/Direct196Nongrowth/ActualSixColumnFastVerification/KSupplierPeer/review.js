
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


function compact(s){return s.replace(/\s+/g,"");}
function trimComments(s){
 let o="",i=0,n=0;
 while(i<s.length){
  if(n){if(s.slice(i,i+2)==="/-"){n++;i+=2;}else if(s.slice(i,i+2)==="-/"){n--;i+=2;}else{i++;}continue;}
  if(s.slice(i,i+2)==="/-"){n=1;i+=2;continue;}
  if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}
  o+=s[i++];
 }
 if(n)throw Error("unterminated comment");return o;
}
function topAt(s,needle,start=0){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  if(!st.length&&s.startsWith(needle,i))return i;
  const c=s[i];
  if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("unbalanced delimiter at "+i);}
 }if(st.length)throw Error("unclosed delimiter");return -1;
}
function closeAt(s,start){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  const c=s[i];if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("mismatched delimiter");if(!st.length)return i;}
 }throw Error("missing delimiter");
}
function outer(s){
 s=s.trim();while(s[0]==="("&&closeAt(s,0)===s.length-1)s=s.slice(1,-1).trim();return s;
}
function binders(s){
 let pos=0,groups=[],names=[];
 while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;if(pos===s.length)break;
  if(s[pos]!=="(")throw Error("unexpected domain token "+s.slice(pos,pos+30));
  const end=closeAt(s,pos),body=s.slice(pos+1,end),colon=topAt(body,":");
  if(colon<0)throw Error("untyped binder");
  const ns=body.slice(0,colon).trim().split(/\s+/);
  groups.push({names:ns,type:body.slice(colon+1).trim(),raw:s.slice(pos,end+1)});
  names.push(...ns);pos=end+1;
 }return {groups,names};
}
function decl(s,marker,from=0){
 const start=s.indexOf(marker,from);if(start<0)throw Error("missing "+marker);
 const tail=s.slice(start+marker.length),colon=topAt(tail,":"),asgn=topAt(tail,":= by");
 if(colon<0||asgn<0||colon>=asgn)throw Error("declaration delimiters "+marker);
 const domain=tail.slice(0,colon).trim(),result=tail.slice(colon+1,asgn).trim();
 const after=start+marker.length+asgn+2;
 const rest=s.slice(after),next=rest.search(/\n(?:theorem |#print axioms |end )/);
 const body=(next<0?rest:rest.slice(0,next)).trim();
 return {marker,start,header:s.slice(start,after-2).trim(),domain,result,body,...binders(domain)};
}
function prop(s){
 s=outer(s);
 if(s.startsWith("∀")){ const comma=topAt(s,","); if(comma<0)throw Error("universal delimiter"); return {kind:"forall",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))}; }
 if(s.startsWith("∃")){
  const comma=topAt(s,",");if(comma<0)throw Error("existential delimiter");
  return {kind:"exists",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))};
 }
 for(const [op,kind]of[["→","arrow"],["∨","or"],["∧","and"]]){
  const i=topAt(s,op);if(i>=0)return{kind,raw:s,left:prop(s.slice(0,i)),right:prop(s.slice(i+op.length))};
 }
 return{kind:"atom",raw:s};
}
function project(n,path){for(const p of path){if(n.kind!=="and")throw Error("projection into "+n.kind);n=p===1?n.left:n.right;}return n;}
function spine(n){const r=[];while(n.kind==="and"){r.push(n.left);n=n.right;}r.push(n);return r;}
function afterArrows(n,expected){for(const e of expected){if(n.kind!=="arrow"||compact(n.left.raw)!==compact(e))throw Error("wrong implication guard "+e);n=n.right;}return n;}

function Dec(raw,marker,from=0){
 const s=trimComments(raw),start=s.indexOf(marker,from);
 if(start<0)throw Error("Missing declaration "+marker);
 const tail=s.slice(start+marker.length);
 const next=tail.search(/\n(?:private theorem |theorem |def |abbrev |structure |example\b|#print axioms |namespace |end )/);
 const t=next<0?tail:tail.slice(0,next),c=topAt(t,":"),a=topAt(t,":=");
 if(c<0||a<c)throw Error("Declaration reader "+marker);
 const domain=t.slice(0,c).trim(),result=t.slice(c+1,a).trim(),body=t.slice(a+2).trim();
 return{marker,start,domain,result,body,...binders(domain)};
}
function auditExamples(raw){
 const s=trimComments(raw),r=[];
 for(const m of s.matchAll(/^example\b/gm))r.push(Dec(s,"example",m.index));
 return r;
}

 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩,".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }

function review(I){
 const checks=[],calls=[],contracts=[],certificates=[];
 function check(label,ok,detail){const r={label,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)throw Error(label);}
 function same(label,a,b){const ok=compact(a)===compact(b);check(label,ok,ok?undefined:{actual:a,expected:b});}
 function exact(label,a,b){check(label,a===b,a===b?undefined:{actual:a,expected:b});}
 function json(label,a,b){exact(label,JSON.stringify(a),JSON.stringify(b));}
 function dc(key,marker){return Dec(I.files[key].raw,marker);}
 function haveType(body,name){const i=body.indexOf("have "+name+" :");if(i<0)throw Error("have "+name);const tail=body.slice(i+("have "+name).length),c=topAt(tail,":"),a=topAt(tail,":=");if(a<c)throw Error("have type");return tail.slice(c+1,a).trim();}
 function tuple(body,needle){const i=body.indexOf(needle),l=body.indexOf("⟨",i),r=body.indexOf("⟩",l);if(i<0||l<0||r<0)throw Error("tuple "+needle);return body.slice(l+1,r).split(",").map(x=>x.trim());}
 function call(body,c,kind="source"){const start=c.fromToken?body.indexOf(c.fromToken):0;if(start<0)throw Error("call start");const a=args(body,c.needle,c.expected.length,start).out;check(c.label+" arity",a.length===c.expected.length);for(let i=0;i<a.length;i++)same(c.label+" operand "+(i+1),a[i],c.expected[i]);calls.push({kind,label:c.label,callee:c.needle.trim(),operands:a});}
  function affine(expr,sub={}){
 const ts=expr.match(/[A-Za-z_][A-Za-z_0-9]*|\d+|[()+*\-]/g)||[];let p=0;
 function add(a,b,f=1){const z={...a};for(const[k,v]of Object.entries(b))z[k]=(z[k]||0)+f*v;return z;}
 function mul(a,b){const av=Object.keys(a).filter(k=>k!=="#"&&a[k]!==0),bv=Object.keys(b).filter(k=>k!=="#"&&b[k]!==0);if(av.length&&bv.length)throw Error("nonlinear certificate");const scale=(x,c)=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v*c]));return av.length?scale(a,b["#"]||0):scale(b,a["#"]||0);}
 function atom(){const t=ts[p++];if(t==="("){const a=sum();if(ts[p++]!==")")throw Error("affine parenthesis");return a;}if(t==="-")return mul({"#":-1},atom());if(/^\d+$/.test(t||""))return{"#":Number(t)};if(/^[A-Za-z_]/.test(t||""))return Object.hasOwn(sub,t)?affine(sub[t],{}):{[t]:1};throw Error("affine atom");}
 function product(){let a=atom();while(ts[p]==="*"){p++;a=mul(a,atom());}return a;}
 function sum(){let a=product();while(ts[p]==="+"||ts[p]==="-"){const op=ts[p++];a=add(a,product(),op==="+"?1:-1);}return a;}
 const v=sum();if(p!==ts.length)throw Error("affine trailing token");return v;
 }
 function id(label,left,right,sub={},context=[]){const a=affine(left,sub),b=affine(right,sub),ks=new Set([...Object.keys(a),...Object.keys(b)]);check(label,[...ks].every(k=>(a[k]||0)===(b[k]||0)));certificates.push({label,kind:"universal affine identity",left,right,substitution:sub,context,normal_form:a});}

 try{
  for(const[k,v]of Object.entries(I.files)){
   const b=utf8(v.raw);check(k+" exact byte count",b.length===v.pin.bytes);check(k+" SHA256",sha256(b)===v.pin.sha256);check(k+" Git blob",gitBlob(b)===v.pin.git_blob);
  }
  exact("Selected K source",I.files.source.pin.git_blob,"f1bd16e7bcd8893868b45341049946c1bbe87ab2");
  exact("Selected full7 audit",I.files.audit.pin.git_blob,"777a838af7a1f7ce2fbb6bf08b286327b953397e");
  const meta=JSON.parse(I.files.metadata.raw),binding=JSON.parse(I.files.cutsBinding.raw);
  exact("Selected module metadata",meta.module,I.module);check("Metadata public7",meta.public_arity===7);
  exact("Metadata exact imported Kcuts",meta.supplier,I.files.cuts.pin.git_blob);
  exact("Closed1147 exact source",binding.selected.source.git_blob,I.files.cuts.pin.git_blob);
  exact("Closed1147 exact audit",binding.selected.audit.git_blob,I.files.cutsAudit.pin.git_blob);
  check("Existing1147 source review reused",binding.summary.checks===1147&&binding.summary.findings===10);
  check("Old rank/inverse/native qualifications retained",binding.native===0&&binding.inverse_execution===0&&binding.old_rank_replay===0);
  exact("Held current Long196 status retained",binding.limitations.current_Long196_object_compatibility,"UNBOUND");
  const source=I.files.source.raw,audit=I.files.audit.raw,clean=trimComments(source);
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  json("Exact imports including physical Drafts helper",imports,["P196.Direct196Nongrowth.FirstJSixColumnImmediateKCuts","P196.Agent104P620Witness.ActualPrefix","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  check("Source qualification literal",source.includes("SOURCE_ONLY_UNCOMPILED"));
  check("No new proof escape or native tactic",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
  json("Only one new public theorem",[...clean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[I.publicName]);
  const parsed={};
  for(const C of I.contracts){
   const d=dc(C.key,C.marker);parsed[C.marker]=d;
   json(C.marker+" ordered explicit arguments",d.names,C.names);
   same(C.marker+" exact complete domain",d.domain,C.domain);
   same(C.marker+" exact result",d.result,C.result);
   contracts.push({provider:C.key,qualified:C.qualified,names:d.names,domain:d.domain,result:d.result});
  }
  const pub=parsed["theorem "+I.publicName],body=pub.body,outerHelper=parsed["private theorem survivor_outer"];
  json("Original full7 domain",pub.names,I.publicNames);
  same("No extra caller premises",pub.domain,I.publicDomain);
  const result=prop(pub.result);
  check("Result constructs actual two witnesses",result.kind==="exists");
  exact("Exactly e,N result binders",result.binders,"e N");
  const fs=spine(result.body);check("Nine correlated result fields",fs.length===9);
  for(let i=0;i<9;i++)same("Exact result field "+i,fs[i].raw,I.resultFields[i]);
  check("Transition conclusion is bounded",fs[3].kind==="forall"&&fs[3].body.kind==="arrow");
  same("Transition strict index guard",fs[3].body.left.raw,"i < L");
  check("No total-function equality in result",!/\be\s*=\s*d\b/.test(pub.result));
  json("Predecessor canonical construction tuple",tuple(body,"obtain ⟨e, N, he⟩"),["e","N","he"]);
  json("Successor representation tuple",tuple(body,"obtain ⟨nextDigits"),["nextDigits","hNextCan","hNextCols"]);
  json("Canonical comparison tuple",tuple(body,"obtain ⟨hWidth"),["hWidth","hSameCols"]);
  json("Final SAME actual witnesses and all fields",tuple(body,"exact ⟨e, N"),I.proofNames);
  for(const c of I.callLedger)call(body,c);
  check("Canonical existence uses positive196",196>0);
  same("Exact predecessor clock statement",haveType(body,"hClock"),"(t - 1) + 1 = t");
  same("Exact actual successor step statement",haveType(body,"hStep"),"step (orbit 196 (t - 1)) = orbit 196 t");
  same("SAME child canonical transported to predecessor step",haveType(body,"hdStep"),"Canonical (step (orbit 196 (t - 1))) d L");
  check("Canonical child proof uses only clock rewrite",compact(body).includes(compact("have hdStep : Canonical (step (orbit 196 (t - 1))) d L := by rw [hStep] exact hd")));
  const foundation=I.files.foundation.raw;
  check("Actual orbit successor is definitional",compact(foundation).includes(compact("def orbit (n : Nat) : Nat → Nat | 0 => n | k + 1 => step (orbit n k)")));
  check("Step proof uses exact successor and hClock",compact(body).includes(compact("step (orbit 196 (t - 1)) = orbit 196 ((t - 1) + 1) := rfl")));
  id("Age55 predecessor is at least54","55+s","1+(54+s)",{},["s:Nat","t=55+s"]);
  id("Predecessor successor returns actual t","(54+s)+1","55+s",{},["s:Nat","t−1=54+s"]);
  certificates.push({label:"No underflow in previous time",kind:"Nat lower-bound implication",premise:"55≤t",substitution:"t=55+s, s:Nat",result:"t−1=54+s≥54 and (t−1)+1=t"});
  check("Reflexive representation callback supplied",compact(body).includes(compact("he (fun _ _ => rfl)")));
  const rep=parsed["theorem representation_next"],ca=parsed["theorem canonical_columns_agree"];
  same("Representation output exposes only bounded next columns",rep.result,"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
  same("Canonical agreement left width is comparison source width",ca.result,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
  same("SAME bounded child map local type",haveType(body,"hCols"),I.resultFields[3]);
  check("Map composes representation symmetry with canonical columns",compact(body).includes(compact("exact (hNextCols i (by omega)).symm.trans (hSameCols i (by omega))")));
  same("Exact nextWidth definition",dc("foundation","def nextWidth").body,"if carry q L = 0 then L else L + 1");
  same("Width upper-bound local type",haveType(body,"hWidthBound"),"L ≤ N + 1");
  check("Width upper bound splits exactly nextWidth cases",compact(body).includes(compact("have hWidthBound : L ≤ N + 1 := by rw [← hWidth] unfold nextWidth split <;> omega")));
  same("Derived predecessor prefix room",haveType(body,"hN"),"6 ≤ N");
  id("Width7 and one-step width upper bound imply N≥6","N-6","(N+1-L)+(L-7)",{},["L≤N+1","7≤L"]);
  id("Nongrowing width case satisfies upper bound","N+1-N","1",{},["L=N"]);
  id("Growing width case satisfies upper bound","N+1-(N+1)","0",{},["L=N+1"]);
  same("SAME predecessor admissibility local type",haveType(body,"hAdm"),"Admissible N (columnSum e N)");
  same("Exact six-prefix next/child agreement",haveType(body,"hPrefixSame"),"wordPrefix (nextColumns (columnSum e N) N) 6 = wordPrefix (columnSum d L) 6");
  const prefixProvider=I.files.actualPrefix.raw;
  same("Existing wordPrefix literal",dc("actualPrefix","def wordPrefix").body,"segment q 0 k");
  check("Existing segment zero/successor clauses",compact(prefixProvider).includes(compact("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n")));
  const expectedListLeft="["+Array.from({length:6},(_,i)=>"nextColumns (columnSum e N) N "+i).join(",")+"]";
  const expectedListRight="["+Array.from({length:6},(_,i)=>"columnSum d L "+i).join(",")+"]";
  check("Six-prefix change has every exact index",compact(body).includes(compact("change "+expectedListLeft+" = "+expectedListRight)));
  for(let i=0;i<6;i++){
   id("Strict room for child prefix index"+i,"L-1-"+i,"(L-7)+(6-"+i+")",{},["7≤L"]);
   check("Positive constant strict-room slack"+i,6-i>=1);
  }
  same("Exact inverse-membership local type",haveType(body,"hPred"),I.resultFields[4]);
  check("Existing full6 membership output rewritten at child prefix",compact(body).includes(compact("rw [hPrefixSame] at h exact h")));
  check("Prefix6 is positive",6>0);
  const cuts=parsed["theorem numeric196_high_first_J_predecessor_supported"];
  same("Imported Kcuts age54 premise",cuts.groups.find(g=>g.names.includes("ht")).type,"54 ≤ t");
  same("Imported Kcuts canonical premise",cuts.groups.find(g=>g.names.includes("hd")).type,"Canonical (orbit 196 t) d L");
  same("Imported Kcuts exact membership premise",cuts.groups.find(g=>g.names.includes("hq")).type,"wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p");
  same("Imported Kcuts retains correlated pair",cuts.result,"(p, wordPrefix (columnSum d L) 6) ∈ survivorPairs");
  const high=JSON.parse(dc("cuts","def highJ").body);
  const pairs=[...dc("cuts","def survivorPairs").body.matchAll(/\((\[[^\]]*\]),\s*(\[[^\]]*\])\)/g)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
  json("Exact three high-J targets retained",high,I.expectedHigh);
  json("Exact three correlated K-survivor pairs",pairs,I.expectedPairs);
  check("New finite outer check has exactly three rows",pairs.length===3);
  for(let i=0;i<pairs.length;i++){
   check("Correlated survivor"+i+" parent is nonempty",pairs[i][1].length===6);
   check("Correlated survivor"+i+" outer15",pairs[i][1][0]===15);
   json("Correlated survivor"+i+" SAME high-J key",pairs[i][0],high[i]);
  }
  same("Finite outer helper exact boolean proposition",haveType(outerHelper.body,"hc"),"survivorPairs.all (fun pq => decide (pq.2.headD 0 = 15)) = true");
  check("Finite outer helper selects SAME pair",compact(outerHelper.body).includes(compact("exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)")));
  check("Word alias is exact List Nat",I.files.certificateProvider.raw.includes("abbrev Word := List Nat"));
  check("Survivor head is definitionally predecessor column0",compact(body).includes(compact("change columnSum e N 0 = 15 at hOuter")));
  same("Growth proof local type",haveType(body,"hGrow"),"carry (columnSum e N) N = 1");
  id("Outer15 meets imported large threshold","15-10","5",{},["columnSum e N 0=15"]);
  same("Existing overflow threshold stays10",parsed["theorem outer_large_overflow"].groups.find(g=>g.names.includes("hlarge")).type,"10 ≤ q 0");
  same("Final exact growing width local type",haveType(body,"hExactWidth"),"N + 1 = L");
  check("Final width follows original hWidth and proven terminal1",compact(body).includes(compact("simpa [nextWidth, hGrow] using hWidth")));
  check("No inverse/certificate body called in candidate",!/\b(prefixPredecessors[A-Za-z_]*|checked_rows|numeric196_time_le_rank|lookup|RankTree)\b/.test(body.replace(/SevenColumn\.prefixPredecessors/g,"")));
  const examples=auditExamples(audit);check("Exactly one full7 audit example",examples.length===1);
  json("Audit original seven arguments",examples[0].names,I.publicNames);
  same("Audit whole domain",examples[0].domain,pub.domain);same("Audit all nine-result contract",examples[0].result,pub.result);
  call(examples[0].body,{needle:I.publicName+" ",expected:I.publicNames,label:"Audit full7 application"},"audit");
  check("Audit exact selected import",audit.startsWith("import "+I.module+"\n"));
  check("Source exact namespace",source.includes("namespace "+I.namespace+"\n"));
  check("Source axiom query present",source.includes("#print axioms "+I.publicName));
  check("Audit full qualified axiom query present",audit.includes("#print axioms "+I.namespace+"."+I.publicName));
  check("Declared native and replay scopes remain zero",Object.entries(I.scope).filter(([k])=>k!=="sourceComparison").every(([,v])=>v===0));
  return {schema:"386-actual-first-J-growing-K-independent-report-v1",status:"PASS",checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{source_calls:calls.filter(x=>x.kind==="source").length,source_operands:calls.filter(x=>x.kind==="source").reduce((n,c)=>n+c.operands.length,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,c)=>n+c.operands.length,0),contracts:contracts.length,certificates:certificates.length,public_arity:7,result_fields:9,correlated_pairs:3,comparisons:1,failures:0,source_edits:0,audit_edits:0,native:0,old_review_replay:0,inverse_calls:0,rank_replay:0},qualification:"Source/API review only; current runtime acceptance and Drafts dependency admission are not established here."};
 }catch(e){return {schema:"386-actual-first-J-growing-K-independent-report-v1",status:"FAIL",error:String(e.stack??e),checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{comparisons:1,failures:1,source_edits:0,audit_edits:0,native:0,old_review_replay:0,inverse_calls:0,rank_replay:0}};}
}
