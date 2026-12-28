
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
 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩,".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
function verifyVariable196Rank(I){
 const F=I.files, checks=[],calls=[],contracts=[],certificates=[];
 let operands=0;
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

 function check(label,ok,detail){if(!ok)throw Error(label+(detail?" :: "+detail:""));checks.push({label,pass:true});}
 function bind(label,a,b){check(label,compact(a)===compact(b),compact(a)+" / "+compact(b));}
 function has(label,s,x){check(label,compact(s).includes(compact(x)));}
 function anyBinders(s){
  let i=0,out=[];
  while(i<s.length){
   while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i===s.length)break;
   if(!"({".includes(s[i]))throw Error("provider binder "+s.slice(i,i+50));
   const e=closeAt(s,i),inside=s.slice(i+1,e),c=topAt(inside,":");
   if(c<0)throw Error("provider binder colon");
   const names=inside.slice(0,c).trim().split(/\s+/),type=inside.slice(c+1).trim();
   out.push({kind:s[i]==="("?"explicit":"implicit",names,type});i=e+1;
  }return out;
 }
 function signature(raw,marker,style="assignment"){
  const clean=trimComments(raw),at=clean.indexOf(marker);
  if(at<0)throw Error("provider marker "+marker);
  const tail=clean.slice(at+marker.length),colon=topAt(tail,":");
  const end=style==="equations"?tail.search(/\n\s*\|/):topAt(tail,":=");
  if(colon<0||end<colon)throw Error("provider signature "+marker);
  const domain=tail.slice(0,colon).trim(),result=tail.slice(colon+1,end).trim();
  return{domain,result,groups:anyBinders(domain),tail,at,end};
 }
 function bodyOf(raw,marker){
  const d=signature(raw,marker),rest=d.tail.slice(d.end+2),e=rest.search(/\n(?:theorem |def |end )/);
  return(e<0?rest:rest.slice(0,e)).trim();
 }
 function call(label,body,needle,wanted,start=0){
  const got=args(body,needle,wanted.length,start);
  for(let i=0;i<wanted.length;i++)bind(label+" operand "+(i+1),got.out[i],wanted[i]);
  calls.push({label,needle,arguments:got.out});operands+=wanted.length;return got.after;
 }
 function nonneg(label,e,sub,context){
  const a=affine(e,sub);check(label,Object.values(a).every(x=>x>=0));
  certificates.push({label,kind:"universal nonnegative affine slack",expression:e,substitution:sub,context,normal_form:a});
 }
 try{
  for(const [key,v]of Object.entries({...F,...I.evidence})){
   const b=utf8(v.raw);check(key+" exact bytes",b.length===v.pin.bytes);
   check(key+" exact Git blob",gitBlob(b)===v.pin.git_blob);
   check(key+" exact SHA256",sha256(b)===v.pin.sha256);
   check(key+" complete read custody",v.pin.full_readback===true);
  }
  check("selected source identity",F.source.pin.git_blob==="9699be0fc2061bd78f8d418dd65a4ccd070cac6c");
  check("selected audit identity",F.audit.pin.git_blob==="0e18299384494cb162c0db7148340bbdf486dabf");
  check("current exact Long196",F.long196.pin.git_blob==="e565d0acd510736b09c055917496bc6ab67f5be4");
  check("candidate sole import",JSON.stringify(F.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Sprint.Agent02.Long196"]));
  for(const[a,mod,b]of I.import_paths){
   check(a+" imports "+mod,(F[a].raw.match(/^import .+$/gm)||[]).includes("import "+mod));
   check("reachable provider "+b,typeof F[b].raw==="string");
  }
  for(const spec of I.contracts){
   const s=signature(F[spec.file].raw,spec.marker,spec.style);
   bind(spec.marker+" exact domain",s.domain,spec.domain);
   bind(spec.marker+" exact result",s.result,spec.result);
   contracts.push({provider:F[spec.file].pin.git_blob,marker:spec.marker,domain:s.domain,result:s.result,binders:s.groups});
  }
  bind("complete original longPred definition",bodyOf(F.longRows.raw,"def longPred "),"if p.length = width then prefixPredecessors p else []");
  bind("complete original RowsClosed definition",bodyOf(F.prefixR.raw,"def RowsClosed "),"∀ w r, (∀ x ∈ w, x < 19) → R w = some r → ∀ q ∈ longPred k w, ∃ s, R q = some s ∧ s < r");
  bind("complete original checked rows definition",bodyOf(F.prefixCertificate.raw,"def CheckedRows "),"tree.All (fun p r => checkRow tree pred p r = true)");
  bind("q50 definitional initial column representation",bodyOf(F.long196.raw,"def q50 "),"columnSum d50 24");
  bind("actual column definition",bodyOf(F.foundation.raw,"def columnSum "),"d i + reflected d L i");
  bind("actual reflected definition",bodyOf(F.foundation.raw,"def reflected "),"d (L - 1 - i)");
  bind("prefix direction remains low to high",bodyOf(F.actualPrefix.raw,"def wordPrefix "),"segment q 0 k");
  const pubs=I.publics.map(s=>{
   const d=signature(F.source.raw,s.marker);bind(s.name+" exact public domain",d.domain,s.domain);bind(s.name+" exact public result",d.result,s.result);
   const names=d.groups.flatMap(g=>g.names);check(s.name+" full explicit callers",JSON.stringify(names)===JSON.stringify(s.names)&&d.groups.every(g=>g.kind==="explicit"));
   return{...d,body:bodyOf(F.source.raw,s.marker)};
  });
  const close=pubs[0],main=pubs[1];
  has("closure uses original RowsClosed binders",close.body,"intro w r _ hRank q hPred");
  has("only length guard is stripped",close.body,"unfold longPred at hPred split at hPred · exact hPred · contradiction");
  call("complete predecessor closure",close.body,"@checkedRows_closed",["tree","SevenColumn.prefixPredecessors","hRows","w","q","r","hRank","hPrefix"]);
  has("no strengthened row length assumption",close.domain,"(hRows : CheckedRows tree SevenColumn.prefixPredecessors)");
  has("exact elapsed time identity",main.body,"have hTime : 50 + (t - 50) = t := by omega");
  has("SAME orbit equality",main.body,"have hOrbit : orbit 196 t = orbit N50 (t - 50) := by");
  call("actual clock congruence",main.body,"congrArg",["(orbit 196)","hTime.symm"]);
  call("imported orbit addition",main.body,"LychrelCertificates.orbit_add",["196","50","(t - 50)"]);
  has("only imported orbit50 equality reused",main.body,"_ = orbit N50 (t - 50) := by rw [orbit196_50]");
  call("initial canonical representation",main.body,"iterPairs_representation",["N50","d50","q50","24","(t - 50)","canonical50","(fun _ _ => rfl)"]);
  has("current canonical transferred at exact orbit",main.body,"have hd' : Canonical (orbit N50 (t - 50)) d L := by rw [← hOrbit] exact hd");
  call("SAME current canonical uniqueness",main.body,"@SevenColumnKernel.PalindromeBridge.canonical_unique",["(orbit N50 (t - 50))","d","e","L","(iterPairs q50 24 (t - 50)).1","hd'","he"]);
  has("width equality is substituted internally",main.body,"subst L have hRepD");
  has("bounded SAME column representation",main.body,"have hRepD : ∀ i, i < (iterPairs q50 24 (t - 50)).1 → columnSum d (iterPairs q50 24 (t - 50)).1 i = (iterPairs q50 24 (t - 50)).2 i");
  has("only actual column/reflection definitions unfolded",main.body,"unfold columnSum reflected");
  const first=call("bounded current digit",main.body,"hDigits ",["i","hi"]);
  call("bounded reflected digit",main.body,"hDigits ",["((iterPairs q50 24 (t - 50)).1 - 1 - i)","(by omega)"],first);
  call("bounded representation callback",main.body,"hRep ",["i","hi"]);
  call("width transitivity",main.body,"Nat.le_trans",["hk24","(iterPairs_width_ge q50 24 (t - 50))"]);
  call("unchanged width monotonic API",main.body,"iterPairs_width_ge",["q50","24","(t - 50)"]);
  call("bounded projection congruence",main.body,"projectK_congr",["k","(columnSum d (iterPairs q50 24 (t - 50)).1)","(iterPairs q50 24 (t - 50)).2","(iterPairs q50 24 (t - 50)).1","hRepD"]);
  const pc=call("actual canonical long projection",main.body,"projectK_long",["k","(columnSum d (iterPairs q50 24 (t - 50)).1)","(iterPairs q50 24 (t - 50)).1","hLong"]);
  call("iterated pair long projection",main.body,"projectK_long",["k","(iterPairs q50 24 (t - 50)).2","(iterPairs q50 24 (t - 50)).1","hLong"],pc);
  has("prefix equality rewrites the rank in correct direction",main.body,"have hRankIter : lookup tree (wordPrefix (iterPairs q50 24 (t - 50)).2 k) = some r := by rw [← hProjection] exact hRank");
  call("canonical initial admissibility",main.body,"canonical_admissible",["N50","d50","24","canonical50"]);
  call("imported rank_long exact full application",main.body,"@Sprint.Agent02.rank_long",["k","(by omega)","(lookup tree)","(checked_prefix_rows_closed tree k hRows)","q50","24","hAdmissible","hk24","(t - 50)","r","hRankIter"]);
  call("new closure application",main.body,"checked_prefix_rows_closed",["tree","k","hRows"]);
  const audits=trimComments(F.audit.raw),starts=[...audits.matchAll(/^example\b/gm)].map(x=>x.index);
  check("two fully applied audit examples",starts.length===2);
  let auditOps=0;
  for(let i=0;i<2;i++){
   const end=i+1<2?starts[i+1]:audits.indexOf("#print",starts[i]);
   const seg=audits.slice(starts[i],end),d=signature(seg,"example"),s=I.publics[i];
   bind(s.name+" audit domain",d.domain,s.domain);bind(s.name+" audit result",d.result,s.result);
   const got=args(seg,"@Direct196Nongrowth.Actual196VariableWidthRank."+s.name,s.names.length);
   got.out.forEach((x,j)=>bind(s.name+" audit operand "+(j+1),x,s.names[j]));auditOps+=got.out.length;
   check(s.name+" exact axiom query",audits.includes("#print axioms Direct196Nongrowth.Actual196VariableWidthRank."+s.name));
  }
  check("full3 plus full12 audit coverage",auditOps===15);
  id("untruncated time shift","50+(t-50)","t",{t:"50+s"},["ht:50≤t","s:Nat","t=50+s"]);
  id("elapsed clock is exactly remaining steps","t-50","s",{t:"50+s"},["ht:50≤t","Nat subtraction untruncated"]);
  nonneg("hk1 supplies strictly positive k","k-1",{k:"1+a"},["a:Nat","hk1:1≤k"]);
  id("reflected index normal form","W-1-i","b",{W:"i+1+b"},["i<W","b:Nat"]);
  nonneg("reflected index strictly below W","W-1-(W-1-i)",{W:"i+1+b"},["i,b:Nat","W=i+1+b"]);
  id("width transitivity slack","W-k","a+b",{W:"k+a+b"},["k+a=24","24+b=W","a,b:Nat"]);
  nonneg("current prefix room is derived","W-k",{W:"k+a+b"},["k≤24≤W","a,b:Nat"]);
  const author=JSON.parse(I.evidence.authorBinding.raw),complete=JSON.parse(I.evidence.authorComplete.raw);
  check("author selected source unchanged",author.source.git_blob===F.source.pin.git_blob);
  check("author selected audit unchanged",author.audit.git_blob===F.audit.pin.git_blob);
  check("author173 separately bound",author.author.checks===173&&author.author.findings===14&&author.author.comparisons===1&&author.author.failures===0);
  check("author records no current object",author.current_compatibility.Long196_object===null);
  check("complete author preserves source qualification",complete.status==="SOURCE_ONLY_UNCOMPILED_AUTHOR_CHECKED");
  const candidate=trimComments(F.source.raw);
  check("no proof escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(candidate)&&!/^axiom\b/m.test(candidate));
  check("no new rank induction or orbit evaluation",!/\b(induction|decide|native_decide)\b/.test(candidate));
  check("no short-row closure added",!/\bShortClosed\b/.test(candidate));
  return{schema:"p196-variable-width-196-rank-independent-report-v1",status:"PASS",checks:checks.length,findings:I.manual.length,source:F.source.pin,audit:F.audit.pin,
   stats:{source_calls:calls.length,source_operands:operands,audit_operands:auditOps,contracts:contracts.length,certificates:certificates.length},
   selected_comparisons:1,failed_comparisons:0,source_edits:0,audit_edits:0,native:0,old_reviews:0,rank_induction_replays:0,orbit50_evaluations:0,inverse_computations:0,
   manual:I.manual,qualification:I.qualification,precomparison_history:I.precomparison_history,predispatch_history:I.predispatch_history,rows:checks,calls,contracts,certificates};
 }catch(e){return{schema:"p196-variable-width-196-rank-independent-report-v1",status:"FAIL",error:String(e),checks:checks.length,rows:checks,calls,contracts,certificates,source:F.source.pin,audit:F.audit.pin,native:0,old_reviews:0,rank_induction_replays:0,orbit50_evaluations:0};}
}
return verifyVariable196Rank(INPUT);
