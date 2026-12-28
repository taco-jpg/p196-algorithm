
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
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}
function verify(I) {
 const checks=[],calls=[],certificates=[];
 function check(label,ok,details=null){if(!ok)throw Object.assign(Error(label),{checked:checks.length,checks,details});checks.push({label,pass:true,details});}
 function eq(label,a,b){check(label,compact(a)===compact(b),{actual:a,expected:b});}
 function pin(label,f,sha){const b=utf8(f.raw);check(label+" exact Git object",gitBlob(b)===sha);check(label+" byte count",b.length===f.pin.bytes);check(label+" SHA256",sha256(b)===f.pin.sha256);}
 function D(s,marker){
  const p=s.indexOf(marker);check("declaration exists "+marker,p>=0);
  const t=s.slice(p),n=t.slice(marker.length).search(/\n(?:private theorem |theorem |#print axioms |end )/);
  return decl(n<0?t:t.slice(0,marker.length+n),marker);
 }
 function Def(s,name){
  const marker="def "+name,p=s.indexOf(marker);check("definition exists "+name,p>=0);
  const t=s.slice(p+marker.length),c=topAt(t,":"),a=topAt(t,":=");
  check("definition delimiters "+name,c>=0&&a>c);
  const q=t.slice(a+2),end=q.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);
  return {domain:t.slice(0,c).trim(),type:t.slice(c+1,a).trim(),body:(end<0?q:q.slice(0,end)).trim(),...binders(t.slice(0,c).trim())};
 }
 function header(label,d,expected,result){
  check(label+" arity",d.names.length===expected.length);
  expected.forEach(([name,type],i)=>{
   check(label+" binder "+(i+1)+" name",d.names[i]===name);
   const g=d.groups.find(g=>g.names.includes(name));eq(label+" binder "+name+" type",g.type,type);
  });
  eq(label+" conclusion",d.result,result);
 }
 function typedCall(label,body,name,expected,provider=null,start=0){
  const r=args(body,name,expected.length,start);
  expected.forEach((e,i)=>eq(label+" argument "+(i+1),r.out[i],e));
  if(provider!==null)check(label+" provider arity",provider===expected.length);
  calls.push({label,callee:name,operands:r.out,provider_arity:provider});
  return r.after;
 }
 function has(label,s,t){check(label,compact(s).includes(compact(t)));}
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
 const F=I.files;
 const pins={
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
 growth:"3d12a8478a6b4f5026f2970527ab81266b487b34",
 growthAudit:"cbd63bd3c270d7dad62e1de294c35d0d6a82324e",
 parent:"6e103c939333657f8a683be18ebdeb6a65d87446",
 parentAudit:"c3f07caa9af0fa26fcd366acaf46da788f1981ae",
 secondCore:"261831eebce2f4d27f66e4d11a15fc5b2c260955",
 secondConsumer:"f22fa986bb23e25789cef2b716d83faaabb5cedf",
 evenResidual:"98ddadaabd7b864d2daebe93a5dfa5a6dda29963",
 actual590:"590a4706c6d27c995526c2d2c77638004f2f9786",
 core:"7a27fd1a4b35755f3f0fb93b83fee7423eafbe2e",
 coreAudit:"d11f2a45ef3a95d6470593b031a5673df9e84d26",
 consumer:"41469d87a181df0d9247390c11eb3b7716570c2a",
 consumerAudit:"3bcfd0511c6b86fa90e244bad5fb87cb1b197fdb"
 };
 for(const [k,v]of Object.entries(pins))pin(k,F[k],v);
 for(const k of["core","coreAudit","consumer","consumerAudit"]){
  const s=trimComments(F[k].raw);
  check(k+" no unproved placeholders or new axioms",!/\b(?:sorry|admit|axiom|opaque|unsafe|native_decide)\b/.test(s));
  check(k+" explicit implicit/async settings",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  check(k+" audit query present",s.includes("#print axioms "));
 }
 const core=F.core.raw,consumer=F.consumer.raw;
 check("generic sole import",JSON.stringify([...core.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.CorrectedGrowthImage"]));
 check("consumer exact two imports",JSON.stringify([...consumer.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.NongrowingFourRippleIsolation","P196.Direct196Nongrowth.EvenResidualGrowthImage"]));
 has("core exact namespace",core,"namespace P196.Direct196Nongrowth.NongrowingFourRippleIsolation");
 has("core carry/emission namespaces",core,"open DecimalDigits FoldedDecimal");
 has("consumer exact namespace",consumer,"namespace P196.Direct196Nongrowth.EvenResidualGrowthRippleFour");
 has("consumer actual namespace",consumer,"open Direct196Nongrowth.K3NotNineFifteenIncomingLower");
 const small=D(core,"private theorem small_nongrowing_image");
 const nine=D(core,"private theorem nine_image_forces_four");
 const prefix=D(core,"private theorem nonempty_zero_nine_prefix_phase");
 const generic=D(core,"theorem nongrowing_four_ripple_isolation");
 const actual=D(consumer,"theorem even_residual_growth_ripple_four");
 const parent=D(F.parent.raw,"theorem even_residual_growth_image");
 const auditG=D(F.coreAudit.raw,"example"),auditA=D(F.consumerAudit.raw,"example");
 header("small image",small,[
 ["u","Nat → Nat"],["L","Nat"],["r","Nat"],["hu","Admissible L u"],["hRoom","r < L"],
 ["hUZero","carry u L = 0"],["hLow","carry u r = 1"],["hSmall","u r ≤ 8"]
 ],"nextColumns u L r = 2 * u r + 1 + carry u (L - (r + 1))");
 header("nine phase",nine,[["value","Nat"],["bit","Nat"],["hBit","bit ≤ 1"],["hNine","9 = 2 * value + 1 + bit"]],"value = 4 ∧ bit = 0");
 header("nonempty prefix phase",prefix,[
 ["u","Nat → Nat"],["L","Nat"],["r","Nat"],["i","Nat"],["hu","Admissible L u"],["hRoom","r < L"],
 ["hUZero","carry u L = 0"],["hLow","carry u r = 1"],["hSmall","u r ≤ 8"],
 ["hPositive","1 ≤ i"],["hPrefix","ZeroNinePrefix (nextColumns u L) r i"]
 ],"u r = 4 ∧ carry u (L - (r + 1)) = 0");
 header("generic full11",generic,[
 ["u","Nat → Nat"],["w","Nat → Nat"],["L","Nat"],["r","Nat"],["K","Nat"],["hu","Admissible L u"],["hRoom","r < L"],
 ["hUZero","carry u L = 0"],["hLow","carry u r = 1"],["hSmall","u r ≤ 8"],
 ["hImage","GrowthImageTransport (nextColumns u L) w L r K"]
 ],"FourRippleIsolation u w L r K");
 header("consumer full9",actual,[
 ["a","Nat → Nat"],["u","Nat → Nat"],["N","Nat"],["j","Nat"],["r","Nat"],
 ["hu","Admissible (N + 1) u"],["hUZero","carry u (N + 1) = 0"],
 ["hEven","EvenResidual a u N j r"],["hCrop","CroppedNongrowingOutput a u N r"]
 ],actual.result);
 eq("consumer whole domain identical to parent",actual.domain,parent.domain);
 const at=prop(actual.result);
 check("consumer intended outer conjunction",at.kind==="and");
 eq("entire parent is left conjunct",outer(at.left.raw),outer(parent.result));
 eq("new right conclusion exact with conditional growth",at.right.raw,
 "let M := N - 2 * r\nlet v := nextColumns (Crop a r) M\nlet w := nextColumns v (M + 1)\ncarry w (M + 1) = 1 → FourRippleIsolation u w (N + 1) r (M + 1)");
 eq("full11 audit domain exact",auditG.domain,generic.domain);
 eq("full11 audit conclusion exact",auditG.result,generic.result);
 eq("full9 audit domain exact",auditA.domain,actual.domain);
 eq("full9 audit conclusion exact",auditA.result,actual.result);
 has("whole parent proof projection",actual.body,"refine ⟨hParent, ?_⟩");
 const zero=Def(F.growth.raw,"ZeroNinePrefix"),split=Def(F.growth.raw,"CarrySplit"),image=Def(F.growth.raw,"GrowthImageTransport");
 eq("reused zero-prefix complete definition",zero.body,"carry x r = 0 ∧ ∀ k, k < i → x (r + k) = 9");
 eq("reused mismatch preserves both carry values and prefix",split.body,
 "(carry w i = carry x (r + i) ∧ ¬ ZeroNinePrefix x r i) ∨ (carry w i = 1 ∧ carry x (r + i) = 0 ∧ ZeroNinePrefix x r i)");
 const imageFields=spine(prop(image.body));
 check("reused image has eight fields",imageFields.length===8);
 eq("hImage split projection exactly fourth field",project(prop(image.body),[2,2,2,1]).raw,"∀ i, 1 ≤ i → i < K → CarrySplit x w r i");
 has("generic projection uses that path",generic.body,"have hSplits := hImage.2.2.2.1");
 const isolation=Def(core,"FourRippleIsolation");
 check("isolation five data arguments",isolation.names.join(",")==="u,w,L,r,K");
 eq("isolation proposition type",isolation.type,"Prop");
 const iso=prop(isolation.body);
 check("isolation exactly refined split plus outside implication",iso.kind==="and"&&iso.left.kind==="forall"&&iso.right.kind==="arrow");
 eq("isolation exact refined field",iso.left.raw,
 "∀ i, 1 ≤ i → i < K → ((carry w i = carry (nextColumns u L) (r + i) ∧ ¬ ZeroNinePrefix (nextColumns u L) r i) ∨ (u r = 4 ∧ carry u (L - (r + 1)) = 0 ∧ carry w i = 1 ∧ carry (nextColumns u L) (r + i) = 0 ∧ ZeroNinePrefix (nextColumns u L) r i))");
 eq("outside phase is a disjunction, not stronger conjunction",iso.right.left.raw,"u r ≠ 4 ∨ carry u (L - (r + 1)) ≠ 0");
 eq("outside conclusion exact synchronization only",iso.right.right.raw,"∀ i, 1 ≤ i → i < K → carry w i = carry (nextColumns u L) (r + i)");
 check("necessary only: no reverse implication or iff",!isolation.body.includes("↔"));
 const refined=afterArrows(iso.left.body,["1 ≤ i","i < K"]);
 check("refined split remains disjunction",refined.kind==="or");
 const exceptional=spine(refined.right);
 check("exception five correlated fields",exceptional.length===5);
 ["u r = 4","carry u (L - (r + 1)) = 0","carry w i = 1","carry (nextColumns u L) (r + i) = 0","ZeroNinePrefix (nextColumns u L) r i"].forEach((x,i)=>eq("exception field "+(i+1),exceptional[i].raw,x));
 const cb=D(F.foundation.raw,"theorem carry_bounded");
 check("Foundation carry bounded three initial binders",cb.names.join(",")==="q,L,hq");
 eq("Foundation carry bound actual remaining arguments",cb.result,"∀ i, i ≤ L → carry q i ≤ 1");
 eq("Foundation carry bound numeric domain",cb.groups.find(g=>g.names.includes("hq")).type,"∀ i, i < L → q i ≤ 18");
 const emission=D(F.foundation.raw,"theorem folded_emission_no_overflow");
 check("Foundation folded emission arity6",emission.names.length===6);
 eq("Foundation folded emission exact reflected index",emission.result,"nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10");
 eq("Foundation nongrowth is terminal carry0",emission.groups.find(g=>g.names.includes("hc")).type,"carry q L = 0");
 eq("Foundation symmetry is bounded",emission.groups.find(g=>g.names.includes("hs")).type,"∀ j, j < L → q j = q (L - 1 - j)");
 const adm=Def(F.foundation.raw,"Admissible");
 const admFields=spine(prop(adm.body));
 check("Foundation Admissible five fields",admFields.length===5);
 eq("hu coefficient bound projection",project(prop(adm.body),[2,2,1]).raw,"∀ i, i < L → q i ≤ 18");
 eq("hu symmetry projection",project(prop(adm.body),[2,2,2,1]).raw,"∀ i, i < L → q i = q (L - 1 - i)");
 typedCall("small reflected bit",small.body,"carry_bounded",["u","L","hu.2.2.1","(L - (r + 1))","(Nat.sub_le _ _)"],5);
 typedCall("small folded emission",small.body,"folded_emission_no_overflow",["u","L","r","hRoom","hu.2.2.2.1","hUZero"],6);
 let pos=typedCall("small lower residue",small.body,"Nat.mod_eq_of_lt",["(by omega)"],1);
 typedCall("small reflected residue",small.body,"Nat.mod_eq_of_lt",["(by omega)"],1,pos);
 has("small index normalization",small.body,"have hIndex : L - 1 - r = L - (r + 1) := by omega");
 has("small emission low/index rewrites",small.body,"rw [hIndex, hLow] at hEmit");
 has("small lower modulo type",small.body,"have hLowMod : (u r + 1) % 10 = u r + 1");
 has("small back modulo type",small.body,"have hBackMod : (u r + carry u (L - (r + 1))) % 10 = u r + carry u (L - (r + 1))");
 has("both residue equations consumed",small.body,"rw [hLowMod, hBackMod] at hEmit");
 typedCall("prefix actual image",prefix.body,"small_nongrowing_image",["u","L","r","hu","hRoom","hUZero","hLow","hSmall"],8);
 typedCall("prefix first digit",prefix.body,"hPrefix.2",["0","(by omega)"],2);
 has("prefix first index normalized",prefix.body,"simpa only [Nat.add_zero] using hFirst");
 typedCall("prefix reflected bit",prefix.body,"carry_bounded",["u","L","hu.2.2.1","(L - (r + 1))","(Nat.sub_le _ _)"],5);
 has("prefix equality orientation",prefix.body,"hNine.symm.trans hImage");
 typedCall("prefix scalar phase",prefix.body,"nine_image_forces_four",["(u r)","(carry u (L - (r + 1)))","hBit","hEquation"],4);
 typedCall("generic parent split",generic.body,"hSplits",["i","hi0","hi"],3,generic.body.indexOf("rcases hSplits"));
 typedCall("generic necessary phase",generic.body,"nonempty_zero_nine_prefix_phase",["u","L","r","i","hu","hRoom","hUZero","hLow","hSmall","hi0","hExceptional.2.2"],11);
 has("generic carries and entire prefix retained in tuple",generic.body,"⟨hPhase.1, hPhase.2, hExceptional.1, hExceptional.2.1, hExceptional.2.2⟩");
 has("equal branch unchanged",generic.body,"exact Or.inl hEqual");
 typedCall("outside split",generic.body,"hRefined",["i","hi0","hi"],3,generic.body.indexOf("rcases hRefined"));
 has("outside equal projection",generic.body,"exact hEqual.1");
 has("outside not-four contradiction",generic.body,"exact False.elim (hNotFour hExceptional.1)");
 has("outside not-zero contradiction",generic.body,"exact False.elim (hNotZero hExceptional.2.1)");
 typedCall("actual whole parent",actual.body,"EvenResidualGrowthImage.even_residual_growth_image",["a","u","N","j","r","hu","hUZero","hEven","hCrop"],9);
 has("actual SAME M",actual.body,"let M := N - 2 * r");
 has("actual SAME v",actual.body,"let v := nextColumns (Crop a r) M");
 has("actual SAME w",actual.body,"let w := nextColumns v (M + 1)");
 has("actual growth remains implication",actual.body,"change carry w (M + 1) = 1 → FourRippleIsolation u w (N + 1) r (M + 1)");
 has("actual image typed SAME width",actual.body,"GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1)");
 has("actual image obtains parent growth premise",actual.body,"(hParent.2 hWGrow).1");
 const even=Def(F.evenResidual.raw,"EvenResidual"),ef=spine(prop(even.body));
 check("EvenResidual exact twelve fields",ef.length===12);
 const expectedEven=["r = j + 1 ∨ r = j + 2","u r ≤ 8","carry u r = 1","backCarry u (N + 1) r = 0","carry u (r + 1) = 0","p (r - 1) = 9","p r = u r + 10","carry p r = 0","backCarry p N r = 1","carry p (r + 1) = 1","2 * r < N","CorrectedResidual p u N r"];
 expectedEven.forEach((x,i)=>eq("EvenResidual retained field "+(i+1),ef[i].raw,x));
 has("actual exact twelve-field destructuring",actual.body,"⟨_hWhere, hSmall, hLow, _hBack, _hAfterLow, _hPrevious, _hCurrent, _hALow, _hABack, _hAfterALow, hRoom, _hResidual⟩");
 typedCall("actual generic11",actual.body,"nongrowing_four_ripple_isolation",["u","w","(N + 1)","r","(M + 1)","hu","(by omega)","hUZero","hLow","hSmall","hImage"],11);
 typedCall("generic full applied audit",auditG.body,"nongrowing_four_ripple_isolation",["u","w","L","r","K","hu","hRoom","hUZero","hLow","hSmall","hImage"],11);
 typedCall("actual full applied audit",auditA.body,"P196.Direct196Nongrowth.EvenResidualGrowthRippleFour.even_residual_growth_ripple_four",["a","u","N","j","r","hu","hUZero","hEven","hCrop"],9);
 has("generic source exact axiom query",core,"#print axioms nongrowing_four_ripple_isolation");
 has("generic audit exact axiom query",F.coreAudit.raw,"#print axioms P196.Direct196Nongrowth.NongrowingFourRippleIsolation.nongrowing_four_ripple_isolation");
 has("actual source exact axiom query",consumer,"#print axioms even_residual_growth_ripple_four");
 has("actual audit exact axiom query",F.consumerAudit.raw,"#print axioms P196.Direct196Nongrowth.EvenResidualGrowthRippleFour.even_residual_growth_ripple_four");

 id("index subtraction normalized under L=r+1+d","L-1-r","L-(r+1)",{L:"r+1+d"},["r,d are natural","r<L"]);
 id("lower residue slack","9-(value+1)","8-value",{},["value<=8"]);
 id("back residue slack","9-(value+bit)","(8-value)+(1-bit)",{},["value<=8","bit<=1"]);
 id("both residues sum to2value+1+bit","(value+1)+(value+bit)","2*value+1+bit");
 id("nine phase affine rearrangement","9-(2*value+1+bit)","(8-bit)-2*value",{},["9=2*value+1+bit"]);
 id("nine phase integer lower slack","(8-bit)-7","1-bit",{},["bit<=1"]);
 id("nine phase integer upper slack","8-(8-bit)","bit",{},["bit>=0"]);
 check("integer interval2value in[7,8] forcesvalue4",Math.ceil(7/2)===4&&Math.floor(8/2)===4);
 certificates.push({label:"nine phase integer interval",kind:"unbounded integer quotient interval",premises:["value>=0","0<=bit<=1","2value+bit=8"],lower:7,upper:8,divisor:2,only_value:4});
 id("substitutionvalue4 forcesbit0","9-(2*value+1+bit)","-bit",{value:"4"},["equation residual=0"]);
 id("positive prefix point0 legal","i-0","1+d",{i:"1+d"},["d natural","1<=i"]);
 id("actual strict room","N+1-r","r+2+d",{N:"2*r+1+d"},["r,d natural","2*r<N"]);
 const bindings={parent337:"a5e5ab8b74006ed83c6215c522b93cd84f728023",late711:"54b8085d208042c8d2635e4fabd953f400e165e5",late302:"56d56c6966a640663495940890ec13413f511b2f"};
 for(const[k,sha]of Object.entries(bindings))pin("reused "+k,I.reused[k],sha);
 const prior=JSON.parse(I.reused.parent337.raw),late711=JSON.parse(I.reused.late711.raw),late302=JSON.parse(I.reused.late302.raw);
 check("prior independent337 core exact",prior.selected.core.git_blob===pins.growth&&prior.selected.consumer.git_blob===pins.parent);
 check("prior337 counts reused",prior.counts.checks===337&&prior.counts.findings===18);
 check("late711 actual590 exact",late711.sourcePairs.some(p=>p.source.git_blob===pins.actual590));
 check("late711 counts reused",late711.counts.checks===711&&late711.counts.findings===23);
 check("late302 actual93fb exact",late302.selected.source.git_blob==="93fbd3ae8c334f31dc8efaafa722f412d7e7fb0c");
 check("late302 closes only named parent qualification",late302.metrics.checks===302&&late302.metrics.findings===18);
 check("no inherited native promotion",prior.qualifications.native_compilation.includes("PENDING"));
 check("adjacent authorship disclosed",I.authorship_disclosure.includes("adjacent")&&I.authorship_disclosure.includes("did not author"));
 check("comparison initial accounting",I.comparison_before===0&&I.native===0&&I.old_comparison_replay===0);
 const findings=[
 "Exact generic11 and consumer9 source/audit pairs are bound.",
 "One additive review; parent337 and late711/302 reused without old comparison.",
 "The nongrowing source image is exactly2*U_r+1+following reflected carry.",
 "Both source summands are strictly below10 under U_r<=8 and bit<=1.",
 "The nonempty prefix yields its first image coefficient9.",
 "The unbounded integer phase argument forces U_r4 and following reflected carry0.",
 "The exceptional branch retains crop carry1, shifted original carry0 and complete zero-inlet nine-prefix.",
 "Phase necessity is not replaced by sufficiency or unconditional ripple.",
 "Every other return phase has exact interior carry synchronization.",
 "The consumer keeps the entire correctly grouped parent as its left conjunct.",
 "The consumer preserves SAMEa,u,N,j,r and both return positions; r<N+1 is derived from2r<N.",
 "No new guard, cropped reset or future nongrowth claim is added.",
 "All full applied audit arguments and exact axiom-query targets match.",
 "Adjacent authorship is disclosed; native compilation and global closure are not claimed."
 ];
 return {schema:"p196-ripple-four-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"386",source_author:"387",selected:pins,
 counts:{checks:checks.length,findings:findings.length,calls:calls.length,proof_operands:calls.slice(0,-2).reduce((n,c)=>n+c.operands.length,0),audit_operands:calls.slice(-2).reduce((n,c)=>n+c.operands.length,0),symbolic_certificates:certificates.length,native:0,old_comparison_replay:0,source_edits:0},
 findings,checks,calls,certificates,authorship_disclosure:I.authorship_disclosure,
 qualifications:["Source/API/mathematical review only; no Lean compilation or native admission.",
 "The full prefix remains necessary for exceptional carry. U_r4/alpha0 alone is not asserted sufficient.",
 "No complete cropped orbit, future guard, inherited three-nongrowth clock, reset or P196 closure.",
 "Earlier native/timeout qualifications remain; late711 and302 bind only their exact source-review scopes."],
 accounting:{selected_comparisons:1,failed_comparisons:0,native:0,old_comparisons:0}
 };
}
