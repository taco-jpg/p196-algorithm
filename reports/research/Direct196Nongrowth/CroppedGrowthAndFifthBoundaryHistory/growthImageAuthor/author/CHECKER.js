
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

function verify(I){
 const checks=[],calls=[],certificates=[];
 function ok(label,b,detail){if(!b){const e=new Error(label);e.partial={checks:checks.length,calls:calls.length,certificates:certificates.length,detail};throw e;}checks.push({label,status:"PASS",...(detail===undefined?{}:{detail})});}
 function bind(label,a,b){ok(label,compact(a)===compact(b),{actual:a,expected:b});}
 function has(label,s,t){ok(label,compact(s).includes(compact(t)),t);}
 function D(s,name){const p=s.indexOf(name);if(p<0)throw Error("missing "+name);const tail=s.slice(p),n=tail.slice(name.length).search(/\n(?:private theorem |theorem |#print axioms |end )/);return decl(n<0?tail:tail.slice(0,name.length+n),name);}
 function typed(label,d,domain,result,names){bind(label+" domain",d.domain,domain);bind(label+" result",d.result,result);ok(label+" ordered names",JSON.stringify(d.names)===JSON.stringify(names),d.names);}
 function definition(s,name,next){const p=s.indexOf("def "+name),q=s.indexOf("\n"+next,p);if(p<0||q<0)throw Error("definition "+name);return s.slice(p,q).trim();}
 function invoke(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,i)=>bind(label+" arg"+(i+1),a.out[i],v));calls.push({label,name,arity:expected.length,arguments:a.out});}
 const A=I.artifacts,C=A.core.raw,B=A.consumer.raw,F=A.foundation.raw;
 for(const[k,x]of Object.entries(A)){const b=utf8(x.raw);ok(k+" git",gitBlob(b)===x.pin.git_blob,x.pin.git_blob);ok(k+" bytes",b.length===x.pin.bytes);ok(k+" sha256",sha256(b)===x.pin.sha256);}
 for(const k of ["core","coreAudit","consumer","consumerAudit"])ok(k+" exact first construction",A[k].raw===I.authoredTexts[k]);
 ok("one construction per distinct module",I.sourceConstructions.core===1&&I.sourceConstructions.consumer===1);
 ok("no previous author comparison or native",I.authorComparisonsBeforeRun===0&&I.native===0);
 bind("core Foundation-only import",C.match(/^import .+$/gm).join("\n"),"import P196.Foundations.LychrelDigitSums");
 bind("consumer exact imports",B.match(/^import .+$/gm).join("\n"),"import P196.Direct196Nongrowth.CorrectedGrowthImage\nimport P196.Direct196Nongrowth.EvenResidualSecondClock");
 ok("no proof holes or added axioms",![C,B,A.coreAudit.raw,A.consumerAudit.raw].some(s=>/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(s).replace(/#print axioms[^\n]*/g,""))));
 const extra=definition(C,"BoundaryExtra","def ZeroNinePrefix");
 bind("boundary increment exact",extra,"def BoundaryExtra (K i : Nat) : Nat := if i = 0 ∨ i = K - 1 then 1 else 0");
 const run=definition(C,"ZeroNinePrefix","def CarrySplit");
 bind("zero-inlet all-nine prefix exact",run,"def ZeroNinePrefix (x : Nat → Nat) (r i : Nat) : Prop := carry x r = 0 ∧ ∀ k, k < i → x (r + k) = 9");
 const split=definition(C,"CarrySplit","def GrowthImageTransport");
 bind("carry split retains mismatch",split,"def CarrySplit (x w : Nat → Nat) (r i : Nat) : Prop := (carry w i = carry x (r + i) ∧ ¬ ZeroNinePrefix x r i) ∨ (carry w i = 1 ∧ carry x (r + i) = 0 ∧ ZeroNinePrefix x r i)");
 const transport=definition(C,"GrowthImageTransport","private theorem zero_nine_prefix_one");
 bind("complete growth transport predicate",transport,
 "def GrowthImageTransport (x w : Nat → Nat) (L r K : Nat) : Prop := K + 2 * r = L ∧ Admissible (K + 1) (nextColumns w K) ∧ nextWidth w K = K + 1 ∧ (∀ i, 1 ≤ i → i < K → CarrySplit x w r i) ∧ nextColumns w K 0 + 10 * carry w 1 = x r + 2 ∧ nextColumns w K K = nextColumns w K 0 ∧ (∀ i, 0 < i → i < K → nextColumns w K i + 10 * (carry w (i + 1) + carry w (K - i + 1)) = x (r + i) + x (r + (i - 1)) + BoundaryExtra K i + BoundaryExtra K (i - 1) + carry w i + carry w (K - i)) ∧ (∀ i, i < K → output w i + 10 * carry w (i + 1) + carry x (r + i) = output x (r + i) + 10 * carry x ((r + i) + 1) + BoundaryExtra K i + carry w i)");
 const dom="(x w : Nat → Nat) (L r K : Nat) (hx : Admissible L x) (hWidth : K + 2 * r = L) (hK : 2 ≤ K) (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧ ∀ i, 0 < i → i < K - 1 → w i = x (r + i))";
 const one=D(C,"private theorem zero_nine_prefix_one"),succ=D(C,"private theorem zero_nine_prefix_succ"),shape=D(C,"private theorem corrected_shape_at"),prefix=D(C,"private theorem corrected_prefix_carries"),core=D(C,"theorem corrected_growth_image_transport");
 typed("prefix one",one,"(x : Nat → Nat) (r : Nat)","ZeroNinePrefix x r 1 ↔ carry x r = 0 ∧ x r = 9",["x","r"]);
 typed("prefix successor",succ,"(x : Nat → Nat) (r i : Nat)","ZeroNinePrefix x r (i + 1) ↔ ZeroNinePrefix x r i ∧ x (r + i) = 9",["x","r","i"]);
 typed("corrected shape",shape,dom+" (i : Nat) (hi : i < K)","w i = x (r + i) + BoundaryExtra K i",["x","w","L","r","K","hx","hWidth","hK","hShape","i","hi"]);
 typed("prefix carry",prefix,dom,"∀ i, 1 ≤ i → i < K → CarrySplit x w r i",["x","w","L","r","K","hx","hWidth","hK","hShape"]);
 const coreDom="(x w : Nat → Nat) (L r K : Nat) (hx : Admissible L x) (hw : Admissible K w) (hWidth : K + 2 * r = L) (hK : 2 ≤ K) (hShape : w 0 = x r + 1 ∧ w (K - 1) = x r + 1 ∧ ∀ i, 0 < i → i < K - 1 → w i = x (r + i)) (hGrow : carry w K = 1)";
 typed("public core11",core,coreDom,"GrowthImageTransport x w L r K",["x","w","L","r","K","hx","hw","hWidth","hK","hShape","hGrow"]);
 const phase=definition(B,"CroppedGrowthPhases","theorem even_residual_growth_image");
 bind("three exact phase families",phase,
 "def CroppedGrowthPhases (u w : Nat → Nat) (N j r K : Nat) : Prop := K + 1 ≤ N ∧ (1 ≤ j → K + 1 < N) ∧ ((u r = 3 ∧ carry u ((N + 1) - (r + 1)) = 1 ∧ carry w (K - 1) = 1 ∧ carry w 1 = 0 ∧ nextColumns w K 0 = 10 ∧ carry (nextColumns w K) (K + 1) = 1) ∨ (4 ≤ u r ∧ u r ≤ 7 ∧ carry w 1 = 1 ∧ nextColumns w K 0 + 7 = 2 * u r + carry u ((N + 1) - (r + 1)) ∧ 1 ≤ nextColumns w K 0 ∧ nextColumns w K 0 ≤ 8 ∧ carry (nextColumns w K) (K + 1) = 0) ∨ (u r = 8 ∧ carry u ((N + 1) - (r + 1)) = 0 ∧ carry w 1 = 1 ∧ nextColumns w K 0 = 9 ∧ carry (nextColumns w K) (K + 1) = carry (nextColumns w K) K))");
 const consumer=D(B,"theorem even_residual_growth_image"),parent=D(A.secondConsumer.raw,"theorem even_residual_second_clock");
 const parentDom="(a u : Nat → Nat) (N j r : Nat) (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0) (hEven : EvenResidual a u N j r) (hCrop : CroppedNongrowingOutput a u N r)";
 const newResult="(EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧ let M := N - 2 * r let v := nextColumns (Crop a r) M SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)) ∧ (let M := N - 2 * r let v := nextColumns (Crop a r) M let w := nextColumns v (M + 1) carry w (M + 1) = 1 → GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1) ∧ CroppedGrowthPhases u w N j r (M + 1))";
 typed("consumer full9",consumer,parentDom,newResult,["a","u","N","j","r","hu","hUZero","hEven","hCrop"]);
 bind("consumer domain identical to parent",consumer.domain,parent.domain);
 const whole=prop(consumer.result);ok("consumer wraps whole parent",whole.kind==="and");bind("whole parent result retained",whole.left.raw,parent.result);
 const ca=D(A.coreAudit.raw,"example"),ba=D(A.consumerAudit.raw,"example");
 typed("core full audit",ca,core.domain,core.result,core.names);
 typed("consumer full audit",ba,consumer.domain,consumer.result,consumer.names);
 const methods=[
 ["carry_bounded","(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18)","∀ i, i ≤ L → carry q i ≤ 1"],
 ["next_column_overflow_outer","(q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1)","nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],
 ["next_column_overflow_interior","(q : Nat → Nat) (L i : Nat) (hi0 : 0 < i) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 1)","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"],
 ["column_equation","(q : Nat → Nat) (i : Nat)","output q i + 10 * carry q (i + 1) = q i + carry q i"],
 ["admissible_next","(q : Nat → Nat) (L : Nat) (ha : Admissible L q)","Admissible (nextWidth q L) (nextColumns q L)"],
 ["outer_small_no_overflow","(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hsmall : q 0 ≤ 8)","carry q L = 0"],
 ["outer_large_overflow","(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hlarge : 10 ≤ q 0)","carry q L = 1"]
 ];
 for(const[name,domain,res]of methods){const d=D(F,"theorem "+name);bind(name+" provider domain",d.domain,domain);bind(name+" provider result",d.result,res);}
 has("qualified small-outer reuse",consumer.body,"NormalizationBridge.outer_small_no_overflow");
 has("qualified large-outer reuse",consumer.body,"OverflowNormalizationNine.outer_large_overflow");

 const common=["x","w","L","r","K","hx","hWidth","hK","hShape"];
 invoke("prefix-one zero index",one.body,"h.2",["0","(by decide)"]);
 invoke("prefix-succ terminal index",succ.body,"h.2",["i","(by omega)"]);
 invoke("prefix-succ previous range",succ.body,"h.2",["k","(by omega)"],succ.body.indexOf("exact h.2"));
 invoke("prefix-succ earlier range",succ.body,"h.1.2",["k","(by omega)"]);
 invoke("shape original symmetry",shape.body,"hx.2.2.2.1",["r","(by omega)"]);
 invoke("shape retained interior",shape.body,"hShape.2.2",["i","(by omega)","(by omega)"]);
 invoke("prefix starting coefficient bound",prefix.body,"hx.2.2.1",["r","(by omega)"]);
 invoke("prefix starting carry bound",prefix.body,"carry_bounded",["x","L","hx.2.2.1","r","(by omega)"]);
 invoke("prefix-one true equivalence",prefix.body,"zero_nine_prefix_one",["x","r"]);
 invoke("prefix-one false equivalence",prefix.body,"zero_nine_prefix_one",["x","r"],prefix.body.indexOf("exact hNine"));
 invoke("prefix induction hypothesis",prefix.body,"ih",["(by omega)","(by omega)"],prefix.body.indexOf("have hPrevious"));
 invoke("prefix current shape",prefix.body,"hShape.2.2",["i","(by omega)","(by omega)"]);
 invoke("prefix current coefficient bound",prefix.body,"hx.2.2.1",["(r + i)","(by omega)"],prefix.body.indexOf("have hBound"));
 invoke("no-run successor projection",prefix.body,"zero_nine_prefix_succ",["x","r","i"],prefix.body.indexOf("exact hNoRun"));
 invoke("run successor constructor",prefix.body,"zero_nine_prefix_succ",["x","r","i"],prefix.body.indexOf("· by_cases hNine : x (r + i)"));
 invoke("run-breaking successor projection",prefix.body,"zero_nine_prefix_succ",["x","r","i"],prefix.body.lastIndexOf("exact hNine"));
 invoke("growth admissibility",core.body,"NormalizationBridge.admissible_next",["w","K","hw"]);
 invoke("growth prefix lemma",core.body,"corrected_prefix_carries",common);
 invoke("growth shape function",core.body,"corrected_shape_at",common);
 invoke("growth outer balance",core.body,"next_column_overflow_outer",["w","K","hw.1","hGrow"]);
 invoke("growth image symmetry",core.body,"hNext.2.2.2.1",["0","(by omega)"]);
 invoke("growth adjacent balance",core.body,"next_column_overflow_interior",["w","K","i","hi0","hi","hw.2.2.2.1","hGrow"]);
 invoke("growth current corrected coefficient",core.body,"hAt",["i","hi"],core.body.indexOf("have hCurrent"));
 invoke("growth previous corrected coefficient",core.body,"hAt",["(i - 1)","(by omega)"],core.body.indexOf("have hPrevious"));
 invoke("growth crop digit balance",core.body,"column_equation",["w","i"]);
 invoke("growth original digit balance",core.body,"column_equation",["x","(r + i)"],core.body.indexOf("have hX"));
 invoke("growth digit shape substitution",core.body,"hAt",["i","hi"],core.body.indexOf("rw [hAt"));
 invoke("same-field parent9",consumer.body,"even_residual_second_clock",["a","u","N","j","r","hu","hUZero","hEven","hCrop"]);
 invoke("original next admissibility",consumer.body,"NormalizationBridge.admissible_next",["u","(N + 1)","hu"]);
 invoke("cropped next admissibility",consumer.body,"NormalizationBridge.admissible_next",["v","(M + 1)","hv"],consumer.body.indexOf("have hw"));
 invoke("same-field full11 growth",consumer.body,"corrected_growth_image_transport",["(nextColumns u (N + 1))","w","(N + 1)","r","(M + 1)","hx","hw","hWidth","hK","hNextShape","hWGrow"]);
 invoke("same-field free original reflected bit",consumer.body,"carry_bounded",["u","(N + 1)","hu.2.2.1","((N + 1) - (r + 1))","(Nat.sub_le _ _)"]);
 invoke("second-row outer bound",consumer.body,"hw.2.2.1",["0","hw.1"]);
 invoke("outer-nine free end bit",consumer.body,"carry_bounded",["(nextColumns w (M + 1))","((M + 1) + 1)","hz.2.2.1","(M + 1)","(by omega)"],consumer.body.indexOf("have hZEndBit"));
 invoke("small-outer nongrowth reuse",consumer.body,"NormalizationBridge.outer_small_no_overflow",["(nextColumns w (M + 1))","((M + 1) + 1)","hz","hZUpper"]);
 invoke("large-outer growth reuse",consumer.body,"OverflowNormalizationNine.outer_large_overflow",["(nextColumns w (M + 1))","((M + 1) + 1)","hz","(by omega)"]);
 invoke("core applied audit",ca.body,"corrected_growth_image_transport",core.names);
 invoke("consumer applied audit",ba.body,"even_residual_growth_image",consumer.names);
 has("core source axiom query",C,"#print axioms corrected_growth_image_transport");
 has("consumer source axiom query",B,"#print axioms even_residual_growth_image");
 has("core audit axiom query",A.coreAudit.raw,"#print axioms P196.Direct196Nongrowth.CorrectedGrowthImage.corrected_growth_image_transport");
 has("consumer audit axiom query",A.consumerAudit.raw,"#print axioms P196.Direct196Nongrowth.EvenResidualGrowthImage.even_residual_growth_image");
 const fields=spine(prop(transport.slice(transport.indexOf(":=")+2)));
 ok("growth transport has8 retained fields",fields.length===8,fields.map(x=>x.raw));
 bind("growth field2 admissibility",fields[1].raw,"Admissible (K + 1) (nextColumns w K)");
 bind("growth field5 outer",fields[4].raw,"nextColumns w K 0 + 10 * carry w 1 = x r + 2");
 bind("growth field6 symmetry",fields[5].raw,"nextColumns w K K = nextColumns w K 0");
 has("consumer exact admissibility projection",consumer.body,"have hz : Admissible ((M + 1) + 1) (nextColumns w (M + 1)) := hGrowth.2.1");
 has("consumer exact outer projection",consumer.body,"have hOuter := hGrowth.2.2.2.2.1");
 has("consumer exact symmetry projection",consumer.body,"have hLast := hGrowth.2.2.2.2.2.1");
 has("consumer retains parent literally",consumer.body,"refine ⟨hParent, ?_⟩");
 has("consumer growth stays a consequent",consumer.body,"intro hWGrow");
 has("consumer original free carry not assumed",consumer.body,"hNextShape hWGrow");
 has("consumer original nongrowth used for admissibility",consumer.body,"simpa only [nextWidth, hUZero, if_true] using NormalizationBridge.admissible_next u (N + 1) hu");
 has("consumer crop nongrowth used for admissibility",consumer.body,"simpa only [nextWidth, hVZero, if_true] using NormalizationBridge.admissible_next v (M + 1) hv");
 has("prefix induction complete",prefix.body,"induction i with | zero => intro hi0 _hi omega | succ i ih => intro _hi0 hi");
 has("prefix one initial-carry split",prefix.body,"by_cases hZero : carry x r = 0");
 has("prefix one nine boundary split",prefix.body,"by_cases hNine : x r = 9");
 has("prefix one mismatch retained",prefix.body,"refine Or.inr ⟨?_, ?_, (zero_nine_prefix_one x r).mpr ⟨hZero, hNine⟩⟩");
 has("prefix inherited equality propagates",prefix.body,"rw [hAt, hEqual]");
 has("prefix inherited mismatch has exact phase",prefix.body,"rcases hPrevious with ⟨hEqual, hNoRun⟩ | ⟨hCrop, hOriginal, hRun⟩");
 has("prefix mismatch nine transition",prefix.body,"rw [hAt, hCrop, hNine]");
 has("prefix mismatch coalesces at nonnine",prefix.body,"rw [hAt, hCrop, hOriginal] omega");
 has("prefix successor preserves every earlier index",succ.body,"by_cases he : k = i · simpa only [he] using h.2 · exact h.1.2 k (by omega)");
 has("corrected last coefficient uses exact mirror",shape.body,"have hIndex : L - 1 - r = r + i := by omega");
 has("shape both boundaries remain",shape.body,"by_cases hZero : i = 0");
 has("shape last boundary remains",shape.body,"by_cases hLast : i = K - 1");
 ok("generic image no original nongrowth premise",!core.domain.includes("carry x L = 0"));
 has("main growth proof retains width",core.body,"refine ⟨hWidth, hNext, hNextWidth, hPrefix, hOuter, hLast, ?_, ?_⟩");
 has("main image new width",core.body,"simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using NormalizationBridge.admissible_next w K hw");
 has("main adjacent balance substitutes two coefficients",core.body,"rw [hCurrent, hPrevious] at h omega");
 has("main digit balance independent of carry agreement",core.body,"rw [hAt i hi] at hW omega");
 has("same return choices retained in widths",consumer.body,"rcases hWhere with hWhere | hWhere <;> omega");
 has("strict width bound remains conditional",consumer.body,"have hDecrease : 1 ≤ j → (M + 1) + 1 < N := by intro hj");
 has("consumer second-clock high/exception split",consumer.body,"rcases hClock.2.2.1.mp hWGrow with hHigh | ⟨hThree, hAlpha, hEnd⟩");
 has("outer-nine following clock keeps end bit",consumer.body,"rw [hLast, hZ9] omega");
 has("all three return phase constructors",consumer.body,"Or.inr (Or.inr ⟨hEight, hAlphaZero, hFirstOne, hZ9, hNextClock⟩)");
 has("middle phase full correlated result",consumer.body,"⟨hHigh, hUpper, hFirstOne, hZRelation, hZLower, hZUpper, hNextZero⟩");
 has("outer-ten phase full correlated result",consumer.body,"Or.inl ⟨hThree, hAlpha, hEnd, hFirstZero, hZ10, hNextGrow⟩");

 function P(x){return typeof x==="number"?(x===0?{}:{$:x}):{...x};}
 function add(...xs){const z={};for(const x of xs)for(const[k,v]of Object.entries(P(x)))z[k]=(z[k]||0)+v;for(const k of Object.keys(z))if(z[k]===0)delete z[k];return z;}
 function mul(n,x){return Object.fromEntries(Object.entries(P(x)).map(([k,v])=>[k,n*v]).filter(([,v])=>v!==0));}
 function sub(x,y){return add(x,mul(-1,y));}
 function eq(label,a,b,domain){ok("affine "+label,Object.keys(sub(a,b)).length===0,{a,b,domain});certificates.push({kind:"affine_identity",label,a,b,domain});}
 function ge(label,p,domain){ok("affine "+label,Object.values(p).every(v=>Number.isInteger(v)&&v>=0),{nonnegative:p,domain});certificates.push({kind:"nonnegative_nat",label,p,domain});}
 function ns(label,a,b,domain){const d=sub(a,b);ge(label+" Nat subtraction exact",d,domain);return d;}
 const r={r:1},s={s:1},t={t:1};
 {
  const K=add(s,2),L=add(K,mul(2,r)),domain="r,s in Nat; K=s+2,L=K+2r";
  const km=ns("crop last",K,1,domain),lm=ns("original last",L,1,domain),mirror=ns("original reflected r",lm,r,domain);
  eq("last coefficient symmetry",mirror,add(r,km),domain);
  ge("original r in range",sub(sub(L,1),r),domain);
  ge("original r carry in range",sub(L,r),domain);
  eq("new image reflected zero",ns("new image last",add(K,1),1,domain),K,domain);
  ge("new image positive",K,domain);
 }
 {
  const i=add(s,1),K=add(i,t,2),L=add(K,mul(2,r)),domain="r,s,t in Nat;i=s+1,K=i+t+2,L=K+2r; carry induction successor i+1<K";
  ge("induction previous >=1",sub(i,1),domain);
  ge("induction previous <K",sub(sub(K,1),i),domain);
  ge("induction shape interior",sub(sub(K,2),i),domain);
  ge("induction coefficient r+i<L",sub(sub(L,1),add(r,i)),domain);
  eq("carry recursion same target",add(r,add(i,1)),add(add(r,i),1),domain);
 }
 {
  const i=add(s,1),K=add(i,t,1),L=add(K,mul(2,r)),domain="r,s,t in Nat;i=s+1,K=i+t+1,L=K+2r; exhaustive 0<i<K";
  const prev=ns("growth previous i-1",i,1,domain);
  ge("growth previous inside crop",sub(sub(K,1),prev),domain);
  ge("growth current inside original",sub(sub(L,1),add(r,i)),domain);
  const back=ns("growth mirror K-i",K,i,domain);
  ge("growth mirror positive",sub(back,1),domain);
  ge("growth mirror below K",sub(sub(K,1),back),domain);
 }
 {
  const xi={xi:1},xp={xp:1},ei={ei:1},ep={ep:1},lo={lo:1},bk={bk:1},c={c:1};
  eq("adjacent corrected coefficient expansion",add(add(xi,ei),add(xp,ep),lo,bk),add(xi,xp,ei,ep,lo,bk),"independent Nat coefficients and carry terms");
  eq("digit balance common right side",add(xi,ei,lo,c),add(xi,c,ei,lo),"both column equations substituted, no carry equality");
  eq("outer increment twice",add(add(xi,1),1),add(xi,2),"endpoint coefficient increases once and appended growth carry is1");
 }
 for(const eps of [0,1]){
  const j={j:1},M=add(s,1),rr=add(j,1,eps),N=add(mul(2,rr),M),image=add(M,2);
  ge("width nonincrease return offset"+(eps+1),sub(N,image),"j,s in Nat;r=j+"+(eps+1)+";M=s+1;N=M+2r");
  const jj=add(j,1),rStrict=add(jj,1,eps),NStrict=add(M,mul(2,rStrict));
  ge("strict width at j>=1 offset"+(eps+1),sub(sub(NStrict,1),image),"j+1 is original j; every required inequality is nonnegative");
  eq("crop width transport offset"+(eps+1),add(add(M,1),mul(2,rr)),add(N,1),"same original U width N+1");
 }
 const baseRows=[],stepRows=[];
 for(let a=0;a<=18;a++)for(let c=0;c<=1;c++){
  const cp=Math.floor((a+1)/10),orig=Math.floor((a+c)/10),run=c===0&&a===9;
  const pass=run?(cp===1&&orig===0):(cp===orig);
  ok("new prefix base a="+a+" carry="+c,pass,{a,c,cp,orig,run});
  baseRows.push({a,c,cropCarry:cp,originalCarry:orig,run});
 }
 for(let a=0;a<=18;a++){
  const cp=Math.floor((a+1)/10),orig=Math.floor(a/10),run=a===9;
  ok("new mismatch transition a="+a,run?(cp===1&&orig===0):cp===orig,{a,cp,orig,run});
  stepRows.push({a,cropCarry:cp,originalCarry:orig,runContinues:run});
 }
 certificates.push({kind:"bounded_quotient",label:"prefix starting carry, full coefficient and inlet-bit domain",cases:baseRows});
 certificates.push({kind:"bounded_quotient",label:"single mismatch step, every admissible coefficient",cases:stepRows});
 const boundaryExtra=(K,i)=>i===0||i===K-1?1:0;
 ok("K2 adjacent boundary overlap retained",boundaryExtra(2,1)+boundaryExtra(2,0)===2);
 const phases=[{u:3,a:1,b:1}];
 for(let u=4;u<=7;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)phases.push({u,a,b});
 for(let b=0;b<=1;b++)phases.push({u:8,a:0,b});
 const newPhaseRows=phases.map(({u,a,b})=>{
  const front=2*u+2+a,first=Math.floor(front/10),image=front+1-10*first;
  let branch;
  if(u===3){branch="outer10_growth";ok("growth image exceptional b="+b,a===1&&b===1&&front===9&&first===0&&image===10);}
  else if(u<=7){branch="outer1to8_nongrowth";ok("growth image middle u="+u+" a="+a+" b="+b,first===1&&image>=1&&image<=8&&image+7===2*u+a);}
  else{branch="outer9_free_end";ok("growth image upper b="+b,a===0&&front===18&&first===1&&image===9);}
  return{u,a,b,front,first,image,branch};
 });
 ok("new phase domain has19 full assignments",newPhaseRows.length===19);
 for(let end=0;end<=1;end++)ok("outer9 terminal remains end="+end,Math.floor((9+end)/10)===end);
 certificates.push({kind:"bounded_new_phase",label:"only new image/clock consequences of existing second-clock split",rows:newPhaseRows,oldClockReplay:false});
 const findings=[
  "Public full11 is Foundation-only and retains the original alignment width and changed image width.",
  "The exact zero-inlet all-nine prefix is the sole carry discrepancy; initial carry1 and every coalesced phase retain equality.",
  "One new uniform induction covers arbitrary interior positions; no fixed-column ladder or ancestor classifier.",
  "Both corrected endpoint increments remain explicit, including the K2 adjacent-overlap case.",
  "The growing image uses adjacent original coefficients and its own four carry ports; original nongrowing pairing is not assumed.",
  "Digit/carry balances remain exact even during the retained discrepancy.",
  "The full9 consumer has exactly Root's old caller domain and retains its whole result as the first conjunct.",
  "Admissibility, current room and K>=2 derive from the retained SAME crop fields.",
  "Both return positions j+1/j+2 yield width nonincrease; existing j>=1 yields strict decrease without a new caller.",
  "Growth image outer10, outer1..8 and outer9 preserve all corresponding carry alternatives.",
  "Existing outer_large_overflow and outer_small_no_overflow supply the following clocks directly.",
  "Outer9 keeps its free reflected end carry; no closure or crop-orbit equality is claimed.",
  "One source construction per new module and one selected author comparison; prior383/407/178/219 and classifiers not replayed.",
  "SOURCE_ONLY_UNCOMPILED; P196 undecided and native route remains365."
 ];
 return{
  schema:"corrected-growth-image-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:386,
  selected:{core:A.core.pin,coreAudit:A.coreAudit.pin,consumer:A.consumer.pin,consumerAudit:A.consumerAudit.pin},
  metrics:{checks:checks.length,findings:findings.length,calls:calls.length,arguments:calls.reduce((n,c)=>n+c.arity,0),affineCertificates:certificates.filter(c=>c.kind==="affine_identity"||c.kind==="nonnegative_nat").length,baseCarryCases:38,mismatchStepCases:19,newPhaseCases:19,native:0,oldComparisonReplay:0},
  findings,checks,calls,certificates,qualifications:I.qualifications
 };
}
