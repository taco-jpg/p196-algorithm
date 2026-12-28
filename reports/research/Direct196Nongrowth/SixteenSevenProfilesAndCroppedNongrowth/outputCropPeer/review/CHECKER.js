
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
 const checks=[],calls=[],certificates=[],findings=[];
 const H={utf8,sha256,gitBlob};
 function ok(label,condition,detail){if(!condition){const e=new Error(label);e.partial={checks:checks.length,calls:calls.length,certificates:certificates.length,detail};throw e;}checks.push({label,status:"PASS",...(detail===undefined?{}:{detail})});}
 function bind(label,actual,expected){ok(label,compact(actual)===compact(expected),{actual,expected});}
 function has(label,body,part){ok(label,compact(body).includes(compact(part)),part);}
 function one(label,s,needle){ok(label,s.split(needle).length-1===1,{needle,count:s.split(needle).length-1});}
 function declOne(s,marker){
   const start=s.indexOf(marker);if(start<0)throw Error("missing "+marker);
   const tail=s.slice(start),rest=tail.slice(marker.length);
   const next=rest.search(/\n(?:private theorem |theorem |#print axioms |end )/);
   return decl(next<0?tail:tail.slice(0,marker.length+next),marker);
 }
 function domain(label,d,expected){bind(label+" domain",d.domain,expected);ok(label+" typed binders",d.names.length===d.groups.reduce((a,g)=>a+g.names.length,0),d.names);}
 function result(label,d,expected){bind(label+" result",d.result,expected);}
 function invocation(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" argument "+(k+1),a.out[k],v));calls.push({label,name,arity:expected.length,arguments:a.out});return a.after;}
 function definition(s,name,next){const i=s.indexOf("def "+name),j=s.indexOf("\n"+next,i);if(i<0||j<0)throw Error("definition boundary "+name);return s.slice(i,j).trim();}
 const A=I.artifacts,C=A.core.raw,R0=A.adapter.raw,R=A.adapterR1.raw,F=A.foundation.raw;
 for(const [key,item] of Object.entries(A)){
   const b=H.utf8(item.raw);
   ok(key+" exact Git identity",H.gitBlob(b)===item.pin.git_blob,item.pin.git_blob);
   ok(key+" exact byte length",b.length===item.pin.bytes,item.pin.bytes);
   ok(key+" exact SHA256",H.sha256(b)===item.pin.sha256,item.pin.sha256);
 }
 ok("source ownership disclosure",I.reviewer===386&&I.sourceAuthor===387&&I.authorshipDisclosure.includes("No independent credit"),I.authorshipDisclosure);
 ok("no replay or native scope",Object.values(I.exclusions).every(x=>x===0),I.exclusions);
 bind("core sole import",C.match(/^import .+$/gm).join("\n"),"import P196.Foundations.LychrelDigitSums");
 bind("adapter exact two imports",R.match(/^import .+$/gm).join("\n"),"import P196.Direct196Nongrowth.CorrectedCropOutputTransport\nimport P196.Direct196Nongrowth.UniformEvenResidual");
 ok("no proof hole or unsafe axiom",![C,R,A.coreAudit.raw,A.adapterAudit.raw].some(s=>/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(s).replace(/#print axioms[^\n]*/g,""))));
 const oldCall="have h := admissible_next (Crop p r) M hCrop";
 const newCall="have h := NormalizationBridge.admissible_next (Crop p r) M hCrop";
 one("R0 provider occurrence",R0,oldCall);one("R1 provider occurrence",R,newCall);
 ok("exact source forward repair",R0.replace(oldCall,newCall)===R);
 ok("exact source inverse repair",R.replace(newCall,oldCall)===R0);
 const delta=JSON.parse(A.repairDelta.raw);
 bind("repair delta old call",delta.edits[0].old,oldCall);
 bind("repair delta selected call",delta.edits[0].replacement,newCall);
 ok("repair delta is one span",delta.edits.length===1&&delta.original.git_blob===A.adapter.pin.git_blob&&delta.selected.git_blob===A.adapterR1.pin.git_blob);
 const providerAt=F.indexOf("theorem admissible_next "),nsAt=F.lastIndexOf("namespace NormalizationBridge",providerAt);
 ok("exact provider namespace",nsAt>=0&&!/\nend NormalizationBridge\b/.test(F.slice(nsAt,providerAt)),{nsAt,providerAt});
 const provider=declOne(F,"theorem admissible_next");
 domain("Foundation admissible_next",provider,"(q : Nat → Nat) (L : Nat) (ha : Admissible L q)");
 result("Foundation admissible_next",provider,"Admissible (nextWidth q L) (nextColumns q L)");
 has("carry recurrence",F,"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
 has("output definition",F,"def output (q : Nat → Nat) (i : Nat) : Nat := (q i + carry q i) % 10");
 has("backCarry definition",F,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
 has("backOutput definition",F,"def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)");
 has("nextWidth definition",F,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1");
 has("nextColumns definition",F,"def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat := if carry q L = 0 then columnSum (output q) L i else columnSum (extended q L) (L + 1) i");
 const foundationContracts=[
 ["backCarry_bounded","(q : Nat → Nat) (L i : Nat) (hq : ∀ j, j < L → q j ≤ 18)","backCarry q L i ≤ 1"],
 ["back_column_equation","(q : Nat → Nat) (L i : Nat) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L)","backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"],
 ["column_equation","(q : Nat → Nat) (i : Nat)","output q i + 10 * carry q (i + 1) = q i + carry q i"],
 ["columnSum_symmetric","(d : Nat → Nat) (L i : Nat) (hi : i < L)","columnSum d L i = columnSum d L (L - 1 - i)"]
 ];
 for(const [name,dom,res]of foundationContracts){const d=declOne(F,"theorem "+name);domain("Foundation "+name,d,dom);result("Foundation "+name,d,res);}
 const expectedBoundary="def BoundaryCorrected (u v : Nat → Nat) (r K : Nat) : Prop := v 0 = u r + 1 ∧ v (K - 1) = u r + 1 ∧ ∀ i, 0 < i → i < K - 1 → v i = u (r + i)";
 const expectedCarry="def CarryTransport (u v : Nat → Nat) (L r K : Nat) : Prop := (∀ i, 1 ≤ i → i < K → carry v i = carry u (r + i)) ∧ (∀ i, 1 ≤ i → i < K → backCarry v K i = backCarry u L (r + i)) ∧ carry v K = (u r + 1 + backCarry u L (r + 1)) / 10 ∧ (carry v K = 1 ↔ u r = 8 ∧ backCarry u L (r + 1) = 1) ∧ (carry v K = 0 ↔ u r ≤ 7 ∨ backCarry u L (r + 1) = 0)";
 const expectedOutput="def OutputTransport (u v : Nat → Nat) (L r K : Nat) : Prop := CarryTransport u v L r K ∧ (∀ i, 0 < i → i + 1 < K → v i = u (r + i) ∧ carry v i + backCarry v K (i + 1) = carry u (r + i) + backCarry u L ((r + i) + 1)) ∧ (carry v K = 0 → output v 0 = output u r ∧ (∀ i, 0 < i → i < K - 1 → output v i = output u (r + i)) ∧ output v (K - 1) = output u (L - 1 - r) + 1) ∧ (carry u L = 0 → carry v K = 0 → BoundaryCorrected (nextColumns u L) (nextColumns v K) r K)";
 bind("BoundaryCorrected exact contract",definition(C,"BoundaryCorrected","def CarryTransport"),expectedBoundary);
 bind("CarryTransport exact contract",definition(C,"CarryTransport","def OutputTransport"),expectedCarry);
 bind("OutputTransport exact contract",definition(C,"OutputTransport","private theorem terminal_scalar"),expectedOutput);
 const base="(u v : Nat → Nat) (L r K : Nat) (hu : Admissible L u) (hWidth : K + 2 * r = L) (hK : 2 ≤ K) (hShape : BoundaryCorrected u v r K) (hPorts : carry u r = 1 ∧ backCarry u L r = 0 ∧ u r ≤ 8)";
 const scalar=declOne(C,"private theorem terminal_scalar");
 const carryD=declOne(C,"private theorem corrected_crop_carry_transport");
 const digits=declOne(C,"private theorem corrected_crop_output_digits");
 const next=declOne(C,"private theorem corrected_crop_next_columns");
 const interior=declOne(C,"private theorem corrected_crop_interior_ports");
 const pub=declOne(C,"theorem corrected_crop_output_transport");
 domain("terminal scalar",scalar,"(a b : Nat) (ha : a ≤ 8) (hb : b ≤ 1)");
 result("terminal scalar",scalar,"((a + 1 + b) / 10 = 1 ↔ a = 8 ∧ b = 1) ∧ ((a + 1 + b) / 10 = 0 ↔ a ≤ 7 ∨ b = 0)");
 domain("carry transport",carryD,base);result("carry transport",carryD,"CarryTransport u v L r K");
 domain("output digits",digits,base+" (hVZero : carry v K = 0)");
 result("output digits",digits,"output v 0 = output u r ∧ (∀ i, 0 < i → i < K - 1 → output v i = output u (r + i)) ∧ output v (K - 1) = output u (L - 1 - r) + 1");
 domain("next columns",next,base+" (hUZero : carry u L = 0) (hVZero : carry v K = 0)");
 result("next columns",next,"BoundaryCorrected (nextColumns u L) (nextColumns v K) r K");
 domain("interior ports",interior,base+" (i : Nat) (hi : 0 < i ∧ i + 1 < K)");
 result("interior ports",interior,"v i = u (r + i) ∧ carry v i + backCarry v K (i + 1) = carry u (r + i) + backCarry u L ((r + i) + 1)");
 domain("public full10",pub,base);result("public full10",pub,"OutputTransport u v L r K");
 ok("public full10 arity",pub.names.length===10,pub.names);
 const shape=declOne(R,"private theorem corrected_residual_output_shape");
 const adapter=declOne(R,"theorem corrected_residual_output_transport");
 domain("shape adapter",shape,"(p u : Nat → Nat) (N r : Nat) (hResidual : CorrectedResidual p u N r)");
 result("shape adapter",shape,"let M := N - 2 * r let v := nextColumns (Crop p r) M Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1)");
 domain("public full7",adapter,"(p u : Nat → Nat) (N r : Nat) (hu : Admissible (N + 1) u) (hResidual : CorrectedResidual p u N r) (hPorts : carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧ u r ≤ 8)");
 result("public full7",adapter,"let M := N - 2 * r let v := nextColumns (Crop p r) M Admissible (M + 1) v ∧ BoundaryCorrected u v r (M + 1) ∧ OutputTransport u v (N + 1) r (M + 1)");
 ok("public full7 arity",adapter.names.length===7,adapter.names);
 bind("unchanged full7 complete declaration",adapter.header+adapter.body,(()=>{const d=declOne(R0,"theorem corrected_residual_output_transport");return d.header+d.body;})());
 bind("unchanged private shape header",shape.header,declOne(R0,"private theorem corrected_residual_output_shape").header);
 has("adjacent contract only, not proof replay",A.adjacent.raw,"def CorrectedResidual (p u : Nat → Nat) (N r : Nat) : Prop := let M := N - 2 * r 0 < M ∧ M < N ∧ Admissible M (Crop p r) ∧ carry (Crop p r) M = 1 ∧ nextColumns (Crop p r) M 0 = u r + 1 ∧ nextColumns (Crop p r) M 0 ≠ u r ∧ (∀ i, 0 < i → i < M → nextColumns (Crop p r) M i = u (r + i))");

 const common=["u","v","L","r","K","hu","hWidth","hK","hShape","hPorts"];
 invocation("carry reflected bound",carryD.body,"backCarry_bounded",["u","L","(r + 1)","hu.2.2.1"]);
 invocation("carry scalar",carryD.body,"terminal_scalar",["(u r)","(backCarry u L (r + 1))","hPorts.2.2","hBit"]);
 invocation("carry shape interior",carryD.body,"hShape.2.2",["i","(by omega)","(by omega)"]);
 invocation("carry reversed transport",carryD.body,"hShift",["(K - i)","(by omega)","(by omega)"],carryD.body.indexOf("have hBack"));
 invocation("carry end transport",carryD.body,"hShift",["(K - 1)","(by omega)","(by omega)"],carryD.body.indexOf("have hEndCarry"));
 invocation("carry terminal congruence",carryD.body,"congrArg",["(carry v)","hIndex"]);
 invocation("digits carry transport",digits.body,"corrected_crop_carry_transport",common);
 invocation("digits shape interior",digits.body,"hShape.2.2",["i","hi0","hi"]);
 invocation("digits interior carry",digits.body,"hTransport.1",["i","(by omega)","(by omega)"]);
 invocation("digits last carry",digits.body,"hTransport.1",["(K - 1)","(by omega)","(by omega)"],digits.body.indexOf("have hEndCarry"));
 invocation("digits last balance",digits.body,"column_equation",["v","(K - 1)"]);
 invocation("digits original reflected balance",digits.body,"back_column_equation",["u","L","r","hu.2.2.2.1","(by omega)"]);
 invocation("digits final congruence",digits.body,"congrArg",["(fun x : Nat => x + 1)","hOriginalOut.symm"]);
 invocation("next digits",next.body,"corrected_crop_output_digits",[...common,"hVZero"]);
 invocation("next symmetry",next.body,"columnSum_symmetric",["(output v)","K","0","(by omega)"]);
 invocation("next low digit",next.body,"hOut.2.1",["i","hi0","hi"],next.body.indexOf("have hLow"));
 invocation("next high digit",next.body,"hOut.2.1",["(K - 1 - i)","(by omega)","(by omega)"],next.body.indexOf("have hHigh"));
 invocation("interior carry transport",interior.body,"corrected_crop_carry_transport",common);
 invocation("interior exact shape",interior.body,"hShape.2.2",["i","hi.1","(by omega)"]);
 invocation("interior lower carry",interior.body,"hTransport.1",["i","(by omega)","(by omega)"]);
 invocation("interior reflected carry",interior.body,"hTransport.2.1",["(i + 1)","(by omega)","hi.2"]);
 invocation("public carry",pub.body,"corrected_crop_carry_transport",common);
 invocation("public interior",pub.body,"corrected_crop_interior_ports",[...common,"i","⟨hi0, hi⟩"]);
 invocation("public digits",pub.body,"corrected_crop_output_digits",[...common,"hVZero"]);
 invocation("public next",pub.body,"corrected_crop_next_columns",[...common,"hUZero","hVZero"]);
 invocation("shape corrected provider",shape.body,"NormalizationBridge.admissible_next",["(Crop p r)","M","hCrop"]);
 invocation("shape symmetry",shape.body,"hv.2.2.2.1",["0","(by omega)"]);
 invocation("shape interior",shape.body,"hInterior",["i","hi0","(by omega)"],shape.body.indexOf("exact hInterior"));
 invocation("adapter shape",adapter.body,"corrected_residual_output_shape",["p","u","N","r","hResidual"]);
 invocation("adapter core",adapter.body,"corrected_crop_output_transport",["u","(nextColumns (Crop p r) (N - 2 * r))","(N + 1)","r","(N - 2 * r + 1)","hu","hWidth","hK","hShape.2","hPorts"]);
 const coreAudit=declOne(A.coreAudit.raw,"example");
 domain("core audit",coreAudit,base);result("core audit",coreAudit,pub.result);
 invocation("core audit full application",coreAudit.body,"P196.Direct196Nongrowth.CorrectedCropOutputTransport.corrected_crop_output_transport",common);
 const adapterAudit=declOne(A.adapterAudit.raw,"example");
 domain("adapter audit",adapterAudit,adapter.domain);result("adapter audit",adapterAudit,adapter.result);
 invocation("adapter audit full application",adapterAudit.body,"P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport",["p","u","N","r","hu","hResidual","hPorts"]);
 has("core source axiom query",C,"#print axioms corrected_crop_output_transport");
 has("adapter source axiom query",R,"#print axioms corrected_residual_output_transport");
 has("core applied audit axiom query",A.coreAudit.raw,"#print axioms P196.Direct196Nongrowth.CorrectedCropOutputTransport.corrected_crop_output_transport");
 has("adapter applied audit axiom query",A.adapterAudit.raw,"#print axioms P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport");
 has("carry base changes only compensated input",carryD.body,"have hFirst : carry v 1 = carry u (r + 1) := by change (v 0 + 0) / 10 = (u r + carry u r) / 10 simp only [hShape.1, hPorts.1, Nat.add_zero]");
 has("carry induction starts at one",carryD.body,"induction i with | zero => intro hi0 _hi omega | succ i ih => intro _hi0 hi by_cases hz : i = 0");
 has("carry induction zero successor",carryD.body,"simpa only [hz, Nat.zero_add] using hFirst");
 has("carry induction exact predecessor",carryD.body,"have hPrev := ih (by omega) (by omega)");
 has("carry induction recurrence congruence",carryD.body,"change (v i + carry v i) / 10 = (u (r + i) + carry u (r + i)) / 10 rw [hAt, hPrev]");
 has("carry reflected index identity",carryD.body,"have hIndex : r + (K - i) = L - (r + i) := by omega");
 has("carry endpoint index identity",carryD.body,"have hIndex : r + (K - 1) = L - (r + 1) := by omega");
 has("carry terminal exact recurrence",carryD.body,"_ = (v (K - 1) + carry v (K - 1)) / 10 := rfl");
 has("carry outputs preserve both iff branches",carryD.body,"refine ⟨hShift, hBack, hTerminal, ?_, ?_⟩ · rw [hTerminal] exact hScalar.1 · rw [hTerminal] exact hScalar.2");
 has("digits compensated first modulus",digits.body,"change (v 0 + 0) % 10 = (u r + carry u r) % 10 simp only [hShape.1, hPorts.1, Nat.add_zero]");
 has("digits interior modulus congruence",digits.body,"change (v i + carry v i) % 10 = (u (r + i) + carry u (r + i)) % 10 rw [hAt, hCarry]");
 has("digits crop terminal uses explicit nongrowth",digits.body,"simpa only [hKStep, hVZero, Nat.mul_zero, Nat.add_zero, hShape.2.1, hEndCarry] using hCropEq");
 has("digits original mirror uses zero current back",digits.body,"simpa only [backOutput, hPorts.2.1, Nat.mul_zero, Nat.add_zero] using hOriginalEq");
 has("digits last correction is plus one",digits.body,"_ = (u r + backCarry u L (r + 1)) + 1 := by omega");
 has("next first uses both nongrowth clocks",next.body,"simp only [nextColumns, hVZero, hUZero, ite_true, columnSum, reflected, Nat.sub_zero]");
 has("next last uses output symmetry",next.body,"simpa only [nextColumns, hVZero, ite_true, Nat.sub_zero] using hSym.symm");
 has("next mirrored interior exact identity",next.body,"have hIndex : r + (K - 1 - i) = L - 1 - (r + i) := by omega");
 has("next interior uses both nongrowth clocks",next.body,"simp only [nextColumns, hVZero, hUZero, ite_true, columnSum, reflected] rw [hLow, hHigh, hIndex]");
 has("interior guard-input sum only local",interior.body,"(by omega) hi.2]");
 has("public output transport combines four fields",pub.body,"refine ⟨corrected_crop_carry_transport u v L r K hu hWidth hK hShape hPorts, ?_, ?_, ?_⟩");
 has("public next clocks remain introduced premises",pub.body,"intro hUZero hVZero exact corrected_crop_next_columns");
 has("shape retained residual unpacking",shape.body,"obtain ⟨hM, _hSmaller, hCrop, hGrow, hFirst, _hChanged, hInterior⟩ := hResidual");
 has("shape width chosen from proved crop growth",shape.body,"simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using h");
 has("shape last endpoint comes from admissible symmetry",shape.body,"simp only [Nat.sub_zero] at hSym exact hSym.symm.trans hFirst");
 has("shape proof retains bounded interior",shape.body,"intro i hi0 hi exact hInterior i hi0 (by omega)");
 has("adapter positivity projected not assumed",adapter.body,"have hPositive : 0 < N - 2 * r := hResidual.1");
 has("adapter room derived",adapter.body,"have hRoom : 2 * r < N := by omega");
 has("adapter width derived",adapter.body,"have hWidth : (N - 2 * r + 1) + 2 * r = N + 1 := by omega");
 has("adapter distinct endpoints derived",adapter.body,"have hK : 2 ≤ N - 2 * r + 1 := by omega");
 has("adapter three exact returned contracts",adapter.body,"refine ⟨hShape.1, hShape.2, ?_⟩");

 function P(x){if(typeof x==="number")return x===0?{}:{$:x};return {...x};}
 function add(...xs){const z={};for(const x of xs)for(const[k,v]of Object.entries(P(x)))z[k]=(z[k]||0)+v;for(const k of Object.keys(z))if(z[k]===0)delete z[k];return z;}
 function mul(n,x){return Object.fromEntries(Object.entries(P(x)).map(([k,v])=>[k,n*v]).filter(([,v])=>v!==0));}
 function sub(x,y){return add(x,mul(-1,y));}
 function equalPoly(x,y){return Object.keys(sub(x,y)).length===0;}
 function eqCert(label,lhs,rhs,domain){const pass=equalPoly(lhs,rhs);ok("affine "+label,pass,{lhs,rhs,domain});certificates.push({kind:"unbounded_affine_identity",label,lhs,rhs,domain});}
 function geCert(label,value,domain){const pass=Object.values(value).every(x=>Number.isInteger(x)&&x>=0);ok("affine "+label,pass,{nonnegativePolynomial:value,domain});certificates.push({kind:"unbounded_nonnegative_nat_polynomial",label,value,domain});}
 function natSub(label,a,b,domain){const v=sub(a,b);geCert(label+" Nat subtraction has no truncation",v,domain);return v;}
 const rr={r:1},xx={x:1},yy={y:1},bb={b:1};
 {
  const i=add(xx,1),K=add(i,yy,1),L=add(K,mul(2,rr));
  const dom="r,x,y range over Nat; i=x+1, K=i+y+1, L=K+2r; exhaustive 1<=i<K";
  const km=natSub("back index K-i",K,i,dom);
  const ri=add(rr,i),mirror=natSub("back index L-(r+i)",L,ri,dom);
  eqCert("back carry index",add(rr,km),mirror,dom);
  geCert("reversed carry index >=1",sub(km,1),dom);
  geCert("reversed carry index <K",sub(sub(K,1),km),dom);
 }
 {
  const K=add(xx,2),L=add(K,mul(2,rr)),dom="r,x range over Nat; K=x+2, L=K+2r; exhaustive K>=2";
  const last=natSub("last index K-1",K,1,dom);
  const back=natSub("last index L-(r+1)",L,add(rr,1),dom);
  eqCert("last carry mirror",add(rr,last),back,dom);
  eqCert("last successor equals K",add(last,1),K,dom);
  geCert("last carry index >=1",sub(last,1),dom);
  geCert("last carry index <K",sub(sub(K,1),last),dom);
  geCert("r in original word",sub(sub(L,1),rr),dom);
  geCert("r+1 within original word",sub(sub(L,1),add(rr,1)),dom);
  geCert("zero index in cropped word",sub(K,1),dom);
 }
 {
  const i=add(xx,1),K=add(i,yy,2),L=add(K,mul(2,rr));
  const dom="r,x,y range over Nat; i=x+1, K=i+y+2, L=K+2r; exhaustive 0<i<K-1";
  const last=natSub("interior K-1",K,1,dom);
  const reflected=natSub("interior K-1-i",last,i,dom);
  const Llast=natSub("interior L-1",L,1,dom);
  const mirror=natSub("interior L-1-(r+i)",Llast,add(rr,i),dom);
  eqCert("interior reflected target",add(rr,reflected),mirror,dom);
  geCert("interior reflection positive",sub(reflected,1),dom);
  geCert("interior reflection below K-1",sub(sub(last,1),reflected),dom);
  geCert("interior induction predecessor >=1",sub(i,1),dom);
  geCert("interior induction predecessor below K",sub(sub(K,1),i),dom);
  geCert("interior shape predecessor below K-1",sub(sub(last,1),i),dom);
  geCert("interior next carry index >=1",sub(add(i,1),1),dom);
  geCert("interior next carry index below K",sub(sub(K,1),add(i,1)),dom);
  eqCert("associative next target",add(add(rr,i),1),add(rr,add(i,1)),dom);
 }
 {
  const M=add(xx,1),N=add(mul(2,rr),M),K=add(M,1);
  const dom="r,x range over Nat; M=x+1, N=2r+M, K=M+1; exhaustive positive N-2r";
  const remaining=natSub("adapter N-2r",N,mul(2,rr),dom);
  eqCert("adapter cropped width",remaining,M,dom);
  eqCert("adapter output width",add(K,mul(2,rr)),add(N,1),dom);
  geCert("adapter K>=2",sub(K,2),dom);
  geCert("adapter derived 2r<N",sub(sub(N,1),mul(2,rr)),dom);
  eqCert("adapter output last index",natSub("adapter K-1",K,1,dom),M,dom);
 }
 {
  const dom="a,b,f range over Nat; exact output equations are hypotheses";
  const a={a:1},b={b:1},f={f:1};
  eqCert("endpoint addition commutes",add(a,1,b),add(add(a,b),1),dom);
  eqCert("following outer correction",add(f,add(a,b,1)),add(add(f,a,b),1),dom);
 }
 const scalarRows=[];
 for(let a=0;a<=8;a++)for(let b=0;b<=1;b++){
  const q=Math.floor((a+1+b)/10);
  const one=(q===1)===(a===8&&b===1),zero=(q===0)===(a<=7||b===0);
  ok("terminal exact quotient a="+a+" b="+b,one&&zero&&q>=0&&q<=1,{a,b,numerator:a+1+b,quotient:q,one,zero});
  scalarRows.push({a,b,quotient:q,terminalOne:a===8&&b===1,terminalZero:a<=7||b===0});
 }
 certificates.push({kind:"complete_bounded_Nat_quotient",label:"terminal scalar two iff",domain:"a in0..8 and b in0..1",rows:scalarRows,count:18});
 findings.push(
  {id:1,result:"Exact full10 and full7 public types and fully applied audits preserved; new source qualifications explicit."},
  {id:2,result:"Reviewer386 adjacent A-crop and actual-consumer authorship disclosed; those proofs receive no independent peer credit here."},
  {id:3,result:"K>=2 remains explicit in the generic theorem and derives internally from positive cropped predecessor width in the adapter."},
  {id:4,result:"The carry comparison starts at index1; initial lower carry1 is compensated by the increased first endpoint."},
  {id:5,result:"The single new carry induction uses only interior shape, the previous carry equality and the defining recurrence."},
  {id:6,result:"All mirror indices stay in range under K+2r=L; no total function equality or tail equality is used."},
  {id:7,result:"Terminal carry equals (u_r+1+backU(r+1))/10; both exact terminal branches remain in the contract."},
  {id:8,result:"The 18 bounded scalar assignments cover the full finite domain of the two terminal iff statements; no ancestor classifier was rerun."},
  {id:9,result:"Cropped output first/interior digits equal the original; its last digit is exactly original reflected output plus1 under crop nongrowth."},
  {id:10,result:"Following-row BoundaryCorrected explicitly needs both original and cropped nongrowth. Neither is inferred by the generic core."},
  {id:11,result:"Only strictly interior current guard-input sums are transported. No universal following guard or full orbit reset is claimed."},
  {id:12,result:"Adapter output admissibility follows the existing fully qualified NormalizationBridge.admissible_next and retained crop growth."},
  {id:13,result:"Single call qualification has an exact whole-source forward/inverse; original unqualified e274 static finding is preserved without a native failure claim."},
  {id:14,result:"All after-reflected choices are retained; no endpoint branch or terminal exception is silently removed."},
  {id:15,result:"All review checks are source/API and exact arithmetic checks. Lean compilation, replay and audit execution are absent."},
  {id:16,result:"Historical author236 and adjacent383/407/178 comparisons were not rerun; dependency status is not promoted."}
 );
 return{
  schema:"independent-corrected-crop-output-review-report-v1",
  status:"PASS_SOURCE_ONLY_UNCOMPILED",
  reviewer:I.reviewer,sourceAuthor:I.sourceAuthor,
  selected:{core:A.core.pin,coreAudit:A.coreAudit.pin,adapter:A.adapterR1.pin,adapterAudit:A.adapterAudit.pin},
  supersededAdapter:A.adapter.pin,
  authorshipDisclosure:I.authorshipDisclosure,
  metrics:{checks:checks.length,findings:findings.length,calls:calls.length,arguments:calls.reduce((n,c)=>n+c.arity,0),affineCertificates:certificates.filter(x=>x.kind!=="complete_bounded_Nat_quotient").length,finiteQuotientCertificates:1,finiteQuotientCases:18,sourceChangesByReviewer:0,native:0,ancestorReplay:0},
  findings,checks,calls,certificates,
  sourceFinding:A.finding.pin,sourceRepair:A.repairDelta.pin,sourceRepairBinding:A.repairBinding.pin,
  qualifications:["Not a Lean compile or proof-kernel check.","Public adapter statement unchanged by author namespace repair.","Adjacent A-crop/source proof status retained; no independent review of reviewer-authored dependencies.","Native execution remains with365 and existing admission procedures."]
 };
}
