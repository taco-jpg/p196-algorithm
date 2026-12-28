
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
 function ok(label,condition,detail){if(!condition){const e=new Error(label);e.partial={checks:checks.length,calls:calls.length,certificates:certificates.length,detail};throw e;}checks.push({label,status:"PASS",...(detail===undefined?{}:{detail})});}
 function bind(label,a,b){ok(label,compact(a)===compact(b),{actual:a,expected:b});}
 function has(label,s,part){ok(label,compact(s).includes(compact(part)),part);}
 function declOne(s,marker){
  const p=s.indexOf(marker);if(p<0)throw Error("missing "+marker);
  const t=s.slice(p),n=t.slice(marker.length).search(/\n(?:private theorem |theorem |#print axioms |end )/);
  return decl(n<0?t:t.slice(0,marker.length+n),marker);
 }
 function typed(label,d,domain,result,names){
  bind(label+" domain",d.domain,domain);bind(label+" result",d.result,result);
  ok(label+" ordered arguments",JSON.stringify(d.names)===JSON.stringify(names),d.names);
 }
 function invocation(label,body,name,expected,start=0){
  const a=args(body,name,expected.length,start);for(let i=0;i<expected.length;i++)bind(label+" operand"+(i+1),a.out[i],expected[i]);
  calls.push({label,name,arity:expected.length,arguments:a.out});
 }
 function definition(s,name,next){
  const p=s.indexOf("def "+name),q=s.indexOf("\n"+next,p);if(p<0||q<0)throw Error("definition boundary "+name);return s.slice(p,q).trim();
 }
 const A=I.artifacts,C=A.core.raw,B=A.consumer.raw,F=A.foundation.raw;
 for(const[key,x]of Object.entries(A)){
  const bytes=utf8(x.raw);ok(key+" Git identity",gitBlob(bytes)===x.pin.git_blob,x.pin.git_blob);
  ok(key+" byte count",bytes.length===x.pin.bytes,x.pin.bytes);
  ok(key+" SHA256",sha256(bytes)===x.pin.sha256,x.pin.sha256);
 }
 ok("review ownership and adjacent disclosure",I.reviewer===386&&I.sourceAuthor===370&&I.authorshipDisclosure.includes("not independently re-reviewed"),I.authorshipDisclosure);
 ok("no replay/native/source mutation",Object.values(I.exclusions).every(v=>v===0),I.exclusions);
 bind("core sole Foundation import",C.match(/^import .+$/gm).join("\n"),"import P196.Foundations.LychrelDigitSums");
 bind("consumer exact imports",B.match(/^import .+$/gm).join("\n"),"import P196.Direct196Nongrowth.CorrectedSecondClock\nimport P196.Direct196Nongrowth.K3NotNineFifteenIncomingLower");
 ok("no proof holes or added axioms",![C,B,A.coreAudit.raw,A.consumerAudit.raw].some(s=>/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(s).replace(/#print axioms[^\n]*/g,""))));
 has("core namespace",C,"namespace P196.Direct196Nongrowth.CorrectedSecondClock");
 has("consumer namespace",B,"namespace P196.Direct196Nongrowth.EvenResidualSecondClock");
 const split=definition(C,"SecondClockSplit","theorem corrected_second_clock");
 bind("complete SecondClockSplit contract",split,
 "def SecondClockSplit (u v : Nat → Nat) (L r K : Nat) : Prop := v 0 = 2 * u r + 2 + carry u (L - (r + 1)) ∧ carry v K = (2 * u r + 2 + carry u (L - (r + 1)) + carry v (K - 1)) / 10 ∧ (carry v K = 1 ↔ 4 ≤ u r ∨ (u r = 3 ∧ carry u (L - (r + 1)) = 1 ∧ carry v (K - 1) = 1)) ∧ (carry v K = 0 ↔ u r ≤ 2 ∨ (u r = 3 ∧ (carry u (L - (r + 1)) = 0 ∨ carry v (K - 1) = 0)))");
 const core=declOne(C,"theorem corrected_second_clock");
 const coreDom="(u v : Nat → Nat) (L r K : Nat) (hu : Admissible L u) (hv : Admissible K v) (hRoom : r < L) (hUZero : carry u L = 0) (hLow : carry u r = 1) (hSmall : u r ≤ 8) (hBoundary : v 0 = nextColumns u L r + 1)";
 typed("core full12",core,coreDom,"SecondClockSplit u v L r K",["u","v","L","r","K","hu","hv","hRoom","hUZero","hLow","hSmall","hBoundary"]);
 const consumer=declOne(B,"theorem even_residual_second_clock");
 const consumerDom="(a u : Nat → Nat) (N j r : Nat) (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0) (hEven : EvenResidual a u N j r) (hCrop : CroppedNongrowingOutput a u N r)";
 const consumerResult="EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧ let M := N - 2 * r let v := nextColumns (Crop a r) M SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)";
 typed("consumer full9",consumer,consumerDom,consumerResult,["a","u","N","j","r","hu","hUZero","hEven","hCrop"]);
 const folded=declOne(F,"theorem folded_emission_no_overflow");
 typed("existing folded emission",folded,"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0)",
 "nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",["q","L","i","hi","hs","hc"]);
 const fp=F.indexOf("theorem folded_emission_no_overflow"),fns=F.lastIndexOf("namespace FoldedDecimal",fp);
 ok("folded provider correctly opened",fns>=0&&!/\nend FoldedDecimal\b/.test(F.slice(fns,fp))&&C.includes("open DecimalDigits FoldedDecimal "),{fns,fp});
 const cb=declOne(F,"theorem carry_bounded");
 typed("existing carry bound",cb,"(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18)","∀ i, i ≤ L → carry q i ≤ 1",["q","L","hq"]);
 const an=declOne(F,"theorem admissible_next");
 typed("existing admissibility",an,"(q : Nat → Nat) (L : Nat) (ha : Admissible L q)","Admissible (nextWidth q L) (nextColumns q L)",["q","L","ha"]);
 const ap=F.indexOf("theorem admissible_next"),ans=F.lastIndexOf("namespace NormalizationBridge",ap);
 ok("admissibility provider qualified",ans>=0&&!/\nend NormalizationBridge\b/.test(F.slice(ans,ap))&&consumer.body.includes("NormalizationBridge.admissible_next"),{ans,ap});
 has("carry recurrence fixed",F,"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
 has("Admissible exact finite bounds and symmetry",F,"def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
 has("nextWidth fixed",F,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1");
 invocation("original mirrored carry bound",core.body,"carry_bounded",["u","L","hu.2.2.1","(L - (r + 1))","(Nat.sub_le _ _)"]);
 invocation("original folded emission",core.body,"folded_emission_no_overflow",["u","L","r","hRoom","hu.2.2.2.1","hUZero"]);
 invocation("new row endpoint symmetry",core.body,"hv.2.2.2.1",["0","hK"]);
 invocation("terminal index congruence",core.body,"congrArg",["(carry v)","hStep"]);
 invocation("new row terminal end carry bound",core.body,"carry_bounded",["v","K","hv.2.2.1","(K - 1)","(Nat.sub_le _ _)"],core.body.indexOf("have hEndBit"));
 invocation("new row outer coefficient bound",core.body,"hv.2.2.1",["0","hK"],core.body.indexOf("have hFrontBound"));
 invocation("consumer next-row admissibility",consumer.body,"NormalizationBridge.admissible_next",["v","(M + 1)","hv"]);
 invocation("consumer core full12",consumer.body,"corrected_second_clock",["u","(nextColumns v (M + 1))","(N + 1)","r","(M + 1)","hu","hw","(by omega)","hUZero","hLow","hSmall","hNextShape.1"]);
 const ca=declOne(A.coreAudit.raw,"example"),ba=declOne(A.consumerAudit.raw,"example");
 typed("core audit full12",ca,coreDom,core.result,core.names);
 typed("consumer audit full9",ba,consumerDom,consumerResult,consumer.names);
 invocation("core full audit application",ca.body,"corrected_second_clock",core.names);
 invocation("consumer full audit application",ba.body,"even_residual_second_clock",consumer.names);
 has("core source axiom query",C,"#print axioms corrected_second_clock");
 has("core audit axiom query",A.coreAudit.raw,"#print axioms P196.Direct196Nongrowth.CorrectedSecondClock.corrected_second_clock");
 has("consumer source axiom query",B,"#print axioms even_residual_second_clock");
 has("consumer audit axiom query",A.consumerAudit.raw,"#print axioms P196.Direct196Nongrowth.EvenResidualSecondClock.even_residual_second_clock");

 const evenDef=definition(A.evenResidual.raw,"EvenResidual","private theorem admissible_crop");
 const evenBody=evenDef.slice(evenDef.indexOf(":=")+2).trim(),evenFields=spine(prop(evenBody));
 ok("retained EvenResidual has12 fields",evenFields.length===12,evenFields.map(x=>x.raw));
 bind("EvenResidual field2 small",evenFields[1].raw,"u r ≤ 8");
 bind("EvenResidual field3 incoming carry",evenFields[2].raw,"carry u r = 1");
 bind("EvenResidual field11 room",evenFields[10].raw,"2 * r < N");
 bind("EvenResidual both return locations",evenFields[0].raw,"r = j + 1 ∨ r = j + 2");
 const cropDef=definition(A.actual590.raw,"CroppedNongrowingOutput","theorem ");
 has("fixed actual590 crop width",cropDef,"let M := N - 2 * r");
 has("fixed actual590 crop row",cropDef,"let v := nextColumns (P196.Direct196Nongrowth.UniformEvenResidual.Crop a r) M");
 const cropBody=cropDef.slice(cropDef.indexOf("Admissible (M + 1) v")),cropFields=spine(prop(cropBody));
 ok("retained crop output has5 fields",cropFields.length===5,cropFields.map(x=>x.raw));
 bind("crop field1 admissibility",cropFields[0].raw,"Admissible (M + 1) v");
 bind("crop field4 nongrowth",cropFields[3].raw,"carry v (M + 1) = 0");
 bind("crop field5 next corrected shape",cropFields[4].raw,"P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)");
 has("BoundaryCorrected first projection exact",A.outputCore.raw,"def BoundaryCorrected (u v : Nat → Nat) (r K : Nat) : Prop := v 0 = u r + 1 ∧ v (K - 1) = u r + 1 ∧ ∀ i, 0 < i → i < K - 1 → v i = u (r + i)");
 has("consumer retains whole two results before unpacking",consumer.body,"refine ⟨hEven, hCrop, ?_⟩");
 has("consumer exact EvenResidual projections",consumer.body,"rcases hEven with ⟨_, hSmall, hLow, _, _, _, _, _, _, _, hRoom, _⟩");
 has("consumer exact crop projections",consumer.body,"rcases hCrop with ⟨hv, _, _, hVZero, hNextShape⟩");
 has("consumer width from retained nongrowth",consumer.body,"simpa only [nextWidth, hVZero, if_true] using NormalizationBridge.admissible_next v (M + 1) hv");
 has("consumer same crop alias",consumer.body,"let M := N - 2 * r let v := nextColumns (Crop a r) M");
 has("consumer exact target",consumer.body,"change SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)");
 has("core mirror index",core.body,"have hIndex : L - 1 - r = L - (r + 1) := by omega");
 has("core rewrite same low and reflected index",core.body,"rw [hIndex, hLow] at hEmit");
 has("core outer exact derived statement",core.body,"have hFront : v 0 = 2 * u r + 2 + carry u (L - (r + 1)) := by omega");
 has("core positive width from admissibility",core.body,"have hK : 0 < K := hv.1");
 has("core endpoint symmetry orientation",core.body,"simpa only [Nat.sub_zero] using h.symm");
 has("core step identity",core.body,"have hStep : K = (K - 1) + 1 := by omega");
 has("core terminal recurrence",core.body,"_ = (v (K - 1) + carry v (K - 1)) / 10 := rfl");
 has("core terminal exact outer substitution",core.body,"rw [hLast, hFront]");
 has("core both iff results retain same terminal equation",core.body,"refine ⟨hFront, hTerminal, ?_, ?_⟩ · rw [hTerminal] omega · rw [hTerminal] omega");
 ok("consumer has no guard premise",!consumer.domain.includes("Guard")&&!consumer.domain.includes("guard"));
 ok("core has no extra endpoint phase premise",!core.domain.includes("hEndBit")&&!core.domain.includes("backCarry")&&!core.domain.includes("2 ≤ K"));
 function P(x){return typeof x==="number"?(x===0?{}:{$:x}):{...x};}
 function add(...xs){const z={};for(const x of xs)for(const[k,v]of Object.entries(P(x)))z[k]=(z[k]||0)+v;for(const k of Object.keys(z))if(z[k]===0)delete z[k];return z;}
 function mul(n,x){return Object.fromEntries(Object.entries(P(x)).map(([k,v])=>[k,n*v]).filter(([,v])=>v!==0));}
 function sub(a,b){return add(a,mul(-1,b));}
 function eqCert(label,lhs,rhs,domain){ok("affine "+label,Object.keys(sub(lhs,rhs)).length===0,{lhs,rhs,domain});certificates.push({kind:"unbounded_affine_identity",label,lhs,rhs,domain});}
 function geCert(label,p,domain){ok("affine "+label,Object.values(p).every(v=>Number.isInteger(v)&&v>=0),{nonnegative:p,domain});certificates.push({kind:"unbounded_nat_nonnegative",label,polynomial:p,domain});}
 function ns(label,a,b,domain){const d=sub(a,b);geCert(label+" no Nat truncation",d,domain);return d;}
 const r={r:1},x={x:1};
 {
  const L=add(r,x,1),domain="r,x range over Nat; L=r+x+1; exhaustive r<L";
  const lm=ns("original L-1",L,1,domain);
  const left=ns("original L-1-r",lm,r,domain),right=ns("original L-(r+1)",L,add(r,1),domain);
  eqCert("same mirror carry index",left,right,domain);
  geCert("mirror carry index <=L",sub(L,right),domain);
 }
 {
  const K=add(x,1),domain="x ranges over Nat; K=x+1; exhaustive positive K including K=1";
  const end=ns("new row K-1",K,1,domain);
  eqCert("terminal successor",add(end,1),K,domain);
  geCert("end carry index <=K",sub(K,end),domain);
  geCert("zero in new row",sub(K,1),domain);
 }
 {
  const N=add(mul(2,r),x,1),domain="r,x range over Nat; N=2r+x+1; exhaustive EvenResidual room2r<N";
  const M=ns("consumer N-2r",N,mul(2,r),domain);
  geCert("consumer r<N+1",sub(sub(add(N,1),1),r),domain);
  geCert("consumer positive crop output width",M,domain);
  eqCert("consumer SAME width identity",add(M,1,mul(2,r)),add(N,1),domain);
 }
 {
  const a={a:1},b={b:1},domain="a,b are arbitrary Nat; folded residues already normalized under supplied bounds";
  eqCert("outer endpoint plus one",add(add(a,1),add(a,b),1),add(mul(2,a),2,b),domain);
 }
 const foldedRows=[],clockRows=[],excluded=[];
 for(let a=0;a<=8;a++)for(let b=0;b<=1;b++){
  const next=(a+1)%10+(a+b)%10,front=next+1;
  ok("folded outer a="+a+" b="+b,front===2*a+2+b&&a+1<10&&a+b<10,{a,b,next,front});
  foldedRows.push({a,b,next,front});
  for(let c=0;c<=1;c++){
   if(front>18){excluded.push({a,b,c,front,reason:"Contradicts explicit admissibility v0<=18"});continue;}
   const terminal=Math.floor((front+c)/10),growth=a>=4||(a===3&&b===1&&c===1),zero=a<=2||(a===3&&(b===0||c===0));
   ok("second clock a="+a+" b="+b+" c="+c,(terminal===1)===growth&&(terminal===0)===zero&&terminal>=0&&terminal<=1&&growth!==zero,{a,b,c,front,terminal,growth,zero});
   clockRows.push({a,b,c,front,terminal,growth,zero});
  }
 }
 ok("complete bounded scalar domain",foldedRows.length===18&&clockRows.length+excluded.length===36&&clockRows.length===34&&excluded.length===2,{folded:foldedRows.length,admissibleClock:clockRows.length,excluded:excluded.length});
 certificates.push({kind:"complete_bounded_Nat_residue",label:"outer coefficient from exact no-overflow emission",domain:"a in0..8,b in0..1",rows:foldedRows});
 certificates.push({kind:"complete_bounded_Nat_quotient",label:"terminal growth/zero exhaustive iff",domain:"a in0..8,b,c in0..1,2a+2+b<=18",rows:clockRows,inadmissibleRows:excluded});
 findings.push(
  {id:1,result:"Full12 and full9 types and their complete applied audits match the frozen source."},
  {id:2,result:"Adjacent386 A-crop/actual590 authorship is disclosed; only the two Root370 proofs receive independent credit."},
  {id:3,result:"The original reflected carry index is exact; no crop-boundary or current-back assumption is added."},
  {id:4,result:"No-overflow emission, incoming carry1 and u_r<=8 give outer coefficient2u_r+2+a with both residues unchanged."},
  {id:5,result:"New-row admissibility supplies positive width, endpoint symmetry, outer bound18 and end carry bound1."},
  {id:6,result:"The terminal formula remains valid for K=1 as well; no unnecessary distinct-endpoint hypothesis is added."},
  {id:7,result:"Growth iff u_r>=4 or the exact u_r3/a1/end1 exceptional case; zero iff the complementary stated cases."},
  {id:8,result:"All34 admissible bounded assignments satisfy both iff statements. The other2 violate the explicitly supplied new-row outer bound."},
  {id:9,result:"Consumer preserves whole EvenResidual and CroppedNongrowingOutput before projection, on the SAME a,N,j,r."},
  {id:10,result:"Consumer room follows2r<N, and next-row admissibility follows retained cropped-output nongrowth via qualified existing admissible_next."},
  {id:11,result:"No original or future guard, new orbit assertion or automatic inheritance of three nongrowth clocks appears."},
  {id:12,result:"One new independent source/API/arithmetic comparison; no adjacent proof, author suite, classifier or native replay."}
 );
 return{
  schema:"reviewer386-corrected-second-clock-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
  reviewer:386,sourceAuthor:370,selected:{core:A.core.pin,coreAudit:A.coreAudit.pin,consumer:A.consumer.pin,consumerAudit:A.consumerAudit.pin},
  metrics:{checks:checks.length,findings:findings.length,calls:calls.length,arguments:calls.reduce((n,c)=>n+c.arity,0),affineCertificates:certificates.filter(c=>c.kind.startsWith("unbounded")).length,finiteCertificates:2,foldedCases:18,admissibleClockCases:34,explicitlyInadmissibleClockCases:2,sourceEdits:0,native:0,ancestorReplay:0},
  authorshipDisclosure:I.authorshipDisclosure,findings,checks,calls,certificates,
  qualifications:["Source/API and exact arithmetic review; not Lean compilation or proof-kernel acceptance.","Adjacent reviewer-authored contracts are reused without independent proof credit.","Both growth/zero alternatives remain; no further cropped clock or guard is inferred.","Root author status at intake is recorded separately; no author checker was run."]
 };
}
