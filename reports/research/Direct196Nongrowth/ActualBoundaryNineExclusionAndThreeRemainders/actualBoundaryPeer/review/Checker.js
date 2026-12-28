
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
 const checks=[],calls=[],certificates=[],finite=[];
 function check(label,ok,details=null){if(!ok)throw Object.assign(Error(label),{checked:checks.length,checks,details});checks.push({label,pass:true,details});}
 function eq(label,a,b){check(label,compact(a)===compact(b),{actual:a,expected:b});}
 function pin(label,f,sha){const b=utf8(f.raw);check(label+" Git",gitBlob(b)===sha);check(label+" bytes",b.length===f.pin.bytes);check(label+" SHA256",sha256(b)===f.pin.sha256);}
 function Dec(s,marker,from=0){
  s=trimComments(s);const p=s.indexOf(marker,from);check("declaration "+marker,p>=0);
  const tail=s.slice(p+marker.length),n=tail.search(/\n(?:private theorem |theorem |def |abbrev |structure |#print axioms |namespace |end )/);
  const t=n<0?tail:tail.slice(0,n),c=topAt(t,":"),a=topAt(t,":=");
  check("header delimiter "+marker,c>=0&&a>c);
  const domain=t.slice(0,c).trim();return{marker,domain,result:t.slice(c+1,a).trim(),body:t.slice(a+2).trim(),...binders(domain)};
 }
 function header(label,d,expected,result=null){
  check(label+" arity",d.names.length===expected.length);
  expected.forEach(([n,t],i)=>{check(label+" name"+(i+1),d.names[i]===n);eq(label+" "+n+" type",d.groups.find(g=>g.names.includes(n)).type,t);});
  if(result!==null)eq(label+" result",d.result,result);
 }
 function has(label,s,t){check(label,compact(s).includes(compact(t)));}
 function typedCall(label,body,name,expected,providerArity=null,start=0){
  const r=args(body,name,expected.length,start);expected.forEach((e,i)=>eq(label+" arg"+(i+1),r.out[i],e));
  if(providerArity!==null)check(label+" full provider arity",providerArity===expected.length);
  calls.push({label,callee:name,operands:r.out,provider_arity:providerArity});return r.after;
 }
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
 const expectedPins={
 first:"510fde457ecef7c872c5641fc7ebc75afe944e1f",firstAudit:"0139512ff9d42098837972cffb0e720f0236b254",
 nine:"9682d570d4efe67fdc9f13b9bea3adc690c0bad3",nineAudit:"6fad6b4a12e11b7c3152af6be057156317225de3",
 rank:"991209025fbca6af6f7a0134dd63db441a88e1fa",rankAudit:"a1e834c6d6a60ad196cea2c2ed4550f8a7a59523",
 parent:"5bf2cb62ebc508093d13660e463164b096285ad1",parentAudit:"f032e73f16974f1ef70208c03a7a6e10f2e265a5",
 fifthHistory:"a49c0418ac1d9047f4f7da4de62af645c0a6e8d4",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
 earlierHistory:"eb44e079637e0ea67995afea6b423334a31262a6",prefixObstruction:"bddb63494cb05566e4013ecc37bb0ad00c35c7d6",
 originalSpec:"4749801f652b40fedc027afc362357cec565e5c9",actualBridge:"bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
 table:"49dd5e64510ef8279e6c860266a7777728c9bf38",tableAudit:"ee15ff5c5c8ecdbf7cda1a1afd43e3dd63ce64c0",
 rank_neighbor:"4135c0aaf007b16ba82108f86352caa6add743ee",rank_grandparent:"4ad181210a22a582df372aa97ce070e52e7c52a6",
 rank_earlier:"85a538837b8a211fca4c8a3357781cf8473a3860",rank_inverse:"c9ba79545ec486297946c418014190f1e6f3a1f0",rank_certificate:"ad2f0d745b82ac796e7008894254f753ee396817"
 };
 for(const[k,sha]of Object.entries(expectedPins))pin(k,F[k],sha);
 for(const k of["first","firstAudit","nine","nineAudit","rank","rankAudit"]){
  const s=trimComments(F[k].raw);
  check(k+" no proof hole/new axiom",!/\b(?:sorry|admit|axiom|unsafe|opaque|native_decide)\b/.test(s));
  check(k+" explicit autoImplicit",s.includes("set_option autoImplicit false"));
  check(k+" axiom query present",s.includes("#print axioms "));
 }
 function imports(k,expected){check(k+" import list",JSON.stringify([...F[k].raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(expected));}
 imports("first",["P196.Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory","P196.Direct196Nongrowth.FifthBoundaryPredecessors","P196.Agent104P620Witness.ActualPrefix"]);
 imports("nine",["P196.Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier","P196.Direct196Nongrowth.BoundaryNineRankReuse"]);
 imports("rank",["P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]);
 has("first correct namespace",F.first.raw,"namespace Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier");
 has("nine correct namespace",F.nine.raw,"namespace Direct196Nongrowth.K3NotNineFifteenSixteenFifthNotNine");
 has("rank correct namespace",F.rank.raw,"namespace P196.Direct196Nongrowth.BoundaryNineRankReuse");
 const parent=Dec(F.parent.raw,"theorem global_not_nine_fifteen_sixteen_fifth_history");
 const first=Dec(F.first.raw,"theorem global_not_nine_fifteen_sixteen_boundary_earlier");
 const nine=Dec(F.nine.raw,"theorem global_not_nine_fifteen_sixteen_fifth_not_nine");
 const firstAudit=Dec(F.firstAudit.raw,"example"),nineAudit=Dec(F.nineAudit.raw,"example");
 const orig8=[["t","Nat"],["ell","Nat"],["W","Nat"],["d","Nat → Nat"],["e","Nat → Nat"],["g","Nat → Nat"],["hCommon","CommonFrame t ell d"],["hK3","K3NotNine t ell W d e g"]];
 header("first original8",first,orig8);header("nine original8",nine,orig8);
 eq("first domain original parent",first.domain,parent.domain);eq("nine domain original parent",nine.domain,parent.domain);
 for(const[label,a,d]of[["first",firstAudit,first],["nine",nineAudit,nine]]){eq(label+" audit full domain",a.domain,d.domain);eq(label+" audit full conclusion",a.result,d.result);}
 const pt=prop(parent.result),ft=prop(first.result),nt=prop(nine.result);
 for(const[label,t]of[["parent",pt],["first",ft],["nine",nt]]){
  check(label+" outer conjunction",t.kind==="and");
  eq(label+" head refinement",t.left.raw,"ExistingHeadRefinement t ell W d e g");
  check(label+" SAME existential",t.right.kind==="exists");
  eq(label+" SAME witness binders",t.right.binders,"(p : Nat → Nat) (L : Nat)");
 }
 const pf=spine(pt.right.body),ff=spine(ft.right.body),nf=spine(nt.right.body);
 check("parent eleven payload fields",pf.length===11);check("first twelve payload fields",ff.length===12);check("nine thirteen payload fields",nf.length===13);
 pf.forEach((p,i)=>eq("first preserves parent field"+i,ff[i].raw,p.raw));
 ff.forEach((p,i)=>eq("nine preserves first field"+i,nf[i].raw,p.raw));
 const guards=["columnSum g W 0 = 11","carry (columnSum p L) L = 0","carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0","columnSum g W 1 = 2","columnSum p L 2 = 15","columnSum p L 3 = 11","Q (columnSum p L) L 3 = 16"];
 eq("first new consequent under exact eight guards",afterArrows(ff.at(-1),guards).raw,"ActualFifthBoundaryEarlier t L p");
 eq("nine new consequent under exact eight guards",afterArrows(nf.at(-1),guards).raw,"columnSum p L 4 ≠ 9");
 const oldDef=Dec(F.parent.raw,"def ActualFifthPredecessors");
 const newDef=Dec(F.first.raw,"def ActualFifthBoundaryEarlier");
 eq("boundary predicate caller domain retained",newDef.domain,oldDef.domain);eq("boundary predicate type",newDef.result,"Prop");
 const od=prop(oldDef.body),nd=prop(newDef.body);
 check("old/new fifth witnesses existential",od.kind==="exists"&&nd.kind==="exists");
 eq("SAME a,b,V,H witness binders",nd.binders,od.binders);
 const of=spine(od.body),df=spine(nd.body);
 check("old3/new4 fifth payload fields",of.length===3&&df.length===4);
 of.forEach((x,i)=>eq("boundary retains fifth witness field"+i,df[i].raw,x.raw));
 check("new F only conclusion-side implication",df[3].kind==="arrow");
 eq("boundary is r4 or r9",df[3].left.raw,"columnSum p L 4 = 4 ∨ columnSum p L 4 = 9");
 const fe=df[3].right;check("new F existential",fe.kind==="exists");
 eq("new F canonical witness binders",fe.binders,"(f : Nat → Nat) (N : Nat)");
 const fs=spine(fe.body),fExpected=[
 "Canonical (orbit 196 ((t - 6) - 3)) f N","27 ≤ V","26 ≤ N","nextWidth (columnSum f N) N = V",
 "∀ i, i < V → nextColumns (columnSum f N) N i = columnSum a V i",
 "(wordPrefix (columnSum a V) 5, wordPrefix (columnSum f N) 5) ∈ boundaryPairs",
 "columnSum p L 4 = 9 → columnSum f N 0 = 4 ∧ carry (columnSum f N) N = 0"];
 check("new F seven correlated fields",fs.length===7);fExpected.forEach((x,i)=>eq("new F exact field"+i,fs[i].raw,x));
 const hist=Dec(F.fifthHistory.raw,"def FifthHistory");
 header("FifthHistory data arguments",hist,[["a","Nat → Nat"],["e","Nat → Nat"],["V","Nat"],["W","Nat"],["L","Nat"],["r","Nat"]],"Prop");
 const hf=spine(prop(hist.body));check("FifthHistory ten fields",hf.length===10);
 ["5 ≤ V","6 ≤ W","W = V+1","L = W+1"].forEach((x,i)=>eq("FifthHistory width field"+i,hf[i].raw,x));
 eq("FifthHistory exact five earlier words",hf[9].raw,
 "[columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4] ∈ [[9,16,2,0,r-2],[9,16,2,0,r+7],[9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]");
 const history=Dec(F.earlierHistory.raw,"def EarlierHistory"),common=Dec(F.originalSpec.raw,"def CommonFrame");
 has("EarlierHistory canonical current at t-6",history.body,"Canonical (orbit 196 (t - 6)) p L ∧ 29 ≤ L ∧");
 const histNoLet=history.body.slice(history.body.indexOf("\n")+1);
 eq("EarlierHistory .2.1 is29 room",project(prop(histNoLet),[2,1]).raw,"29 ≤ L");
 eq("CommonFrame first field is110",project(prop(common.body),[1]).raw,"110 ≤ T");
 const can=Dec(F.foundation.raw,"theorem canonical_exists"),positive=Dec(F.foundation.raw,"theorem orbit_positive"),rep=Dec(F.foundation.raw,"theorem representation_next"),
 agree=Dec(F.prefixObstruction.raw,"theorem canonical_columns_agree"),adm=Dec(F.foundation.raw,"theorem canonical_admissible"),
 actualInv=Dec(F.actualBridge.raw,"theorem actual_mem_prefixPredecessors"),outerSmall=Dec(F.foundation.raw,"theorem outer_small_no_overflow");
 header("canonical exists",can,[["n","Nat"],["hn","0 < n"]],"∃ d L, Canonical n d L");
 header("orbit positivity",positive,[["n","Nat"],["hn","0 < n"],["k","Nat"]],"0 < Lychrel196.orbit n k");
 header("representation_next",rep,[["n","Nat"],["d","Nat → Nat"],["q","Nat → Nat"],["L","Nat"],["hcan","Canonical n d L"],["hrep","∀ i, i < L → columnSum d L i = q i"]],
 "∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
 header("canonical columns agree",agree,[["n","Nat"],["d","Nat → Nat"],["e","Nat → Nat"],["L","Nat"],["W","Nat"],["hd","Canonical n d L"],["he","Canonical n e W"]],
 "L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 header("canonical admissible",adm,[["n","Nat"],["d","Nat → Nat"],["L","Nat"],["hc","Canonical n d L"]],"Admissible L (columnSum d L)");
 header("actual inverse API",actualInv,[["q","Nat → Nat"],["L","Nat"],["k","Nat"],["ha","Admissible L q"],["hk0","0 < k"],["hk","k ≤ L"]],
 "wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)");
 header("outer small",outerSmall,[["q","Nat → Nat"],["L","Nat"],["ha","Admissible L q"],["hsmall","q 0 ≤ 8"]],"carry q L=0");
 eq("nextWidth only N orN+1",Dec(F.foundation.raw,"def nextWidth").body,"if carry q L = 0 then L else L + 1");
 const supported=Dec(F.table.raw,"theorem predecessor_supported"),outer4=Dec(F.table.raw,"theorem nine_parent_outer_four");
 header("table membership API",supported,[["p","List Nat"],["q","List Nat"],["hp","p ∈ boundaryTargets"],["hq","q ∈ prefixPredecessors p"]],"(p, q) ∈ boundaryPairs");
 header("table outer API",outer4,[["p","List Nat"],["q","List Nat"],["hp","p ∈ nineTargets"],["hq","q ∈ prefixPredecessors p"]],"q.headD 0 = 4");
 const word=Dec(F.first.raw,"private theorem boundary_word_supported");
 header("boundary word helper",word,[["r","Nat"],["w","List Nat"],
 ["hWord","w ∈ [[9,16,2,0,r-2], [9,16,2,0,r+7], [9,16,11,0,r-2], [9,16,11,0,r+7], [9,16,11,9,r+7]]"],["hr","r = 4 ∨ r = 9"]],"w ∈ boundaryTargets");
 has("word proof split r4/r9",word.body,"rcases hr with rfl | rfl");
 has("word proof retains all five alternatives",word.body,"rcases hWord with h | h | h | h | h");
 has("word proof only literal table simplification",word.body,"all_goals simp [h, boundaryTargets, boundaryRows]");
 typedCall("first parent8",first.body,"global_not_nine_fifteen_sixteen_fifth_history",["t","ell","W","d","e","g","hCommon","hK3"],8);
 has("first preserve SAME whole parent",first.body,"refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, ?_⟩");
 typedCall("first SAME fifth witnesses",first.body,"hFifthBranch ",["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen"],8,first.body.indexOf("obtain ⟨a, b"));
 has("first reuses a,b,V,H directly",first.body,"refine ⟨a, b, V, H, ha, hb, hFifth, ?_⟩");
 has("first exact FifthHistory field pattern",first.body,"⟨hV, hH, hHV, hLH, hIncoming, hEWord, hAGrow, hELow, hEBack, hAWord⟩");
 has("first29 room direct projection",first.body,"have hL : 29 ≤ L := hHistory.2.1");
 has("firstCommon time direct projection",first.body,"have hTime0 := hCommon.1");
 typedCall("construct SAME earlier F",first.body,"DecimalDigits.canonical_exists",["(orbit 196 ((t - 6) - 3))","(DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 3))"],2);
 typedCall("positive actual196 F time",first.body,"DecimalDigits.orbit_positive",["196","(by decide)","((t - 6) - 3)"],3);
 has("first explicit predecessor clock",first.body,"have hClock : ((t - 6) - 3) + 1 = (t - 6) - 2 := by omega");
 has("first ordinary step clock",first.body,"have hStep : step (orbit 196 ((t - 6) - 3)) = orbit 196 ((t - 6) - 2)");
 has("first canonical a rewritten at step",first.body,"have haStep : Canonical (step (orbit 196 ((t - 6) - 3))) a V := by rw [hStep] exact ha");
 typedCall("first representation next",first.body,"representation_next",["(orbit 196 ((t - 6) - 3))","f","(columnSum f N)","N","hf","(fun _ _ => rfl)"],6);
 typedCall("first bounded canonical uniqueness",first.body,"DecimalPrefixObstruction.canonical_columns_agree",
 ["(step (orbit 196 ((t - 6) - 3)))","fNext","a","(nextWidth (columnSum f N) N)","V","hNextCanonical","haStep"],7);
 typedCall("first original output equation",first.body,"hNextColumns ",["i","(by omega)"],2,first.body.indexOf("exact (hNextColumns"));
 typedCall("first bounded same-columns equation",first.body,"hSameColumns ",["i","(by omega)"],2,first.body.indexOf("exact (hNextColumns"));
 has("first equality orientation",first.body,"(hNextColumns i (by omega)).symm.trans (hSameColumns i (by omega))");
 has("first bounded map no total equality",first.body,"have hSame : ∀ i, i < V → nextColumns (columnSum f N) N i = columnSum a V i");
 has("first nextWidth bound both phases",first.body,"rw [← hWidth] unfold nextWidth split <;> omega");
 has("first derived N>=26",first.body,"have hNLarge : 26 ≤ N := by omega");
 typedCall("first canonical admissibility",first.body,"NormalizationBridge.canonical_admissible",["(orbit 196 ((t - 6) - 3))","f","N","hf"],4);
 let cpos=first.body.indexOf("rw [hSame 0");
 for(let i=0;i<5;i++)cpos=typedCall("first prefix column"+i,first.body,"hSame ",[String(i),"(by omega)"],2,cpos);
 typedCall("first actual inverse membership",first.body,"SevenColumnProjection.actual_mem_prefixPredecessors",["(columnSum f N)","N","5","hAdm","(by decide)","(by omega)"],6);
 has("first uses bounded prefix substitution",first.body,"rw [hPrefixSame] at h");
 typedCall("first boundary target",first.body,"boundary_word_supported",["(columnSum p L 4)","(wordPrefix (columnSum a V) 5)","hAWord","hBoundary"],4);
 typedCall("first checked pair",first.body,"FifthBoundaryPredecessors.predecessor_supported",["(wordPrefix (columnSum a V) 5)","(wordPrefix (columnSum f N) 5)","hTarget","hActual"],4);
 has("first exact correlated F tuple",first.body,"refine ⟨f, N, hf, hVLarge, hNLarge, hWidth, hSame, hPair, ?_⟩");
 has("first r9 target from SAME fifth word",first.body,"simpa [hNine, nineTargets] using hAWord");
 typedCall("first r9 outer",first.body,"FifthBoundaryPredecessors.nine_parent_outer_four",["(wordPrefix (columnSum a V) 5)","(wordPrefix (columnSum f N) 5)","hNineTarget","hActual"],4);
 has("first headD agrees actual column0",first.body,"change columnSum f N 0 = 4 at hOuter");
 typedCall("first r9 nongrowth",first.body,"NormalizationBridge.outer_small_no_overflow",["(columnSum f N)","N","hAdm","(by omega)"],4);
 const parents=Dec(F.rank.raw,"def nineParents"),lookups=Dec(F.rank.raw,"theorem five_nine_parent_lookups"),age=Dec(F.rank.raw,"theorem numeric_after_three_no_nine_parent");
 eq("rank parent list type",parents.result,"List Word");
 header("rank five lookups0",lookups,[],"nineParents.all (fun p => decide (lookup NeighborFiveRankCertificate.rankTree p = some 2)) = true");
 eq("rank new concrete lookup proof remains decide",lookups.body,"by decide");
 header("rank age full8",age,[["n","Nat"],["t","Nat"],["hn","0 < n"],["ht","3 ≤ t"],["d","Nat → Nat"],["L","Nat"],["hd","Canonical (orbit n t) d L"],["hL","5 ≤ L"]],
 "¬ (wordPrefix (columnSum d L) 5 ∈ nineParents)");
 const time=Dec(F.rank_earlier.raw,"theorem numeric_time_le_rank"),rows=Dec(F.rank_neighbor.raw,"theorem checked_rows"),widths=Dec(F.rank_neighbor.raw,"theorem checked_widths");
 header("old numeric rank initial6",time,[["tree","RankTree"],["hrows","CheckedRows tree SevenColumn.prefixPredecessors"],["hwidths","tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)"],["n","Nat"],["hn","0 < n"],["t","Nat"]],
 "∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r");
 const tt=prop(time.result);check("rank output3 explicit binders",binders(tt.binders).names.join(",")==="d,L,r");
 eq("rank output exact three implications",afterArrows(tt.body,["Canonical (orbit n t) d L","5 ≤ L","lookup tree (wordPrefix (columnSum d L) 5) = some r"]).raw,"t ≤ r");
 eq("old checked_rows type",rows.result,"CheckedRows rankTree prefixPredecessors");
 eq("old checked_widths type",widths.result,"rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)");
 const nw=Dec(F.rank_neighbor.raw,"def shortWidthConflict"),ew=Dec(F.rank_earlier.raw,"def shortWidthConflict");
 eq("old width predicate exact domain",nw.domain,ew.domain);eq("old width predicate exact RHS",nw.body,ew.body);
 has("rank width proof unfolds only both existing definitions",age.body,
 "simpa only [NeighborFiveRankCertificate.shortWidthConflict, EarlierFiveAncestryCuts.shortWidthConflict] using NeighborFiveRankCertificate.checked_widths");
 typedCall("rank reused width-age theorem full12",age.body,"EarlierFiveAncestryCuts.numeric_time_le_rank",
 ["NeighborFiveRankCertificate.rankTree","NeighborFiveRankCertificate.checked_rows","hwidths","n","hn","t","d","L","2","hd","hL","hr"],12);
 typedCall("rank list all eliminator",age.body,"List.all_eq_true.mp",["five_nine_parent_lookups"],1);
 typedCall("rank decide equality elimination",age.body,"of_decide_eq_true",
 ["((List.all_eq_true.mp five_nine_parent_lookups) (wordPrefix (columnSum d L) 5) hbad)"],1);
 has("rank actual membership instantiated SAME word",age.body,"(wordPrefix (columnSum d L) 5) hbad");
 has("rank concludes only from existing age",age.body,"omega");
 const pair=Dec(F.nine.raw,"private theorem boundary_nine_pair_parent");
 header("nine finite pair helper4",pair,[["p","List Nat"],["q","List Nat"],["hp","p ∈ nineTargets"],["hPair","(p, q) ∈ boundaryPairs"]],"q ∈ nineParents");
 has("finite pair exact conditional Boolean",pair.body,"boundaryPairs.all (fun pq => decide (pq.1 ∈ nineTargets → pq.2 ∈ nineParents)) = true");
 typedCall("finite pair all eliminator",pair.body,"List.all_eq_true.mp",["hChecked"],1);
 typedCall("finite pair decide elimination",pair.body,"of_decide_eq_true",["((List.all_eq_true.mp hChecked) (p, q) hPair)"],1);
 typedCall("finite pair conditional use",pair.body,"h ",["hp"],1,pair.body.indexOf("exact h hp"));
 typedCall("nine whole first parent8",nine.body,"global_not_nine_fifteen_sixteen_boundary_earlier",["t","ell","W","d","e","g","hCommon","hK3"],8);
 has("nine re-emits whole first payload",nine.body,"refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, ?_⟩");
 typedCall("nine SAME boundary witnesses",nine.body,"hBoundaryBranch ",["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen"],8,nine.body.indexOf("obtain ⟨a, b"));
 typedCall("nine select only r9",nine.body,"hBoundary ",["(Or.inr hNine)"],1,nine.body.indexOf("obtain ⟨f, N"));
 has("nine retains SAME F fields",nine.body,"⟨f, N, hf, hVLarge, hNLarge, hWidth, hSame, hPair, hOuter⟩");
 has("nine SAME target uses fifth word",nine.body,"simpa [hNine, nineTargets] using hAWord");
 typedCall("nine finite pair membership",nine.body,"boundary_nine_pair_parent",["(wordPrefix (columnSum a V) 5)","(wordPrefix (columnSum f N) 5)","hNineTarget","hPair"],4);
 has("nine actual age supplied internally",nine.body,"have hTime : 3 ≤ (t - 6) - 3 := by have hTime0 := hCommon.1 omega");
 typedCall("nine supplied canonical age full8",nine.body,"numeric_after_three_no_nine_parent",["196","((t - 6) - 3)","(by decide)","hTime","f","N","hf","(by omega)"],8);
 has("nine contradiction uses SAME membership",nine.body,"(by omega)) hParent");
 typedCall("first full applied audit",firstAudit.body,"global_not_nine_fifteen_sixteen_boundary_earlier",["t","ell","W","d","e","g","hCommon","hK3"],8);
 typedCall("nine full applied audit",nineAudit.body,"global_not_nine_fifteen_sixteen_fifth_not_nine",["t","ell","W","d","e","g","hCommon","hK3"],8);
 const ra0=Dec(F.rankAudit.raw,"example"),ra8=Dec(F.rankAudit.raw,"example",trimComments(F.rankAudit.raw).indexOf("example (n t"));
 check("rank audit0 has no binders",ra0.names.length===0);
 eq("rank audit0 exact list theorem",ra0.result,"BoundaryNineRankReuse.nineParents.all (fun p => decide (lookup NeighborFiveRankCertificate.rankTree p = some 2)) = true");
 eq("rank audit8 exact domain",ra8.domain,age.domain);
 eq("rank audit8 exact result",ra8.result,"¬ (wordPrefix (columnSum d L) 5 ∈ BoundaryNineRankReuse.nineParents)");
 typedCall("rank lookup full0 audit",ra0.body,"BoundaryNineRankReuse.five_nine_parent_lookups",[],0);
 typedCall("rank age full8 audit",ra8.body,"BoundaryNineRankReuse.numeric_after_three_no_nine_parent",["n","t","hn","ht","d","L","hd","hL"],8);
 for(const[k,target]of[
 ["first","#print axioms global_not_nine_fifteen_sixteen_boundary_earlier"],
 ["firstAudit","#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier.global_not_nine_fifteen_sixteen_boundary_earlier"],
 ["nine","#print axioms global_not_nine_fifteen_sixteen_fifth_not_nine"],
 ["nineAudit","#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFifthNotNine.global_not_nine_fifteen_sixteen_fifth_not_nine"],
 ["rank","#print axioms five_nine_parent_lookups"],
 ["rank","#print axioms numeric_after_three_no_nine_parent"],
 ["rankAudit","#print axioms P196.Direct196Nongrowth.BoundaryNineRankReuse.five_nine_parent_lookups"],
 ["rankAudit","#print axioms P196.Direct196Nongrowth.BoundaryNineRankReuse.numeric_after_three_no_nine_parent"]
 ])has(k+" exact query "+target,F[k].raw,target);
 function literalList(body){
  check("numeric finite literal alphabet",/^[\s\d[\](),]+$/.test(body));
  return JSON.parse(body.replace(/\(/g,"[").replace(/\)/g,"]"));
 }
 const br=literalList(Dec(F.table.raw,"def boundaryRows").body),
 nTargets=literalList(Dec(F.table.raw,"def nineTargets").body),
 nParents=literalList(parents.body);
 check("reused ten boundary rows retained",br.length===10);
 check("rank helper exactly five parents",nParents.length===5);
 const expectedParents=[[4,18,0,10,3],[4,18,5,0,8],[4,18,5,4,18],[4,18,0,10,7],[4,18,5,0,3]];
 check("rank literal word order exact",JSON.stringify(nParents)===JSON.stringify(expectedParents));
 const eqWord=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of[4,9]){
  const candidates=[[9,16,2,0,r-2],[9,16,2,0,r+7],[9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]];
  for(let k=0;k<candidates.length;k++){
   const w=candidates[k];check("new target membership r"+r+" choice"+k,br.some(row=>eqWord(row[0],w)));
   finite.push({kind:"new two-case target inclusion",r,choice:k,target:w});
  }
 }
 let pairs=0,ninePairs=0;
 for(const [target,parents0]of br)for(const parent0 of parents0){
  const antecedent=nTargets.some(t=>eqWord(t,target)),consequent=nParents.some(p=>eqWord(p,parent0));
  check("new finite pair implication "+pairs,!antecedent||consequent);
  finite.push({kind:"new finite pair implication",target,parent:parent0,antecedent,consequent});
  pairs++;if(antecedent)ninePairs++;
 }
 check("complete26 existing pairs considered",pairs===26);
 check("exact five r9 pairs",ninePairs===5);
 const mixed=br.find(x=>eqWord(x[0],[9,16,11,9,11]));
 check("r4 mixed target retains17 alternatives",mixed&&mixed[1].length===17);
 check("all16 head18 r4 alternatives retained",mixed[1].filter(w=>w[0]===18).length===16);
 id("V lower bound transported from L=V+2","(V+2)-29","V-27");
 id("N lower slack from V>=27 and V<=N+1","N-26","(N+1-V)+(V-27)");
 id("positive ordinary orbit integer196","196-1","195");
 id("t-6 age slack from t=110+d","(110+d)-6-5","99+d");
 id("F age slack from t=110+d","((110+d)-6)-3-3","98+d");
 id("F-to-A clock under tau=5+d","((5+d)-3)+1","(5+d)-2");
 id("five prefix fits V>=27","V-5","(V-27)+22");
 id("five prefix fits N>=26","N-5","(N-26)+21");
 id("r9 outer4 fits existing bound8","8-4","4");
 id("rank age impossible slacks","(t-3)+(2-t)","-1",{},["t>=3","t<=2"]);
 check("negative total cannot be two nonnegative slacks",-1<0);
 const reuse169=JSON.parse(I.reused.table169.raw),reuse304=JSON.parse(I.reused.parent304.raw),accepted=JSON.parse(I.acceptedRank.raw);
 pin("reused169",I.reused.table169,"f4456100c99c04da37e163f7be4797d4f787fd01");
 pin("reused304",I.reused.parent304,"3c4146d29edeba4e8875dacde5e6753b6cb4d943");
 check("reused169 source/audit",reuse169.source.git_blob===expectedPins.table&&reuse169.audit.git_blob===expectedPins.tableAudit);
 check("reused169 counts",reuse169.checks===169&&reuse169.findings===12);
 check("reused304 exact source/audit",reuse304.selected.actual.git_blob===expectedPins.parent&&reuse304.selected.actualAudit.git_blob===expectedPins.parentAudit);
 check("reused304 exact fifthHistory",reuse304.selected.history.git_blob===expectedPins.fifthHistory);
 check("reused304 counts",reuse304.checks===304&&reuse304.findings===12);
 pin("held accepted rank input",I.acceptedRank,"3517de241e9a468495ece72ef3829d1b29a6b1e3");
 const na=accepted.rank_acceptances.find(x=>x.module==="P196.Direct196Nongrowth.NeighborFiveRankCertificate"),ea=accepted.earlier_five_acceptances.find(x=>x.module==="P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
 check("accepted Neighbor source SHA bound",na.source.sha256===F.rank_neighbor.pin.sha256&&na.source.bytes===F.rank_neighbor.pin.bytes);
 check("accepted EarlierFive source SHA bound",ea.source.sha256===F.rank_earlier.pin.sha256&&ea.source.bytes===F.rank_earlier.pin.bytes);
 check("Neighbor old objects remain explicit",na.object.sha256==="ed89447221b4b90932e9ffa4b53fd8944524deb7e2094bd469d71afb64560dee");
 check("EarlierFive old object remains explicit",ea.object.sha256==="41544829efd69b668c18f8bf6ebbdc56e068390c1fd2465dd53f4d04f114da27");
 check("review counters initiallyzero",I.comparisons_before===0&&I.native===0&&I.rank_lookup_replay===0&&I.inverse_replay===0&&I.old_comparison_replay===0);
 check("new source and rank computation status explicit",I.new_source_status==="SOURCE_ONLY_UNCOMPILED"&&I.closed_lookup_status==="NEW_KERNEL_DECIDE_NOT_RUN_BY_REVIEWER");
 check("adjacent authorship disclosed",I.authorship_disclosure.includes("did not author"));
 const findings=[
 "All six selected source/audit blobs are exact and unchanged.",
 "Both actual endpoints retain their original8 callers and all earlier payload fields on the SAME p,L.",
 "The first addition reuses the SAME fifth-history a,b,V,H rather than choosing unrelated predecessors.",
 "The new canonical F occurs at exactly(t-6)-3, with its ordinary step matching a at(t-6)-2.",
 "CommonFrame110 supplies predecessor time and rank-age premises internally.",
 "EarlierHistory29 plus the fifth width equations gives V>=27; the nextWidth bound gives N>=26.",
 "Only bounded canonical column equality is transported. No total function equality is assumed.",
 "The old inverse API/table are applied directly without inverse or old20-row replay.",
 "The first addition is conditional on r4/r9; r9 exposes the SAME F head4 and nongrowth.",
 "The imported rank helper uses the SAME explicit n,t,d,L canonical row.",
 "Old checked_rows and checked_widths are reused; both width predicates are literally identical.",
 "The new finite pair implication covers all26 existing pairs and exactly the five r9 parents.",
 "The five new rank lookups remain closed kernel-decide source proofs; no lookup or old certificate was rerun here.",
 "Actual r9 contradicts age>=3 and imported rank2 without new original8 premises.",
 "All17 r4 mixed predecessors, including the16 head18 alternatives, remain intact.",
 "The full0/8 rank audits and both actual8 audits match their complete public types.",
 "Accepted historical rank objects and source hashes are reused without new native promotion.",
 "Source-only qualifications, global branch complements, and the absence of a global P196/seed closure claim remain explicit."
 ];
 const auditCalls=calls.filter(c=>c.label.includes("audit"));
 return{
 schema:"p196-boundary-actual-and-nine-rank-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"386",source_authors:{first:"388",nine:"388",rank:"387"},selected:expectedPins,
 counts:{checks:checks.length,findings:findings.length,calls:calls.length,proof_operands:calls.filter(c=>!c.label.includes("audit")).reduce((n,c)=>n+c.operands.length,0),audit_operands:auditCalls.reduce((n,c)=>n+c.operands.length,0),symbolic_certificates:certificates.length,new_finite_target_cases:10,new_finite_pair_implications:26,native:0,old_comparison_replay:0,rank_lookup_replay:0,inverse_replay:0,source_edits:0},
 checks,findings,calls,certificates,finite,authorship_disclosure:I.authorship_disclosure,
 qualifications:["Source/API review only. No new Lean compile, replay, audit execution or admission.",
 "Closed decide proofs for the five rank lookups and existing inverse table were not evaluated by this review; native route remains365.",
 "The exact finite pair implication is newly checked from the already saved literal table; no predecessor enumeration or rank-tree traversal.",
 "Only the guarded actual r9 branch is excluded. Every original caller, SAME witness and other branch remains.",
 "Old rank certificate objects are reused with their recorded source hashes; no unrelated ancestor or global closure is promoted."],
 accounting:{selected_comparisons:1,failed_comparisons:0,candidate_source_edits:0,candidate_audit_edits:0,native:0,old_comparisons:0,rank_lookups:0,inverse_computations:0}
 };
}
