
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
function reviewActualJ(I){
 const checks=[],calls=[],contracts=[],certificates=[],labels=new Set(),F=I.files;
 const mainName="global_not_nine_fifteen_sixteen_four_fourth_earlier",parentName="global_not_nine_fifteen_sixteen_four_third_four_cases";
 function check(label,ok,evidence=null){if(labels.has(label))throw Error("Duplicate label "+label);labels.add(label);if(!ok)throw Error("Actual-J independent check failed: "+label);checks.push({label,pass:true,...(evidence===null?{}:{evidence})});}
 function bind(label,a,b){check(label,compact(outer(a))===compact(outer(b)),{actual:a,expected:b});}
 function has(label,a,b){check(label,compact(a).includes(compact(b)),{required:b});}
 function contract(label,d,names,types,result=null){
  check(label+" ordered arguments",JSON.stringify(d.names)===JSON.stringify(names));
  const flat=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));
  types.forEach((t,j)=>bind(label+" type "+names[j],flat[j]?.[1]||"",t));
  if(result!==null)bind(label+" result",d.result,result);
  contracts.push({label,names:d.names,groups:d.groups,result:d.result});return d;
 }
 function tuple(body,marker,start=0){const at=body.indexOf(marker,start);if(at<0)throw Error("Missing tuple "+marker);const a=body.indexOf("⟨",at),b=body.indexOf("⟩",a);return body.slice(a+1,b).split(",").map(s=>s.trim());}
 function tupleEq(label,a,b){check(label+" count",a.length===b.length);b.forEach((s,j)=>bind(label+" field "+j,a[j]||"",s));}
 function disj(n){const xs=[];while(n.kind==="or"){xs.push(n.left);n=n.right;}xs.push(n);return xs;}
 function data(s){if(!/^[\s\d,\[\]()]*$/.test(s))throw Error("Nonliteral saved data");const t=s.match(/\d+|[\[\](),]/g)||[];let p=0;
  function one(){let x=t[p++];if(/^\d+$/.test(x||""))return Number(x);if(x!=="["&&x!=="(")throw Error("Literal opener");const end=x==="["?"]":")",r=[];if(t[p]===end){p++;return r;}while(true){r.push(one());if(t[p]===end){p++;break;}if(t[p++]!==",")throw Error("Literal comma");}return r;}
  const out=one();if(p!==t.length)throw Error("Literal trailing");return out;
 }
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),mem=(a,xs)=>xs.some(b=>same(a,b));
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

 function nonneg(label,expr,sub={},context=[]){const v=affine(expr,sub);check(label,Object.values(v).every(x=>x>=0));certificates.push({label,kind:"unbounded Nat affine nonnegativity",expression:expr,substitution:sub,context,normal_form:v});}
 try{
  for(const[key,v]of Object.entries(F)){const b=utf8(v.raw);check(key+" exact Git body",gitBlob(b)===v.pin.git_blob);if(v.pin.sha256)check(key+" exact SHA256",sha256(b)===v.pin.sha256);if(v.pin.bytes!==undefined)check(key+" exact bytes",b.length===v.pin.bytes);}
  for(const[key,v]of Object.entries(I.evidence)){const b=utf8(v.raw);check(key+" evidence Git",gitBlob(b)===v.pin.git_blob);check(key+" evidence SHA",sha256(b)===v.pin.sha256);}
  check("selected source",F.source.pin.git_blob===I.selected.source.git_blob);check("selected audit",F.audit.pin.git_blob===I.selected.audit.git_blob);
  const main=Dec(F.source.raw,"theorem "+mainName),parent=Dec(F.parent.raw,"theorem "+parentName);
  const domainTypes=["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat","CommonFrame t ell d","K3NotNine t ell W d e g"],domainNames=["t","ell","W","d","e","g","hCommon","hK3"];
  contract("original public8",main,domainNames,domainTypes);
  bind("unchanged original domain",main.domain,parent.domain);
  const np=prop(main.result),pp=prop(parent.result);
  check("whole outer conjunction preserved",np.kind==="and"&&pp.kind==="and"&&np.right.kind==="exists"&&pp.right.kind==="exists");
  bind("whole existing head refinement",np.left.raw,pp.left.raw);bind("same original p L",np.right.binders,pp.right.binders);
  const nf=spine(np.right.body),pf=spine(pp.right.body);
  check("one new global branch only",nf.length===pf.length+1);
  pf.forEach((v,i)=>bind("whole parent public field "+i,nf[i].raw,v.raw));
  bind("exact new branch consequent",afterArrows(nf[nf.length-1],I.guards).raw,"ActualFourFourthEarlierChain t L p");
  const pd=Dec(F.source.raw,"def ActualFourFourthEarlierChain"),oldpd=Dec(F.parent.raw,"def ActualFourFinalThirdEarlierChain");
  contract("new actual predicate3",pd,["t","L","p"],["Nat","Nat","Nat → Nat"],"Prop");
  const p=prop(pd.body),oldp=prop(oldpd.body),fs=spine(p.body),oldfs=spine(oldp.body);
  const oldWitnesses=["a","b","V","H","f","N","z","M","w","K","y","P"],newWitnesses=[...oldWitnesses,"x","B"];
  check("SAME fourteen witnesses",same(binders(p.binders).names,newWitnesses));
  check("whole twelve predecessor witnesses",same(binders(oldp.binders).names,oldWitnesses));
  check("55 actual fields",fs.length===55);check("45 frozen parent fields",oldfs.length===45);
  I.fields.forEach((v,i)=>bind("exact actual field "+i,fs[i].raw,v));
  oldfs.forEach((v,i)=>bind("whole predicate parent field "+i,fs[i].raw,v.raw));
  tupleEq("whole parent public destructure",tuple(main.body,"obtain ⟨"),["hExisting","p","L",...I.historyNames]);
  tupleEq("whole parent public return",tuple(main.body,"refine ⟨"),["hExisting","p","L",...I.historyNames,"?_"]);
  has("exact nine branch introductions",main.body,"intro "+I.guardArgs.join(" "));
  tupleEq("SAME actual parent destructure",tuple(main.body,"obtain ⟨",main.body.indexOf("intro hEleven")),[...oldWitnesses,...I.parentFactNames]);
  tupleEq("whole actual return",tuple(main.body,"exact ⟨",main.body.lastIndexOf("exact ⟨")),[...newWitnesses,...I.parentFactNames,...I.newFactNames]);
  const aud=auditExamples(F.audit.raw);check("one complete original8 audit",aud.length===1);bind("audit exact domain",aud[0].domain,main.domain);bind("audit exact result",aud[0].result,main.result);
  bind("audit fully applied proof",aud[0].body,"by exact "+mainName+" "+domainNames.join(" "));
  const auditArgs=args(aud[0].body,mainName,8).out;auditArgs.forEach((v,j)=>bind("audit operand "+j,v,domainNames[j]));
  check("complete axiom audit query",F.audit.raw.includes("#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthEarlier."+mainName));
  const inv=JSON.parse(I.evidence.inverse.raw),ih=Dec(inv.parent_header+" := by\n trivial\n","theorem "+parentName),nh=Dec(inv.selected_header+" := by\n trivial\n","theorem "+mainName);
  bind("saved old header domain",ih.domain,parent.domain);bind("saved old header result",ih.result,parent.result);
  bind("saved selected header domain",nh.domain,main.domain);bind("saved selected header result",nh.result,main.result);
  check("inverse old identity",inv.parent_source.git_blob===F.parent.pin.git_blob);check("inverse selected identity",inv.selected_source.git_blob===F.source.pin.git_blob);
  const cp=Dec(F.source.raw,"private theorem four_carry_profile");
  contract("private carry profile8",cp,["q","u","N","hq","hRoom","hZero","hMap","hPair"],
   ["Nat → Nat","Nat → Nat","Nat","Admissible N q","6 ≤ N","carry q N = 0","∀ i, i < 5 → nextColumns q N i = u i","(wordPrefix u 5, wordPrefix q 5) ∈ fourFourthPairs"],"FourFourthCarryProfile q N u");
  contract("finite target support3",Dec(F.source.raw,"private theorem four_target_supported"),["h","i","hPair"],["List Nat","List Nat","(h, i) ∈ fourRemainingBranchPairs"],"i ∈ fifteenTargets");
  contract("finite correlated pair support5",Dec(F.source.raw,"private theorem four_pair_supported"),["h","i","j","hHI","hIJ"],["List Nat","List Nat","List Nat","(h, i) ∈ fourRemainingBranchPairs","(i, j) ∈ fifteenPairs"],"(i, j) ∈ fourFourthPairs");
  let operands=0;
  for(const L of I.ledger){
   const body=L.scope==="main"?main.body:Dec(F.source.raw,L.scope).body;
   let start=L.start?body.indexOf(L.start):0;check(L.label+" caller scope",start>=0);
   let a;for(let j=0;j<=(L.occurrence||0);j++){a=args(body,L.needle,L.args.length,start);start=a.after;}
   L.args.forEach((v,j)=>bind(L.label+" operand "+j,a.out[j],v));operands+=a.out.length;
   if(L.provider){const d=Dec(F[L.provider].raw,L.marker);
    if(L.marker==="theorem carry_bounded "){check(L.label+" full five arity",d.names.length===3&&a.out.length===5);bind(L.label+" returned index API",d.result,"∀ i, i ≤ L → carry q i ≤ 1");}
    else check(L.label+" provider arity",d.names.length===a.out.length,{names:d.names});
   }
   calls.push({label:L.label,needle:L.needle,args:a.out,provider:L.provider,marker:L.marker});
  }
  const carryProfile=Dec(F.source.raw,"def FourFourthCarryProfile");
  contract("correlated profile3",carryProfile,["q","N","u"],["Nat → Nat","Nat","Nat → Nat"],"Prop");
  const cases=disj(prop(carryProfile.body));check("four profile alternatives",cases.length===4);
  const pairs=data(Dec(F.source.raw,"def fourFourthPairs ").body);
  check("exact four I/J pairs",same(pairs,I.rows.map(r=>[r.i,r.j])));
  const saved=data(Dec(F.table.raw,"def fifteenRows ").body),targets=saved.map(r=>r[0]),savedPairs=saved.flatMap(r=>r[1].map(w=>[r[0],w]));
  I.parentPairs.forEach((hi,n)=>check("new target support from parent "+n,mem(hi[1],targets)));
  let cross=0;for(const[hiIndex,hi]of I.parentPairs.entries())for(const[ijIndex,ij]of savedPairs.entries()){
   check("new correlated saved join "+hiIndex+"/"+ijIndex,!same(hi[1],ij[0])||mem(ij,pairs));cross++;
  }
  has("target helper uses actual retained pair",F.source.raw,"exact of_decide_eq_true ((List.all_eq_true.mp hChecked) (h, i) hPair)");
  has("pair helper first retained membership",F.source.raw,"have hRow := (List.all_eq_true.mp hChecked) (h, i) hHI");
  has("pair helper second actual membership",F.source.raw,"have hMatch := of_decide_eq_true ((List.all_eq_true.mp hRow) (i, j) hIJ) exact hMatch rfl");
  const cparts=cp.body.split("  · have hICols");check("four proof cases",cparts.length===5);
  const eq=Dec(F.foundation.raw,"theorem next_column_no_overflow ");
  contract("nongrowing equation6",eq,["q","L","i","hi","hs","hc"],["Nat → Nat","Nat","Nat","i < L","∀ j, j < L → q j = q (L - 1 - j)","carry q L = 0"],
   "nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)");
  const adm=prop(Dec(F.foundation.raw,"def Admissible").body);
  bind("bounded digit projection",project(adm,[2,2,1]).raw,"∀ i, i < L → q i ≤ 18");
  bind("bounded symmetry projection",project(adm,[2,2,2,1]).raw,"∀ i, i < L → q i = q (L - 1 - i)");
  for(let i=0;i<5;i++){
   const refl=i===0?"carry q N":"carry q (N - "+i+")";
   const low="carry q "+i,after="carry q "+(i+1),backAfter="carry q (N - "+(i+1)+")";
   has("typed nongrowing balance"+i,cp.body,"have hEq"+i+" : u "+i+" + 10 * ("+after+" + "+refl+") = 2 * q "+i+" + "+low+" + "+backAfter+" := by");
   has("mapped balance normalization"+i,cp.body,"simpa only [hMap"+i+", Nat.sub_zero, Nat.sub_sub] using (next_column_no_overflow q N "+i+" (by omega) hq.2.2.2.1 hZero)");
  }
  for(let c=0;c<4;c++){
   const row=I.rows[c],body="have hICols"+cparts[c+1],fields=spine(cases[c]),expected=[
    "wordPrefix u 5 = "+JSON.stringify(row.i),"wordPrefix q 5 = "+JSON.stringify(row.j),
    "wordPrefix (carry q) 6 = "+JSON.stringify(row.low),
    "wordPrefix (fun j => carry q (N - j)) 6 = "+JSON.stringify(row.back),row.tail,...(row.front6===null?[]:["carry q 6 = 1"])];
   check("row"+c+" conjunct count",fields.length===expected.length);expected.forEach((x,j)=>bind("row"+c+" exact correlated field"+j,fields[j].raw,x));
   has("row"+c+" I columns",body,"have hICols : "+row.i.map((x,j)=>"u "+j+" = "+x).join(" ∧ ")+" := by simpa [wordPrefix, segment] using hI");
   has("row"+c+" J columns",body,"have hJCols : "+row.j.map((x,j)=>"q "+j+" = "+x).join(" ∧ ")+" := by simpa [wordPrefix, segment] using hJ");
   let carry=0;
   for(let j=0;j<6;j++){
    check("row"+c+" front carry"+j,carry===row.low[j],{carry});
    has("row"+c+" source front carry"+j,body,"have hl"+j+" : carry q "+j+" = "+row.low[j]+" := by simp [carry, hq0, hq1, hq2, hq3, hq4]");
    if(j<5){const numerator=row.j[j]+carry,next=Math.floor(numerator/10);
     check("row"+c+" ground quotient interval"+j,10*next<=numerator&&numerator<10*(next+1));
     certificates.push({label:"row"+c+" front carry recurrence"+j,kind:"exact integer quotient interval",numerator,denominator:10,quotient:next});carry=next;}
   }
   check("row"+c+" reflected terminal0",row.back[0]===0);
   for(let j=0;j<5;j++){
    const solved=row.i[j]+10*(row.low[j+1]+row.back[j])-2*row.j[j]-row.low[j];
    check("row"+c+" reflected carry"+(j+1),solved===row.back[j+1]);
    check("row"+c+" reflected bit"+(j+1),solved===0||solved===1);
    has("row"+c+" source reflected"+(j+1),body,"have hb"+(j+1)+" : carry q (N - "+(j+1)+") = "+row.back[j+1]+" := by omega");
    id("row"+c+" exact reflected balance"+j,String(row.i[j])+"+10*("+row.low[j+1]+"+"+row.back[j]+")", "2*"+row.j[j]+"+"+row.low[j]+"+"+row.back[j+1]);
   }
   has("row"+c+" exact front prefix",body,"have hLow : wordPrefix (carry q) 6 = "+JSON.stringify(row.low)+" := by");
   has("row"+c+" exact reflected prefix",body,"have hBack : wordPrefix (fun j => carry q (N - j)) 6 = "+JSON.stringify(row.back)+" := by");
   has("row"+c+" fifth bound",body,"have hTail : "+row.tail+" := by omega");
   const leaves=["exact Or.inl ⟨hI, hJ, hLow, hBack, hTail⟩","exact Or.inr (Or.inl ⟨hI, hJ, hLow, hBack, hTail⟩)","exact Or.inr (Or.inr (Or.inl ⟨hI, hJ, hLow, hBack, hTail, hLowSix⟩))","exact Or.inr (Or.inr (Or.inr ⟨hI, hJ, hLow, hBack, hTail, hLowSix⟩))"];
   has("row"+c+" exact disjunction injection",body,leaves[c]);
   if(row.front6!==null){has("row"+c+" front6 proof",body,"have hLowSix : carry q 6 = 1 := by change (q 5 + carry q 5) / 10 = 1 rw [hl5] omega");}
   else check("row"+c+" does not fix front6",!body.includes("have hLowSix"));
  }
  check("no reflected6 equality exported",!compact(carryProfile.body).includes("N-6"));
  has("free reflected6 kept bounded",cp.body,"have hTailBit := carry_bounded q N hq.2.2.1 (N - 6) (by omega)");
  has("reflected tail symmetry",cp.body,"have hSym : q (N - 6) = q 5 := by have h := hq.2.2.2.1 5 (by omega) rw [hMirror] at h exact h.symm");
  has("reflected tail equation normalization",cp.body,"have hTailEq := column_equation q (N - 6) rw [hMirrorNext, hSym] at hTailEq");
  contract("current reflected column equation2",Dec(F.foundation.raw,"theorem column_equation "),["q","i"],["Nat → Nat","Nat"],"output q i + 10 * carry q (i + 1) = q i + carry q i");
  contract("current output bound2",Dec(F.foundation.raw,"theorem output_bounded "),["q","i"],["Nat → Nat","Nat"],"output q i ≤ 9");
  has("new J literal clock",main.body,"have hClock : ((t - 6) - 7) + 1 = (t - 6) - 6 := by omega");
  has("new J actual destination",main.body,"have hyStep : Canonical (step (orbit 196 ((t - 6) - 7))) y P := by rw [hStep] exact hy");
  has("new J initial lower width",main.body,"have hBPre : 24 ≤ B := by omega");
  has("new J bounded successor map",main.body,"have hJToI : ∀ i, i < P → nextColumns (columnSum x B) B i = columnSum y P i");
  has("outer bound derives actual nongrowth",main.body,"change columnSum x B 0 = 1 ∨ columnSum x B 0 = 6 at hJOuter");
  has("equal width uses derived nongrowth",main.body,"have hBWidth : B = P := by simpa [nextWidth, hJZero] using hWidthJ");
  has("new J width25 after equal width",main.body,"have hBLarge : 25 ≤ B := by omega");
  check("width25 chronology is noncircular",main.body.indexOf("have hBPre")<main.body.indexOf("have hJZero")&&main.body.indexOf("have hJZero")<main.body.indexOf("have hBLarge"));
  check("CommonFrame exact actual age",compact(Dec(F.common.raw,"def CommonFrame").body).startsWith("110≤T∧"));
  id("actual J next clock","(t-6)-7+1","(t-6)-6",{},["t>=110; all Nat subtractions untruncated"]);
  nonneg("actual J required seven-before room","t-6-7",{t:"110+s"},["s:Nat"]);
  id("B>=24 from P>=25 and P<=B+1","B-24","s+v",{B:"24+s+v"},["P=25+s;B+1=P+v;s,v:Nat"]);
  id("equal width transfers25","B-25","s",{B:"25+s"},["B=P=25+s;s:Nat"]);
  for(let i=0;i<5;i++){
   nonneg("actual bounded output column"+i,"P-1-"+i,{P:"25+s"},["s:Nat"]);
   nonneg("generic bounded current column"+i,"N-1-"+i,{N:"6+s"},["s:Nat"]);
   id("generic reflected index"+i,"N-1-"+i,"N-"+(i+1),{},["N>=6;i<=4"]);
  }
  nonneg("generic symmetry index5","N-1-5",{N:"6+s"},["s:Nat"]);
  id("generic reflected tail index","N-1-5","N-6",{},["N>=6"]);
  id("generic reflected tail successor","N-6+1","N-5",{},["N>=6"]);
  id("tail upper bound identity","9-q5","outSlack+b",{q5:"9-outSlack-b"},["q5+b=out;out+outSlack=9;b<=1;q5,b,out,outSlack:Nat"]);
  id("tail lower bound identity","q5-9","out+bitSlack",{q5:"9+out+bitSlack"},["q5+b=out+10;b+bitSlack=1;all variables Nat"]);
  nonneg("front6 lower quotient endpoint","q5+1-10",{q5:"9+s"},["q5>=9;s:Nat"]);
  nonneg("front6 strict upper quotient endpoint","19-(q5+1)",{q5:"18-v"},["q5<=18;v:Nat; q5+1<=19<20"]);
  const prefixes=I.rows.map(r=>({I:r.i,J:r.j,front:r.low,reflected:r.back,J5:r.tail,front6:r.front6,reflected6:"unfixed"}));
  check("new second-I rank5 scope excluded",!F.source.raw.includes("SecondI")&&!F.source.raw.includes("rank5"));
  check("no native/admission escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(trimComments(F.source.raw))&&!/^axiom /m.test(trimComments(F.source.raw)));
  check("strict implicit setting preserved",F.source.raw.includes("set_option autoImplicit false"));
  return {schema:"p196-independent-actual-J-report-v1",status:"PASS",checks:checks.length,findings:I.manual.length,source:F.source.pin,audit:F.audit.pin,
   stats:{calls:calls.length,source_operands:operands,audit_operands:8,contracts:contracts.length,certificates:certificates.length,new_saved_join_checks:cross},
   comparisons:1,failed_comparisons:0,candidate_edits:0,native:0,old_comparisons:0,inverse_computations:0,certificate_replays:0,
   profiles:prefixes,manual:I.manual,qualification:I.qualification,reused:I.reused,rows:checks,calls,contracts,certificates};
 }catch(e){return {schema:"p196-independent-actual-J-report-v1",status:"FAIL",error:String(e),checks:checks.length,rows:checks,calls,contracts,certificates,source:F.source.pin,audit:F.audit.pin,native:0,old_comparisons:0,inverse_computations:0};}
}
return reviewActualJ(INPUT);
