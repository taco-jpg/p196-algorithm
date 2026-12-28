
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
function verifyActualI(I){
 const checks=[],calls=[],contracts=[],certificates=[],labels=new Set(),F=I.files,D={},stats={sourceOperands:0,auditOperands:0};
 function check(label,ok,evidence=null){
  if(labels.has(label))throw Error("Duplicate label "+label);labels.add(label);
  if(!ok){const e=new Error("Independent actual-I check failed: "+label);e.partial={checks,calls,contracts,certificates,stats};throw e;}
  checks.push({label,pass:true,...(evidence===null?{}:{evidence})});
 }
 function bind(label,a,b){check(label,compact(outer(a))===compact(outer(b)),{actual:a,expected:b});}
 function has(label,s,t){check(label,compact(s).includes(compact(t)),{required:t});}
 function C(label,d,names,types=null,result=null){
  check(label+" ordered arguments",JSON.stringify(d.names)===JSON.stringify(names));
  if(types){const flat=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));types.forEach((t,j)=>bind(label+" type "+names[j],flat[j]?.[1]||"",t));}
  if(result!==null)bind(label+" result",d.result,result);
  contracts.push({label,names:d.names,groups:d.groups,result:d.result});return d;
 }
 function recordCall(L){
  const body=L.scope==="main"?D[L.key].body:Dec(F[L.key].raw,L.scope).body;
  const start=L.start?body.indexOf(L.start):0;
  check(L.label+" scope",start>=0);
  const actual=args(body,L.needle,L.args.length,start).out;
  L.args.forEach((x,j)=>bind(L.label+" operand "+(j+1),actual[j],x));
  stats.sourceOperands+=actual.length;
  if(L.provider){
   const p=Dec(F[L.provider].raw,L.marker);
   if(L.marker==="theorem numeric_time_le_rank"){
    C(L.label+" supplier",p,["tree","hrows","hwidths","n","hn","t"],null,
      "∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r");
    check(L.label+" supplied full12",actual.length===12);
   }else check(L.label+" supplier arity",p.names.length===actual.length,{names:p.names});
  }
  calls.push({label:L.label,source:L.key,needle:L.needle,args:actual,provider:L.provider,marker:L.marker});
 }
 function tuple(body,marker,start=0){
  const at=body.indexOf(marker,start);if(at<0)throw Error("Missing tuple "+marker);
  const a=body.indexOf("⟨",at),b=body.indexOf("⟩",a);
  return body.slice(a+1,b).split(",").map(x=>x.trim());
 }
 function matchTuple(label,actual,expected){
  check(label+" length",actual.length===expected.length);
  expected.forEach((x,j)=>bind(label+" slot "+j,actual[j]||"",x));
 }
 function data(s){
  if(!/^[\s\d,\[\]()]*$/.test(s))throw Error("Unexpected saved list data");
  const t=s.match(/\d+|[\[\](),]/g)||[];let p=0;
  function one(){const x=t[p++];if(/^\d+$/.test(x||""))return Number(x);
   if(x!=="["&&x!=="(")throw Error("Saved list opener");
   const end=x==="["?"]":")",out=[];
   if(t[p]===end){p++;return out;}
   while(true){out.push(one());if(t[p]===end){p++;break;}if(t[p++]!==",")throw Error("Saved list comma");}
   return out;
  }const out=one();if(p!==t.length)throw Error("Saved list trailing");return out;
 }
 function defData(key,name){return data(Dec(F[key].raw,"def "+name+" ").body);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),mem=(x,xs)=>xs.some(y=>same(x,y));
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

 function nonneg(label,expr,sub={},context=[]){
  const v=affine(expr,sub);check(label,Object.values(v).every(x=>x>=0));
  certificates.push({label,kind:"unbounded Nat affine nonnegativity",expression:expr,substitution:sub,context,normal_form:v});
 }
 try {
  for(const [key,v]of Object.entries(F)){
   const b=utf8(v.raw);
   check(key+" Git bytes",gitBlob(b)===v.pin.git_blob);
   if(v.pin.sha256)check(key+" SHA256",sha256(b)===v.pin.sha256);
   if(v.pin.bytes!==undefined)check(key+" byte length",b.length===v.pin.bytes);
  }
  for(const[key,pin]of Object.entries(I.selected))check(key+" selected identity",F[key].pin.git_blob===pin);
  const actualKeys=["I","three","five","four"];
  for(const key of ["parent",...actualKeys,"sole"])D[key]=Dec(F[key].raw,"theorem "+I.names[key][1]);
  const domain="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)";
  const types=["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat","CommonFrame t ell d","K3NotNine t ell W d e g"];
  const originalArgs=["t","ell","W","d","e","g","hCommon","hK3"];
  const transitions=[["I","parent"],["three","I"],["five","three"],["four","five"]];
  const expectedWitnesses=["a","b","V","H","f","N","z","M","w","K","y","P"];
  let history=[...I.historyNames];
  for(const[key,parent]of transitions){
   C(key+" original8",D[key],originalArgs,types);bind(key+" unchanged domain",D[key].domain,domain);
   const np=prop(D[key].result),op=prop(D[parent].result);
   check(key+" whole conjunction shape",np.kind==="and"&&np.right.kind==="exists"&&op.kind==="and"&&op.right.kind==="exists");
   bind(key+" unchanged head consequence",np.left.raw,op.left.raw);
   bind(key+" same original witnesses",np.right.binders,op.right.binders);
   const nf=spine(np.right.body),of=spine(op.right.body);
   check(key+" one appended original branch",nf.length===of.length+1);
   of.forEach((v,j)=>bind(key+" whole old conclusion "+j,nf[j].raw,v.raw));
   const last=afterArrows(nf[nf.length-1],I.guards);
   bind(key+" exact new consequent",last.raw,I.names[key][0]+" t L p");
   const pred=Dec(F[key].raw,"def "+I.names[key][0]);
   C(key+" predicate parameters",pred,["t","L","p"],["Nat","Nat","Nat → Nat"],"Prop");
   const pp=prop(pred.body);check(key+" existential predicate",pp.kind==="exists");
   const ws=binders(pp.binders).names;check(key+" SAME twelve witnesses",same(ws,expectedWitnesses));
   const pf=spine(pp.body);check(key+" complete field count",pf.length===I.fields[key].length);
   I.fields[key].forEach((f,j)=>bind(key+" exact retained field "+j,pf[j].raw,f));
   const parentPred=Dec(F[parent].raw,"def "+I.names[parent][0]),parentP=prop(parentPred.body),parentF=spine(parentP.body);
   parentF.forEach((v,j)=>bind(key+" whole predicate parent "+j,pf[j].raw,v.raw));
   const ex=auditExamples(F[key+"Audit"].raw);
   check(key+" one complete audit",ex.length===1);
   bind(key+" audit domain",ex[0].domain,D[key].domain);bind(key+" audit conclusion",ex[0].result,D[key].result);
   bind(key+" full audit proof",ex[0].body,"by exact "+I.names[key][1]+" "+originalArgs.join(" "));
   const aa=args(ex[0].body,I.names[key][1],8).out;
   aa.forEach((v,j)=>bind(key+" audit argument "+j,v,originalArgs[j]));stats.auditOperands+=8;
   check(key+" axiom query",F[key+"Audit"].raw.includes("#print axioms ")&&F[key+"Audit"].raw.includes("."+I.names[key][1]));
   matchTuple(key+" global parent destructure",tuple(D[key].body,"obtain ⟨"),["hExisting","p","L",...history]);
   matchTuple(key+" global parent preservation",tuple(D[key].body,"refine ⟨"),["hExisting","p","L",...history,"?_"]);
   has(key+" exact branch intros",D[key].body,"intro "+I.guardArgs.join(" "));
   const start=D[key].body.indexOf("intro hEleven"),oldWitnesses=parent==="parent"?expectedWitnesses.slice(0,10):expectedWitnesses;
   matchTuple(key+" actual parent destructure",tuple(D[key].body,"obtain ⟨",start),[...oldWitnesses,...I.factNames[parent]]);
   const endAt=D[key].body.lastIndexOf("exact ⟨");
   matchTuple(key+" actual return preservation",tuple(D[key].body,"exact ⟨",endAt),[...expectedWitnesses,...I.factNames[key]]);
   const inv=JSON.parse(I.evidence[key+"Inverse"].raw);
   const ih=Dec((inv.old_header||inv.parent_header)+" := by\n trivial\n","theorem "+I.names[parent][1]);
   const nh=Dec(inv.selected_header+" := by\n trivial\n","theorem "+I.names[key][1]);
   bind(key+" saved inverse old domain",ih.domain,D[parent].domain);
   bind(key+" saved inverse old result",ih.result,D[parent].result);
   bind(key+" saved inverse new domain",nh.domain,D[key].domain);
   bind(key+" saved inverse new result",nh.result,D[key].result);
   const ip=inv.parent||inv.parent_source,sp=inv.selected||inv.selected_source;
   check(key+" inverse exact parent identity",ip.git_blob===F[parent].pin.git_blob);
   check(key+" inverse exact target identity",sp.git_blob===F[key].pin.git_blob);
   history.push({I:"hThirdEarlierBranch",three:"hRestrictedBranch",five:"hFiveCutBranch",four:"hFourCaseBranch"}[key]);
  }
  C("sole public8",D.sole,["n","t","hn","ht","d","L","hd","hL"],
    ["Nat","Nat","0 < n","2 ≤ t","Nat → Nat","Nat","Canonical (orbit n t) d L","5 ≤ L"],
    "wordPrefix (columnSum d L) 5 ≠ [2,5,17,14,15]");
  const sa=auditExamples(F.soleAudit.raw);check("sole one complete audit",sa.length===1);
  bind("sole audit domain",sa[0].domain,D.sole.domain);bind("sole audit result",sa[0].result,D.sole.result);
  const soleAuditArgs=args(sa[0].body,I.names.sole[1],8).out;
  D.sole.names.forEach((x,j)=>bind("sole audit argument "+j,soleAuditArgs[j],x));stats.auditOperands+=8;
  check("sole axiom query",F.soleAudit.raw.includes("#print axioms P196.Direct196Nongrowth.FourEarlierRankZeroExclusion."+I.names.sole[1]));
  for(const key of ["I","sole","three","five","four"]){
   const raw=trimComments(F[key].raw);
   check(key+" no admission escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(raw)&&!/^axiom\s/m.test(raw));
   check(key+" strict implicit policy",raw.includes("set_option autoImplicit false"));
  }
  I.ledger.forEach(recordCall);
  C("new finite branch-target helper",Dec(F.I.raw,"private theorem branch_target_supported"),["p","q","h"],
   ["List Nat","List Nat","(p, q) ∈ earlierPairs"],"q ∈ branchTargets");
  has("new branch-target proof actual pair",F.I.raw,"exact of_decide_eq_true ((List.all_eq_true.mp hChecked) (p, q) h)");
  const cf=Dec(F.common.raw,"def CommonFrame");
  check("CommonFrame supplies exact age",compact(cf.body).startsWith("110≤T∧"));
  has("I literal step clock",D.I.body,"have hClock : ((t - 6) - 6) + 1 = (t - 6) - 5 := by omega");
  has("I same retained canonical destination",D.I.body,"have hwStep : Canonical (step (orbit 196 ((t - 6) - 6))) w K := by rw [hStep] exact hw");
  has("I bounded map only",D.I.body,"have hIToH : ∀ i, i < K → nextColumns (columnSum y P) P i = columnSum w K i");
  has("I same width bound",D.I.body,"have hWidthBound : K ≤ P + 1 := by rw [← hWidthI] unfold nextWidth split <;> omega");
  has("I width25 derived",D.I.body,"have hPLarge : 25 ≤ P := by omega");
  has("I phase2 complete",D.I.body,"exact Or.inl ⟨hTwo, hZero, hEq⟩");
  has("I phase13 complete",D.I.body,"exact Or.inr ⟨hThirteen, hOne, hEq⟩");
  has("I phase2 width transport",D.I.body,"simpa [nextWidth, hZero] using hWidthI");
  has("I phase13 width transport",D.I.body,"simpa [nextWidth, hOne] using hWidthI");
  C("small outer API",Dec(F.provider_foundation.raw,"theorem outer_small_no_overflow"),["q","L","ha","hsmall"],
   ["Nat → Nat","Nat","Admissible L q","q 0 ≤ 8"],"carry q L = 0");
  C("large outer API",Dec(F.provider_foundation.raw,"theorem outer_large_overflow"),["q","L","ha","hlarge"],
   ["Nat → Nat","Nat","Admissible L q","10 ≤ q 0"],"carry q L = 1");
  const adm=prop(Dec(F.provider_foundation.raw,"def Admissible").body);
  bind("Admissible bounded symmetry projection",project(adm,[2,2,2,1]).raw,"∀ i, i < L → q i = q (L - 1 - i)");
  const cw=Dec(F.sole.raw,"private theorem current_width");
  C("sole current-width helper5",cw,["q","L","ha","hL","hroot"],
   ["Nat → Nat","Nat","Admissible L q","5 ≤ L","wordPrefix q 5 = [2,5,17,14,15]"],"7 ≤ L");
  for(const [i,n]of[[1,5],[3,14],[4,15]])has("sole digit"+i+" projection",cw.body,"have h"+i+" : q "+i+" = "+n+" := congrArg (fun xs : List Nat => xs.getD "+i+" 0) hroot");
  has("sole symmetry same index1",cw.body,"have hs := ha.2.2.2.1 1 (by omega)");
  has("sole exhaustive short widths",cw.body,"have hwidths : L = 5 ∨ L = 6 := by omega");
  has("sole width5 contradiction",cw.body,"have heq : q 1 = q 3 := by simpa only [hfive] using hs omega");
  has("sole width6 contradiction",cw.body,"have heq : q 1 = q 4 := by simpa only [hsix] using hs omega");
  const ds=I.donor_span,donor=F.provider_transportDonor.raw.slice(ds.start,ds.end);
  check("sole exact donor slice",donor===I.donor_literal);
  check("sole retained 1501-byte donor",F.sole.raw.includes(donor)&&utf8(donor).length===1501);
  check("sole donor Git identity",gitBlob(utf8(donor))===ds.pin.git_blob);
  check("sole donor SHA identity",sha256(utf8(donor))===ds.pin.sha256);
  const sr=Dec(F.sole.raw,"private theorem saved_complete_row");
  bind("sole saved complete row type",sr.result,"SevenColumn.prefixPredecessors [2,5,17,14,15] = [[1,2,18,16,17]]");
  has("sole row projects saved certificate",sr.body,"((List.all_eq_true.mp _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows) ([2,5,17,14,15], [[1,2,18,16,17]]) hmember)");
  const fr=defData("fifteenTable","fifteenRows");
  check("sole exact saved row present",fr.some(r=>same(r,[[2,5,17,14,15],[[1,2,18,16,17]]])));
  const zr=Dec(F.sole.raw,"private theorem saved_rank_zero");
  bind("sole existing rank-zero type",zr.result,"lookup EarlierFiveAncestryCuts.rankTree [1,2,18,16,17] = some 0");
  bind("sole rank-zero proof imports exact literal node",zr.body,"rfl");
  check("sole accepted rank zero literal retained",F.provider_earlier.raw.includes("RankTree.node 2626957 [1,2,18,16,17] 0"));
  bind("accepted lookup API use",Dec(F.provider_certificate.raw,"def lookup ").body,"lookupKey tree (wordCode w) w");
  has("sole singleton child binding",D.sole.body,"have hchild : wordPrefix q 5 = [1,2,18,16,17] := List.mem_singleton.mp hmem");
  has("sole rank uses same canonical prefix",D.sole.body,"change lookup EarlierFiveAncestryCuts.rankTree (wordPrefix q 5) = some 0 rw [hchild] exact saved_rank_zero");
  check("sole final time contradiction",compact(D.sole.body).endsWith("hRankomega"));
  const current=Dec(F.second.raw,"theorem numeric_after_two_no_rank_one_parent"),old=Dec(F.secondOriginal.raw,"theorem numeric_after_two_no_rank_one_parent");
  bind("current rank public domain identical",current.domain,old.domain);bind("current rank public result identical",current.result,old.result);
  check("current rank exact selected provider",F.second.pin.git_blob==="d1842e2a5f11c9acfee862d50256563e1191f2cc");
  check("current rank late old identity recorded",I.evidence.cutsLate.raw.includes(F.secondOriginal.pin.git_blob));
  check("current rank late selected identity recorded",I.evidence.cutsLate.raw.includes(F.second.pin.git_blob));
  for(const[key,provider,marker,age]of[["three","six","numeric_after_one_no_empty_parent",1],["five","second","numeric_after_two_no_rank_one_parent",2],["four","root41","numeric_after_four_no_excluded_I",4]]){
   const d=Dec(F[provider].raw,"theorem "+marker);
   C(key+" cut exact generic8",d,["n","t","hn","ht","d","L","hd","hL"],
    ["Nat","Nat","0 < n",age+" ≤ t","Nat → Nat","Nat","Canonical (orbit n t) d L","5 ≤ L"]);
   has(key+" age from SAME CommonFrame",D[key].body,"have hTime0 := hCommon.1 omega");
  }
  const er=defData("earlierTable","earlierRows"),br=defData("branchTable","branchRows");
  const bt=br.map(r=>r[0]),ep=er.flatMap(r=>r[1].map(q=>[r[0],q]));
  ep.forEach((p,i)=>check("new branch-target implication "+i,mem(p[1],bt)));
  const pairs=br.flatMap(r=>r[1].map(q=>[r[0],q]));
  check("starting saved correlated pairs15",pairs.length===15);
  const cut3=[[2,5,17,14,15],[13,7,17,2,18],[13,16,17,11,18]],cut2=[[13,7,17,2,9],[13,7,17,11,18]];
  const empty=defData("six","emptyRoots"),rank1=defData("second","cutRoots"),excluded=defData("root41","excludedI");
  check("three empty root0 exactly included",mem(cut3[1],empty));check("three empty root1 exactly included",mem(cut3[2],empty));
  cut2.forEach((w,i)=>check("five rank-one root"+i+" included",mem(w,rank1)));
  bind("three filter is exact new cuts",Dec(F.three.raw,"def survivingBranchPairs ").body,"branchPairs.filter (fun pq => decide (pq.2 ≠ [2,5,17,14,15] ∧ pq.2 ≠ [13,7,17,2,18] ∧ pq.2 ≠ [13,16,17,11,18]))");
  bind("five filter is exact new cuts",Dec(F.five.raw,"def rankSurvivingBranchPairs ").body,"survivingBranchPairs.filter (fun pq => decide (pq.2 ≠ [13,7,17,2,9] ∧ pq.2 ≠ [13,7,17,11,18]))");
  bind("four filter uses imported exact excludedI",Dec(F.four.raw,"def fourRemainingBranchPairs ").body,"rankSurvivingBranchPairs.filter (fun pq => decide (pq.2 ∉ P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.excludedI))");
  for(const[key,record,proof]of[["three","hPairHI","hNotSmall, hNotEmpty0, hNotEmpty1"],["five","hSurvive","hNotRank0, hNotRank1"],["four","hRankSurvive","hNoExcluded"]])
   has(key+" pair membership exact filters",D[key].body,"apply List.mem_filter.mpr exact ⟨"+record+", by simp ["+proof+"]⟩");
  const p12=pairs.filter(p=>!mem(p[1],cut3)),p10=p12.filter(p=>!mem(p[1],cut2)),p4=p10.filter(p=>!mem(p[1],excluded));
  check("saved-only filter15 to12",p12.length===12);check("saved-only filter12 to10",p10.length===10);check("saved-only filter10 to4",p4.length===4);
  const expected=[
   [[4,11,15,10,11],[13,7,8,2,9]],
   [[4,11,15,10,11],[13,7,8,11,18]],
   [[4,14,2,16,5],[2,7,1,8,2]],
   [[4,14,2,16,8],[2,7,1,8,4]]];
  expected.forEach((p,i)=>check("exact final correlated survivor"+i,same(p4[i],p),{pair:p}));
  check("both outer phases retained",p4.filter(p=>p[1][0]===2).length===2&&p4.filter(p=>p[1][0]===13).length===2);
  check("all three H histories retained",new Set(p4.map(p=>JSON.stringify(p[0]))).size===3);
  id("global literal predecessor clock","(t-6)-6+1","(t-6)-5",{},["t>=110; both Nat subtractions untruncated"]);
  id("global common age normal form","(t-6)-6","98+s",{t:"110+s"},["s:Nat"]);
  id("global six-before room","t-6","104+s",{t:"110+s"},["s:Nat"]);
  for(const age of [1,2,3,4,6])nonneg("actual I age supports "+age,"(t-6)-6-"+age,{t:"110+s"},["s:Nat"]);
  nonneg("I time six-before is at least6","t-6-6",{t:"110+s"},["s:Nat"]);
  id("I width25 from K26 and K<=P+1","P-25","s+v",{P:"25+s+v"},["K=26+s;P+1=K+v;s,v:Nat"]);
  for(let i=0;i<5;i++){
   nonneg("I/H bounded prefix index"+i,"K-1-"+i,{K:"26+s"},["s:Nat"]);
   nonneg("I predecessor bounded prefix index"+i,"P-1-"+i,{P:"25+s"},["s:Nat"]);
   nonneg("sole output bounded prefix index"+i,"L-1-"+i,{L:"7+s"},["s:Nat"]);
   nonneg("sole predecessor bounded prefix index"+i,"W-1-"+i,{W:"6+s"},["s:Nat"]);
  }
  id("sole L5 reflection index1","L-1-1","3",{L:"5"},["Nat reflection index in range"]);
  id("sole L6 reflection index1","L-1-1","4",{L:"6"},["Nat reflection index in range"]);
  check("sole width5 numerical contradiction",5!==14);check("sole width6 numerical contradiction",5!==15);
  id("sole predecessor actual clock","t-1+1","t",{},["t>=2"]);
  id("sole W6 from L7 growth","L-1","6+s",{L:"7+s"},["W=L-1;L>=7;s:Nat"]);
  nonneg("sole W6 nongrowth","W-6",{W:"7+s"},["L=W;L>=7;s:Nat"]);
  nonneg("sole time contradiction strict gap","t-1-1",{t:"2+s"},["t=2+s;s:Nat; rank bound t-1<=0 contradicts t-1>=1"]);
  check("source peer remains non-native",I.qualification.includes("No Lean native execution"));
  return {schema:"p196-independent-actual-I-and-15-to4-report-v1",status:"PASS",checks:checks.length,findings:I.manual.length,
   comparison_count:1,native_executions:0,inverse_recomputations:0,certificate_replays:0,old_comparison_replays:0,candidate_source_edits:0,
   selected:I.selected,scope:I.claim,stats:{...stats,calls:calls.length,contracts:contracts.length,certificates:certificates.length},
   manual:I.manual,correlated_survivors:p4,qualification:I.qualification,reused:I.reused,rows:checks,calls,contracts,certificates};
 }catch(e){return {schema:"p196-independent-actual-I-and-15-to4-report-v1",status:"FAIL",error:String(e),checks:checks.length,rows:checks,calls,contracts,certificates,stats,selected:I.selected,native_executions:0,old_comparison_replays:0,inverse_recomputations:0,certificate_replays:0};}
}
return verifyActualI(INPUT);
