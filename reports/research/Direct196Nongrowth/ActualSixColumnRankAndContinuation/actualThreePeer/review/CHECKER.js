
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
function verifyActualThreeI(I){
 const checks=[],calls=[],contracts=[],certificates=[],labels=new Set(),F=I.files;
 const mainName="global_not_nine_fifteen_sixteen_four_fourth_three_cases",parentName="global_not_nine_fifteen_sixteen_four_fourth_earlier";
 function check(label,ok,evidence=null){if(labels.has(label))throw Error("Duplicate label "+label);labels.add(label);if(!ok)throw Error("Actual-three-I check failed: "+label);checks.push({label,pass:true,...(evidence===null?{}:{evidence})});}
 function bind(label,a,b){check(label,compact(outer(a))===compact(outer(b)),{actual:a,expected:b});}
 function has(label,a,b){check(label,compact(a).includes(compact(b)),{required:b});}
 function contract(label,d,names,types,result=null){check(label+" ordered arguments",JSON.stringify(d.names)===JSON.stringify(names));const flat=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));types.forEach((v,j)=>bind(label+" type "+names[j],flat[j]?.[1]||"",v));if(result!==null)bind(label+" result",d.result,result);contracts.push({label,names:d.names,groups:d.groups,result:d.result});}
 function tuple(s,marker,start=0){const at=s.indexOf(marker,start);if(at<0)throw Error("Missing tuple "+marker);const a=s.indexOf("⟨",at),b=s.indexOf("⟩",a);return s.slice(a+1,b).split(",").map(x=>x.trim());}
 function tupleEq(label,a,b){check(label+" count",a.length===b.length);b.forEach((v,j)=>bind(label+" slot"+j,a[j]||"",v));}
 function disj(n){const r=[];while(n.kind==="or"){r.push(n.left);n=n.right;}r.push(n);return r;}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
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

 function nonneg(label,expr,sub,context){const v=affine(expr,sub);check(label,Object.values(v).every(x=>x>=0));certificates.push({label,kind:"unbounded Nat affine nonnegativity",expression:expr,substitution:sub,context,normal_form:v});}
 try{
  for(const[key,v]of Object.entries(F)){const b=utf8(v.raw);check(key+" exact Git body",gitBlob(b)===v.pin.git_blob);if(v.pin.sha256)check(key+" exact SHA256",sha256(b)===v.pin.sha256);if(v.pin.bytes!==undefined)check(key+" exact bytes",b.length===v.pin.bytes);}
  for(const[key,v]of Object.entries(I.evidence)){const b=utf8(v.raw);check(key+" evidence Git",gitBlob(b)===v.pin.git_blob);check(key+" evidence SHA",sha256(b)===v.pin.sha256);}
  check("selected source exact",F.source.pin.git_blob==="ec30e286f84832ac4675aba9f5e26bf206ecf794");
  check("selected audit exact",F.audit.pin.git_blob==="83bd4cee925faa63fa900e1a5ba20cbc79218ea2");
  const main=Dec(F.source.raw,"theorem "+mainName),parent=Dec(F.parent.raw,"theorem "+parentName);
  const dn=["t","ell","W","d","e","g","hCommon","hK3"],dt=["Nat","Nat","Nat","Nat → Nat","Nat → Nat","Nat → Nat","CommonFrame t ell d","K3NotNine t ell W d e g"];
  contract("original8 actual domain",main,dn,dt);bind("original domain literal",main.domain,parent.domain);
  const np=prop(main.result),pp=prop(parent.result);check("whole parent conjunction",np.kind==="and"&&pp.kind==="and"&&np.right.kind==="exists"&&pp.right.kind==="exists");
  bind("whole head refinement",np.left.raw,pp.left.raw);bind("same original p L",np.right.binders,pp.right.binders);
  const nf=spine(np.right.body),pf=spine(pp.right.body);check("one appended global branch",nf.length===pf.length+1);
  pf.forEach((v,j)=>bind("whole parent public field"+j,nf[j].raw,v.raw));
  bind("new branch all nine antecedents",afterArrows(nf[nf.length-1],I.guards).raw,"ActualThreeFourthEarlierChain t L p");
  const pd=Dec(F.source.raw,"def ActualThreeFourthEarlierChain"),opd=Dec(F.parent.raw,"def ActualFourFourthEarlierChain");
  contract("actual predicate3",pd,["t","L","p"],["Nat","Nat","Nat → Nat"],"Prop");
  const pr=prop(pd.body),opr=prop(opd.body),nfs=spine(pr.body),ofs=spine(opr.body),witnesses=["a","b","V","H","f","N","z","M","w","K","y","P","x","B"];
  check("SAME fourteen witness names",same(binders(pr.binders).names,witnesses));
  bind("SAME fourteen witness types",pr.binders,opr.binders);
  check("whole55 parent and58 new fields",ofs.length===55&&nfs.length===58);
  I.fields.forEach((f,j)=>bind("exact retained/new field"+j,nfs[j].raw,f));
  ofs.forEach((f,j)=>bind("literal parent field"+j,nfs[j].raw,f.raw));
  tupleEq("whole public destructure",tuple(main.body,"obtain ⟨"),["hExisting","p","L",...I.historyNames]);
  tupleEq("whole public return",tuple(main.body,"refine ⟨"),["hExisting","p","L",...I.historyNames,"?_"]);
  has("same nine conclusion-side conditions",main.body,"intro "+I.guardArgs.join(" "));
  tupleEq("whole SAME actual destructure",tuple(main.body,"obtain ⟨",main.body.indexOf("intro hEleven")),[...witnesses,...I.parentFactNames]);
  tupleEq("whole SAME actual return",tuple(main.body,"exact ⟨",main.body.lastIndexOf("exact ⟨")),[...witnesses,...I.parentFactNames,...I.newFactNames]);
  const inv=JSON.parse(I.evidence.inverse.raw),ih=Dec(inv.parent_header+" := by\n trivial\n","theorem "+parentName),nh=Dec(inv.selected_header+" := by\n trivial\n","theorem "+mainName);
  bind("saved parent header domain",ih.domain,parent.domain);bind("saved parent header result",ih.result,parent.result);
  bind("saved selected header domain",nh.domain,main.domain);bind("saved selected header result",nh.result,main.result);
  check("inverse exact parent pin",inv.parent_source.git_blob===F.parent.pin.git_blob);check("inverse exact selected pin",inv.selected_source.git_blob===F.source.pin.git_blob);
  const aud=auditExamples(F.audit.raw);check("one original8 audit",aud.length===1);bind("audit full domain",aud[0].domain,main.domain);bind("audit full conclusion",aud[0].result,main.result);
  bind("audit complete application",aud[0].body,"by exact "+mainName+" "+dn.join(" "));
  const aa=args(aud[0].body,mainName,8).out;dn.forEach((v,j)=>bind("audit operand"+j,aa[j],v));
  check("axiom query retained",F.audit.raw.includes("#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthThreeCases."+mainName));
  let operands=0;
  for(const L of I.ledger){
   const start=L.start?main.body.indexOf(L.start):0;check(L.label+" scope",start>=0);
   const a=args(main.body,L.needle,L.args.length,start).out;
   L.args.forEach((v,j)=>bind(L.label+" operand"+j,a[j],v));operands+=a.length;
   if(L.provider){const d=Dec(F[L.provider].raw,L.marker);check(L.label+" provider arity",d.names.length===a.length,{names:d.names});}
   calls.push({label:L.label,needle:L.needle,args:a,provider:L.provider,marker:L.marker});
  }
  const cert=Dec(F.certificate.raw,"theorem numeric_after_six_ne_second_I"),oldCert=Dec(F.certificateR0.raw,"theorem numeric_after_six_ne_second_I");
  contract("selected certificate full8",cert,["n","t","hn","ht","d","L","hd","hL"],
   ["Nat","Nat","0 < n","6 ≤ t","Nat → Nat","Nat","Canonical (orbit n t) d L","5 ≤ L"],
   "wordPrefix (columnSum d L) 5 ≠ [13,7,8,11,18]");
  bind("certificate public domain unchanged",cert.domain,oldCert.domain);bind("certificate public conclusion unchanged",cert.result,oldCert.result);
  check("current certificate exact identity",F.certificate.pin.git_blob==="3abf33756097360b7550dd334108ceb28c53fd87");
  check("current certificate unchanged audit",F.certificateAudit.pin.git_blob==="91defa6b083227531c269c7bcf1a2b92b6a85e27");
  const ca=auditExamples(F.certificateAudit.raw),applied=ca.filter(x=>x.names.length===8);
  check("certificate exact full8 audit retained",applied.length===1);
  bind("certificate audit full8 domain",applied[0].domain,cert.domain);bind("certificate audit full8 result",applied[0].result,cert.result);
  const rem=Dec(F.source.raw,"private theorem remove_second_ports");
  contract("profile removal full5",rem,["q","u","N","hPorts","hNot"],
   ["Nat → Nat","Nat → Nat","Nat","FourFourthCarryProfile q N u","wordPrefix u 5 ≠ [13,7,8,11,18]"],"ThreeFourthCarryProfile q N u");
  const oldProf=Dec(F.parent.raw,"def FourFourthCarryProfile"),newProf=Dec(F.source.raw,"def ThreeFourthCarryProfile");
  bind("profile exact same parameters",oldProf.domain,newProf.domain);
  const oldArms=disj(prop(oldProf.body)),newArms=disj(prop(newProf.body));
  check("four inherited and three selected arms",oldArms.length===4&&newArms.length===3);
  I.retainedArmIndices.forEach((oldIndex,j)=>bind("literal kept profile arm"+(oldIndex+1),newArms[j].raw,oldArms[oldIndex].raw));
  bind("removed arm has exact conflicting first field",spine(oldArms[1])[0].raw,"wordPrefix u 5 = [13,7,8,11,18]");
  bind("profile removal complete logical proof",rem.body,"by unfold FourFourthCarryProfile at hPorts unfold ThreeFourthCarryProfile rcases hPorts with hFirst | hSecond | hThird | hFourth · exact Or.inl hFirst · exact False.elim (hNot hSecond.1) · exact Or.inr (Or.inl hThird) · exact Or.inr (Or.inr hFourth)");
  check("no reflected6 assignment added",!compact(newProf.body).includes("N-6"));
  bind("only I-component filter",Dec(F.source.raw,"def threeFourthPairs ").body,"fourFourthPairs.filter (fun pq => decide (pq.1 ≠ [13,7,8,11,18]))");
  has("filter uses SAME I/J pair",main.body,"unfold threeFourthPairs apply List.mem_filter.mpr exact ⟨hFourPairIJ, by simp [hNotSecondI]⟩");
  const rows=I.parentRows.filter(r=>!same(r.i,I.excluded));
  check("exactly one saved profile removed",rows.length===3);
  I.retainedArmIndices.forEach((i,j)=>check("saved surviving correlated row"+j,same(rows[j],I.parentRows[i])));
  has("literal actual age statement",main.body,"have hTime : 6 ≤ (t - 6) - 6 := by have hTime0 := hCommon.1 omega");
  check("actual common age>=110",compact(Dec(F.common.raw,"def CommonFrame").body).startsWith("110≤T∧"));
  bind("SAME I canonical predicate field",nfs[30].raw,"Canonical (orbit 196 ((t - 6) - 6)) y P");
  bind("SAME I width retained",nfs[31].raw,"25 ≤ P");
  id("actual I clock normal form","(t-6)-6","98+s",{t:"110+s"},["t>=110;s:Nat"]);
  nonneg("required age6 follows internally","(t-6)-6-6",{t:"110+s"},["t>=110;s:Nat; Nat subtractions untruncated"]);
  nonneg("retained width25 supplies5","P-5",{P:"25+s"},["s:Nat"]);
  check("actual starting value positive",196>0);
  const correction=JSON.parse(I.evidence.correction.raw);
  check("history old certificate exact",correction.originalSource===F.certificateR0.pin.git_blob);
  check("history unchanged certificate audit",correction.unchangedAudit===F.certificateAudit.pin.git_blob);
  let amended=F.certificateR0.raw,total=0;
  for(const [j,c]of correction.changes.entries()){
   const count=amended.split(c.oldField).length-1;check("recorded selector occurrence"+j,count===c.occurrences);
   amended=amended.split(c.oldField).join(c.newField);total+=count;
  }
  check("exact seven selectors repaired",total===7);
  check("whole current certificate equals exact selector delta",amended===F.certificate.raw);
  check("history has zero type/node/rank/data changes",correction.publicTypeChanges===0&&correction.nodeOrRankChanges===0&&correction.tableDataChanges===0);
  check("history correction is static not native failure",correction.nativeFailures===0&&correction.status==="STATIC_SOURCE_IMPORT_NAME_DEFECT_CORRECTED_BEFORE_COMPARISON");
  const m=JSON.parse(I.evidence.earlyInputManifest.raw),parts=[0,1,2,3].map(j=>I.evidence["earlyInput"+j]),earlyRaw=parts.map(v=>v.raw).join(""),earlyBytes=utf8(earlyRaw);
  check("early input computed whole Git",gitBlob(earlyBytes)===m.whole.git_blob);
  check("early input computed whole SHA",sha256(earlyBytes)===m.whole.sha256);
  check("early input computed whole bytes",earlyBytes.length===m.whole.bytes);
  check("early input remains computed-only",m.whole_status==="COMPUTED_ONLY_WHOLE");
  parts.forEach((v,j)=>check("early input exact part"+j,v.pin.git_blob===m.parts[j].git_blob));
  check("early input never executed",m.comparisons===0&&m.native===0&&m.status==="UNEXECUTED_SUPERSEDED_DEPENDENCY_INPUT");
  const E=JSON.parse(earlyRaw);
  check("early input exact old supplier preserved",E.bodies.certificate===F.certificateR0.raw&&E.pins.certificate.git_blob===F.certificateR0.pin.git_blob);
  check("early actual source unchanged",E.bodies.source===F.source.raw);
  check("early actual audit unchanged",E.bodies.audit===F.audit.raw);
  const meta=JSON.parse(I.evidence.metadata.raw),first=JSON.parse(I.evidence.firstMetadata.raw);
  check("current metadata pins selected supplier",meta.certificate.source.git_blob===F.certificate.pin.git_blob);
  check("current metadata pins audit",meta.certificate.audit.git_blob===F.certificateAudit.pin.git_blob);
  check("current metadata keeps old supplier history",meta.dependency_history.old_source.git_blob===F.certificateR0.pin.git_blob);
  check("first metadata actual source unchanged",first.source.git_blob===F.source.pin.git_blob);
  check("first metadata actual audit unchanged",first.audit.git_blob===F.audit.pin.git_blob);
  const peer=JSON.parse(I.evidence.certificatePeer.raw);
  check("closed1155 exact current supplier",peer.selected.certificate.source.git_blob===F.certificate.pin.git_blob);
  check("closed1155 exact unchanged audit",peer.selected.certificate.audit.git_blob===F.certificateAudit.pin.git_blob);
  check("closed1155 scope retained",peer.summary.checks===1155&&peer.summary.findings===11&&peer.summary.native===0);
  check("historical author pending status not rewritten",meta.certificate.independent==="PENDING_VERIFICATION387");
  check("no source admission escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(trimComments(F.source.raw))&&!/^axiom /m.test(trimComments(F.source.raw)));
  check("source strict implicit policy",F.source.raw.includes("set_option autoImplicit false"));
  return {schema:"p196-independent-actual-three-I-report-v1",status:"PASS",checks:checks.length,findings:I.manual.length,source:F.source.pin,audit:F.audit.pin,
   stats:{source_calls:calls.length,source_operands:operands,audit_operands:8,contracts:contracts.length,certificates:certificates.length,retained_parent_fields:55,actual_fields:58,retained_profile_arms:[1,3,4]},
   selected_supplier:F.certificate.pin,supplier_audit:F.certificateAudit.pin,selected_comparisons:1,failed_comparisons:0,source_edits:0,audit_edits:0,native:0,old_reviews:0,inverse_computations:0,certificate_replays:0,
   retained_rows:rows,manual:I.manual,reused:I.reused,qualification:I.qualification,rows:checks,calls,contracts,certificates};
 }catch(e){return {schema:"p196-independent-actual-three-I-report-v1",status:"FAIL",error:String(e),checks:checks.length,rows:checks,calls,contracts,certificates,source:F.source.pin,audit:F.audit.pin,native:0,old_reviews:0,inverse_computations:0,certificate_replays:0};}
}
return verifyActualThreeI(INPUT);
