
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

function review(I) {
 const checks=[],calls=[],contracts=[],certificates=[];
 function check(label,ok,detail){const r={label,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)throw Error(label);}
 function same(label,a,b){const ok=compact(a)===compact(b);check(label,ok,ok?undefined:{actual:a,expected:b});}
 function exact(label,a,b){check(label,a===b,a===b?undefined:{actual:a,expected:b});}
 function json(label,a,b){exact(label,JSON.stringify(a),JSON.stringify(b));}
 function dc(k,m){return Dec(I.files[k].raw,m);}
 function tuple(body,needle,last=false){const at=last?body.lastIndexOf(needle):body.indexOf(needle);if(at<0)throw Error("tuple marker "+needle);const l=body.indexOf("⟨",at),r=body.indexOf("⟩",l);if(l<0||r<0)throw Error("tuple delimiter");return body.slice(l+1,r).split(",").map(x=>x.trim());}
 function call(body,c,kind="source"){const st=c.fromToken?body.indexOf(c.fromToken):0;if(st<0)throw Error("call start "+c.label);const callee=c.needle.trimEnd();let at=body.indexOf(callee,st);while(at>=0&&!/\s/.test(body[at+callee.length]||""))at=body.indexOf(callee,at+1);if(at<0)throw Error("callee delimiter "+c.label);const a=args(body,callee,c.expected.length,at).out;check(c.label+" arity",a.length===c.expected.length);for(let j=0;j<a.length;j++)same(c.label+" operand "+(j+1),a[j],c.expected[j]);calls.push({kind,label:c.label,callee:c.needle.trim(),operands:a});}
 function haveType(body,name){const at=body.indexOf("have "+name+" :");if(at<0)throw Error("have "+name);const s=body.slice(at+("have "+name).length),c=topAt(s,":"),a=topAt(s,":=");if(a<c)throw Error("have delimiters");return s.slice(c+1,a).trim();}
 function orRows(n){return n.kind==="or"?[n.left,...orRows(n.right)]:[n];}
 function typed(label,d,names,domain,result){json(label+" caller names",d.names,names);same(label+" full domain",d.domain,domain);same(label+" full result",d.result,result);contracts.push({label,names,domain:d.domain,result:d.result});}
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
   const b=utf8(v.raw);check(k+" exact bytes",b.length===v.pin.bytes);check(k+" exact SHA256",sha256(b)===v.pin.sha256);check(k+" exact Git blob",gitBlob(b)===v.pin.git_blob);
  }
  exact("Selected upper source",I.files.source.pin.git_blob,"6b7609a274ccde8e9ad2792578a6d7829f38d5f1");
  exact("Selected upper audit",I.files.audit.pin.git_blob,"979f11ce860e1ea05821b5657f7d17a2a8f1f8c3");
  const PB=JSON.parse(I.files.parentPeerBinding.raw),GB=JSON.parse(I.files.genericPeerBinding.raw),AB=JSON.parse(I.files.authorBinding.raw);
  exact("Parent592 exact selected source",PB.selected.next.source.git_blob,I.files.parent.pin.git_blob);
  exact("Parent592 exact audit",PB.selected.next.audit.git_blob,I.files.parentAudit.pin.git_blob);
  check("Closed parent592/14 reused",PB.summary.checks===592&&PB.summary.findings===14);
  exact("Generic705 exact rank source",GB.selected.rank.git_blob,I.files.generic.pin.git_blob);
  exact("Generic705 exact rank audit",GB.selected.rank_audit.git_blob,I.files.genericAudit.pin.git_blob);
  check("Closed generic705/15 reused",GB.summary.checks===705&&GB.summary.findings===15);
  check("Independent generic author/reviewer distinct from wrapper author",GB.reviewer==="Support388"&&GB.author==="Direct386");
  check("Parent and generic native scopes remain separate",PB.summary.native===0&&GB.summary.native===0);
  check("Historical author qualification keeps61 to63",AB.qualification.prior_chain_fields===61&&AB.qualification.current_chain_fields===63);
  const src=I.files.source.raw,aud=I.files.audit.raw,body=dc("source","theorem "+I.publicName).body;
  const imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  json("Exactly parent and selected generic imports",imports,["P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJHighTail","P196.Direct196Nongrowth.TwoLowJSixEmptyRank"]);
  check("Required scopes are opened",["Lychrel196","DecimalDigits","FoldedDecimal"].every(x=>src.includes(x)));
  check("Candidate contains no proof placeholders or extra axioms",!/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(src)));
  const pub=dc("source","theorem "+I.publicName),parent=dc("parent","theorem "+I.parentName);
  json("Original eight caller names",pub.names,I.callers);exact("Original whole caller domain literal",pub.domain,parent.domain);
  const np=prop(pub.result),op=prop(parent.result);
  check("Whole global result conjunction shape",np.kind==="and"&&op.kind==="and");
  exact("Existing head refinement remains literal",np.left.raw,op.left.raw);
  check("SAME p,L global existential",np.right.kind==="exists"&&op.right.kind==="exists");
  exact("SAME global existential domain",np.right.binders,op.right.binders);
  const nf=spine(np.right.body),of=spine(op.right.body);
  check("Only one global branch appended",nf.length===25&&of.length===24);
  for(let j=0;j<of.length;j++)same("Retained global field "+(j+1),nf[j].raw,of[j].raw);
  const last=afterArrows(nf.at(-1),I.guards);same("New branch exact consequent",last.raw,I.chainName+" t L p");
  for(let j=0;j<I.guards.length;j++){
   let z=nf.at(-1);for(let k=0;k<j;k++)z=z.right;
   same("Guard "+(j+1)+" unchanged",z.left.raw,I.guards[j]);
  }
  const chain=dc("source","def "+I.chainName),oldChain=dc("parent","def "+I.parentChainName);
  exact("Chain domain remains literal",chain.domain,oldChain.domain);same("Chain result is Prop",chain.result,"Prop");
  const nc=prop(chain.body),oc=prop(oldChain.body);
  check("Actual chain retains existential",nc.kind==="exists"&&oc.kind==="exists");
  exact("All fourteen existential binders literal",nc.binders,oc.binders);
  const cf=spine(nc.body),pf=spine(oc.body);
  check("Exact grouped field61 to63",pf.length===61&&cf.length===63);
  check("Whole old predicate is literal prefix",chain.body.startsWith(oldChain.body));
  for(let j=0;j<pf.length;j++)exact("SAME parent payload "+I.parentFacts[j],cf[j].raw,pf[j].raw);
  same("First new conditional interval",cf[61].raw,outer(I.added[0]));
  same("Second new conditional interval",cf[62].raw,outer(I.added[1]));
  const fields=Object.fromEntries(I.newFacts.map((n,j)=>[n,cf[j]]));
  same("SAME canonical J clock",fields.hx.raw,"Canonical (orbit 196 ((t - 6) - 7)) x B");
  same("Retained J width25",fields.hBLarge.raw,"25 ≤ B");
  same("Retained grouped carry profile",fields.hThreePorts.raw,"ThreeFourthCarryProfile (columnSum x B) B (columnSum y P)");
  same("Retained first-J tail membership",fields.hFirstHighJ.raw,"wordPrefix (columnSum y P) 5 = [13,7,8,2,9] → wordPrefix (columnSum x B) 6 ∈ highFirstJTargets ∧ columnSum x B 5 ∈ [7,8,9]");
  check("Added fields contain no carry requirement",I.added.every(x=>!/\bcarry\b|backCarry/.test(x)));
  const history=tuple(body,"obtain ⟨hExisting");
  json("Exact whole parent destructuring",history,I.history);
  json("Exact whole parent reconstruction",tuple(body,"refine ⟨"),[...I.history,"?_"]);
  json("Exact SAME witness destructuring",tuple(body,"obtain ⟨a, b"),[...I.witnesses,...I.parentFacts]);
  json("Exact SAME witness final constructor",tuple(body,"exact ⟨",true),[...I.witnesses,...I.newFacts]);
  check("Final constructor has77 entries",I.witnesses.length+I.newFacts.length===77);
  check("Original nine branch introductions literal",compact(body).includes(compact("intro "+I.guardArgs.join(" "))));
  for(const c of I.callLedger)call(body,c);
  const six=dc("source","private theorem six_prefix_with_tail");
  typed("Prefix extension private full3",six,["q","c","hPrefix"],I.helperDomains.six,I.helperResults.six);
  const ports=dc("source","private theorem other_I_five_ports");
  typed("Inherited ports private full4",ports,["q","u","N","hPorts"],I.helperDomains.ports,I.helperResults.ports);
  const prof=dc("profileProvider","def ThreeFourthCarryProfile"),rows=orRows(prop(prof.body));
  check("Exactly three inherited profile alternatives",rows.length===3);
  for(let j=0;j<rows.length;j++){
   const r=I.profileRows[j],expected=[
    "wordPrefix u 5 = "+JSON.stringify(r.u),"wordPrefix q 5 = "+JSON.stringify(r.q),
    "wordPrefix (carry q) 6 = "+JSON.stringify(r.low),
    "wordPrefix (fun j => carry q (N - j)) 6 = "+JSON.stringify(r.back),r.tail].join(" ∧ ");
   same("Exact inherited profile "+(j+1),rows[j].raw,expected);
  }
  for(const j of [1,2]){
   const prefix=project(rows[j],[2,1]),lower=project(rows[j],[2,2,2,2,1]);
   same("Matching profile"+j+" prefix projection",prefix.raw,"wordPrefix q 5 = "+JSON.stringify(I.profileRows[j].q));
   same("Matching profile"+j+" lower9 projection",lower.raw,"9 ≤ q 5");
  }
  check("Both profile splits use all three alternatives",(ports.body.match(/rcases hPorts with hFirst \| hTen \| hEleven/g)||[]).length===2);
  check("Matching ten constructor uses exact projections",compact(ports.body).includes(compact("exact ⟨hTen.2.1, hTen.2.2.2.2.1⟩")));
  check("Matching eleven constructor uses exact projections",compact(ports.body).includes(compact("exact ⟨hEleven.2.1, hEleven.2.2.2.2.1⟩")));
  const mismatches=[
   {name:"hFirst",left:I.profileRows[0].u,right:I.profileRows[1].u},
   {name:"hEleven",left:I.profileRows[2].u,right:I.profileRows[1].u},
   {name:"hFirst",left:I.profileRows[0].u,right:I.profileRows[2].u},
   {name:"hTen",left:I.profileRows[1].u,right:I.profileRows[2].u}
  ];
  let seek=0;
  for(let j=0;j<mismatches.length;j++){
   const m=mismatches[j],line="have hBad : ("+JSON.stringify(m.left)+" : List Nat) = "+JSON.stringify(m.right)+" :=";
   check("Literal mismatch"+j+" type",compact(ports.body).includes(compact(line)));
   check("Literal mismatch"+j+" unequal list",m.left.some((v,k)=>v!==m.right[k]));
   const needle=m.name+".1.symm.trans ",at=ports.body.indexOf(needle,seek);check("Literal mismatch"+j+" exact transport",at>=0);
   const actual=args(ports.body,needle,1,at).out;json("Literal mismatch"+j+" equality operand",actual,["hI"]);
   calls.push({kind:"source",label:"Inherited literal-list contradiction "+j,callee:needle.trim(),operands:actual});seek=at+needle.length;
   certificates.push({label:"Literal list mismatch "+j,kind:"constructor disjointness",left:m.left,right:m.right,differing_index:m.left.findIndex((v,k)=>v!==m.right[k])});
  }
  check("Four mismatches discharged by simp",(ports.body.match(/simp at hBad/g)||[]).length===4);
  same("Prefix helper extracts exactly five columns",haveType(six.body,"hColumns"),"q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 10 ∧ q 3 = 13 ∧ q 4 = c");
  check("Prefix helper uses existing definitions",compact(six.body).includes(compact("simpa [wordPrefix, segment] using hPrefix")));
  const colNode=prop(haveType(six.body,"hColumns"));
  const paths=[[1],[2,1],[2,2,1],[2,2,2,1],[2,2,2,2]];
  const expectedCols=["q 0 = 1","q 1 = 3","q 2 = 10","q 3 = 13","q 4 = c"];
  for(let j=0;j<5;j++){same("Prefix output substitution "+j,project(colNode,paths[j]).raw,expectedCols[j]);check("Prefix output uses projection "+j,six.body.includes("hColumns."+paths[j].join(".")));}
  const AP=I.files.actualPrefix.raw;
  check("Exact wordPrefix definition authority",compact(AP).includes(compact("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")));
  check("Exact segment recursion authority",compact(AP).includes(compact("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n")));
  certificates.push({label:"Five-prefix to six-prefix",kind:"literal recursion normalization",input:["q0","q1","q2","q3","q4"],output:["q0","q1","q2","q3","q4","q5"],substitutions:["q0=1","q1=3","q2=10","q3=13","q4=c"],no_outside_range_fact:true});
  const common=dc("common","def CommonFrame"),can=dc("foundation","def Canonical");
  same("CommonFrame supplies110",prop(common.body).left.raw,"110 ≤ T");
  same("Canonical digits projection hx.2.1",project(prop(can.body),[2,1]).raw,"∀ i, i < L → d i ≤ 9");
  same("Local age threshold",haveType(body,"hTime"),"51 ≤ (t - 6) - 7");
  check("Age uses retained CommonFrame first field",compact(body).includes(compact("have hTime0 := hCommon.1")));
  id("Age first Nat subtraction room","t-6","(t-110)+104",{},["110≤t"]);
  id("Age second Nat subtraction room","t-6-7","(t-110)+97",{},["110≤t","6≤t","7≤t-6"]);
  id("Imported51 age slack","t-6-7-51","(t-110)+46",{},["110≤t","Nat subtractions are untruncated"]);
  id("Index5 strict room from25","B-6","(B-25)+19",{},["25≤B"]);
  const bounded=dc("foundation","theorem columnSum_bounded");
  typed("Existing columnSum bounded full3 plus two quantified operands",bounded,["d","L","hd"],"(d : Nat → Nat) (L : Nat) (hd : ∀ i, i < L → d i ≤ 9)","∀ i, i < L → columnSum d L i ≤ 18");
  same("Exact coefficient bound local type",haveType(body,"hBound"),"columnSum x B 5 ≤ 18");
  for(const [word,n,max]of[["ten",10,15],["eleven",11,16]]){
   const gd=dc("generic","theorem numeric196_"+word+"_sixth_upper");
   typed("Imported "+word+" full8",gd,["t","ht","d","L","hd","v","hv","hp"],I.apiDomain+" (hp : wordPrefix (columnSum d L) 6 = [1,3,10,13,"+n+",v])","v ≤ "+max);
   const nm=word==="ten"?"hTenTail":"hElevenTail",idx=word==="ten"?0:1;
   same("Actual "+word+" local full consequent",haveType(body,nm),outer(I.added[idx]));
  }
  check("Only imported upper API called from generic",!/\b(numeric196_time_le_rank|numeric196_not_empty_six|checked_rows|prefixPredecessors|orbit196_50|rank_long)\b/.test(body));
  check("No carry bit is assigned by new proof",!/\b(hJBack|hBackJ|backCarry)\b/.test(body));
  const audits=auditExamples(aud);check("Exactly one full8 audit",audits.length===1);
  json("Audit original8 callers",audits[0].names,I.callers);exact("Audit full domain literal",audits[0].domain,pub.domain);exact("Audit full result literal",audits[0].result,pub.result);
  call(audits[0].body,{label:"Audit full8",needle:I.publicName+" ",expected:I.callers},"audit");
  check("Exact source namespace",src.includes("namespace "+I.namespace+"\n"));
  check("Exact audit import",aud.startsWith("import "+I.module+"\n"));
  check("Source axiom query present",src.includes("#print axioms "+I.publicName));
  check("Audit axiom query present",aud.includes("#print axioms "+I.namespace+"."+I.publicName));
  check("No old/native work included",Object.entries(I.scope).filter(([k])=>k!=="sourceComparison").every(([,v])=>v===0));
  return {schema:"386-actual-other-two-J-six-upper-independent-report-v1",status:"PASS",checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{source_calls:calls.filter(c=>c.kind==="source").length,source_operands:calls.filter(c=>c.kind==="source").reduce((n,c)=>n+c.operands.length,0),audit_operands:calls.filter(c=>c.kind==="audit").reduce((n,c)=>n+c.operands.length,0),contracts:contracts.length,certificates:certificates.length,original_callers:8,same_witnesses:14,grouped_fields:[61,63],comparisons:1,failures:0,source_edits:0,audit_edits:0,native:0,parent_replay:0,generic_replay:0,inverse:0,rank_replay:0},qualification:"Source/API review only. Adjacent generic authorship disclosed; generic705 and parent592 reused. No current wrapper compilation or native admission inferred."};
 }catch(e){return {schema:"386-actual-other-two-J-six-upper-independent-report-v1",status:"FAIL",error:String(e.stack??e),checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{comparisons:1,failures:1,source_edits:0,audit_edits:0,native:0,parent_replay:0,generic_replay:0,inverse:0,rank_replay:0}};}
}
