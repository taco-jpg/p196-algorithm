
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
 function call(body,c,kind="source"){const st=c.fromToken?body.indexOf(c.fromToken):0;if(st<0)throw Error("call start "+c.label);const callee=c.needle.trimEnd();let at=body.indexOf(callee,st);while(at>=0&&!/\s/.test(body[at+callee.length]||""))at=body.indexOf(callee,at+1);if(at<0)throw Error("callee delimiter "+c.label);const a=args(body,callee,c.expected.length,at).out;check(c.label+" arity",a.length===c.expected.length);for(let j=0;j<a.length;j++)same(c.label+" operand "+(j+1),a[j],c.expected[j]);calls.push({kind,label:c.label,callee,operands:a});}
 function haveType(body,name){const at=body.indexOf("have "+name+" :");if(at<0)throw Error("have "+name);const s=body.slice(at+("have "+name).length),c=topAt(s,":"),a=topAt(s,":=");if(a<c)throw Error("have delimiters");return s.slice(c+1,a).trim();}
 function pairBody(xs){return "["+xs.map(x=>"("+JSON.stringify(x[0])+","+JSON.stringify(x[1])+")").join(",")+"]";}
 function contract(label,names,domain,result){contracts.push({label,names,domain,result});}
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


 try {
  for(const[k,v]of Object.entries(I.files)){
   const b=utf8(v.raw);check(k+" exact bytes",b.length===v.pin.bytes);check(k+" exact SHA256",sha256(b)===v.pin.sha256);check(k+" exact Git blob",gitBlob(b)===v.pin.git_blob);
  }
  exact("Selected actual-L source",I.files.source.pin.git_blob,"36ee5aa81b2b35c8d9b62f5066566013bee440b1");
  exact("Selected actual-L audit",I.files.audit.pin.git_blob,"1aa54b3e5d1e3badccdb8419f91e687355b122be");
  const PB=JSON.parse(I.files.parentPeerBinding.raw),SB=JSON.parse(I.files.supplierPeerBinding.raw),DB=JSON.parse(I.files.supplierDeltaBinding.raw);
  exact("Parent310 exact source",PB.selected.source.git_blob,I.files.parent.pin.git_blob);
  exact("Parent310 exact audit",PB.selected.audit.git_blob,I.files.parentAudit.pin.git_blob);
  check("Closed310/12 reused",PB.summary.checks===310&&PB.summary.findings===12);
  exact("Original supplier304 exact source",SB.selected.main.source.git_blob,I.files.supplierOriginal.pin.git_blob);
  exact("Original supplier304 exact audit",SB.selected.main.audit.git_blob,I.files.supplierAudit.pin.git_blob);
  check("Closed304/15 reused",SB.summary.checks===304&&SB.summary.findings===15);
  exact("Selected supplier36 exact source",DB.selected.source.git_blob,I.files.supplier.pin.git_blob);
  exact("Selected supplier36 same audit",DB.selected.audit.git_blob,I.files.supplierAudit.pin.git_blob);
  exact("Selected supplier36 original inverse identity",DB.prior_source.git_blob,I.files.supplierOriginal.pin.git_blob);
  check("Closed36/6 reused",DB.delta_review.checks===36&&DB.delta_review.findings===6);
  check("Reviewer not candidate author",I.author===388&&I.reviewer===386);
  check("Source receipts do not confer native credit",PB.summary.native===0&&SB.summary.native===0&&DB.qualifications.native_by_reviewer===0);
  const src=I.files.source.raw,aud=I.files.audit.raw;
  const pubDecl=dc("source","theorem "+I.publicName),oldDecl=dc("parent","theorem "+I.parentName),proof=pubDecl.body;
  json("Exact two module imports",[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[
   "P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJGrowingK",
   "P196.Direct196Nongrowth.FirstJSixColumnActualLSupplier"]);
  check("No added axiom or proof placeholder",!/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(src)));
  check("Only new finite helper predicate and original8 theorem",[...trimComments(src).matchAll(/^(?:def|theorem|private theorem) /gm)].length===3);
  json("Original8 public callers",pubDecl.names,I.callers);
  exact("Original8 domain literal parent",pubDecl.domain,oldDecl.domain);
  contract("Original8 unchanged domain",pubDecl.names,pubDecl.domain,pubDecl.result);

  const rootNew=prop(pubDecl.result),rootOld=prop(oldDecl.result);
  check("Head and existential conjunction shape",rootNew.kind==="and"&&rootOld.kind==="and");
  exact("Head result literal",rootNew.left.raw,rootOld.left.raw);
  check("SAME p,L existential shape",rootNew.right.kind==="exists"&&rootOld.right.kind==="exists");
  exact("SAME p,L binders literal",rootNew.right.binders,rootOld.right.binders);
  const globalNew=spine(rootNew.right.body),globalOld=spine(rootOld.right.body);
  check("Whole global parent26 to27",globalOld.length===26&&globalNew.length===27);
  for(let j=0;j<globalOld.length;j++)exact("Whole old global field "+(j+1),globalNew[j].raw,globalOld[j].raw);
  same("Added result after original nine guards",afterArrows(globalNew.at(-1),I.guards).raw,I.chainName+" t L p");
  for(let j=0;j<I.guards.length;j++){let q=globalNew.at(-1);for(let k=0;k<j;k++)q=q.right;same("Unchanged selected guard "+(j+1),q.left.raw,I.guards[j]);}

  const chain=dc("source","def "+I.chainName),oldChain=dc("parent","def "+I.parentChainName);
  exact("Chain explicit domain literal",chain.domain,oldChain.domain);same("Chain Prop result",chain.result,"Prop");
  const chainNew=prop(chain.body),chainOld=prop(oldChain.body);
  check("SAME14 existential shape",chainNew.kind==="exists"&&chainOld.kind==="exists");
  exact("SAME14 binders literal",chainNew.binders,chainOld.binders);
  const newFields=spine(chainNew.body),oldFields=spine(chainOld.body);
  check("Whole parent64 to65 fields",oldFields.length===64&&newFields.length===65);
  check("Old predicate body literal prefix",chain.body.startsWith(oldChain.body));
  for(let j=0;j<oldFields.length;j++)exact("Retained SAME field "+I.parentFacts[j],newFields[j].raw,oldFields[j].raw);
  const fieldMap=Object.fromEntries(I.newFacts.map((name,j)=>[name,newFields[j]]));
  const added=newFields[64];
  check("New L field remains conditional",added.kind==="arrow");
  same("Only first-I antecedent",added.left.raw,I.antecedent);
  check("Joint K,L existential retained",added.right.kind==="exists");
  same("Joint typed k,C,l,D binders",added.right.binders,I.jointExistential);
  const jointFields=spine(added.right.body),wantFields=[...I.kFields,...I.lFields];
  check("All20 joint K,L fields",jointFields.length===20);
  for(let j=0;j<20;j++)same("Joint field "+(j+1),jointFields[j].raw,outer(wantFields[j]));
  check("Old K field remains conditional",fieldMap.hFirstK.kind==="arrow");
  same("Old K antecedent matches joint antecedent",fieldMap.hFirstK.left.raw,added.left.raw);
  const retainedK=spine(fieldMap.hFirstK.right.body);
  check("Old K all10 fields retained in joint field",retainedK.length===10);
  for(let j=0;j<10;j++)same("Exact joint K reuse "+(j+1),jointFields[j].raw,retainedK[j].raw);
  same("Other J9..15 branch retained",fieldMap.hTenTail.raw,"wordPrefix (columnSum y P) 5 = [2,7,1,8,2] → 9 ≤ columnSum x B 5 ∧ columnSum x B 5 ≤ 15");
  same("Other J9..16 branch retained",fieldMap.hElevenTail.raw,"wordPrefix (columnSum y P) 5 = [2,7,1,8,4] → 9 ≤ columnSum x B 5 ∧ columnSum x B 5 ≤ 16");
  check("No new backCarry assignment or hypothesis in joint field",!/\bbackCarry\b/.test(added.raw));
  contract("New conditional joint K,L20",["k","C","l","D"],added.right.binders,added.right.body.raw);

  json("Whole parent global destructuring",tuple(proof,"obtain ⟨hExisting"),I.history);
  json("Whole parent global constructor",tuple(proof,"refine ⟨"),[...I.history,"?_"]);
  json("SAME14 plus old64 destructuring",tuple(proof,"obtain ⟨a, b"),[...I.witnesses,...I.parentFacts]);
  json("SAME14 plus new65 final constructor",tuple(proof,"exact ⟨",true),[...I.witnesses,...I.newFacts]);
  check("Final tuple79 only adds conditional L",I.witnesses.length+I.newFacts.length===79);
  check("Original guard introductions literal",compact(proof).includes(compact("intro "+I.guardArgs.join(" "))));
  same("Local hFirstL exactly matches new field",haveType(proof,"hFirstL"),added.raw);
  for(const c of I.calls)call(proof,c);
  json("SAME K witness destructuring",tuple(proof,"obtain ⟨k, C"),I.kTuple);
  json("SAME L supplier destructuring",tuple(proof,"obtain ⟨l, D"),I.lTuple);
  json("Joint exact witness constructor",tuple(proof,"exact ⟨k, C"),I.jointTuple);
  for(let j=0;j<10;j++)exact("Joint constructor old K field "+(j+1),I.jointTuple[4+j],I.kTuple[2+j]);
  exact("L canonical proof only clock normalization",I.jointTuple[14],"hlAt");
  for(let j=1;j<9;j++)exact("Joint constructor unchanged L field "+(j+1),I.jointTuple[14+j],I.lTuple[2+j]);
  exact("Final width24 appended",I.jointTuple[23],"hD24");

  const helper=dc("source","private theorem surviving_K_target");
  json("Membership helper full3 names",helper.names,["p","q","h"]);
  same("Membership helper full domain",helper.domain,I.helperDomain);
  same("Membership helper full result",helper.result,I.helperResult);
  contract("Finite pair membership helper3",helper.names,helper.domain,helper.result);
  const pairDecl=dc("kCuts","def survivorPairs"),saved=dc("supplier","def savedRows"),targets=dc("supplier","def threeKTargets"),kl=dc("supplier","def survivingKLPairs");
  same("Existing J,K survivor triples literal",pairDecl.body,pairBody(I.jkPairs));
  same("Existing K savedRows literal",saved.body,pairBody(I.savedRows));
  same("K target definition uses saved first projection",targets.body,"savedRows.map Prod.fst");
  same("Existing K,L survivors literal",kl.body,pairBody(I.klPairs));
  const targetVectors=I.savedRows.map(x=>x[0]);
  for(let j=0;j<I.jkPairs.length;j++){
   const q=I.jkPairs[j][1];check("New helper finite target inclusion "+j,targetVectors.some(x=>JSON.stringify(x)===JSON.stringify(q)));
  }
  certificates.push({label:"Finite existing pair-to-target inclusion",kind:"three saved members only",pairs:I.jkPairs,targets:targetVectors,inverse_execution:false});
  const expectedHC="Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs.all (fun pq => decide (pq.2 ∈ Direct196Nongrowth.FirstJSixColumnActualLSupplier.threeKTargets)) = true";
  same("Exact List.all membership Boolean",haveType(helper.body,"hc"),expectedHC);
  call(helper.body,{label:"of_decide_eq_true explicit Boolean witness",needle:"of_decide_eq_true",expected:["((List.all_eq_true.mp hc) (p, q) h)"]});
  call(helper.body,{label:"List.all_eq_true forward implication",needle:"List.all_eq_true.mp",expected:["hc"]});
  same("List.all resulting function applied to SAME pair and membership",helper.body.slice(helper.body.indexOf("exact ")+6),"of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)");
  calls.push({kind:"source",label:"List.all pointwise result applied",callee:"(List.all_eq_true.mp hc)",operands:["(p, q)","h"]});
  contract("List.all pointwise typing",["(p,q)","h"],"h : (p,q) ∈ survivorPairs","decide (q ∈ threeKTargets) = true");
  const joined=I.jkPairs.flatMap(([j,k])=>I.klPairs.filter(([k2])=>JSON.stringify(k2)===JSON.stringify(k)).map(([,l])=>[j[5],k[5],l[5]]));
  json("SAME prefix J,K,L correlations",joined,[[7,17,8],[8,18,8],[9,9,9]]);
  certificates.push({label:"Joint saved J,K,L necessary profiles",kind:"finite join on identical K vector",rows:joined,not_new_inverse:true});

  const supplier=dc("supplier","theorem numeric196_growing_K_has_nongrowing_L");
  json("Imported full7 names",supplier.names,I.supplierNames);
  same("Imported full7 domain",supplier.domain,I.supplierDomain);
  const supplierResult=prop(supplier.result);
  check("Imported actual L existential",supplierResult.kind==="exists");
  same("Imported L witness variables",supplierResult.binders,"e N");
  const supplierFields=spine(supplierResult.body);
  check("Imported all9 L result fields",supplierFields.length===9);
  for(let j=0;j<9;j++)same("Imported L field "+(j+1),supplierFields[j].raw,outer(I.supplierFields[j]));
  contract("Existing full7 actual nongrowing L",supplier.names,supplier.domain,supplier.result);
  const subst={t:"((t - 6) - 8)",d:"k",L:"C",e:"l",N:"D"};
  for(let j=1;j<9;j++){
   const inst=supplierFields[j].raw.replace(/\b(t|d|L|e|N)\b/g,x=>subst[x]).replace(/\bsurvivingKLPairs\b/g,"Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs");
   same("Exact SAME L supplier result "+(j+1),inst,jointFields[10+j].raw);
  }
  same("Local K target premise",haveType(proof,"hKMember"),"wordPrefix (columnSum k C) 6 ∈ Direct196Nongrowth.FirstJSixColumnActualLSupplier.threeKTargets");
  same("Existing K canonical supplied unchanged",retainedK[0].raw,"Canonical (orbit 196 ((t - 6) - 8)) k C");
  same("Existing K width24 supplied unchanged",retainedK[9].raw,"24 ≤ C");
  same("Derived current age54",haveType(proof,"hTime"),"54 ≤ (t - 6) - 8");
  same("Derived current width7",haveType(proof,"hRoom"),"7 ≤ C");
  const common=dc("common","def CommonFrame");
  same("Existing CommonFrame first projection",prop(common.body).left.raw,"110 ≤ T");
  check("No extra time premise: use hCommon.1",compact(proof).includes(compact("have hTime0 := hCommon.1")));
  id("Nat first subtraction is untruncated","t-6","(t-110)+104",{},["110≤t"]);
  id("K clock lower96","t-6-8","(t-110)+96",{},["110≤t","Nat subtraction room"]);
  id("K supplier54 age slack","t-6-8-54","(t-110)+42",{},["110≤t","Nat subtraction room"]);
  id("Current K width7 from24","C-7","(C-24)+17",{},["24≤C"]);
  same("Explicit new L clock identity",haveType(proof,"hClock"),"((t - 6) - 8) - 1 = (t - 6) - 9");
  id("L predecessor clock normalization","t-6-8-1","t-6-9",{},["110≤t","Nat subtractions untruncated"]);
  same("Normalized actual L canonical type",haveType(proof,"hlAt"),"Canonical (orbit 196 ((t - 6) - 9)) l D");
  check("Canonical transport only uses hClock",compact(proof).includes(compact("simpa only [hClock] using hl")));
  same("Derived L width24",haveType(proof,"hD24"),"24 ≤ D");
  id("Width24 under nongrowth","D-24","C-24",{D:"C"},["D=C","24≤C"]);
  check("No inverse/rank/orbit calculation in new body",!/\b(checked_rows|rank_long|numeric196_time_le_rank|orbit196_50|prefixPredecessors[A-Za-z_]+)\b/.test(proof));
  check("No additional terminal or reflected-bit caller",!/\bbackCarry\b/.test(pubDecl.domain));

  const au=auditExamples(aud);
  check("Exactly one full8 audit",au.length===1);
  json("Audit names exact original8",au[0].names,I.callers);
  exact("Audit complete domain literal",au[0].domain,pubDecl.domain);
  exact("Audit complete result literal",au[0].result,pubDecl.result);
  call(au[0].body,{label:"Audit full8 application",needle:I.publicName,expected:I.callers},"audit");
  check("Exact namespace",src.includes("namespace "+I.namespace+"\n"));
  check("Exact audit import",aud.startsWith("import "+I.module+"\n"));
  check("Source axiom query",src.includes("#print axioms "+I.publicName));
  check("Audit qualified axiom query",aud.includes("#print axioms "+I.namespace+"."+I.publicName));
  check("No old/native comparison requested",Object.entries(I.scope).filter(([k])=>k!=="sourceComparison").every(([,v])=>v===0));
  return {schema:"386-first-J-nongrowing-L-original8-independent-report-v1",status:"PASS",checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,
   stats:{source_calls:calls.filter(x=>x.kind==="source").length,source_operands:calls.filter(x=>x.kind==="source").reduce((n,x)=>n+x.operands.length,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,x)=>n+x.operands.length,0),contracts:contracts.length,certificates:certificates.length,original_callers:8,same_witnesses:14,grouped_fields:[64,65],joint_witnesses:4,joint_fields:20,comparisons:1,failures:0,source_edits:0,audit_edits:0,native:0,parent_replay:0,supplier_replay:0,inverse:0,rank_replay:0},
   qualification:"Source/API composition review. Whole parent310 and exact selected supplier304+36 reused; no native or generic proof replay."};
 } catch(e) {return {schema:"386-first-J-nongrowing-L-original8-independent-report-v1",status:"FAIL",error:String(e.stack??e),checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{comparisons:1,failures:1,source_edits:0,audit_edits:0,native:0,parent_replay:0,supplier_replay:0,inverse:0,rank_replay:0}};}
}
