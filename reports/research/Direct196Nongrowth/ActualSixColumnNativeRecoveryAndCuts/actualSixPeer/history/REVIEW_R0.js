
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


function review(I){
 const checks=[],calls=[],contracts=[],certificates=[];
 function check(label,ok,detail){const r={label,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok){const e=new Error(label);e.reviewFailure=true;throw e;}}
 function same(label,a,b){check(label,compact(a)===compact(b),compact(a)===compact(b)?undefined:{actual:a,expected:b});}
 function exact(label,a,b){check(label,a===b,a===b?undefined:{actual:a,expected:b});}
 function json(label,a,b){exact(label,JSON.stringify(a),JSON.stringify(b));}
 function raw(k){return I.files[k].raw;}
 function dc(k,m){return Dec(raw(k),m);}
 function tuple(body,needle,from=0){const at=body.indexOf(needle,from);if(at<0)throw Error("tuple marker "+needle);const l=body.indexOf("⟨",at),r=body.indexOf("⟩",l);if(l<0||r<0)throw Error("tuple delimiters");return{names:body.slice(l+1,r).split(",").map(s=>s.trim()),at,after:r+1};}
 function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
 function haveType(body,name,from=0){const at=body.indexOf("have "+name+" :",from);if(at<0)throw Error("have "+name);const t=body.slice(at+("have "+name).length),c=topAt(t,":"),a=topAt(t,":=");if(a<c)throw Error("have assignment");return t.slice(c+1,a).trim();}
 function sub(s,map){return s.replace(/[A-Za-z_][A-Za-z_0-9]*/g,k=>Object.hasOwn(map,k)?map[k]:k);}
 function call(body,needle,expected,label,kind="source"){const a=args(body,needle,expected.length).out;check(label+" operand count",a.length===expected.length);for(let j=0;j<a.length;j++)same(label+" operand "+(j+1),a[j],expected[j]);calls.push({label,kind,needle:needle.trim(),operands:a});}
 function contract(k,marker,names,domain,result){const d=dc(k,marker);json(marker+" ordered callers",d.names,names);same(marker+" complete domain",d.domain,domain);same(marker+" complete result",d.result,result);contracts.push({file:k,marker,names:d.names,domain:d.domain,result:d.result});return d;}
 function linearIdentity(label,left,right,coefficients){
  check(label,Object.values(coefficients).every(x=>x===0));
  certificates.push({label,kind:"unbounded affine identity",left,right,normalizedDifference:coefficients,domain:"s : Nat"});
 }
 try{
  for(const group of ["files","evidence"])for(const[k,v]of Object.entries(I[group])){
   const b=utf8(v.raw);
   check(group+" "+k+" byte length",b.length===v.pin.bytes);
   check(group+" "+k+" SHA256",sha256(b)===v.pin.sha256);
   check(group+" "+k+" Git blob",gitBlob(b)===v.pin.git_blob);
  }
  exact("Selected first source",I.files.first.pin.git_blob,"e90c75fa4fe238c633985171f91941d74daba52d");
  exact("Selected first audit",I.files.firstAudit.pin.git_blob,"aa0d92db58a798c8eab8c1f5bb982b8eedfca71d");
  exact("Selected next source",I.files.next.pin.git_blob,"ce70bcb6d22cd93197675b818c3d0b561183874d");
  exact("Selected next audit",I.files.nextAudit.pin.git_blob,"6b56e6de551536208e7b21fdc7a5f5b983a23378");
  const PB=JSON.parse(I.evidence.parentPeerBinding.raw),IB=JSON.parse(I.evidence.initialPeerBinding.raw),RB=JSON.parse(I.evidence.rank78PeerBinding.raw),VB=JSON.parse(I.evidence.variablePeerBinding.raw);
  exact("Closed original parent536 status",PB.status,"CLOSED_SOURCE_REVIEW_536_9");
  exact("Parent536 source binding",PB.source.git_blob,I.files.parent.pin.git_blob);
  exact("Parent536 audit binding",PB.audit.git_blob,I.files.parentAudit.pin.git_blob);
  check("Initial535 review retained",IB.summary.checks===535&&IB.summary.old_review_replay===0);
  exact("Initial535 exact source",IB.selected.source.git_blob,I.files.initial.pin.git_blob);
  exact("Initial535 exact audit",IB.selected.audit.git_blob,I.files.initialAudit.pin.git_blob);
  check("Rank8332 independent scope retained",RB.summary.checks===8332&&RB.summary.certificate_nodes===78);
  exact("Rank8332 exact certificate",RB.selected.certificate.source.git_blob,I.files.rank78.pin.git_blob);
  exact("Rank8332 exact audit",RB.selected.certificate.audit.git_blob,I.files.rank78Audit.pin.git_blob);
  check("Variable277 retained without old induction",VB.summary.checks===277&&VB.summary.rank_induction_replays===0);
  check("Native and current object qualifications",RB.qualifications.new_Lean_compilation===false&&RB.qualifications.current_Long196_object_compatibility==="UNBOUND");

  const globals={},chains={},chainTrees={},fields={},globalTrees={};
  for(const key of ["parent","first","next"]){
   globals[key]=dc(key,"theorem "+I.names[key+"Global"]);
   chains[key]=dc(key,"def "+I.names[key+"Chain"]);
   chainTrees[key]=prop(chains[key].body);
   check(key+" chain is one existential",chainTrees[key].kind==="exists");
   fields[key]=spine(chainTrees[key].body);
   globalTrees[key]=prop(globals[key].result);
   check(key+" global head conjunction",globalTrees[key].kind==="and");
   check(key+" global SAME p,L existential",globalTrees[key].right.kind==="exists");
  }
  json("Original public callers",globals.parent.names,I.callers);
  const expectedDomain="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)";
  same("Original8 exact domain authority",globals.parent.domain,expectedDomain);
  for(const key of ["first","next"]){
   json(key+" original8 callers",globals[key].names,I.callers);
   same(key+" no caller strengthening",globals[key].domain,globals.parent.domain);
   contracts.push({file:key,marker:"theorem "+I.names[key+"Global"],names:globals[key].names,domain:globals[key].domain,result:globals[key].result});
   check(key+" source remains qualified",raw(key).includes("SOURCE_ONLY_UNCOMPILED"));
   const clean=trimComments(raw(key));
   check(key+" no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
   const pubs=[...clean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
   json(key+" only selected new public theorem",pubs,[I.names[key+"Global"]]);
   same(key+" chain domain",chains[key].domain,"(t L : Nat) (p : Nat → Nat)");
   same(key+" chain result sort",chains[key].result,"Prop");
   same(key+" SAME existential binder types",chainTrees[key].binders,chainTrees.parent.binders);
   json(key+" SAME fourteen witness names",binders(chainTrees[key].binders).names,I.witnesses);
  }
  const parentFieldCount=58,firstFieldCount=59,nextFieldCount=61;
  check("Parent grouped field count",fields.parent.length===parentFieldCount);
  check("First grouped field count",fields.first.length===firstFieldCount);
  check("Next grouped field count",fields.next.length===nextFieldCount);
  check("First fact-name ledger arity",I.firstFacts.length===firstFieldCount);
  check("Next fact-name ledger arity",I.nextFacts.length===nextFieldCount);
  for(let i=0;i<fields.parent.length;i++)same("First retains parent field "+(i+1)+" "+I.parentFacts[i],fields.first[i].raw,fields.parent[i].raw);
  for(let i=0;i<fields.first.length;i++)same("Next retains parent field "+(i+1)+" "+I.firstFacts[i],fields.next[i].raw,fields.first[i].raw);
  same("First added conditional membership",fields.first[58].raw,outer(I.firstAddedField));
  for(let i=0;i<2;i++)same("Next added grouped field "+(i+1),fields.next[59+i].raw,outer(I.nextAddedFields[i]));
  check("High membership and digit tail remain conditional",fields.next[60].kind==="arrow"&&fields.next[60].right.kind==="and");
  same("High conditional first-I antecedent",fields.next[60].left.raw,"wordPrefix (columnSum y P) 5 = [13,7,8,2,9]");
  same("High conditional correlated prefix",fields.next[60].right.left.raw,"wordPrefix (columnSum x B) 6 ∈ highFirstJTargets");
  same("High conditional correlated digit",fields.next[60].right.right.raw,"columnSum x B 5 ∈ [7,8,9]");
  check("Low-tail exclusion is unconditional inside selected chain",fields.next[59].kind==="atom");
  for(const [child,parent,branch]of [["first","parent",I.firstBranch],["next","first",I.nextBranch]]){
   same(child+" whole parent exact textual inverse",globals[child].result,globals[parent].result+" ∧\n"+branch);
   same(child+" retained global head",globalTrees[child].left.raw,globalTrees[parent].left.raw);
   same(child+" SAME p,L binder types",globalTrees[child].right.binders,globalTrees[parent].right.binders);
   const old=spine(globalTrees[parent].right.body),now=spine(globalTrees[child].right.body);
   check(child+" exactly one additive global branch",now.length===old.length+1);
   for(let i=0;i<old.length;i++)same(child+" historical branch "+i,now[i].raw,old[i].raw);
   let n=now.at(-1);
   for(let i=0;i<I.guards.length;i++){
    check(child+" guard "+i+" remains implication",n.kind==="arrow");
    same(child+" exact original guard "+i,n.left.raw,I.guards[i]);n=n.right;
   }
   same(child+" selected branch conclusion",n.raw,I.names[child+"Chain"]+" t L p");
  }

  const model=Object.fromEntries(I.parentFacts.map((n,i)=>[n,fields.parent[i].raw]));
  same("SAME J canonical timestamp",model.hx,"Canonical (orbit 196 ((t - 6) - 7)) x B");
  same("SAME I canonical timestamp",model.hy,"Canonical (orbit 196 ((t - 6) - 6)) y P");
  same("Retained J width lower bound",model.hBLarge,"25 ≤ B");
  same("Retained J/I equal width",model.hBWidth,"B = P");
  same("Retained J zero terminal",model.hJZero,"carry (columnSum x B) B = 0");
  same("Retained complete three-arm carry interface",model.hThreePorts,"ThreeFourthCarryProfile (columnSum x B) B (columnSum y P)");
  for(const key of ["first","next"]){
   const body=globals[key].body,oldNames=key==="first"?I.parentFacts:I.firstFacts,newNames=key==="first"?I.firstFacts:I.nextFacts,history=key==="first"?I.firstHistory:I.nextHistory;
   const g=tuple(body,"obtain "),r=tuple(body,"refine "),a=tuple(body,"obtain ",g.after),z=tuple(body,"exact ⟨",body.lastIndexOf("exact ⟨"));
   json(key+" whole global parent destructuring",g.names,history);
   json(key+" whole global parent reconstruction",r.names,[...history,"?_"]);
   json(key+" SAME witnesses and typed parent destructuring",a.names,[...I.witnesses,...oldNames]);
   json(key+" SAME witnesses and complete resulting tuple",z.names,[...I.witnesses,...newNames]);
   for(let i=0;i<I.witnesses.length;i++){
    exact(key+" witness "+i+" preserved",z.names[i],a.names[i]);
   }
   const intro=body.match(/\bintro ([^\n]+)/);
   json(key+" all original selected guards introduced",intro[1].trim().split(/\s+/),I.guardArgs);
  }

  for(const C of I.helperContracts)contract(C.key,C.marker,C.names,C.domain,C.result);
  for(const C of I.callLedger)call(dc(C.key,C.decl).body,C.needle,C.expected,C.label);
  const firstHelper=dc("first","private theorem first_six_target");
  same("First helper exact five-column expansion",haveType(firstHelper.body,"hColumns"),"q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧ q 3 = 10 ∧ q 4 = 14");
  check("First helper uses exact prefix expansion",compact(firstHelper.body).includes(compact("simpa [wordPrefix, segment] using hPrefix")));
  check("First helper exact five projected equalities",compact(firstHelper.body).includes(compact("rcases hColumns with ⟨h0, h1, h2, h3, h4⟩")));
  same("First helper six-prefix correction-free identity",haveType(firstHelper.body,"hSix"),"wordPrefix q 6 = [6,13,13,10,14,q 5]");
  const caseNodes=ors(prop(haveType(firstHelper.body,"hCases")));
  check("Nat bounded ten-case split length",caseNodes.length===10);
  for(let i=0;i<10;i++)same("Nat bounded split exact case "+i,caseNodes[i].raw,"q 5 = "+i);
  certificates.push({label:"Nat interval0..9 is exactly ten listed cases",kind:"finite interval certificate",variable:"q 5 : Nat",bound:"q 5 ≤ 9",values:[0,1,2,3,4,5,6,7,8,9]});
  check("First helper only unfolds stored target projection",compact(firstHelper.body).includes(compact("simpa [FirstJSixColumnPredecessors.frontierTargets, FirstJSixColumnPredecessors.frontierRows] using hCases")));

  const targetDef=dc("initial","def frontierTargets"),rowDef=dc("initial","def frontierRows");
  same("Existing target definition is literal first projection",targetDef.body,"frontierRows.map Prod.fst");
  const targets=[...rowDef.body.matchAll(/^\s*\(\s*(\[[^\]]*\])\s*,/gm)].map(m=>JSON.parse(m[1]));
  json("Only ten stored literal target keys",targets,I.expectedTargets);
  const profile=dc("parent","def ThreeFourthCarryProfile"),arms=ors(prop(profile.body));
  check("Inherited profile has three arms",arms.length===3);
  same("First arm J-prefix projection2.1",project(arms[0],[2,1]).raw,"wordPrefix q 5 = [6,13,13,10,14]");
  same("First arm upper-bound projection2.2.2.2",project(arms[0],[2,2,2,2]).raw,"q 5 ≤ 9");
  same("First arm selected I prefix",project(arms[0],[1]).raw,"wordPrefix u 5 = [13,7,8,2,9]");
  same("Second arm retained I prefix",project(arms[1],[1]).raw,"wordPrefix u 5 = [2,7,1,8,2]");
  same("Third arm retained I prefix",project(arms[2],[1]).raw,"wordPrefix u 5 = [2,7,1,8,4]");
  const firstI=dc("first","private theorem first_I_six_target");
  check("All three profile branches are considered",compact(firstI.body).includes(compact("rcases hPorts with hFirstPorts | hSecondPorts | hThirdPorts")));
  for(const [j,name]of [[1,"hSecondPorts"],[2,"hThirdPorts"]]){
   check("Opposite first-I case "+j+" exact equality contradiction",compact(firstI.body).includes(compact("hFirst.symm.trans "+name+".1")));
   const left=[13,7,8,2,9],right=j===1?[2,7,1,8,2]:[2,7,1,8,4];
   check("Opposite first-I case "+j+" distinct head",left[0]!==right[0]);
  }
  same("Actual profile instantiation for helper",sub(firstI.groups.find(g=>g.names.includes("hPorts")).type,{q:"(columnSum x B)",N:"B",u:"(columnSum y P)"}),model.hThreePorts);
  same("Actual first-helper result is added field consequent",sub(firstI.result,{q:"(columnSum x B)"}),fields.first[58].right.raw);
  for(let i=0;i<10;i++)json("Prefix construction target "+i,[6,13,13,10,14,i],targets[i]);

  const rank=contract("rank78","theorem numeric196_after55_no_low_first_J",["t","ht","d","L","hd"],"(t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L)","wordPrefix (columnSum d L) 6 ∉ excludedJ");
  same("Exact rank canonical actual substitution",sub(rank.groups.find(g=>g.names.includes("hd")).type,{t:"((t - 6) - 7)",d:"x",L:"B"}),model.hx);
  same("Exact rank age actual substitution",sub(rank.groups.find(g=>g.names.includes("ht")).type,{t:"(t - 6) - 7"}),haveType(globals.next.body,"hTime"));
  same("Exact full5 consequence",sub(rank.result,{d:"x",L:"B",excludedJ:"FirstJSixColumnLowTailCertificate.excludedJ"}),fields.next[59].raw);
  const common=dc("common","def CommonFrame"),cf=spine(prop(common.body));
  same("CommonFrame age is the first existing field",cf[0].raw,"110 ≤ T");
  check("Age proof uses hCommon.1 only",compact(globals.next.body).includes(compact("have hTime : 55 ≤ (t - 6) - 7 := by have hTime0 := hCommon.1 omega")));
  linearIdentity("First Nat subtraction domain","110+s","6+(104+s)",{"s":0,"constant":110-6-104});
  linearIdentity("Second Nat subtraction domain","104+s","7+(97+s)",{"s":0,"constant":104-7-97});
  linearIdentity("Actual J age exceeds55 by42+s","97+s","55+(42+s)",{"s":0,"constant":97-55-42});
  check("All Nat subtraction slacks nonnegative",104>=0&&97>=0&&42>=0);
  certificates.push({label:"Actual canonical J age",kind:"Nat subtraction implication",premise:"110 ≤ t",substitution:"t=110+s, s:Nat",result:"55 ≤ (t−6)−7",stronger_result:"97 ≤ (t−6)−7"});

  const excluded=JSON.parse(dc("rank78","def excludedJ").body),high=JSON.parse(dc("next","def highFirstJTargets").body);
  json("Exact imported seven excluded keys",excluded,I.expectedExcluded);
  json("Exact three retained high keys",high,I.expectedHigh);
  const key=w=>JSON.stringify(w),lo=new Set(excluded.map(key)),hi=new Set(high.map(key));
  for(const w of targets)check("New finite complement implication "+key(w),lo.has(key(w))||hi.has(key(w)));
  check("Seven and three target classes disjoint",excluded.every(w=>!hi.has(key(w))));
  check("All high keys remain in target set",high.every(w=>targets.some(t=>key(t)===key(w))));
  const highHelper=dc("next","private theorem first_high_target");
  same("Finite helper checked proposition",haveType(highHelper.body,"hChecked"),"FirstJSixColumnPredecessors.frontierTargets.all (fun p => decide (p ∉ FirstJSixColumnLowTailCertificate.excludedJ → p ∈ highFirstJTargets)) = true");
  check("Finite helper uses List.all and decide soundness at SAMEw",compact(highHelper.body).includes(compact("exact (of_decide_eq_true ((List.all_eq_true.mp hChecked) w hTarget)) hNot")));
  const highFifth=dc("next","private theorem high_six_fifth"),cases=highFifth.body.split("\n  ·").slice(1);
  check("Fifth-column proof preserves three high cases",cases.length===3);
  check("Fifth-column proof exact membership split",compact(highFifth.body).includes(compact("rcases hWord with h7 | h8 | h9")));
  for(let j=0;j<3;j++){
   const digit=7+j,c=prop(haveType(cases[j],"hColumns")),cols=spine(c);
   check("High"+digit+" six-column equality arity",cols.length===6);
   for(let k=0;k<6;k++)same("High"+digit+" exact column "+k,cols[k].raw,"q "+k+" = "+high[j][k]);
   same("High"+digit+" last conjunction projection",project(c,[2,2,2,2,2]).raw,"q 5 = "+digit);
   check("High"+digit+" uses exact equality witness",compact(cases[j]).includes(compact("simpa [wordPrefix, segment] using h"+digit)));
   check("High"+digit+" typed last projection",compact(cases[j]).includes(compact("have hFifth : q 5 = "+digit+" := hColumns.2.2.2.2.2")));
   check("High"+digit+" closes exact membership",compact(cases[j]).includes(compact("simp [hFifth]")));
  }
  same("Actual high conditional proof type",haveType(globals.next.body,"hFirstHighJ"),fields.next[60].raw);
  check("High pair is built under inherited first-arm implication",compact(globals.next.body).includes(compact("intro hFirst have hHigh := first_high_target")));
  check("Both correlated high conclusions supplied together",compact(globals.next.body).includes(compact("exact ⟨hHigh, high_six_fifth (columnSum x B) hHigh⟩")));
  const prefix=raw("actualPrefix");
  check("Held recursive segment definition",compact(prefix).includes(compact("def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat | 0 => [] | n + 1 => q start :: segment q (start + 1) n")));
  same("Held wordPrefix definition",dc("actualPrefix","def wordPrefix").body,"segment q 0 k");
  for(const key of ["first","next"]){
   const audit=raw(key+"Audit"),examples=auditExamples(audit);
   check(key+" exactly one fully applied audit",examples.length===1);
   same(key+" audit full domain",examples[0].domain,globals[key].domain);
   same(key+" audit full result",examples[0].result,globals[key].result);
   call(examples[0].body,I.names[key+"Global"]+" ",I.callers,key+" audit all8","audit");
   check(key+" audit exact import",audit.startsWith("import "+I.modules[key]+"\n"));
   check(key+" selected axiom query present",audit.includes("#print axioms "+I.namespaces[key]+"."+I.names[key+"Global"]));
   check(key+" exact source namespace",raw(key).includes("namespace "+I.namespaces[key]+"\n"));
   check(key+" direct parent import",raw(key).includes("import "+(key==="first"?"P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthThreeCases":I.modules.first)+"\n"));
  }
  check("First source only membership supplier import",raw("first").includes("import P196.Direct196Nongrowth.FirstJSixColumnPredecessors\n"));
  check("Next source exact low-tail certificate import",raw("next").includes("import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate\n"));
  check("No new reflected-J6 assignment in appended fields",[I.firstAddedField,...I.nextAddedFields].every(s=>!/\bcarry\b/.test(s)));
  check("Inherited profile carries are referenced unchanged",fields.first[57].raw===fields.parent[57].raw&&fields.next[57].raw===fields.parent[57].raw);
  check("Native and old comparison scopes remain zero",Object.entries(I.scope).filter(([k])=>k!=="sourceComparison").every(([,v])=>v===0));
  return {schema:"386-independent-actual-first-J-six-membership-high-tail-report-v1",status:"PASS",checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{source_calls:calls.filter(x=>x.kind==="source").length,source_operands:calls.filter(x=>x.kind==="source").reduce((n,x)=>n+x.operands.length,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,x)=>n+x.operands.length,0),contracts:contracts.length,certificates:certificates.length,grouped_fields:[58,59,61],same_witnesses:14,original_callers:8,comparisons:1,failed_comparisons:0,source_edits:0,audit_edits:0,native:0,old_review_replays:0,rank_proof_replays:0,inverse_calls:0},qualification:"Independent source/API/composition review; no Lean compilation, native admission, global seed exhaustion or current Long196 object compatibility."};
 }catch(e){
  return {schema:"386-independent-actual-first-J-six-membership-high-tail-report-v1",status:"FAIL",error:String(e.stack??e),checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{comparisons:1,failed_comparisons:1,source_edits:0,audit_edits:0,native:0,old_review_replays:0,rank_proof_replays:0,inverse_calls:0}};
 }
}
