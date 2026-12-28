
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


 function dataPairs(body){return JSON.parse(body.replaceAll("(","[").replaceAll(")","]"));}
 function allCall(body,proof,row,member,label){call(body,{label,needle:"(List.all_eq_true.mp "+proof+")",expected:[row,member]});calls.at(-1).callee="List.all_eq_true.mp";calls.at(-1).operands.unshift(proof);}
 function constCall(body,needle,label){check(label+" exact term",compact(body).includes(compact(needle)));calls.push({kind:"source",label,callee:needle.trim(),operands:[]});}
 try{
  for(const[k,v]of Object.entries(I.files)){
   const b=utf8(v.raw);check(k+" bytes",b.length===v.pin.bytes);check(k+" SHA256",sha256(b)===v.pin.sha256);check(k+" Git blob",gitBlob(b)===v.pin.git_blob);
  }
  exact("Selected L source",I.files.source.pin.git_blob,"c0464cc8464e9f51cb3a4c214be1ae999832c863");
  exact("Selected L audit",I.files.audit.pin.git_blob,"bd0f91c6da95382a68cf34f253e94e5ef148b8ed");
  exact("Selected L4 source",I.files.rank4.pin.git_blob,"eb7e86bad8956b4770157414095a7998276c77b9");
  exact("Selected L4 audit",I.files.rank4Audit.pin.git_blob,"fd593575da4c831e2ba59fd9e971e2f68c8841e4");
  const RB=JSON.parse(I.files.rank78PeerBinding.raw),VB=JSON.parse(I.files.variablePeerBinding.raw),DB=JSON.parse(I.files.canonicalDonorBinding.raw),AB=JSON.parse(I.files.authorBinding.raw);
  exact("Closed8332 saved-row source",RB.selected.table.source.git_blob,I.files.savedRowsAuthority.pin.git_blob);
  exact("Closed8332 historical tree source",RB.selected.certificate.source.git_blob,I.files.rank78Historical.pin.git_blob);
  check("8332 source scope reused",RB.summary.checks===8332&&RB.summary.findings===15);
  exact("Closed277 variable source",VB.selected.source.git_blob,I.files.variableRank.pin.git_blob);
  exact("Closed277 variable audit",VB.selected.audit.git_blob,I.files.variableRankAudit.pin.git_blob);
  check("277 API scope reused",VB.summary.checks===277&&VB.summary.findings===12);
  exact("Closed261 canonical donor",DB.selected.source.git_blob,I.files.canonicalDonor.pin.git_blob);
  check("261 exact source scope reused",DB.summary.checks===261&&DB.summary.findings===12);
  exact("Author exact first source",AB.selected.source.git_blob,I.files.source.pin.git_blob);
  exact("Author exact audit",AB.selected.audit.git_blob,I.files.audit.pin.git_blob);
  check("Author unchanged/no native",AB.accounting.failures===0&&AB.accounting.native===0);
  const src=I.files.source.raw,aud=I.files.audit.raw,r4=I.files.rank4.raw,ra=I.files.rank4Audit.raw;
  json("Exact main imports without256",[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Agent104P620Witness.FastInverse","P196.Direct196Nongrowth.FirstJSixColumnLFourExclusion","P196.Agent104P620Witness.ActualPrefix","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  json("L4 exact certificate import",[...r4.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate"]);
  json("Current rank78 removes initial/256 imports",[...I.files.rank78Current.raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Agent104P620Witness.FastInverse","P196.Direct196Nongrowth.Actual196VariableWidthRank"]);
  check("No candidate proof placeholder/extra axiom",!/\b(sorry|admit|axiom|unsafe)\b/.test(trimComments(src+"\n"+r4)));
  const saved=dc("source","def savedRows"),targets=dc("source","def threeKTargets"),pairs=dc("source","def survivingKLPairs"),coverage=dc("source","theorem checked_coverage");
  json("Exactly three saved K rows",dataPairs(saved.body),I.rows);
  json("Exactly three correlated survivors",dataPairs(pairs.body),I.pairs);
  same("K targets are exact map",targets.body,"savedRows.map Prod.fst");
  const donorRows=dataPairs(dc("savedRowsAuthority","def frontierRows").body);
  for(let j=0;j<I.rows.length;j++){
   const matching=donorRows.filter(r=>JSON.stringify(r[0])===JSON.stringify(I.rows[j][0]));
   check("Saved donor unique selected row "+j,matching.length===1);json("Selected row fidelity "+j,matching[0],I.rows[j]);
  }
  typed("Public0 coverage",coverage,[],"",I.coverageType);
  same("Coverage proof is kernel decide, unexecuted here",coverage.body,"by decide");
  check("Coverage uses membership rather than ordered equality",!coverage.result.includes(" = row.2")&&coverage.result.includes("q ∈ row.2"));
  const fast=I.files.fastInverse.raw,atFast=fast.indexOf("theorem fastPrefixPredecessors_mem_iff"),endFast=fast.indexOf(":= by",atFast);
  same("Exact FastInverse implicit equivalence",fast.slice(atFast,endFast+5),I.fastIffHeader);
  contracts.push({label:"Existing FastInverse membership equivalence",implicit:["p","s"],domain:"{p s : List Nat}",result:"s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"});
  const covered=dc("source","private theorem predecessor_covered"),sp=dc("source","private theorem surviving_pair"),outers=dc("source","private theorem pair_outers");
  typed("Private covered full4",covered,["p","q","hp","hq"],"(p q : Word) (hp : p ∈ threeKTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)","∃ qs : List Word, (p, qs) ∈ savedRows ∧ q ∈ qs");
  check("Coverage map is same savedRows",compact(covered.body).includes(compact("change p ∈ savedRows.map Prod.fst at hp")));
  check("Same row selected from map",compact(covered.body).includes(compact("obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp")));
  call(covered.body,{label:"Map membership elimination",needle:"List.mem_map.mp",expected:["hp"]});
  allCall(covered.body,"checked_coverage","row","hRow","Selected row coverage");
  call(covered.body,{label:"Inverse membership equivalence mpr",needle:"(SevenColumn.fastPrefixPredecessors_mem_iff).mpr",expected:["hq"]});
  same("Exact fast membership target",haveType(covered.body,"hFast"),"q ∈ SevenColumn.fastPrefixPredecessors row.1");
  allCall(covered.body,"hCoverage","q","hFast","Selected predecessor coverage");
  call(covered.body,{label:"Decide member reflection",needle:"of_decide_eq_true",expected:["((List.all_eq_true.mp hCoverage) q hFast)"]});
  same("Exact saved member target",haveType(covered.body,"hMember"),"q ∈ row.2");
  json("Same covered row returned",tuple(covered.body,"exact ⟨"),["row.2","hRow","hMember"]);

  typed("Private surviving full5",sp,["p","q","hp","hq","hNoFour"],"(p q : Word) (hp : p ∈ threeKTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) (hNoFour : q ≠ [7,13,12,11,14,4])","(p, q) ∈ survivingKLPairs");
  call(sp.body,{label:"Existing coverage projection",needle:"predecessor_covered",expected:["p","q","hp","hq"]});
  same("Allowed finite-table proposition",haveType(sp.body,"hAllowed"),"savedRows.all (fun row => row.2.all (fun q => decide (q = [7,13,12,11,14,4] ∨ (row.1, q) ∈ survivingKLPairs))) = true");
  const four=I.rows.flatMap(([p,qs])=>qs.map(q=>[p,q]));
  check("Exactly four listed pairs",four.length===4);
  for(let j=0;j<four.length;j++){
   const[p,q]=four[j],exc=JSON.stringify(q)===JSON.stringify(I.excluded),keep=I.pairs.some(([a,b])=>JSON.stringify(a)===JSON.stringify(p)&&JSON.stringify(b)===JSON.stringify(q));
   check("New finite allowed pair "+j,exc||keep);
   certificates.push({label:"New finite pair "+j,kind:"listed-data disjunction",pair:[p,q],excluded:exc,surviving:keep});
  }
  allCall(sp.body,"hAllowed","(p, qs)","hRow","Same covered row filtering");
  allCall(sp.body,"hRowAllowed","q","hMember","Same member filtering");
  call(sp.body,{label:"Allowed pair reflection",needle:"of_decide_eq_true",expected:["((List.all_eq_true.mp hRowAllowed) q hMember)"]});
  same("NoFour-or-same-pair proposition",haveType(sp.body,"hEither"),"q = [7,13,12,11,14,4] ∨ (p, q) ∈ survivingKLPairs");
  check("Only excluded alternative eliminated",compact(sp.body).includes(compact("rcases hEither with hFour | hPair · exact False.elim (hNoFour hFour) · exact hPair")));
  call(sp.body,{label:"Excluded branch contradiction",needle:"hNoFour",fromToken:"False.elim",expected:["hFour"]});
  call(sp.body,{label:"False elimination",needle:"False.elim",expected:["(hNoFour hFour)"]});
  typed("Private pair outers full3",outers,["p","q","h"],"(p q : Word) (h : (p, q) ∈ survivingKLPairs)","p.headD 0 = 15 ∧ q.headD 0 = 7");
  same("Outer finite-table proposition",haveType(outers.body,"hc"),"survivingKLPairs.all (fun pq => decide (pq.1.headD 0 = 15 ∧ pq.2.headD 0 = 7)) = true");
  for(let j=0;j<I.pairs.length;j++){check("Child outer15 pair"+j,I.pairs[j][0][0]===15);check("Predecessor outer7 pair"+j,I.pairs[j][1][0]===7);}
  allCall(outers.body,"hc","(p, q)","h","Same pair outer projection");
  call(outers.body,{label:"Outer equality reflection",needle:"of_decide_eq_true",expected:["((List.all_eq_true.mp hc) (p, q) h)"]});
  const main=dc("source","theorem "+I.publicName),body=main.body;
  typed("Public actual L full7",main,I.publicNames,I.publicDomain,"∃ e N, "+I.resultFields.join(" ∧ "));
  const result=prop(main.result);check("Actual L existential",result.kind==="exists");same("Same e,N witness names",result.binders,"e N");
  const fields=spine(result.body);check("All nine result fields",fields.length===9);
  for(let j=0;j<fields.length;j++)same("Result field "+j,fields[j].raw,outer(I.resultFields[j]));
  const donor=dc("canonicalDonor","theorem numeric196_first_J_has_growing_K");
  const newAt=body.indexOf("  have hNoFour"),oldAt=donor.body.indexOf("  have hPair");
  check("Exact reused canonical block endpoints",newAt>0&&oldAt>0);
  exact("Literal canonical construction block reused",body.slice(0,newAt),donor.body.slice(0,oldAt));
  certificates.push({label:"Canonical block reuse",kind:"literal donor binding",donor:I.files.canonicalDonor.pin.git_blob,independent_receipt:I.reuse.donor.binding,bytes:utf8(body.slice(0,newAt)).length,replayed:false});
  same("Clock successor local type",haveType(body,"hClock"),"(t - 1) + 1 = t");
  same("Bounded same-column alignment local type",haveType(body,"hCols"),"∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i");
  same("Width upper local type",haveType(body,"hWidthBound"),"L ≤ N + 1");
  same("Previous width6 local type",haveType(body,"hN"),"6 ≤ N");
  same("Actual predecessor membership local type",haveType(body,"hPred"),I.resultFields[4]);
  id("Clock positivity under54","t-1","(t-54)+53",{},["54≤t"]);
  id("Clock successor normalization","t-1+1","t",{},["54≤t","subtraction untruncated"]);
  id("Cut53 room","t-1-53","t-54",{},["54≤t","subtraction untruncated"]);
  id("Width lower6 consequence","N-6","(N+1-L)+(L-7)",{},["L≤N+1","7≤L"]);
  for(let j=0;j<6;j++)id("Bounded canonical column "+j,"L-"+(j+1),"(L-7)+"+(6-j),{},["7≤L"]);
  call(body,{label:"L4 exact predecessor cut full5",needle:"Direct196Nongrowth.FirstJSixColumnLFourExclusion.numeric196_after53_no_L_four",expected:["(t - 1)","(by omega)","e","N","he"]});
  call(body,{label:"Correlated actual surviving pair",needle:"surviving_pair",fromToken:"have hPair",expected:["(wordPrefix (columnSum d L) 6)","(wordPrefix (columnSum e N) 6)","hK","hPred","hNoFour"]});
  call(body,{label:"Correlated actual outers",needle:"pair_outers",fromToken:"have hOuters",expected:["(wordPrefix (columnSum d L) 6)","(wordPrefix (columnSum e N) 6)","hPair"]});
  check("Child outer comes from pair first field",compact(body).includes(compact("have hKOuter := hOuters.1 change columnSum d L 0 = 15 at hKOuter")));
  check("Previous outer comes from pair second field",compact(body).includes(compact("have hOuter := hOuters.2 change columnSum e N 0 = 7 at hOuter")));

  const overflow=dc("foundation","theorem actual_overflow_cases"),overflowOuter=dc("foundation","theorem next_column_overflow_outer"),nw=dc("foundation","def nextWidth");
  typed("Existing actual overflow dichotomy full3",overflow,["d","L","hd"],"(d : Nat → Nat) (L : Nat) (hd : ∀ i, i < L → d i ≤ 9)","carry (columnSum d L) L = 0 ∨ carry (columnSum d L) L = 1");
  typed("Existing overflow outer full4",overflowOuter,["q","L","hL","hc"],"(q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1)","nextColumns q L 0 + 10 * carry q 1 = q 0 + 1");
  call(body,{label:"Actual complete overflow split",needle:"actual_overflow_cases",fromToken:"have hZero",expected:["e","N","he.2.1"]});
  call(body,{label:"Overflow outer on SAME previous row",needle:"next_column_overflow_outer",fromToken:"have hZero",expected:["(columnSum e N)","N","he.1","hc"]});
  call(body,{label:"SAME actual output at0",needle:"hCols",fromToken:"have hCol0",expected:["0","(by omega)"]});
  check("Both terminal alternatives treated",compact(body).includes(compact("rcases actual_overflow_cases e N he.2.1 with hc | hc · exact hc")));
  check("Outer equation rewrites only actual paired fields",compact(body).includes(compact("rw [hCol0, hKOuter, hOuter] at hOverflow")));
  id("Overflow contradiction natural nonnegative slack","15+10*a-(7+1)","7+10*a",{},["a is a Nat","hypothetical equality15+10*a=8"]);
  certificates.push({label:"Overflow impossibility",kind:"nonnegative affine contradiction",equation:"15 + 10*a = 8",natural_variables:["a"],strict_gap:7});
  same("Zero terminal local type",haveType(body,"hZero"),"carry (columnSum e N) N = 0");
  same("Exact width definition",nw.body,"if carry q L = 0 then L else L + 1");
  same("Nongrowing width local type",haveType(body,"hExactWidth"),"N = L");
  check("Width result simplifies only proven terminal0",compact(body).includes(compact("simpa [nextWidth, hZero] using hWidth")));
  json("All9 result proofs returned unchanged",tuple(body,"exact ⟨",true),I.returned);
  const cut=dc("rank4","theorem "+I.rankPublic),node=dc("rank4","private theorem rank_L_four");
  typed("New Root L4 full5",cut,I.cutNames,I.cutDomain,I.cutResult);
  typed("Root fixed node full0",node,[],"","lookup FirstJSixColumnLowTailCertificate.rankTree [7,13,12,11,14,4] = some 2");
  same("Fixed node proof uses only decide",node.body,"by decide");
  const newTree=dc("rank78Current","def rankTree"),oldTree=dc("rank78Historical","def rankTree");
  exact("Current rank tree is literal reviewed tree",newTree.body,oldTree.body);
  const fixedNode="RankTree.node 66159296 [7,13,12,11,14,4] 2";
  check("Exact pre-existing rank2 node retained",compact(newTree.body).includes(compact(fixedNode)));
  check("Only one literal occurrence of that node",(compact(newTree.body).match(/RankTree\.node66159296\[7,13,12,11,14,4\]2/g)||[]).length===1);
  const currentRows=dc("rank78Current","theorem checked_rows"),oldRows=dc("rank78Historical","theorem checked_rows");
  exact("Current rows API full domain unchanged",currentRows.domain,oldRows.domain);
  exact("Current rows API result unchanged",currentRows.result,oldRows.result);
  same("Rows API matches full12 condition",currentRows.result,"CheckedRows rankTree SevenColumn.prefixPredecessors");
  const variable=dc("variableRank","theorem numeric196_time_le_rank");
  typed("Existing variable rank full12",variable,["tree","k","hk1","hk24","hRows","t","ht","d","L","hd","r","hRank"],I.variableDomain,"t - 50 ≤ r");
  call(cut.body,{label:"Root cut existing full12 rank application",needle:"Actual196VariableWidthRank.numeric196_time_le_rank",expected:["FirstJSixColumnLowTailCertificate.rankTree","6","(by omega)","(by omega)","FirstJSixColumnLowTailCertificate.checked_rows","t","(by omega)","d","L","hd","2","hRank"]});
  same("Cut uses SAME current canonical prefix lookup",haveType(cut.body,"hRank"),"lookup FirstJSixColumnLowTailCertificate.rankTree (wordPrefix (columnSum d L) 6) = some 2");
  check("Cut lookup rewrites only hypothetical exact prefix",compact(cut.body).includes(compact("rw [heq] exact rank_L_four")));
  constCall(cut.body,"exact rank_L_four","Existing fixed-node consequence");
  id("Generic k positive","6-1","5",{},[]);
  id("Generic k24 upper","24-6","18",{},[]);
  id("Generic time50 threshold","t-50","(t-53)+3",{},["53≤t"]);
  id("Rank2 contradiction gap","t-50-2","(t-53)+1",{},["53≤t","t−50≤2 hypothetical"]);
  check("Root cut closes contradiction with omega",cut.body.trim().endsWith("omega"));
  check("No new rank tree in either candidate",!/^def rankTree\b/m.test(r4)&&!/^def rankTree\b/m.test(src));
  const au=auditExamples(aud),ar=auditExamples(ra);
  check("Main audits exactly0 and7",au.length===2);check("Root cut audit exactly5",ar.length===1);
  json("Full0 audit names",au[0].names,[]);same("Full0 coverage audit type",au[0].result,coverage.result);same("Full0 audit complete term",au[0].body,"checked_coverage");
  calls.push({kind:"audit",label:"Public0 coverage audit",callee:"checked_coverage",operands:[]});
  json("Main full7 audit names",au[1].names,I.publicNames);same("Main audit whole domain",au[1].domain,main.domain);same("Main audit whole result",au[1].result,main.result);
  call(au[1].body,{label:"Public7 full audit",needle:I.publicName,expected:I.publicNames},"audit");
  json("Root full5 audit names",ar[0].names,I.cutNames);same("Root audit whole domain",ar[0].domain,cut.domain);same("Root audit whole result",ar[0].result,cut.result);
  call(ar[0].body,{label:"Root full5 audit",needle:I.rankNamespace+"."+I.rankPublic,expected:I.cutNames},"audit");
  check("Main exact audit import",aud.startsWith("import "+I.module+"\n"));
  check("Root exact audit import",ra.startsWith("import "+I.rankModule+"\n"));
  for(const q of ["checked_coverage",I.publicName])check("Main full axiom query "+q,aud.includes("#print axioms "+I.namespace+"."+q));
  check("Root full axiom query",ra.includes("#print axioms "+I.rankNamespace+"."+I.rankPublic));
  check("No old or native replay in scope",Object.entries(I.scope).filter(([k])=>k!=="sourceComparison").every(([,v])=>v===0));
  return{schema:"386-first-J-nongrowing-L-and-L4-independent-report-v1",status:"PASS",checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{new_source_calls:calls.filter(c=>c.kind==="source").length,new_source_operands:calls.filter(c=>c.kind==="source").reduce((n,c)=>n+c.operands.length,0),audit_operands:calls.filter(c=>c.kind==="audit").reduce((n,c)=>n+c.operands.length,0),contracts:contracts.length,certificates:certificates.length,public_arities:[0,7,5],saved_rows:3,saved_entries:4,surviving_pairs:3,canonical_block_reused:true,existing_rank_nodes_reused:1,comparisons:1,failures:0,source_edits:0,audit_edits:0,native:0,inverse:0,old_rank_replay:0,old_table_replay:0,donor_replay:0},qualification:"Independent source/data/API review only. Kernel decision proofs and current fast-rank native validation are outside this comparison; prior261/277/8332 scopes reused."};
 }catch(e){return{schema:"386-first-J-nongrowing-L-and-L4-independent-report-v1",status:"FAIL",error:String(e.stack??e),checks:checks.length,findings:I.manual,check_rows:checks,calls,contracts,certificates,stats:{comparisons:1,failures:1,source_edits:0,audit_edits:0,native:0,inverse:0,old_rank_replay:0,old_table_replay:0,donor_replay:0}};}
}
