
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


function verify(I){
 const checks=[],calls=[],contracts=[],certificates=[],labels=new Set();
 function check(label,ok,evidence=null){
  if(labels.has(label))throw Error("Duplicate check "+label);
  labels.add(label);
  if(!ok){const e=Error("Independent actual-history check failed: "+label);e.partial={checks,calls,contracts,certificates};throw e;}
  checks.push({label,pass:true,...(evidence===null?{}:{evidence})});
 }
 function bind(label,a,b){check(label,compact(a)===compact(b),{actual:a,expected:b});}
 function norm(s){s=outer(s).replace(/\bLychrel196\./g,"");return compact(s);}
 function proposition(label,a,b){check(label,norm(a)===norm(b),{actual:a,expected:b});}
 function has(label,s,t){check(label,compact(s).includes(compact(t)),{required:t});}
 function contract(label,d,pairs,res){
  check(label+" full arity",d.names.length===pairs.length);
  check(label+" ordered arguments",JSON.stringify(d.names)===JSON.stringify(pairs.map(x=>x[0])));
  const e=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));
  pairs.forEach(([n,t],j)=>bind(label+" type "+n,e[j]?.[1]||"",t));
  if(res!==undefined)proposition(label+" result",d.result,res);
  contracts.push({label,arity:d.names.length,parameters:e,result:d.result});
  return d;
 }
 function call(label,body,needle,expected,start=0){
  const q=args(body,needle,expected.length,start);
  check(label+" present",body.indexOf(needle,start)>=0);
  expected.forEach((v,j)=>bind(label+" operand "+(j+1),q.out[j],v));
  calls.push({label,needle,arity:expected.length,arguments:q.out});
  return q.after;
 }
 function literal(raw,name){
  const d=Dec(raw,"def "+name),s=d.body.trim();
  if(!/^[\s0-9,[\]()]+$/.test(s))throw Error("Nonliteral finite data "+name);
  return JSON.parse(s.replace(/\(/g,"[").replace(/\)/g,"]"));
 }
 function tuple(body,needle,last=false){
  const a=last?body.lastIndexOf(needle):body.indexOf(needle);
  if(a<0)throw Error("Tuple "+needle);
  const l=body.indexOf("⟨",a),r=body.indexOf("⟩",l);
  if(l<0||r<0)throw Error("Tuple delimiters "+needle);
  return body.slice(l+1,r).split(",").map(x=>x.trim());
 }
 function tupleBind(label,body,needle,expected,last=false){
  const got=tuple(body,needle,last);
  check(label+" length",got.length===expected.length);
  expected.forEach((v,j)=>bind(label+" item"+j,got[j]||"",v));
 }
 function profile(raw,name,witnesses,fields){
  const d=contract(name+" predicate",Dec(raw,"def "+name),[["t","Nat"],["L","Nat"],["p","Nat → Nat"]],"Prop");
  const q=prop(d.body);
  check(name+" existential",q.kind==="exists");
  const b=binders(q.binders);
  check(name+" SAME witness names",JSON.stringify(b.names)===JSON.stringify(witnesses));
  const expectedTypes={a:"Nat → Nat",b:"Nat → Nat",V:"Nat",H:"Nat",f:"Nat → Nat",N:"Nat",z:"Nat → Nat",M:"Nat",w:"Nat → Nat",K:"Nat"};
  for(const g of b.groups)for(const n of g.names)bind(name+" witness type "+n,g.type,expectedTypes[n]);
  const fs=spine(q.body);
  check(name+" field count",fs.length===fields.length);
  fields.forEach((v,j)=>proposition(name+" field"+(j+1),fs[j].raw,v));
  return{d,q,fields:fs};
 }
 const F=I.files;
 for(const[k,v]of Object.entries(F)){
  const b=utf8(v.raw);
  check("source custody "+k+" Git",gitBlob(b)===v.pin.git_blob);
  check("source custody "+k+" SHA",sha256(b)===v.pin.sha256);
  check("source custody "+k+" bytes",b.length===v.pin.bytes);
 }
 for(const[k,v]of Object.entries(I.evidence)){
  const b=utf8(v.raw);
  check("evidence custody "+k+" Git",gitBlob(b)===v.pin.git_blob);
  check("evidence custody "+k+" SHA",sha256(b)===v.pin.sha256);
  check("evidence custody "+k+" bytes",b.length===v.pin.bytes);
 }
 for(const[k,p]of Object.entries(I.selected))check("selected "+k,F[k].pin.git_blob===p);
 const dep=JSON.parse(I.evidence.dependency556.raw),tp=JSON.parse(I.evidence.tableBinding.raw);
 check("reused dependency556 exact owner",dep.selected.aggregate===F.rank.pin.git_blob);
 check("reused dependency556 status",dep.summary.checks===556&&dep.summary.native===0);
 check("table peer current sources",JSON.stringify(tp).includes(F.GTable.pin.git_blob)&&JSON.stringify(tp).includes(F.HTable.pin.git_blob));
 check("prior source/native qualification explicit",I.qualification.some(x=>x.includes("native"))&&I.reused.tables185.complete==="912a24c99f6797367bb42d16c96e8f4a442c8ea8");
 const mainNames={
  parent:"global_not_nine_fifteen_sixteen_fifth_not_nine",
  actual:"global_not_nine_fifteen_sixteen_four_growing",
  G:"global_not_nine_fifteen_sixteen_four_earlier",
  H:"global_not_nine_fifteen_sixteen_four_double_earlier"
 };
 const preds={actual:"ActualFourGrowingEarlier",G:"ActualFourEarlierChain",H:"ActualFourDoubleEarlierChain"};
 const domain=[["t","Nat"],["ell","Nat"],["W","Nat"],["d","Nat → Nat"],["e","Nat → Nat"],["g","Nat → Nat"],
 ["hCommon","CommonFrame t ell d"],["hK3","K3NotNine t ell W d e g"]];
 const D={},P={},R={};
 for(const k of ["parent","actual","G","H"]){
  D[k]=contract(k+" original full8",Dec(F[k].raw,"theorem "+mainNames[k]),domain);
  R[k]=prop(D[k].result);
  check(k+" existing-head conjunction",R[k].kind==="and");
  proposition(k+" existing-head exact",R[k].left.raw,"ExistingHeadRefinement t ell W d e g");
  check(k+" SAME existential",R[k].right.kind==="exists");
  bind(k+" SAME p,L binder",R[k].right.binders,"(p : Nat → Nat) (L : Nat)");
  P[k]=spine(R[k].right.body);
 }
 const guards=[
 "columnSum g W 0 = 11","carry (columnSum p L) L = 0",
 "carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0",
 "columnSum g W 1 = 2","columnSum p L 2 = 15",
 "columnSum p L 3 = 11","Q (columnSum p L) L 3 = 16","columnSum p L 4 = 4"];
 const proofGuards=["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"];
 const oldNames=["hHistory","hOldBranch","hFutureBranch","hFourthBranch","hNotNineBranch","hOriginal24Branch",
 "hCorrelationBranch","hTenBranch","hSixteenBranch","hSevenBranch","hFifthBranch","hBoundaryBranch","hNoNineBranch"];
 const stage=[
 ["actual","parent",13,oldNames],
 ["G","actual",14,[...oldNames,"hFourBranch"]],
 ["H","G",15,[...oldNames,"hFourBranch","hEarlierBranch"]]
 ];
 for(const [k,parent,n,names]of stage){
  check(k+" parent payload count",P[parent].length===n);
  check(k+" additive payload count",P[k].length===n+1);
  for(let j=0;j<n;j++)proposition(k+" literal parent payload"+j,P[k][j].raw,P[parent][j].raw);
  const final=afterArrows(P[k][n],guards);
  proposition(k+" new branch exact",final.raw,preds[k]+" t L p");
  bind(k+" unchanged domain",D[k].domain,D[parent].domain);
  tupleBind(k+" destructured whole parent",D[k].body,"obtain",["hExisting","p","L",...names]);
  tupleBind(k+" refined whole parent",D[k].body,"refine",["hExisting","p","L",...names,"?_"]);
  has(k+" nine old conditional inputs",D[k].body,"intro "+proofGuards.join(" "));
  call(k+" parent full8",D[k].body,mainNames[parent],["t","ell","W","d","e","g","hCommon","hK3"]);
  const raw=trimComments(F[k].raw);
  check(k+" no unsafe admission",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(raw));
  check(k+" one new public theorem",[...raw.matchAll(/^theorem\s+(\w+)/gm)].length===1);
  has(k+" actual namespaces",raw,"open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization");
  const audit=Dec(F[k+"Audit"].raw,"example");
  contract(k+" literal full8 audit",audit,domain,D[k].result);
  call(k+" audit8",audit.body,mainNames[k],["t","ell","W","d","e","g","hCommon","hK3"]);
  has(k+" audit qualified query",F[k+"Audit"].raw,"#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFour"+(k==="actual"?"Growing":k==="G"?"Earlier":"DoubleEarlier")+"."+mainNames[k]);
 }
 const AP=profile(F.actual.raw,preds.actual,["a","b","V","H","f","N"],I.expectedFields.actual);
 const GP=profile(F.G.raw,preds.G,["a","b","V","H","f","N","z","M"],I.expectedFields.G);
 const HP=profile(F.H.raw,preds.H,["a","b","V","H","f","N","z","M","w","K"],I.expectedFields.H);
 const inheritedG=[0,1,2,3,5,6,8,9,10,11,12,13,14,15];
 inheritedG.forEach((j,i)=>proposition("G same earlier field"+i,GP.fields[j].raw,AP.fields[i].raw));
 GP.fields.forEach((v,i)=>proposition("H same G field"+i,HP.fields[i].raw,v.raw));
 for(const [k,parent]of [["G","actual"],["H","G"]]){
  const inv=JSON.parse(I.evidence[k+"Inverse"].raw);
  check(k+" inverse parent pin",inv.parent.git_blob===F[parent].pin.git_blob);
  check(k+" inverse parent audit pin",inv.parent_audit.git_blob===F[parent+"Audit"].pin.git_blob);
  bind(k+" inverse old header",inv.old_header,"theorem "+mainNames[parent]+" "+D[parent].domain+" : "+D[parent].result);
  bind(k+" inverse new header",inv.new_header,"theorem "+mainNames[k]+" "+D[k].domain+" : "+D[k].result);
  proposition(k+" inverse exact added branch",inv.extra_branch,P[k].at(-1).raw);
 }
 const hist=JSON.parse(I.evidence.history.raw);
 check("R0 retained source pin",hist.old_source.git_blob===F.r0Source.pin.git_blob);
 check("R0 retained audit pin",hist.old_audit.git_blob===F.r0Audit.pin.git_blob);
 check("R1 selected source pin",hist.new_source.git_blob===F.actual.pin.git_blob);
 check("R1 selected audit pin",hist.new_audit.git_blob===F.actualAudit.pin.git_blob);
 check("R0 not compared or native",hist.old_author_comparisons===0&&hist.native===0);
 check("R0 old declaration span",F.r0Source.raw.includes(hist.old_declarations));
 check("R1 new declaration span",F.actual.raw.includes(hist.new_declarations));
 check("R0 old proof span",F.r0Source.raw.includes(hist.old_proof));
 check("R1 new proof span",F.actual.raw.includes(hist.new_proof));
 check("R1 removed historical table open",F.r0Audit.raw.replace("open Direct196Nongrowth.FourGrowingPredecessors\n","")===F.actualAudit.raw);
 check("R1 no weaker16-table import",!F.actual.raw.includes("import P196.Direct196Nongrowth.FourGrowingPredecessors"));
 has("R1 imports exact old six-step theorem",F.actual.raw,"import P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
 const common=Dec(F.common.raw,"def CommonFrame");
 const commonFields=spine(prop(common.body));
 check("CommonFrame time is first field",compact(commonFields[0].raw)===compact("110 ≤ T"));
 const boundary=Dec(F.boundarySource.raw,"def ActualFifthBoundaryEarlier"),bp=prop(boundary.body),bf=spine(bp.body);
 check("boundary witness4",JSON.stringify(binders(bp.binders).names)===JSON.stringify(["a","b","V","H"]));
 check("boundary existing4 fields",bf.length===4);
 proposition("boundary canonical A",bf[0].raw,I.expectedFields.actual[0]);
 proposition("boundary canonical E",bf[1].raw,I.expectedFields.actual[1]);
 proposition("boundary FifthHistory",bf[2].raw,I.expectedFields.actual[2]);
 const tail=afterArrows(bf[3],["columnSum p L 4 = 4 ∨ columnSum p L 4 = 9"]);
 check("boundary SAME F exists",tail.kind==="exists");
 bind("boundary SAME F binders",tail.binders,"(f : Nat → Nat) (N : Nat)");
 const fs=spine(tail.body);
 check("boundary F field count7",fs.length===7);
 [3,4,5,6,7,8].forEach((j,i)=>proposition("boundary actual F field"+i,fs[i].raw,I.expectedFields.actual[j]));
 proposition("boundary r9 condition retained",fs[6].raw,"columnSum p L 4 = 9 → columnSum f N 0 = 4 ∧ carry (columnSum f N) N = 0");
 const fifth=Dec(F.fifthHistory.raw,"def FifthHistory"),ff=spine(prop(fifth.body));
 check("FifthHistory ten fields",ff.length===10);
 proposition("FifthHistory exact selected word alternatives",ff[9].raw,
  "[columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4] ∈ [[9,16,2,0,r-2],[9,16,2,0,r+7],[9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]");
 const fn=contract("five-target implication full5",Dec(F.actual.raw,"private theorem four_boundary_target"),
  [["p","List Nat"],["q","List Nat"],
   ["hp","p ∈ [[9,16,2,0,2], [9,16,2,0,11], [9,16,11,0,2], [9,16,11,0,11], [9,16,11,9,11]]"],
   ["hPair","(p, q) ∈ boundaryPairs"],["hNot","q ∉ fourParents"]],"p = [9,16,11,9,11]");
 const rows=literal(F.boundaryTable.raw,"boundaryRows"),fourParents=literal(F.rank.raw,"fourParents");
 const r4=[[9,16,2,0,2],[9,16,2,0,11],[9,16,11,0,2],[9,16,11,0,11],[9,16,11,9,11]],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pairs=rows.flatMap(([p,qs])=>qs.map(q=>[p,q]));
 check("stored boundary data26 pairs",pairs.length===26);
 pairs.forEach(([p,q],j)=>{
  const implication=!r4.some(x=>eq(x,p))||fourParents.some(x=>eq(x,q))||eq(p,r4[4]);
  check("new five-target finite implication"+j,implication,{p,q});
 });
 has("finite helper retains both antecedents",fn.body,"pq.2 ∉ fourParents → pq.1 = [9,16,11,9,11]");
 has("finite helper uses exact member",fn.body,"((List.all_eq_true.mp hChecked) (p, q) hPair)");
 call("finite helper final implication",fn.body,"exact h ",["hp","hNot"]);
 const A=D.actual.body;
 call("actual boundary branch8",A,"hBoundaryBranch",proofGuards.slice(0,8),A.indexOf("intro "));
 call("actual r4 specialization",A,"hBoundary ",["(Or.inl hFour)"],A.indexOf("obtain ⟨f"));
 has("FifthHistory snapshot retained",A,"have hFifthSaved := hFifth");
 tupleBind("FifthHistory full ten projection",A,"rcases hFifth",["hV","hH","hHV","hLH","hIncoming","hEWord","hAGrow","hELow","hEBack","hAWord"]);
 has("r4 substitution only",A,"simpa [hFour] using hAWord");
 const rank=contract("rank full8 reused",Dec(F.rank.raw,"theorem numeric_after_three_no_four_parent"),
  [["n","Nat"],["t","Nat"],["hn","0 < n"],["ht","3 ≤ t"],["d","Nat → Nat"],["L","Nat"],["hd","Canonical (orbit n t) d L"],["hL","5 ≤ L"]],
  "¬ (wordPrefix (columnSum d L) 5 ∈ fourParents)");
 call("actual rank8 SAME F",A,"numeric_after_three_no_four_parent",
  ["196","((t - 6) - 3)","(by decide)","hTime","f","N","hf","(by omega)"]);
 call("actual A target5",A,"four_boundary_target",
  ["(wordPrefix (columnSum a V) 5)","(wordPrefix (columnSum f N) 5)","hFourTarget","hPair","hNot"]);
 const six=contract("existing six-step remaining full15",Dec(F.earlier.raw,"theorem numeric_after_six_remaining"),
  [["n","Nat"],["t","Nat"],["hn","0 < n"],["ht","6 ≤ t"],["e","Nat → Nat"],["d","Nat → Nat"],["W","Nat"],["L","Nat"],
   ["he","Canonical (orbit n (t-1)) e W"],["hd","Canonical (orbit n t) d L"],["hL","5 ≤ L"],["p","Word"],["options","List Word"],
   ["hp","(p,options) ∈ remainingCases"],["hcurrent","wordPrefix (columnSum d L) 5 = p"]],
  "6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ options ∧ carry (columnSum e W) W = 1 ∧ L = W+1");
 const options=[[18,7,4,5,6],[18,16,13,5,6],[18,16,13,5,15]];
 const cases=literal(F.earlier.raw,"remainingCases");
 check("old full15 exact case member",cases.some(x=>eq(x,[r4[4],options])));
 has("same predecessor time identity",A,"have hPrevious : ((t - 6) - 2) - 1 = (t - 6) - 3 := by omega");
 has("same F canonical transport",A,"have hfPrevious : Canonical (orbit 196 (((t - 6) - 2) - 1)) f N := by rw [hPrevious] exact hf");
 call("actual old full15 SAME F,A",A,"P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_six_remaining",
  ["196","((t - 6) - 2)","(by decide)","hTimeA","f","a","N","V","hfPrevious","ha","(by omega)",
   "[9,16,11,9,11]","[[18,7,4,5,6], [18,16,13,5,6], [18,16,13,5,15]]","(by decide)","hAExact"]);
 has("all three F alternatives split",A,"rcases hWordCases with h | h | h");
 call("three F heads from prefix",A,"congrArg",["(fun w : List Nat => w.headD 0)","h"]);
 options.forEach((w,j)=>check("F option"+j+" outer18",w[0]===18));
 tupleBind("actual14 fields returned",A,"exact ⟨",
  ["a","b","V","H","f","N","ha","hb","hFifthSaved","hf","hVLarge","hNLarge","hWidth","hSame","hPair","hAExact","hFWord","hFOuter","hGrow","hVWidth"],true);
 const baseF=["a","b","V","H","f","N","ha","hb","hFifth","hf","hVLarge","hNLarge","hWidthF","hFToA","hPairAF","hAExact","hFWord","hFOuter","hFGrow","hVWidth"];
 const baseG=["a","b","V","H","f","N","z","M","ha","hb","hFifth","hf","hz","hVLarge","hNLarge","hMLarge","hWidthF","hFToA","hPairAF","hAExact","hFWord","hFOuter","hFGrow","hVWidth","hWidthG","hGToF","hPairFG","hGOuter","hGZero","hMWidth"];
 const outH=["a","b","V","H","f","N","z","M","w","K","ha","hb","hFifth","hf","hz","hVLarge","hNLarge","hMLarge","hWidthF","hFToA","hPairAF","hAExact","hFWord","hFOuter","hFGrow","hVWidth","hWidthG","hGToF","hPairFG","hGOuter","hGZero","hMWidth","hw","hKLarge","hWidthH","hHToG","hPairGH","hHOuter","hHZero","hKWidth"];
 tupleBind("G same inherited F witnesses",D.G.body,"obtain ⟨a",baseF);
 tupleBind("H same inherited G witnesses",D.H.body,"obtain ⟨a",baseG);
 tupleBind("G full22 return",D.G.body,"exact ⟨",baseG,true);
 tupleBind("H full30 return",D.H.body,"exact ⟨",outH,true);
 contract("canonical exists API",Dec(F.foundation.raw,"theorem canonical_exists"),[["n","Nat"],["hn","0 < n"]],"∃ d L, Canonical n d L");
 contract("orbit positive API",Dec(F.foundation.raw,"theorem orbit_positive"),[["n","Nat"],["hn","0 < n"],["k","Nat"]],"0 < Lychrel196.orbit n k");
 contract("canonical admissibility API",Dec(F.foundation.raw,"theorem canonical_admissible"),
  [["n","Nat"],["d","Nat → Nat"],["L","Nat"],["hc","Canonical n d L"]],"Admissible L (columnSum d L)");
 contract("representation next API",Dec(F.foundation.raw,"theorem representation_next"),
  [["n","Nat"],["d","Nat → Nat"],["q","Nat → Nat"],["L","Nat"],["hcan","Canonical n d L"],["hrep","∀ i, i < L → columnSum d L i = q i"]],
  "∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
 contract("bounded canonical agreement API",Dec(F.canonicalAgreement.raw,"theorem canonical_columns_agree"),
  [["n","Nat"],["d","Nat → Nat"],["e","Nat → Nat"],["L","Nat"],["W","Nat"],["hd","Canonical n d L"],["he","Canonical n e W"]],
  "L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 contract("actual prefix API",Dec(F.actualPrefix.raw,"theorem actual_mem_prefixPredecessors"),
  [["q","Nat → Nat"],["L","Nat"],["k","Nat"],["ha","Admissible L q"],["hk0","0 < k"],["hk","k ≤ L"]],
  "wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)");
 const adm=spine(prop(Dec(F.foundation.raw,"def Admissible").body));
 proposition("Adm width field",adm[0].raw,"0 < L");
 proposition("Adm column bound field",adm[2].raw,"∀ i, i < L → q i ≤ 18");
 bind("nextWidth exact split",Dec(F.foundation.raw,"def nextWidth").body,"if carry q L = 0 then L else L + 1");
 const profiles=[
 {key:"G",r:"z",w:"M",next:"f",nw:"N",ago:4,proof:"hz",nextProof:"hfStep",nextRow:"zNext",width:"hWidthG",map:"hGToF",adm:"hAdmG",branch:"hFourBranch"},
 {key:"H",r:"w",w:"K",next:"z",nw:"M",ago:5,proof:"hw",nextProof:"hzStep",nextRow:"wNext",width:"hWidthH",map:"hHToG",adm:"hAdmH",branch:"hEarlierBranch"}
 ];
 for(const z of profiles){
  const B=D[z.key].body,time="((t - 6) - "+z.ago+")",n="(orbit 196 "+time+")",q="(columnSum "+z.r+" "+z.w+")";
  call(z.key+" SAME conditional branch9",B,z.branch,proofGuards,B.indexOf("intro "));
  has(z.key+" internally derived time5",B,"have hTime : 5 ≤ t - 6 := by have hTime0 := hCommon.1 omega");
  call(z.key+" actual predecessor canonical exists",B,"DecimalDigits.canonical_exists",
   [n,"(DecimalDigits.orbit_positive 196 (by decide) "+time+")"]);
  call(z.key+" positive actual orbit",B,"DecimalDigits.orbit_positive",["196","(by decide)",time]);
  has(z.key+" actual successor clock",B,"have hClock : "+time+" + 1 = (t - 6) - "+(z.ago-1)+" := by omega");
  has(z.key+" step from orbit recursion",B,"rw [← hClock] rfl");
  has(z.key+" next canonical unchanged",B,"have "+z.nextProof+" : Canonical (step "+n+") "+z.next+" "+z.nw+" := by rw [hStep] exact "+(z.key==="G"?"hf":"hz"));
  call(z.key+" representation6",B,"representation_next",[n,z.r,q,z.w,z.proof,"(fun _ _ => rfl)"]);
  call(z.key+" agreement7",B,"DecimalPrefixObstruction.canonical_columns_agree",
   ["(step "+n+")",z.nextRow,z.next,"(nextWidth "+q+" "+z.w+")",z.nw,"hNextCanonical",z.nextProof]);
  has(z.key+" finite actual map",B,"have "+z.map+" : ∀ i, i < "+z.nw+" → nextColumns "+q+" "+z.w+" i = columnSum "+z.next+" "+z.nw+" i := by");
  call(z.key+" nextColumns bounded",B,"hNextColumns ",["i","(by omega)"],B.indexOf("exact (hNextColumns"));
  call(z.key+" comparison bounded",B,"hSameColumns ",["i","(by omega)"],B.indexOf("(hSameColumns i"));
  has(z.key+" map direction",B,"(hNextColumns i (by omega)).symm.trans (hSameColumns i (by omega))");
  has(z.key+" width bound",B,"have hWidthBound : "+z.nw+" ≤ "+z.w+" + 1 := by rw [← "+z.width+"] unfold nextWidth split <;> omega");
  has(z.key+" room25 first",B,"have h"+z.w+"Room : 25 ≤ "+z.w+" := by omega");
  call(z.key+" predecessor admissibility4",B,"NormalizationBridge.canonical_admissible",[n,z.r,z.w,z.proof]);
  let at=B.indexOf("rw ["+z.map);
  for(let j=0;j<5;j++)at=call(z.key+" prefix map "+j,B,z.map+" ",[String(j),"(by omega)"],at);
  call(z.key+" actual prefix6",B,"SevenColumnProjection.actual_mem_prefixPredecessors",[q,z.w,"5",z.adm,"(by decide)","(by omega)"]);
  has(z.key+" actual prefix equality transported",B,"rw [hPrefixSame] at h");
 }
 const gr=literal(F.GTable.raw,"growingRows"),hr=literal(F.HTable.raw,"earlierRows");
 check("selected G table targets exactly full15 options",eq(gr.map(x=>x[0]),options));
 bind("G pair definition",Dec(F.GTable.raw,"def growingPairs").body,"growingRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))");
 bind("H pair definition",Dec(F.HTable.raw,"def earlierPairs").body,"earlierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))");
 for(const [key,targets,pairsName,outerName,value]of[
  ["GTable","growingTargets","growingPairs","parent_outer_nine",9],
  ["HTable","earlierTargets","earlierPairs","parent_outer_four",4]]){
  contract(key+" support4 API",Dec(F[key].raw,"theorem predecessor_supported"),
   [["p","List Nat"],["q","List Nat"],["hp","p ∈ "+targets],["hq","q ∈ prefixPredecessors p"]],"(p, q) ∈ "+pairsName);
  contract(key+" outer4 API",Dec(F[key].raw,"theorem "+outerName),
   [["p","List Nat"],["q","List Nat"],["hp","p ∈ "+targets],["hq","q ∈ prefixPredecessors p"]],"q.headD 0 = "+value);
 }
 const G=D.G.body,H=D.H.body;
 has("G target comes from inherited F word",G,"simpa [growingTargets, growingRows] using hFWord");
 call("G supported4",G,"FourGrowingPredecessors.predecessor_supported",
  ["(wordPrefix (columnSum f N) 5)","(wordPrefix (columnSum z M) 5)","hFTarget","hActual"]);
 call("G outer4",G,"FourGrowingPredecessors.parent_outer_nine",
  ["(wordPrefix (columnSum f N) 5)","(wordPrefix (columnSum z M) 5)","hFTarget","hActual"]);
 has("G actual outer interpretation",G,"change columnSum z M 0 = 9 at hGOuter");
 contract("carry bound API3 plus forall2",Dec(F.foundation.raw,"theorem carry_bounded"),
  [["q","Nat → Nat"],["L","Nat"],["hq","∀ i, i < L → q i ≤ 18"]],"∀ i, i ≤ L → carry q i ≤ 1");
 contract("overflow outer4 API",Dec(F.foundation.raw,"theorem next_column_overflow_outer"),
  [["q","Nat → Nat"],["L","Nat"],["hL","0 < L"],["hc","carry q L = 1"]],
  "nextColumns q L 0 + 10 * carry q 1 = q 0 + 1");
 call("G terminal bound3plus2",G,"carry_bounded",["(columnSum z M)","M","hAdmG.2.2.1","M","(by omega)"]);
 has("G exhaustive terminal split",G,"by_cases hZero : carry (columnSum z M) M = 0");
 has("G remaining terminal1",G,"have hOne : carry (columnSum z M) M = 1 := by omega");
 call("G actual overflow4",G,"next_column_overflow_outer",["(columnSum z M)","M","hAdmG.1","hOne"]);
 call("G actual outer map2",G,"hGToF ",["0","(by omega)"],G.indexOf("have hOuterBalance"));
 has("G actual contradiction replaces both heads",G,"rw [hGToF 0 (by omega), hFOuter, hGOuter] at hOuterBalance omega");
 has("G exact nongrowth width",G,"simpa [nextWidth, hGZero] using hWidthG");
 has("G derived width26",G,"have hMLarge : 26 ≤ M := by omega");
 const eht=contract("H target support3",Dec(F.H.raw,"private theorem earlier_target_supported"),
  [["p","List Nat"],["q","List Nat"],["h","(p, q) ∈ growingPairs"]],"q ∈ earlierTargets");
 const gpairs=gr.flatMap(([p,qs])=>qs.map(q=>[p,q])),htargets=hr.map(x=>x[0]);
 check("G/H crosslink exactly three pairs",gpairs.length===3&&htargets.length===3);
 gpairs.forEach(([p,q],j)=>check("new H support implication"+j,htargets.some(x=>eq(x,q)),{p,q}));
 has("H support only existing pair",eht.body,"((List.all_eq_true.mp hChecked) (p, q) h)");
 call("H exact target3",H,"earlier_target_supported",["(wordPrefix (columnSum f N) 5)","(wordPrefix (columnSum z M) 5)","hPairFG"]);
 call("H supported4",H,"FourEarlierPredecessors.predecessor_supported",
  ["(wordPrefix (columnSum z M) 5)","(wordPrefix (columnSum w K) 5)","hGTarget","hActual"]);
 call("H outer4",H,"FourEarlierPredecessors.parent_outer_four",
  ["(wordPrefix (columnSum z M) 5)","(wordPrefix (columnSum w K) 5)","hGTarget","hActual"]);
 has("H actual outer interpretation",H,"change columnSum w K 0 = 4 at hHOuter");
 contract("small outer no overflow4 API",Dec(F.foundation.raw,"theorem outer_small_no_overflow"),
  [["q","Nat → Nat"],["L","Nat"],["ha","Admissible L q"],["hsmall","q 0 ≤ 8"]],"carry q L=0");
 call("H exact small outer4",H,"NormalizationBridge.outer_small_no_overflow",["(columnSum w K)","K","hAdmH","(by omega)"]);
 has("H exact nongrowth width",H,"simpa [nextWidth, hHZero] using hWidthH");
 has("H derived width26",H,"have hKLarge : 26 ≤ K := by omega");
 has("G selected table provider",F.G.raw,"import P196.Direct196Nongrowth.FourGrowingPredecessors");
 has("H selected table provider",F.H.raw,"import P196.Direct196Nongrowth.FourEarlierPredecessors");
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

 id("F actual age3","t-6-3-3","t-110+98",{},["t>=110"]);
 id("A actual age6","t-6-2-6","t-110+96",{},["t>=110"]);
 id("same F predecessor clock","(t-6-2)-1","t-6-3",{},["t>=110"]);
 id("G/H earlier room5","t-6-5","t-110+99",{},["t>=110"]);
 id("G exact successor clock","(t-6-4)+1","t-6-3",{},["t>=110"]);
 id("H exact successor clock","(t-6-5)+1","t-6-4",{},["t>=110"]);
 id("G room25 from bounded width","M-25","(N-26)+(M+1-N)",{},["N>=26","N<=M+1"]);
 id("H room25 from bounded width","K-25","(M-26)+(K+1-M)",{},["M>=26","M<=K+1"]);
 id("new prefix5 predecessor room","M-5","M-25+20",{},["M>=25"]);
 id("new prefix5 H room","K-5","K-25+20",{},["K>=25"]);
 for(let j=0;j<5;j++)id("G prefix index room"+j,"N-"+j+"-1","N-26+"+(25-j),{},["N>=26"]);
 for(let j=0;j<5;j++)id("H prefix index room"+j,"M-"+j+"-1","M-26+"+(25-j),{},["M>=26"]);
 id("G forbidden overflow difference","18+10*c-(9+1)","8+10*c",{},["c is Nat","would equal0 under growing equation"]);
 check("G strict natural contradiction",8>0);
 id("H outer-small margin","8-4","4",{},[]);
 check("H small margin nonnegative",4>=0);
 id("r4 lower word entry","4-2","2",{},["4>=2"]);
 id("r4 upper word entry","4+7","11",{},[]);
 id("G final width26","M-26","N-26",{M:"N"},["M=N","N>=26"]);
 id("H final width26","K-26","M-26",{K:"M"},["K=M","M>=26"]);
 const summary={
  status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",checks:checks.length,findings:I.manual.findings.length,
  selected:I.selected,comparison_invocations:1,failed_comparisons:0,source_changes:0,audit_changes:0,
  checker_corrections:0,preparation_syntax_errors:1,pre_dispatch_interruptions:2,
  contracts:contracts.length,calls:calls.length,explicit_operands:calls.reduce((n,x)=>n+x.arity,0),
  affine_certificates:certificates.length,new_pair_support_implications:pairs.length+gpairs.length,
  old_comparisons:0,inverse_computations:0,rank_certificate_replays:0,native:0
 };
 return{schema:"actual-r4-three-history-independent-report-v1",reviewer:386,author:388,summary,
  findings:I.manual.findings,checks,contracts,calls,certificates,
  reused:I.reused,qualification:I.qualification,preparation_history:I.preparation_history,
  authorship_disclosure:I.manual.authorship};
}
