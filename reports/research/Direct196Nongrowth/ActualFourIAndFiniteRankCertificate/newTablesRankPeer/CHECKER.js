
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
 const checks=[],contracts=[],calls=[],certificates=[],rowLedger=[],nodeLedger=[],labels=new Set();
 function check(label,ok,evidence=null){if(labels.has(label))throw Error("Duplicate label "+label);labels.add(label);
  if(!ok){const e=Error("Independent five-table/rank check failed: "+label);e.partial={checks,contracts,calls,certificates,rowLedger,nodeLedger};throw e;}
  checks.push({label,pass:true,...(evidence===null?{}:{evidence})});}
 function norm(x){return compact(outer(x)).replaceAll("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.","EarlierFiveAncestryCuts.");}
 function bind(label,a,b){check(label,norm(a)===norm(b),{actual:a,expected:b});}
 function has(label,s,t){check(label,compact(s).includes(compact(t)),{required:t});}
 function contract(label,d,ps,res){check(label+" arity",d.names.length===ps.length);check(label+" order",JSON.stringify(d.names)===JSON.stringify(ps.map(x=>x[0])));
  const es=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));ps.forEach(([n,t],i)=>bind(label+" type "+n,es[i]?.[1]||"",t));
  if(res!==undefined)bind(label+" result",d.result,res);contracts.push({label,parameters:es,result:d.result});return d;}
 function call(label,body,needle,expected,start=0){const r=args(body,needle,expected.length,start);check(label+" present",body.indexOf(needle,start)>=0);
  expected.forEach((x,i)=>bind(label+" argument"+(i+1),r.out[i],x));calls.push({label,needle,arguments:r.out,arity:expected.length});return r.after;}
 function literal(raw,name){const s=Dec(raw,"def "+name).body.trim();if(!/^[\s0-9,\[\]\(\)]+$/.test(s))throw Error("Nonliteral data "+name);return JSON.parse(s.replaceAll("(","[").replaceAll(")","]"));}
 function rawDecl(raw,marker){const s=trimComments(raw),start=s.indexOf(marker);if(start<0)throw Error(marker);
  const tail=s.slice(start+marker.length),n=tail.search(/\n(?:private theorem |theorem |def |abbrev |instance |#print axioms |end )/),t=n<0?tail:tail.slice(0,n),c=topAt(t,":"),a=topAt(t,":=");
  if(c<0||a<c)throw Error("Raw declaration "+marker);return{domain:t.slice(0,c).trim(),result:t.slice(c+1,a).trim(),body:t.slice(a+2).trim()};}
 function span(raw,a,b){const s=trimComments(raw),i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<i)throw Error("Span "+a);return s.slice(i,j).trim();}
 function tree(raw){const s=Dec(raw,"def rankTree").body,tokens=s.match(/RankTree\.(?:node|empty)|\d+|[\[\](),]/g)||[];let at=0;
  if(s.replace(/RankTree\.(?:node|empty)|\d+|[\[\](),]|\s/g,"")!=="")throw Error("Tree literal residue");
  function nat(){const t=tokens[at++];if(!/^\d+$/.test(t||""))throw Error("Tree numeral");return Number(t);}
  function word(){if(tokens[at++]!=="[")throw Error("Tree word start");const w=[];while(tokens[at]!=="]"){w.push(nat());if(tokens[at]===",")at++;else if(tokens[at]!=="]")throw Error("Tree word separator");}at++;return w;}
  function read(){const t=tokens[at++];if(t==="("){const a=read();if(tokens[at++]!==")")throw Error("Tree parenthesis");return a;}
   if(t==="RankTree.empty")return null;if(t!=="RankTree.node")throw Error("Tree constructor");
   const pivot=nat(),w=word(),rank=nat(),left=read(),right=read();return{pivot,w,rank,left,right};}
  const r=read();if(at!==tokens.length)throw Error("Tree trailing tokens");return r;}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),F=I.files;
 for(const[key,v]of Object.entries(F)){const b=utf8(v.raw);check(key+" custody Git",gitBlob(b)===v.pin.git_blob);check(key+" custody SHA",sha256(b)===v.pin.sha256);check(key+" custody bytes",b.length===v.pin.bytes);}
 for(const[key,v]of Object.entries(I.evidence)){const b=utf8(v.raw);check(key+" evidence Git",gitBlob(b)===v.pin.git_blob);check(key+" evidence SHA",sha256(b)===v.pin.sha256);check(key+" evidence bytes",b.length===v.pin.bytes);}
 check("exact active scope",I.claim==="p196-root370-five-new-inverse-tables-and-two-rank-sources-peer/f1"&&I.event===14421);
 check("five selected configurations",I.tables.length===5&&I.configuration.length===5);
 const template=F.provider_tableTemplate.raw,templateSupport=Dec(template,"theorem predecessor_supported").body,templateOuter=Dec(template,"theorem parent_outer_nine").body;
 check("exact reused185 source",F.provider_tableTemplate.pin.git_blob==="7a599424e282777054f031dbfa04122addb4baf3");
 const evidence185=JSON.parse(I.evidence.tableBinding.raw);
 check("exact185 binding contains donor",JSON.stringify(evidence185).includes(F.provider_tableTemplate.pin.git_blob));
 const literalTables=[],tableResults=[];let targets=0,parents=0;
 for(let i=0;i<5;i++){
  const cfg=I.configuration[i],selected=I.tables[i],src=F["table"+i+"_source"].raw,audit=F["table"+i+"_audit"].raw,result=JSON.parse(F["table"+i+"_result"].raw);
  const prefix=cfg.prefix,rowsName=prefix+"Rows",targetsName=prefix+"Targets",pairsName=prefix+"Pairs",label="table"+i;
  for(const role of["source","audit","result"])check(label+" selected "+role,F[label+"_"+role].pin.git_blob===selected[role]);
  has(label+" exact import",src,"import P196.Agent104P620Witness.PrefixInverse");
  has(label+" namespace",src,"namespace Direct196Nongrowth."+selected.name);
  has(label+" explicit parameters",src,"set_option autoImplicit false");
  check(label+" no unsafe/proof placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(trimComments(src)));
  const rows=literal(src,rowsName);literalTables.push(rows);tableResults.push(result);
  contract(label+" data definition",Dec(src,"def "+rowsName),[],"List (List Nat × List (List Nat))");
  check(label+" result original execution",result.executions===1&&result.oldTargetsExecuted===0&&result.nativeInvocations===0);
  check(label+" result source-only status",result.status==="COMPUTED_LEAN_TABLE_PENDING");
  check(label+" row count",rows.length===result.rows.length&&rows.length===result.counts.targets);
  rows.forEach(([p,qs],j)=>{
   const r=result.rows[j];check(label+" row"+j+" exact stored target",eq(p,r.target),{target:p});
   check(label+" row"+j+" exact complete children",eq(qs,r.predecessors),{target:p,children:qs});
   check(label+" row"+j+" retained phases",eq(r.predecessors,r.nonOverflow.concat(r.overflow)));
   check(label+" row"+j+" fixed r4 metadata",r.r===4);
   check(label+" row"+j+" target width/bounds",p.length===5&&p.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
   qs.forEach((q,a)=>{check(label+" row"+j+" child"+a+" width/bounds",q.length===5&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
    check(label+" row"+j+" child"+a+" outer conclusion",cfg.allowed.includes(q[0]));});
   rowLedger.push({table:i,index:j,target:p,predecessors:qs,nonoverflow:r.nonOverflow.length,overflow:r.overflow.length});
  });
  const pc=rows.reduce((n,x)=>n+x[1].length,0),nc=result.rows.reduce((n,x)=>n+x.nonOverflow.length,0),oc=result.rows.reduce((n,x)=>n+x.overflow.length,0);
  check(label+" parent entry count",pc===result.counts.parentEntries);
  check(label+" exact phase counts",nc===result.counts.nonOverflowEntries&&oc===result.counts.overflowEntries&&pc===nc+oc);
  targets+=rows.length;parents+=pc;
  bind(label+" targets definition",Dec(src,"def "+targetsName).body,rowsName+".map Prod.fst");
  bind(label+" pairs definition",Dec(src,"def "+pairsName).body,rowsName+".flatMap (fun row => row.2.map (fun q => (row.1, q)))");
  const checked=contract(label+" checked_rows full0",Dec(src,"theorem checked_rows"),[],rowsName+".all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
  bind(label+" checked_rows proof pending kernel",checked.body,"by decide");
  const domain=[["p","List Nat"],["q","List Nat"],["hp","p ∈ "+targetsName],["hq","q ∈ prefixPredecessors p"]];
  const support=contract(label+" support full4",Dec(src,"theorem predecessor_supported"),domain,"(p, q) ∈ "+pairsName);
  bind(label+" reused support proof exact",support.body,templateSupport.replaceAll("growingRows",rowsName));
  const outResult=cfg.membership?"q.headD 0 ∈ [2, 3, 4, 16, 18]":cfg.allowed.map(v=>"q.headD 0 = "+v).join(" ∨ ");
  const outer=contract(label+" outer full4",Dec(src,"theorem "+cfg.outer),domain,outResult);
  bind(label+" reused outer proof exact",outer.body,templateOuter);
  const privateResult=pairsName+".all (fun pq => decide ("+outResult.replaceAll("q.headD","pq.2.headD")+")) = true";
  const checkedOuter=contract(label+" outer certificate full0",Dec(src,"private theorem checked_parent_outer"),[],privateResult);
  bind(label+" new outer proof",checkedOuter.body,"by decide");
  call(label+" outer support call",outer.body,"predecessor_supported",["p","q","hp","hq"]);
  check(label+" exactly3 public declarations",[...trimComments(src).matchAll(/^theorem\s/gm)].length===3);
  const examples=auditExamples(audit);check(label+" three full audits",examples.length===3);
  for(const[j,d]of[checked,support,outer].entries()){
   contract(label+" audit"+j,examples[j],j===0?[]:domain,d.result);
   const name=j===0?"checked_rows":j===1?"predecessor_supported":cfg.outer;
   if(j===0)bind(label+" audit0 body",examples[j].body,name);else call(label+" audit"+j+" operands",examples[j].body,name,["p","q","hp","hq"]);
   has(label+" axioms query"+j,audit,"#print axioms Direct196Nongrowth."+selected.name+"."+name);
  }
  has(label+" audit import",audit,"import P196.Direct196Nongrowth."+selected.name);
 }
 check("all149 target rows",targets===149);check("all221 predecessor entries",parents===221);
 const inverse=contract("imported inverse contract",Dec(F.provider_inverse.raw,"def prefixPredecessors"),[["p","List Nat"]],"List (List Nat)");
 bind("imported inverse complete phase union",inverse.body,"(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
 check("inverse API exact provider",F.provider_inverse.pin.git_blob==="c9ba79545ec486297946c418014190f1e6f3a1f0");
 const cert=F.provider_certificate.raw,earlier=F.provider_earlier.raw;
 check("rank APIs exact providers",F.provider_certificate.pin.git_blob==="ad2f0d745b82ac796e7008894254f753ee396817"&&F.provider_earlier.pin.git_blob==="85a538837b8a211fca4c8a3357781cf8473a3860");
 const checkedRowsAPI=contract("CheckedRows contract",Dec(cert,"def CheckedRows"),[["tree","RankTree"],["pred","Word → List Word"]],"Prop");
 bind("CheckedRows definition",checkedRowsAPI.body,"tree.All (fun p r => checkRow tree pred p r = true)");
 const rowAPI=contract("checkRow contract",Dec(cert,"def checkRow"),[["tree","RankTree"],["pred","Word → List Word"],["p","Word"],["r","Nat"]],"Bool");
 bind("checkRow complete relation",rowAPI.body,"(pred p).all (checkBelow tree r)");
 bind("rank-tree All structure",span(cert,"def RankTree.All","instance RankTree.decAll"),"def RankTree.All (P : Word → Nat → Prop) : RankTree → Prop | .empty => True | .node _ p r left right => left.All P ∧ P p r ∧ right.All P");
 bind("rank-tree key definition",Dec(cert,"def wordCode").body,"w.foldl (fun a d => 19 * a + d) 1");
 bind("rank-tree lookup definition",Dec(cert,"def lookup ").body,"lookupKey tree (wordCode w) w");
 has("rank lookup tests full word",cert,"else if w = p then some r else none");
 const closed=rawDecl(cert,"theorem checkedRows_closed");
 bind("checkedRows_closed implicit and explicit domain",closed.domain,
 "{tree : RankTree} {pred : Word → List Word} (checked : CheckedRows tree pred) {p q : Word} {r : Nat} (hp : lookup tree p = some r) (hq : q ∈ pred p)");
 bind("checkedRows_closed result",closed.result,"∃ s, lookup tree q = some s ∧ s < r");
 const num=contract("numeric rank leading6",Dec(earlier,"theorem numeric_time_le_rank"),
 [["tree","RankTree"],["hrows","CheckedRows tree SevenColumn.prefixPredecessors"],["hwidths","tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)"],["n","Nat"],["hn","0 < n"],["t","Nat"]],
 "∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r");
 bind("short width predicate exact",Dec(earlier,"def shortWidthConflict").body,
 "decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))");
 const shortConflict=w=>(w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]);
 const wordCode=w=>w.reduce((a,d)=>19*a+d,1);
 function nodes(t){return t?[...nodes(t.left),t,...nodes(t.right)]:[];}
 function lookupNew(t,w){if(!t)return null;const key=wordCode(w);if(key<t.pivot)return lookupNew(t.left,w);if(t.pivot<key)return lookupNew(t.right,w);return eq(t.w,w)?t.rank:null;}
 const S=F.sixSource.raw,R=F.rankSource.raw;
 for(const[key,src]of[["SixEmpty",S],["SecondRank",R]]){check(key+" no unsafe/proof placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(trimComments(src)));has(key+" explicit parameters",src,"set_option autoImplicit false");}
 has("SixEmpty direct numeric provider import",S,"import P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
 const emptyRoots=literal(S,"emptyRoots"),expectedEmpty=[[13,7,17,2,18],[13,16,17,11,18],[6,13,18,0,9],[6,13,18,0,14],[6,13,18,5,9],[15,16,6,18,9]];
 check("six exact empty roots",eq(emptyRoots,expectedEmpty));
 const ex=contract("empty exact_row full5",Dec(S,"private theorem exact_row"),
 [["rows","List (Word × List Word)"],["p","Word"],["qs","List Word"],
 ["checked","rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true"],
 ["member","(p, qs) ∈ rows"]],"SevenColumn.prefixPredecessors p = qs");
 bind("exact_row proof complete table projection",ex.body,"by exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) member)");
 const rootTable=[1,1,2,2,2,3];
 for(let i=0;i<6;i++){
  const word=JSON.stringify(expectedEmpty[i]),ti=rootTable[i],cfg=I.configuration[ti],mod="_root_.Direct196Nongrowth."+I.tables[ti].name;
  const d=contract("empty_"+i+" full0",Dec(S,"private theorem empty_"+i),[],"SevenColumn.prefixPredecessors "+word+" = []");
  check("empty_"+i+" exact saved complete row",literalTables[ti].some(([p,qs])=>eq(p,expectedEmpty[i])&&qs.length===0));
  call("empty_"+i+" projection5",d.body,"exact_row",["_","_","_",mod+".checked_rows","(show ("+word+", []) ∈ "+mod+"."+cfg.prefix+"Rows by decide)"]);
  has("SixEmpty exact table import"+i,S,"import P196.Direct196Nongrowth."+I.tables[ti].name);
 }
 const ST=tree(S),RT=tree(R),sn=nodes(ST),rn=nodes(RT);
 check("SixEmpty fresh six nodes",sn.length===6);check("SecondRank fresh five nodes",rn.length===5);
 for(const[name,ts,roots,rank]of[["six",ST,emptyRoots,0],["second",RT,[[13,7,17,2,9],[13,7,17,11,18]],1]]){
  const ns=nodes(ts);
  for(const[n,i]of ns.map((x,i)=>[x,i])){
   check(name+" node"+i+" pivot",n.pivot===wordCode(n.w),{word:n.w,pivot:n.pivot,rank:n.rank});
   check(name+" node"+i+" width5",n.w.length===5);
   check(name+" node"+i+" short-width conflict",shortConflict(n.w));
   check(name+" node"+i+" lookup",lookupNew(ts,n.w)===n.rank);
   nodeLedger.push({certificate:name,word:n.w,pivot:n.pivot,rank:n.rank});
  }
  roots.forEach((w,i)=>check(name+" initial"+i,lookupNew(ts,w)===rank));
 }
 check("SixEmpty covers only exact six roots",sn.every(n=>n.rank===0&&emptyRoots.some(w=>eq(w,n.w))));
 const sc=contract("SixEmpty checked_rows",Dec(S,"theorem checked_rows"),[],"CheckedRows rankTree SevenColumn.prefixPredecessors");
 bind("SixEmpty row proof reuses six projections",sc.body,"by simp [CheckedRows, rankTree, RankTree.All, checkRow, empty_0, empty_1, empty_2, empty_3, empty_4, empty_5]");
 has("SecondRank exact prior import",R,"import P196.Direct196Nongrowth.FourEarlierEmptyRankCuts");
 const oe=contract("SecondRank old_empty full2",Dec(R,"private theorem old_empty"),
 [["p","Word"],["hp","p ∈ FourEarlierEmptyRankCuts.emptyRoots"]],"SevenColumn.prefixPredecessors p = []");
 has("old_empty exact initial lookup",oe.body,"have hr : lookup FourEarlierEmptyRankCuts.rankTree p = some 0 := of_decide_eq_true ((List.all_eq_true.mp FourEarlierEmptyRankCuts.checked_initials) p hp)");
 has("old_empty nil case",oe.body,"cases hpred : SevenColumn.prefixPredecessors p with | nil => rfl");
 has("old_empty cons member",oe.body,"have hq : q ∈ SevenColumn.prefixPredecessors p := by simp [hpred]");
 call("old_empty imported closure3",oe.body,"checkedRows_closed",["FourEarlierEmptyRankCuts.checked_rows","hr","hq"]);
 has("old_empty impossible nonnegative descent",oe.body,"obtain ⟨s, _hs, hlt⟩");has("old_empty contradiction",oe.body,"omega");
 certificates.push({kind:"Nat impossibility",premise:"s < 0",natural_variables:["s"],conclusion:"False"});
 const first=[13,7,17,2,9],second=[13,7,17,11,18],children=[[[6,13,18,0,9],[6,13,18,0,14]],[[6,13,18,5,9]]];
 for(const [j,name]of ["first_exact","second_exact"].entries()){
  const p=j===0?first:second,ps=JSON.stringify(p),cs=JSON.stringify(children[j]),d=contract("SecondRank "+name+" full0",Dec(R,"private theorem "+name),[],"SevenColumn.prefixPredecessors "+ps+" = "+cs);
  check(name+" exact saved complete row",literalTables[1].some(([q,qs])=>eq(q,p)&&eq(qs,children[j])));
  has(name+" projection of unchanged table",d.body,"((List.all_eq_true.mp _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows) ("+ps+", "+cs+") (by decide))");
 }
 const cutRoots=literal(R,"cutRoots");check("SecondRank exact two roots",eq(cutRoots,[first,second]));
 const rowWords=[[6,13,18,0,9],[6,13,18,0,14],[6,13,18,5,9],first,second];
 for(let i=0;i<5;i++){
  const w=rowWords[i],ws=JSON.stringify(w),rank=i<3?0:1,d=contract("SecondRank row_"+i+" full0",Dec(R,"private theorem row_"+i),[],"checkRow rankTree SevenColumn.prefixPredecessors "+ws+" "+rank+" = true");
  check("SecondRank row_"+i+" exact new node",rn.some(n=>eq(n.w,w)&&n.rank===rank));
  if(i<3){call("SecondRank row_"+i+" reuse empty2",d.body,"old_empty",[ws,"(by decide)"]);has("SecondRank row_"+i+" empty reduction",d.body,"simp only [checkRow, h, List.all_nil]");check("SecondRank row_"+i+" empty membership",emptyRoots.some(p=>eq(p,w)));}
  else{bind("SecondRank row_"+i+" selected tactic",d.body,"by simp only [checkRow, "+(i===3?"first_exact":"second_exact")+"] <;> decide");
   children[i-3].forEach((q,j)=>check("SecondRank row_"+i+" lower child"+j,lookupNew(RT,q)===0&&0<rank));}
 }
 function formula(t){return t?"("+formula(t.left)+" ∧ checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(t.w)+" "+t.rank+" = true ∧ "+formula(t.right)+")":"True";}
 function term(t){if(!t)return"True.intro";const i=rowWords.findIndex(w=>eq(w,t.w));if(i<0)throw Error("Missing row witness");return"⟨"+term(t.left)+", row_"+i+", "+term(t.right)+"⟩";}
 const rc=contract("SecondRank checked_rows",Dec(R,"theorem checked_rows"),[],"CheckedRows rankTree SevenColumn.prefixPredecessors");
 bind("SecondRank complete tree proof",rc.body,"by change "+formula(RT)+" exact "+term(RT));
 const globalDomain=(bound)=>[["n","Nat"],["t","Nat"],["hn","0 < n"],["ht",bound+" ≤ t"],["d","Nat → Nat"],["L","Nat"],["hd","Canonical (orbit n t) d L"],["hL","5 ≤ L"]];
 for(const [key,src,audit,roots,rank,age,namespace,name]of[
 ["SixEmpty",S,F.sixAudit.raw,"emptyRoots",0,1,"FourEarlierEmptyRankCuts","numeric_after_one_no_empty_parent"],
 ["SecondRank",R,F.rankAudit.raw,"cutRoots",1,2,"FourEarlierSecondRankCuts","numeric_after_two_no_rank_one_parent"]]){
  const width=contract(key+" checked_widths",Dec(src,"theorem checked_widths"),[],"rankTree.All (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true)");
  bind(key+" widths proof",width.body,"by decide");
  const initial=contract(key+" checked_initials",Dec(src,"theorem checked_initials"),[],roots+".all (fun w => decide (lookup rankTree w = some "+rank+")) = true");
  bind(key+" initials proof",initial.body,"by decide");
  const n=contract(key+" numeric full8",Dec(src,"theorem "+name),globalDomain(age),"¬ (wordPrefix (columnSum d L) 5 ∈ "+roots+")");
  has(key+" lookup from exact initial member",n.body,"of_decide_eq_true ((List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hroot)");
  call(key+" generic rank all12",n.body,"EarlierFiveAncestryCuts.numeric_time_le_rank",["rankTree","checked_rows","checked_widths","n","hn","t","d","L",String(rank),"hd","hL","hr"]);
  has(key+" final age contradiction",n.body,"omega");
  check(key+" strict age exceeds rank",age>rank);certificates.push({kind:"Nat order impossibility",premises:[age+" ≤ t","t ≤ "+rank],gap:age-rank,conclusion:"False"});
  const pubs=[key==="SixEmpty"?sc:rc,width,initial,n],names=["checked_rows","checked_widths","checked_initials",name],examples=auditExamples(audit);
  check(key+" four full audits",examples.length===4);
  for(let j=0;j<4;j++){
   contract(key+" audit"+j,examples[j],j<3?[]:globalDomain(age),pubs[j].result);
   if(j<3)bind(key+" audit"+j+" body",examples[j].body,names[j]);else call(key+" audit numeric8",examples[j].body,name,["n","t","hn","ht","d","L","hd","hL"]);
   has(key+" exact axioms query"+j,audit,"#print axioms P196.Direct196Nongrowth."+namespace+"."+names[j]);
  }
  has(key+" exact audit import",audit,"import P196.Direct196Nongrowth."+namespace);
  check(key+" exactly four public theorems",[...trimComments(src).matchAll(/^theorem\s/gm)].length===4);
 }
 const delta=I.rank_delta;
 check("selected rank revision pin",delta.selected.git_blob===F.rankSource.pin.git_blob);
 check("original rank revision pin",delta.original.git_blob===F.oldRankSource.pin.git_blob&&delta.original.git_blob==="007f96ce95f5d41f6a998056d7e0ca4833be40f2");
 let back=F.rankSource.raw,forward=F.oldRankSource.raw;
 check("exact two tactic edits",delta.replacements.length===2);
 for(const [i,d]of delta.replacements.entries()){
  check("rank inverse unique span"+i,back.split(d.after).length===2);
  check("rank forward unique span"+i,forward.split(d.before).length===2);
  back=back.replace(d.after,d.before);forward=forward.replace(d.before,d.after);
 }
 check("whole original rank inverse",back===F.oldRankSource.raw);check("whole selected rank forward",forward===F.rankSource.raw);
 check("revision no native failure assertion",delta.native_failure_claim===false&&delta.math_changes===0&&delta.public_type_changes===0&&delta.audit_changes===0);
 const summary={status:"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",checks:checks.length,findings:I.manual.findings.length,table_target_rows:targets,parent_entries:parents,
  selected_comparisons:1,total_comparison_invocations:2,failed_comparisons:1,source_changes:0,audit_changes:0,checker_corrections:1,
  contracts:contracts.length,calls:calls.length,explicit_operands:calls.reduce((n,x)=>n+x.arity,0),
  fresh_rank_nodes:nodeLedger.length,order_certificates:certificates.length,
  inverse_recomputations:0,old_rank_replays:0,old_comparisons:0,native:0,pre_dispatch_interruptions:I.preparation_history.length};
 return{schema:"five-new-inverse-tables-two-rank-independent-report-v1",reviewer:386,author:370,claim:I.claim,event:I.event,summary,findings:I.manual.findings,
  selected_tables:I.tables,selected_rank_sources:{six:F.sixSource.pin,sixAudit:F.sixAudit.pin,second:F.rankSource.pin,secondAudit:F.rankAudit.pin},
  checks,contracts,calls,certificates,rowLedger,nodeLedger,rank_revision:delta,reused:I.reused,qualification:I.qualification,
  preparation_history:I.preparation_history,authorship_disclosure:I.manual.authorship};
}
