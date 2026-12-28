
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
  if(labels.has(label))throw Error("Duplicate independent check "+label);
  labels.add(label);
  if(!ok){const e=Error("Independent review check failed: "+label);e.partial={checks,calls,contracts,certificates};throw e;}
  checks.push({label,pass:true,...(evidence===null?{}:{evidence})});
 }
 function bind(label,a,b){check(label,compact(a)===compact(b),{actual:a,expected:b});}
 function norm(s){
  s=outer(s).replace(/\bLychrel196\./g,"");
  if(s.startsWith("¬"))s="¬"+outer(s.slice(1));
  return compact(s);
 }
 function result(label,a,b){check(label,norm(a)===norm(b),{actual:a,expected:b});}
 function contract(label,d,expected,res){
  check(label+" arity",d.names.length===expected.length);
  check(label+" ordered names",JSON.stringify(d.names)===JSON.stringify(expected.map(x=>x[0])));
  const expanded=d.groups.flatMap(g=>g.names.map(n=>[n,g.type]));
  expected.forEach(([n,t],i)=>bind(label+" type "+n,expanded[i]?.[1]||"",t));
  result(label+" result",d.result,res);
  contracts.push({label,arity:d.names.length,parameters:expanded,result:d.result});
  return d;
 }
 function call(label,body,needle,expected,start=0){
  const q=args(body,needle,expected.length,start);
  check(label+" present",body.indexOf(needle,start)>=0);
  expected.forEach((a,i)=>bind(label+" operand "+(i+1),q.out[i],a));
  calls.push({label,needle,arity:expected.length,arguments:q.out});
  return q.after;
 }
 function has(label,s,t){check(label,compact(s).includes(compact(t)),{required:t});}
 function listDef(raw,name){
  const d=Dec(raw,"def "+name);return JSON.parse(d.body);
 }
 const F=I.files;
 for(const[k,v]of Object.entries(F)){
  const b=utf8(v.raw);
  check("custody "+k+" Git",gitBlob(b)===v.pin.git_blob);
  check("custody "+k+" SHA256",sha256(b)===v.pin.sha256);
  check("custody "+k+" bytes",b.length===v.pin.bytes);
 }
 for(const[k,v]of Object.entries(I.evidence)){
  const b=utf8(v.raw);
  check("evidence "+k+" Git",gitBlob(b)===v.pin.git_blob);
  check("evidence "+k+" SHA256",sha256(b)===v.pin.sha256);
  check("evidence "+k+" bytes",b.length===v.pin.bytes);
 }
 for(const[k,h]of Object.entries(I.selected))
  check("selected "+k,F[k].pin.git_blob===h);

 const TC=JSON.parse(I.evidence.twoComplete.raw),AC=JSON.parse(I.evidence.aggregateComplete.raw);
 for(const [k,manifest]of[["middle",TC],["middleAudit",TC],["two",TC],["twoAudit",TC],["aggregate",AC],["aggregateAudit",AC]]){
  check("author complete target "+k,manifest.files.some(x=>(x.git_blob||x.pin?.git_blob)===F[k].pin.git_blob));
 }
 const X=JSON.parse(I.evidence.delta.raw);
 for(const[name,base,selected,byteCount]of[
  ["source","beforeExport","middle",403],["audit","beforeAudit","middleAudit",402]]){
  const d=X[name],b=F[base].raw,a=F[selected].raw;
  check("export "+name+" base",d.base.git_blob===F[base].pin.git_blob);
  check("export "+name+" inserted bytes",utf8(d.inserted).length===byteCount);
  check("export "+name+" forward",b.slice(0,d.insertion_utf16)+d.inserted+b.slice(d.insertion_utf16)===a);
  check("export "+name+" inverse",a.slice(0,d.insertion_utf16)+a.slice(d.insertion_utf16+d.inserted.length)===b);
  check("export "+name+" target length",a.length===d.targetLength);
 }
 check("export before final namespace",X.source.insertion_utf16===F.beforeExport.raw.lastIndexOf("end P196.Direct196Nongrowth.ElevenGrandparentGrowth"));
 check("export audit append",X.audit.insertion_utf16===F.beforeAudit.raw.length);
 const R=JSON.parse(I.evidence.rootRepairReview.raw);
 check("reused repair reviewer",R.reviewer===370&&R.author===386);
 check("reused repair source pins",R.sourceOld===F.failedHistorical.pin.git_blob&&R.sourceSelected===F.beforeExport.pin.git_blob);
 check("reused repair exact inverse receipt",R.exactInverse===true);
 check("reused repair no native or certificate replay",R.native===0&&R.oldCertificateEvaluations===0);
 check("reused repair qualification",R.status==="SOURCE_REVIEW_ONLY_UNCOMPILED");
 check("preserved instance literal in base",F.beforeExport.raw.split(R.insertion).length===2);
 check("preserved instance literal in selected",F.middle.raw.split(R.insertion).length===2);
 check("preserved instance262bytes",utf8(R.insertion).length===262);
 for(const[k,text]of [["middleDelta",X.source.inserted],["two",F.two.raw],["aggregate",F.aggregate.raw]]){
  const s=trimComments(text);
  check(k+" no axiom/admission",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s));
  check(k+" no unsafe execution",!/\b(?:unsafe|run_tac|run_elab|set_option\s+warningAsError\s+false)\b/.test(s));
 }
 check("two selected publics",JSON.stringify([...trimComments(F.two.raw).matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===
  JSON.stringify(["first_complete_row","second_complete_row","numeric_after_three_no_new_four_parent"]));
 check("aggregate selected public",JSON.stringify([...trimComments(F.aggregate.raw).matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===
  JSON.stringify(["numeric_after_three_no_four_parent"]));
 has("two import owner",F.two.raw,"import P196.Direct196Nongrowth.ElevenGrandparentGrowth");
 has("aggregate import two",F.aggregate.raw,"import P196.Direct196Nongrowth.BoundaryFourInverseRows");
 has("owner import earlier",F.middle.raw,"import P196.Direct196Nongrowth.EarlierFiveAncestryCuts");
 has("earlier imports grandparent",F.earlier.raw,"import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts");
 has("grandparent imports actualPrefix",F.grandparent.raw,"import P196.Agent104P620Witness.ActualPrefix");
 has("grandparent imports prefix uniqueness",F.grandparent.raw,"import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
 has("actualPrefix imports foundation",F.actualPrefix.raw,"import P196.Foundations.LychrelDigitSums");
 has("actualPrefix imports inverse",F.actualPrefix.raw,"import P196.Agent104P620Witness.PrefixInverse");
 has("owner imports neighbor",F.middle.raw,"import P196.Direct196Nongrowth.NeighborFiveRankCertificate");
 has("neighbor imports certificate",F.neighbor.raw,"import P196.Agent104P620Witness.PrefixCertificate");
 for(const k of ["middle","two","aggregate"])
  has(k+" explicit namespaces",F[k].raw,"open DecimalDigits FoldedDecimal Lychrel196");
 const domain=(age)=>[["n","Nat"],["t","Nat"],["hn","0 < n"],["ht",age+" ≤ t"],["d","Nat → Nat"],["L","Nat"],["hd","Canonical (orbit n t) d L"],["hL","5 ≤ L"]];
 const oldMiddle=contract("old middle contract only",Dec(F.beforeExport.raw,"private theorem numeric_after_two_no_middle"),
  domain(2),"¬ wordPrefix (columnSum d L) 5 ∈ middleRoots");
 const exportD=contract("new public middle full8",Dec(F.middle.raw,"theorem numeric_after_two_no_middle_export"),
  domain(2),"¬ wordPrefix (columnSum d L) 5 ∈ middleRoots");
 bind("middle identical full domain",exportD.domain,oldMiddle.domain);
 result("middle identical full result",exportD.result,oldMiddle.result);
 bind("middle wrapper proof only",exportD.body,"by exact numeric_after_two_no_middle n t hn ht d L hd hL");
 call("middle wrapper full8",exportD.body,"numeric_after_two_no_middle",["n","t","hn","ht","d","L","hd","hL"]);
 const first=contract("first new closed row",Dec(F.two.raw,"theorem first_complete_row"),[],
  "SevenColumn.prefixPredecessors [4,18,0,10,0] = [[2,9,0,5,0]]");
 const second=contract("second new closed row",Dec(F.two.raw,"theorem second_complete_row"),[],
  "SevenColumn.prefixPredecessors [4,18,5,0,5] = [[2,9,2,10,2]]");
 bind("first closed proof unexecuted",first.body,"by decide");
 bind("second closed proof unexecuted",second.body,"by decide");
 const pred=contract("new predecessor helper full4",Dec(F.two.raw,"private theorem predecessor_is_middle"),
  [["p","Word"],["q","Word"],["hp","p ∈ boundaryRoots"],["hq","q ∈ SevenColumn.prefixPredecessors p"]],
  "q ∈ ElevenGrandparentGrowth.middleRoots");
 const width=contract("new current width helper full5",Dec(F.two.raw,"private theorem two_root_width"),
  [["q","Nat → Nat"],["L","Nat"],["ha","Admissible L q"],["hL","5 ≤ L"],["hroot","wordPrefix q 5 ∈ boundaryRoots"]],
  "7 ≤ L");
 const two=contract("new actual predecessor full8",Dec(F.two.raw,"theorem numeric_after_three_no_new_four_parent"),
  domain(3),"¬ (wordPrefix (columnSum d L) 5 ∈ boundaryRoots)");
 const aggregate=contract("five parent aggregate full8",Dec(F.aggregate.raw,"theorem numeric_after_three_no_four_parent"),
  domain(3),"¬ (wordPrefix (columnSum d L) 5 ∈ fourParents)");
 const cut=contract("old owner cut contract only",Dec(F.middle.raw,"theorem numeric_after_three_no_cut_prefix"),
  domain(3),"¬ wordPrefix (columnSum d L) 5 ∈ cutRoots");
 const grand=contract("old grandparent cut contract only",Dec(F.grandparent.raw,"theorem numeric_after_three_no_cut_prefix"),
  domain(3),"¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots)");
 bind("aggregate identical two domain",aggregate.domain,two.domain);
 const roots=listDef(F.two.raw,"boundaryRoots"),middle=listDef(F.middle.raw,"middleRoots");
 check("two root list exact",JSON.stringify(roots)===JSON.stringify([[4,18,0,10,0],[4,18,5,0,5]]));
 check("old middle list retained",JSON.stringify(middle)===JSON.stringify([[2,9,0,5,0],[2,9,2,10,0],[2,9,2,10,2]]));
 const saved=JSON.parse(I.evidence.savedRows.raw);
 check("saved result exactly two rows",saved.rows.length===2&&saved.complete_rows_executed===2);
 check("saved result old-middle exclusion",saved.old_middle_row_replayed===false&&saved.other_root_rows_replayed===false);
 check("saved prefix overapproximation qualification",saved.finite_prefix_overapproximation_only===true&&saved.full_word_or_orbit_existence_claimed===false&&saved.native===0);
 saved.rows.forEach((row,i)=>{
  check("saved row"+i+" root fidelity",JSON.stringify(row.root)===JSON.stringify(roots[i]));
  const expected=i===0?[[2,9,0,5,0]]:[[2,9,2,10,2]];
  check("saved row"+i+" complete list fidelity",JSON.stringify(row.exactList)===JSON.stringify(expected));
  check("saved row"+i+" unique list fidelity",JSON.stringify(row.uniquePredecessors)===JSON.stringify(expected));
  check("saved row"+i+" retained growing list empty",Array.isArray(row.growing)&&row.growing.length===0);
  check("new finite middle membership"+i,middle.some(x=>JSON.stringify(x)===JSON.stringify(expected[0])));
 });
 has("predecessor two-way split",pred.body,"rcases hcases with rfl | rfl");
 has("predecessor first exact row",pred.body,"rw [first_complete_row] at hq");
 has("predecessor second exact row",pred.body,"rw [second_complete_row] at hq");
 let at=0;
 for(let i=0;i<2;i++)at=call("singleton predecessor equality"+i,pred.body,"List.mem_singleton.mp",["hq"],at);
 check("predecessor membership only",!pred.body.includes("rankTree")&&!pred.body.includes("numeric_after"));
 const adm=Dec(F.foundation.raw,"def Admissible");
 bind("finite admissibility type",adm.domain,"(L : Nat) (q : Nat → Nat)");
 const adfields=spine(prop(adm.body));
 check("admissibility five fields",adfields.length===5);
 bind("admissibility symmetry projection",adfields[3].raw,"∀ i, i < L → q i = q (L - 1 - i)");
 has("width bounds are correlated",width.body,"have hbounds : q 1 = 18 ∧ q 3 ≤ 10 ∧ q 4 ≤ 5");
 const coords=[[1,18],[3,10],[4,0],[1,18],[3,0],[4,5]];
 at=0;
 coords.forEach(([i,v],k)=>{
  const branch=k<3?"hfirst":"hsecond";
  at=call("prefix coordinate"+k,width.body,"congrArg",["(fun xs : List Nat => xs.getD "+i+" 0)",branch],at);
  check("literal prefix coordinate"+k,roots[k<3?0:1][i]===v);
 });
 call("width symmetry at1",width.body,"ha.2.2.2.1",["1","(by omega)"]);
 has("width exhaustive5or6",width.body,"have hwidths : L = 5 ∨ L = 6 := by omega");
 has("width5 same reflection",width.body,"have heq : q 1 = q 3 := by simpa only [hfive] using hs");
 has("width6 same reflection",width.body,"have heq : q 1 = q 4 := by simpa only [hsix] using hs");
 check("width5 reflected index",5-1-1===3);
 check("width6 reflected index",6-1-1===4);
 check("width5 contradiction",18>10);
 check("width6 contradiction",18>5);
 const wp=Dec(F.actualPrefix.raw,"def wordPrefix");
 bind("wordPrefix reducible segment",wp.body,"segment q 0 k");
 has("segment zero branch",F.actualPrefix.raw,"| 0 => []");
 has("segment successor branch",F.actualPrefix.raw,"| n + 1 => q start :: segment q (start + 1) n");
 const exists=contract("canonical exists provider",Dec(F.foundation.raw,"theorem canonical_exists"),
  [["n","Nat"],["hn","0 < n"]],"∃ d L, Canonical n d L");
 const positive=contract("orbit positive provider",Dec(F.foundation.raw,"theorem orbit_positive"),
  [["n","Nat"],["hn","0 < n"],["k","Nat"]],"0 < Lychrel196.orbit n k");
 const admD=contract("canonical admissible provider",Dec(F.foundation.raw,"theorem canonical_admissible"),
  [["n","Nat"],["d","Nat → Nat"],["L","Nat"],["hc","Canonical n d L"]],"Admissible L (columnSum d L)");
 const rep=contract("representation next provider",Dec(F.foundation.raw,"theorem representation_next"),
  [["n","Nat"],["d","Nat → Nat"],["q","Nat → Nat"],["L","Nat"],["hcan","Canonical n d L"],["hrep","∀ i, i < L → columnSum d L i = q i"]],
  "∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i");
 const agree=contract("bounded canonical uniqueness provider",Dec(F.prefixObstruction.raw,"theorem canonical_columns_agree"),
  [["n","Nat"],["d","Nat → Nat"],["e","Nat → Nat"],["L","Nat"],["W","Nat"],["hd","Canonical n d L"],["he","Canonical n e W"]],
  "L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 const actual=contract("actual prefix predecessor provider",Dec(F.actualPrefix.raw,"theorem actual_mem_prefixPredecessors"),
  [["q","Nat → Nat"],["L","Nat"],["k","Nat"],["ha","Admissible L q"],["hk0","0 < k"],["hk","k ≤ L"]],
  "wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)");
 call("current admissibility",two.body,"NormalizationBridge.canonical_admissible",["(orbit n t)","d","L","hd"]);
 call("current width7",two.body,"two_root_width",["(columnSum d L)","L","hAdm","hL","hroot"]);
 call("same orbit predecessor exists",two.body,"canonical_exists",["(orbit n (t-1))","(orbit_positive n hn (t-1))"]);
 call("same orbit predecessor positive",two.body,"orbit_positive",["n","hn","(t-1)"]);
 has("clock t-1+1=t",two.body,"have hshift : t-1+1 = t := by omega");
 has("same value step transport",two.body,"have hstep : step (orbit n (t-1)) = orbit n t := by change orbit n (t-1+1) = orbit n t rw [hshift]");
 has("supplied current witness transported only",two.body,"have hdStep : Canonical (step (orbit n (t-1))) d L := by rw [hstep] exact hd");
 has("one predecessor definition",two.body,"let q : Nat → Nat := columnSum e W");
 call("canonical predecessor representation",two.body,"representation_next",["(orbit n (t-1))","e","q","W","he","(fun _ _ => rfl)"]);
 call("same step canonical agreement",two.body,"DecimalPrefixObstruction.canonical_columns_agree",
  ["(step (orbit n (t-1)))","f","d","(nextWidth q W)","L","hf","hdStep"]);
 has("derived width6 both branches",two.body,"have hW6 : 6 ≤ W := by unfold nextWidth at hw split at hw <;> omega");
 bind("nextWidth exact branches",Dec(F.foundation.raw,"def nextWidth").body,"if carry q L = 0 then L else L + 1");
 has("only bounded column bridge",two.body,"have hagree (i : Nat) (hi : i < L) : nextColumns q W i = columnSum d L i :=");
 call("hrep bounded index",two.body,"hrep ",["i","(by omega)"],two.body.indexOf("(hrep i"));
 call("hcols bounded index",two.body,"hcols ",["i","(by omega)"],two.body.indexOf("(hcols i"));
 has("column equality orientation",two.body,"(hrep i (by omega)).symm.trans (hcols i (by omega))");
 let hpAt=two.body.indexOf("rw [hagree"); for(let i=0;i<5;i++)hpAt=call("prefix bounded coordinate "+i,two.body,"hagree ",[String(i),"(by omega)"],hpAt);
 has("five-coordinate prefix bridge",two.body,"change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,nextColumns q W 3,nextColumns q W 4] = [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]");
 call("actual prefix inverse full6",two.body,"actual_mem_prefixPredecessors",
  ["q","W","5","(NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he)","(by decide)","(by omega)"]);
 call("same predecessor admissibility",two.body,"NormalizationBridge.canonical_admissible",["(orbit n (t-1))","e","W","he"],two.body.indexOf("have hmem"));
 has("actual inverse current root alignment",two.body,"rw [← hprefix]");
 call("actual middle membership full4",two.body,"predecessor_is_middle",["(wordPrefix (columnSum d L) 5)","(wordPrefix q 5)","hroot","hmem"]);
 call("existing age2 middle exclusion full8",two.body,"ElevenGrandparentGrowth.numeric_after_two_no_middle_export",
  ["n","(t-1)","hn","(by omega)","e","W","he","(by omega)"]);
 has("conclusion same membership contradiction",two.body,"e W he (by omega)) hmiddle");
 const oldcut=listDef(F.middle.raw,"directCuts").concat(listDef(F.middle.raw,"freshCuts"));
 bind("old cut definition unchanged",Dec(F.middle.raw,"def cutRoots").body,"directCuts ++ freshCuts");
 const oldgrand=listDef(F.grandparent.raw,"cutRoots");
 const five=listDef(F.aggregate.raw,"fourParents");
 const expectedFive=[[4,18,0,10,0],[4,18,0,10,5],[4,18,5,0,1],[4,18,5,0,5],[4,18,5,4,15]];
 check("all five parent alternatives",JSON.stringify(five)===JSON.stringify(expectedFive));
 for(const [label,needle]of[
  ["new","BoundaryFourInverseRows.numeric_after_three_no_new_four_parent"],
  ["old","ElevenGrandparentGrowth.numeric_after_three_no_cut_prefix"],
  ["grandparent","GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix"]])
  call("aggregate SAME "+label+" full8",aggregate.body,needle,["n","t","hn","ht","d","L","hd","hL"]);
 has("aggregate exhaustive split",aggregate.body,"rcases hcases with hFirst | hSecond | hThird | hFourth | hFifth");
 const routes=[["hNew","hFirst",roots],["hOld","hSecond",oldcut],["hOld","hThird",oldcut],["hNew","hFourth",roots],["hGrand","hFifth",oldgrand]];
 routes.forEach(([hn,hp,set],i)=>{
  has("aggregate route"+i,aggregate.body,"· apply "+hn+" rw ["+hp+"] decide");
  check("aggregate finite membership"+i,set.some(x=>JSON.stringify(x)===JSON.stringify(five[i])));
 });
 check("aggregate no rank or inverse execution",!/(?:rankTree|prefixPredecessors|CheckedRows|List\.all_eq_true)/.test(aggregate.body));
 const auditNew=auditExamples(X.audit.inserted);
 check("middle audit one added example",auditNew.length===1);
 contract("middle new audit full8",auditNew[0],domain(2),"¬ wordPrefix (columnSum d L) 5 ∈ middleRoots");
 call("middle audit full8 application",auditNew[0].body,"P196.Direct196Nongrowth.ElevenGrandparentGrowth.numeric_after_two_no_middle_export",
  ["n","t","hn","ht","d","L","hd","hL"]);
 const ta=auditExamples(F.twoAudit.raw);
 check("two audit exactly3 examples",ta.length===3);
 contract("first row audit0",ta[0],[],first.result);
 contract("second row audit0",ta[1],[],second.result);
 contract("two actual audit8",ta[2],domain(3),two.result);
 call("first row audit reference0",ta[0].body,"first_complete_row",[]);
 call("second row audit reference0",ta[1].body,"second_complete_row",[]);
 call("two actual audit full8 application",ta[2].body,"numeric_after_three_no_new_four_parent",["n","t","hn","ht","d","L","hd","hL"]);
 const aa=auditExamples(F.aggregateAudit.raw);
 check("aggregate audit one example",aa.length===1);
 contract("aggregate audit8",aa[0],domain(3),"¬ (wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.BoundaryFourRankReuse.fourParents)");
 call("aggregate audit full8 application",aa[0].body,"P196.Direct196Nongrowth.BoundaryFourRankReuse.numeric_after_three_no_four_parent",
  ["n","t","hn","ht","d","L","hd","hL"]);
 for(const [text,ns,names]of[
  [X.audit.inserted,"P196.Direct196Nongrowth.ElevenGrandparentGrowth",["numeric_after_two_no_middle_export"]],
  [F.twoAudit.raw,"P196.Direct196Nongrowth.BoundaryFourInverseRows",["first_complete_row","second_complete_row","numeric_after_three_no_new_four_parent"]],
  [F.aggregateAudit.raw,"P196.Direct196Nongrowth.BoundaryFourRankReuse",["numeric_after_three_no_four_parent"]]])
  for(const n of names)has("audit axiom query "+n,text,"#print axioms "+ns+"."+n);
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

 id("width no-growth slack","W-6","L-7+1",{W:"L"},["L>=7","nextWidth=W=L"]);
 id("width growth slack","W-6","L-7",{L:"W+1"},["L>=7","nextWidth=W+1=L"]);
 id("parent minimum width slack","W-5","W-6+1",{},["W>=6"]);
 id("positive predecessor clock","t-1+1","t",{},["t>=3 so Nat subtraction is untruncated"]);
 id("parent age2 slack","t-1-2","t-3",{},["t>=3 so both subtractions are untruncated"]);
 id("symmetry index at width5","L-1-1","3",{L:"5"},["L=5"]);
 id("symmetry index at width6","L-1-1","4",{L:"6"},["L=6"]);
 for(let i=0;i<5;i++)id("current prefix room"+i,"L-"+i+"-1","L-7+"+(6-i),{},["L>=7"]);
 id("coordinate1 symmetry room","L-1-1","L-5+3",{},["L>=5"]);
 check("new affine certificate count",certificates.length===13);
 const summary={
  status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",checks:checks.length,
  findings:I.manual.findings.length,selected:I.selected,comparison_invocations:1,
  failed_comparisons:0,source_changes:0,audit_changes:0,reviewer_corrections:0,
  contracts:contracts.length,calls:calls.length,explicit_operands:calls.reduce((n,c)=>n+c.arity,0),
  affine_certificates:certificates.length,new_inverse_rows_recomputed:0,
  old_middle_rows_recomputed:0,old_rank_certificates_replayed:0,old_comparisons_replayed:0,native:0
 };
 return{schema:"r4-dependency-independent-source-review-v1",reviewer:386,author:387,summary,
  findings:I.manual.findings,checks,contracts,calls,certificates,
  reused:I.reused,qualification:I.qualification,
  authorship_disclosure:I.manual.adjacent_authorship};
}
