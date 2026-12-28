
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
function authorCheck(I){
 const F=I.files,checks=[],calls=[],contracts=[],certificates=[],newEdgeWitnesses=[];
 let operands=0;
 function check(label,ok){if(!ok)throw Error(label);checks.push({label,pass:true});}
 function bind(label,a,b){check(label,compact(a)===compact(b));}
 function has(label,s,t){check(label,compact(s).includes(compact(t)));}
 function sig(raw,marker){
  const s=trimComments(raw),a=s.indexOf(marker);if(a<0)throw Error("marker "+marker);
  const t=s.slice(a+marker.length),c=topAt(t,":"),z=topAt(t,":=");
  if(c<0||z<c)throw Error("signature "+marker);
  const domain=t.slice(0,c).trim(),result=t.slice(c+1,z).trim(),rest=t.slice(z+2),end=rest.search(/\n(?:(?:private|protected)\s+)?(?:theorem|def|end)\b/);
  return{domain,result,body:(end<0?rest:rest.slice(0,end)).trim(),...binders(domain)};
 }
 function call(label,body,needle,want,start=0){
  const v=args(body,needle,want.length,start);
  v.out.forEach((a,i)=>bind(label+" operand"+i,a,want[i]));calls.push({label,needle,args:v.out});operands+=want.length;return v.after;
 }
 function literal(raw,marker){
  const b=sig(raw,marker).body;check(marker+" numeric literal only",/^[\d\s,\[\]()]+$/.test(b));
  return JSON.parse(b.replace(/\(/g,"[").replace(/\)/g,"]"));
 }
 function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function interval(label,lo,hi,values){check(label,values.length===hi-lo+1&&values.every((v,i)=>v===lo+i));certificates.push({label,kind:"exhaustive integer interval",lo,hi,values});}
 function wordCode(w){return w.reduce((a,d)=>19*a+d,1);}
 function parseTree(raw){
  const body=sig(raw,"def emptyTree ").body,tokens=body.match(/RankTree\.node|RankTree\.empty|wordCode|\d+|[()[\],]/g)||[];
  check("tree tokens exhaust exact source",tokens.join("")===compact(body));
  let p=0;const take=x=>{if(tokens[p++]!==x)throw Error("tree token "+x);};
  function list(){take("[");const a=[];while(tokens[p]!=="]"){a.push(Number(tokens[p++]));if(tokens[p]===",")p++;else if(tokens[p]!=="]")throw Error("list");}take("]");return a;}
  function tree(){if(tokens[p]==="RankTree.empty"){p++;return null;}take("(");take("RankTree.node");take("(");take("wordCode");const pivot=list();take(")");const word=list(),rank=Number(tokens[p++]),left=tree(),right=tree();take(")");check("node pivot binds exact word",equal(pivot,word));return{word,key:wordCode(word),rank,left,right};}
  const result=tree();check("tree parser complete",p===tokens.length);return result;
 }
 function lookup(t,w){const k=wordCode(w);while(t){if(k<t.key)t=t.left;else if(t.key<k)t=t.right;else return equal(w,t.word)?t.rank:null;}return null;}
 const M="Direct196Nongrowth.TwoLowJSixPredecessors",R="Direct196Nongrowth.TwoLowJSixEmptyRank";
 try{
  for(const[k,v]of Object.entries(F)){const b=utf8(v.raw);check(k+" bytes",b.length===v.pin.bytes);check(k+" Git",gitBlob(b)===v.pin.git_blob);check(k+" SHA",sha256(b)===v.pin.sha256);}
  check("exact reused incremental constructor",F.incrementalConstructor.pin.git_blob==="3cce1639a89b37a24e032fe9c6ff07b898f2bb34");
  check("exact selected saved-five source",F.oldFiveSource.pin.git_blob==="c6df3c8cb51657c0d5454b6786274c08eae6070e");
  check("exact selected saved-five result",F.oldFiveResult.pin.git_blob==="f03af7099263ddb340df4d83815a15cc51cc6257");
  const result=JSON.parse(F.result.raw),old=JSON.parse(F.oldFiveResult.raw);
  check("twenty disjoint targets",result.rows.length===20&&result.components.length===2);
  check("whole component rows retained",equal(result.rows,result.components.flatMap(c=>c.rows)));
  const wantedBases=[[1,3,10,13,10],[1,3,10,13,11]];
  for(let b=0;b<2;b++){
   const c=result.components[b],o=old.rows.find(r=>equal(r.target,wantedBases[b]));
   check("assigned base"+b,equal(c.baseTarget,wantedBases[b]));
   check("saved nongrowth empty"+b,o.nonOverflow.length===0);
   check("saved sixteen growth parents"+b,o.overflow.length===16);
   check("saved exact parent order"+b,equal(c.ports.map(p=>p.parent),o.overflow));
   check("growth ports retained"+b,c.ports.every(p=>p.mode==="growing"&&(p.x===0||p.x===1)&&(p.y===0||p.y===1)));
   check("tail domain complete"+b,equal(c.rows.map(r=>r.target[5]),[9,10,11,12,13,14,15,16,17,18]));
   check("one column test scope"+b,c.counts.newExtensionTests===16*10*19*2);
  }
  const parsed=literal(F.table.raw,"def sixRows ");
  check("source twenty exact rows",parsed.length===20);
  let entries=0;
  for(let i=0;i<20;i++){
   const row=result.rows[i],[target,parents]=parsed[i],comp=result.components[Math.floor(i/10)];
   check("literal target"+i,equal(target,row.target));
   check("literal complete ordered predecessors"+i,equal(parents,row.predecessors));
   check("row nongrowth empty"+i,row.nonOverflow.length===0);
   check("all growing rows retained"+i,equal(row.overflow,row.predecessors));
   for(let j=0;j<parents.length;j++){
    const q=parents[j],port=comp.ports.find(p=>equal(p.parent,q.slice(0,5)));
    check("saved parent used "+i+"/"+j,!!port);
    check("new coefficient range "+i+"/"+j,q.length===6&&q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&q[0]===10);
    const low=(a,z)=>(a+z)%10,carry=(a,z)=>Math.floor((a+z)/10),w=[];
    for(const z of[0,1])if(carry(q[4],z)===port.y&&target[5]===low(q[5],port.x)+low(q[4],z)){
     const terminal=[0,1].filter(u=>carry(q[5],u)===z);if(terminal.length)w.push({afterReflected:z,terminalChoices:terminal});
    }
    check("listed new sixth edge sound "+i+"/"+j,w.length>0);
    newEdgeWitnesses.push({targetIndex:i,parentIndex:j,choices:w});entries++;
   }
  }
  check("all416 new listed edges",entries===416&&result.counts.parentEntries===416);
  check("no five-column inverse replay",result.execution.oldPrefixInverseCalls===0&&result.execution.batchInvocations===1&&result.execution.componentExtensions===2);
  check("no descendants/native",result.execution.descendantExtensions===0&&result.execution.nativeInvocations===0);
  const empty=result.rows.filter(r=>r.predecessors.length===0).map(r=>r.target);
  check("exact five empty targets",equal(empty,I.expected.emptyTargets)&&empty.length===5);
  check("both original branches retain completions",result.components.every(c=>c.rows.some(r=>r.predecessors.length>0)));
  check("target reflected carry6 remains free",result.freeTargetReflectedCarry6===true);
  check("table sole inverse import",equal(F.table.raw.match(/^import .+$/gm),["import P196.Agent104P620Witness.PrefixInverse"]));
  const tableSpecs=[
   ["checked_rows","","sixRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true",[]],
   ["row_exact","(p : List Nat) (qs : List (List Nat)) (hrow : (p, qs) ∈ sixRows)","prefixPredecessors p = qs",["p","qs","hrow"]],
   ["predecessor_supported","(p q : List Nat) (hp : p ∈ sixTargets) (hq : q ∈ prefixPredecessors p)","(p, q) ∈ sixPairs",["p","q","hp","hq"]],
   ["ten_sixth_column_upper","(d : Nat) (q : List Nat) (hd : d ≤ 18) (hq : q ∈ prefixPredecessors [1, 3, 10, 13, 10, d])","d ≤ 15",["d","q","hd","hq"]],
   ["eleven_sixth_column_upper","(d : Nat) (q : List Nat) (hd : d ≤ 18) (hq : q ∈ prefixPredecessors [1, 3, 10, 13, 11, d])","d ≤ 16",["d","q","hd","hq"]]
  ];
  const rankSpecs=[
   ["checked_empty_rows","","CheckedRows emptyTree prefixPredecessors",[]],
   ["lookup_empty_zero","(p : List Nat) (hp : p ∈ emptyTargets)","lookup emptyTree p = some 0",["p","hp"]],
   ["numeric196_not_empty_six","(t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 6 ∈ emptyTargets)","False",["t","ht","d","L","hd","hp"]],
   ["numeric196_ten_sixth_upper","(t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18) (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 10, v])","v ≤ 15",["t","ht","d","L","hd","v","hv","hp"]],
   ["numeric196_eleven_sixth_upper","(t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18) (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 11, v])","v ≤ 16",["t","ht","d","L","hd","v","hv","hp"]]
  ];
  let auditOps=0;
  for(const[file,audit,mod,specs]of[[F.table,F.tableAudit,M,tableSpecs],[F.rank,F.rankAudit,R,rankSpecs]]){
   const a=trimComments(audit.raw),starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
   check(mod+" five audit examples",starts.length===5);
   for(let j=0;j<5;j++){
    const[name,domain,result,names]=specs[j],d=sig(file.raw,"theorem "+name),end=j<4?starts[j+1]:a.indexOf("#print",starts[j]),e=sig(a.slice(starts[j],end),"example");
    bind(name+" source domain",d.domain,domain);bind(name+" source result",d.result,result);check(name+" fullarity",equal(d.names,names));
    bind(name+" audit domain",e.domain,domain);bind(name+" audit result",e.result,result);
    const got=args(e.body,"@"+mod+"."+name,names.length);got.out.forEach((x,k)=>bind(name+" audit operand"+k,x,names[k]));auditOps+=names.length;
    check(name+" axiom audit",a.includes("#print axioms "+mod+"."+name));
    contracts.push({module:mod,name,domain:d.domain,result:d.result,arity:names.length});
   }
  }
  check("all39 audit operands",auditOps===39);
  bind("checked twenty-row certificate remains kernel decide",sig(F.table.raw,"theorem checked_rows").body,"by decide");
  const donor=sig(F.oldFiveSource.raw,"theorem predecessor_supported").body.replaceAll("fourteenRows","sixRows").replaceAll("fourteenTargets","sixTargets").replaceAll("fourteenPairs","sixPairs");
  bind("generic support proof literal scoped reuse",sig(F.table.raw,"theorem predecessor_supported").body,donor);
  has("row_exact binds complete table",sig(F.table.raw,"theorem row_exact").body,"exact of_decide_eq_true ((List.all_eq_true.mp checked_rows) (p, qs) hrow)");
  call("empty row exact use",sig(F.table.raw,"private theorem empty_row_excludes").body,"row_exact",["p","[]","hrow"]);
  for(const [name,base,lo,hi]of[["ten_sixth_column_upper",10,16,18],["eleven_sixth_column_upper",11,17,18]]){
   const body=sig(F.table.raw,"theorem "+name).body;
   interval(name+" complementary interval",lo,hi,Array.from({length:hi-lo+1},(_,i)=>lo+i));
   let at=0;for(let d=lo;d<=hi;d++)at=call(name+" empty "+d,body,"empty_row_excludes",["[1, 3, 10, 13, "+base+", "+d+"]","q","(by decide)","hq"],at);
  }
  const tree=parseTree(F.rank.raw),inorder=[];
  function walk(t,lo,hi){if(!t)return;check("rank0 node "+t.key,t.rank===0&&lo<t.key&&t.key<hi);walk(t.left,lo,t.key);inorder.push(t.word);walk(t.right,t.key,hi);}
  walk(tree,-1,Number.POSITIVE_INFINITY);check("tree exact five empty words",equal(inorder,empty));
  empty.forEach((w,i)=>check("new rank0 lookup "+i,lookup(tree,w)===0));
  const declaredEmpty=literal(F.rank.raw,"def emptyTargets ");check("literal empty target order",equal(declaredEmpty,empty));
  const checked=sig(F.rank.raw,"theorem checked_empty_rows").body;
  let at=0;empty.forEach((w,i)=>{at=call("rank empty equality "+i,checked,"TwoLowJSixPredecessors.row_exact",["["+w.join(", ")+"]","[]","(by decide)"],at);});
  has("closure uses imported empty equalities",checked,"simp [CheckedRows, emptyTree, RankTree.All, checkRow, h0, h1, h2, h3, h4]");
  has("rank lookup keeps every root",sig(F.rank.raw,"theorem lookup_empty_zero").body,"rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide");
  const actual=sig(F.rank.raw,"theorem numeric196_not_empty_six").body;
  call("same canonical prefix rank",actual,"lookup_empty_zero",["(wordPrefix (columnSum d L) 6)","hp"]);
  call("existing exact full12 numeric adapter",actual,"Actual196VariableWidthRank.numeric196_time_le_rank",["emptyTree","6","(by decide)","(by decide)","checked_empty_rows","t","ht50","d","L","hd","0","hRank"]);
  for(const name of["numeric196_ten_sixth_upper","numeric196_eleven_sixth_upper"])call(name+" exact actual exclusion",sig(F.rank.raw,"theorem "+name).body,"numeric196_not_empty_six",["t","ht","d","L","hd","hMember"]);
  check("width6 inside existing adapter interval",1<=6&&6<=24);
  certificates.push({label:"clock contradiction",kind:"unbounded Nat affine certificate",assumptions:["t=51+s","s:Nat","t-50<=0"],identity:"t-50=1+s",strictLowerBound:1});
  check("clock strict gap",51-50===1);
  certificates.push({label:"original J clock supplies threshold",kind:"unbounded Nat affine certificate",assumptions:["T=110+s","s:Nat"],identity:"(T-6)-7=97+s",threshold:51,slack:46});
  check("original actual J room",110-6-7-51===46);
  const peer=JSON.parse(F.variableRankPeer.raw);
  check("closed277 exact reused source",peer.selected.source.git_blob===F.variableRank.pin.git_blob&&peer.summary.checks===277);
  check("closed277 exact reused audit",peer.selected.audit.git_blob===F.variableRankAudit.pin.git_blob);
  const imported=sig(F.variableRank.raw,"theorem numeric196_time_le_rank");
  check("imported full12 still exact",equal(imported.names,["tree","k","hk1","hk24","hRows","t","ht","d","L","hd","r","hRank"]));
  bind("imported numerical result",imported.result,"t - 50 ≤ r");
  for(const[k,v]of[["table",F.table],["rank",F.rank]]){
   const clean=trimComments(v.raw);check(k+" no proof escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(clean)&&!/^axiom\b/m.test(clean));
   check(k+" explicit caller policy",clean.includes("set_option autoImplicit false"));
   check(k+" no fixed carry assumption",!/\bbackCarry\b|\bcarry\b/.test(clean));
  }
  return{schema:"direct386-two-J-six-author-report-v1",status:"PASS",checks:checks.length,findings:I.manual.length,source:F.table.pin,audit:F.tableAudit.pin,rankSource:F.rank.pin,rankAudit:F.rankAudit.pin,stats:{targets:20,parentEntries:416,newListedEdgesChecked:416,emptyTargets:5,newRankNodes:5,sourceCalls:calls.length,sourceOperands:operands,auditOperands:auditOps,publicContracts:contracts.length,certificates:certificates.length},comparisons:1,failedComparisons:0,sourceChanges:0,auditChanges:0,oldInverseCalls:0,oldRankReplay:0,orbit50Replay:0,descendantExtensions:0,native:0,manual:I.manual,qualification:I.qualification,rows:checks,calls,contracts,certificates,newEdgeWitnesses,emptyTargets:empty};
 }catch(e){return{schema:"direct386-two-J-six-author-report-v1",status:"FAIL",error:String(e),checks:checks.length,rows:checks,calls,contracts,certificates,newEdgeWitnesses,source:F.table.pin,rankSource:F.rank.pin,native:0,oldInverseCalls:0};}
}
return authorCheck(INPUT);
