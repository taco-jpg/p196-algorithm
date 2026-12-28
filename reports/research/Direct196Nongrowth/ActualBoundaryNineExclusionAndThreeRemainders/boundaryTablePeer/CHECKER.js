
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


function verify(I){
 const records=[],calls=[],findings=[];
 function ck(label,condition,detail={}){records.push({label,pass:!!condition,detail});if(!condition){const e=Error(label);e.review={status:"FAIL",checks:records.length,records};throw e;}}
 function eq(label,a,b){ck(label,compact(a)===compact(b),{actual:a,expected:b});}
 function hash(label,x){const b=utf8(x.raw);ck(label+" bytes",b.length===x.pin.bytes);ck(label+" Git",gitBlob(b)===x.pin.git_blob);ck(label+" SHA256",sha256(b)===x.pin.sha256);}
 function declaration(s,marker,start=0){const p=s.indexOf(marker,start);if(p<0)throw Error("missing "+marker);const tail=s.slice(p+marker.length),colon=topAt(tail,":"),asgn=topAt(tail,":="),rest=tail.slice(asgn+2);const next=rest.search(/\n(?:private theorem |theorem |def |example |#print axioms |end )/);const domain=tail.slice(0,colon).trim();return{marker,start:p,domain,result:tail.slice(colon+1,asgn).trim(),body:(next<0?rest:rest.slice(0,next)).trim(),...binders(domain)};}
 function definition(s,name){const marker="def "+name,p=s.indexOf(marker),tail=s.slice(p+marker.length),colon=topAt(tail,":"),asgn=topAt(tail,":="),rest=tail.slice(asgn+2),next=rest.search(/\n(?:private theorem |theorem |def |#print axioms |end )/);if(p<0)throw Error(name);return{domain:tail.slice(0,colon).trim(),type:tail.slice(colon+1,asgn).trim(),body:(next<0?rest:rest.slice(0,next)).trim()};}
 function literal(text){ck("literal table syntax",/^[\s0-9,\[\]\(\)]+$/.test(text));return JSON.parse(text.replaceAll("(","[").replaceAll(")","]"));}
 function term(label,source,needle,operands,type){ck(label+" exact term",compact(source).includes(compact(needle)),{needle,type});calls.push({label,term:needle,operands,type});}
 for(const k of ["source","audit","savedResult","provider"])hash(k,I[k]);
 const S=I.source.raw,A=I.audit.raw,P=I.provider.raw,R=JSON.parse(I.savedResult.raw);
 ck("exact one project import",S.match(/^import .+$/gm).join("\n")==="import P196.Agent104P620Witness.PrefixInverse");
 ck("provider is Std-only",P.match(/^import .+$/gm).join("\n")==="import Std");
 ck("namespace matches audit",S.includes("namespace Direct196Nongrowth.FifthBoundaryPredecessors")&&A.includes("open Direct196Nongrowth.FifthBoundaryPredecessors"));
 ck("provider namespace SevenColumn",P.includes("namespace SevenColumn")&&S.includes("open SevenColumn"));
 ck("no placeholder or new axiom",!/\b(?:sorry|admit|axiom)\b/.test(trimComments(S)));
 const br=definition(S,"boundaryRows"),bt=definition(S,"boundaryTargets"),nt=definition(S,"nineTargets"),bp=definition(S,"boundaryPairs");
 eq("boundaryRows full type",br.type,"List (List Nat × List (List Nat))");
 eq("boundaryTargets full type",bt.type,"List (List Nat)");eq("boundaryTargets exact map",bt.body,"boundaryRows.map Prod.fst");
 eq("nineTargets full type",nt.type,"List (List Nat)");
 eq("boundaryPairs full type",bp.type,"List (List Nat × List Nat)");
 eq("boundaryPairs exact flatten",bp.body,"boundaryRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))");
 const rows=literal(br.body),nine=literal(nt.body);
 ck("saved producer qualifier",R.status==="COMPUTED_LEAN_TABLE_PENDING");
 ck("ten targets",rows.length===10&&R.rows.length===10&&R.counts.targets===10);
 ck("producer record not a new execution",R.executions===1&&R.oldTargetsExecuted===0&&R.nativeInvocations===0);
 const entries=[];let nng=0,ng=0;
 rows.forEach((row,i)=>{
  const saved=R.rows[i];ck("source target exact ordered "+i,JSON.stringify(row[0])===JSON.stringify(saved.target));
  ck("source predecessor list exact ordered "+i,JSON.stringify(row[1])===JSON.stringify(saved.predecessors));
  ck("saved branch concatenation exact "+i,JSON.stringify(saved.nonOverflow.concat(saved.overflow))===JSON.stringify(saved.predecessors));
  ck("target five natural entries "+i,row[0].length===5&&row[0].every(x=>Number.isInteger(x)&&x>=0));
  ck("r boundary label "+i,saved.r===(i<5?4:9));
  row[1].forEach((q,k)=>{ck("saved predecessor shape "+i+"/"+k,q.length===5&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18));entries.push([row[0],q]);});
  nng+=saved.nonOverflow.length;ng+=saved.overflow.length;
 });
 ck("26 parent entries",entries.length===26&&R.counts.parentEntries===26);
 ck("10 nongrowth entries retained",nng===10&&R.counts.nonOverflowEntries===10);
 ck("16 growth entries retained",ng===16&&R.counts.overflowEntries===16);
 ck("mixed r4 row retains17 parents",rows[4][1].length===17&&rows[4][1][0][0]===4&&rows[4][1].slice(1).every(q=>q[0]===18));
 ck("nineTargets exact r9 rows",JSON.stringify(nine)===JSON.stringify(R.rows.filter(x=>x.r===9).map(x=>x.target)));
 ck("nineTargets5",nine.length===5);
 const targets=rows.map(x=>x[0]),key=x=>JSON.stringify(x);
 ck("targets are distinct",new Set(targets.map(key)).size===10);
 nine.forEach((p,i)=>ck("nine target member "+i,targets.some(x=>key(x)===key(p))));
 const supportedNine=entries.filter(([p])=>nine.some(n=>key(n)===key(p)));
 ck("five retained r9 predecessors",supportedNine.length===5);
 supportedNine.forEach(([p,q],i)=>ck("saved r9 parent head4 "+i,q.length>0&&q[0]===4,{p,q}));
 ck("r9 remains nonempty table branch",nine.every(p=>rows.find(x=>key(x[0])===key(p))[1].length>0));
 const pp=definition(P,"prefixPredecessors");
 eq("provider exact domain",pp.domain,"(p : List Nat)");
 eq("provider exact result",pp.type,"List (List Nat)");
 eq("provider ordering matches saved split",pp.body,"(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
 ck("provider does not assert full-word realizability",P.includes("overapproximation")&&P.includes("No assertion of full-word realizability is made"));
 const c=declaration(S,"theorem checked_rows"),s=declaration(S,"theorem predecessor_supported"),n=declaration(S,"theorem nine_parent_outer_four");
 const ct=declaration(S,"private theorem checked_nine_targets"),co=declaration(S,"private theorem checked_nine_outer");
 ck("public arities0/4/4",c.names.length===0&&s.names.length===4&&n.names.length===4);
 eq("checked_rows exact equality certificate",c.result,"boundaryRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true");
 eq("checked_rows planned kernel decision",c.body,"by decide");
 eq("support full4 domain",s.domain,"(p q : List Nat) (hp : p ∈ boundaryTargets) (hq : q ∈ prefixPredecessors p)");
 eq("support exact conclusion",s.result,"(p, q) ∈ boundaryPairs");
 eq("nine full4 domain",n.domain,"(p q : List Nat) (hp : p ∈ nineTargets) (hq : q ∈ prefixPredecessors p)");
 eq("nine necessary head only",n.result,"q.headD 0 = 4");
 eq("checked_nine_targets exact",ct.result,"nineTargets.all (fun p => decide (p ∈ boundaryTargets)) = true");
 eq("checked_nine_targets kernel decision",ct.body,"by decide");
 eq("checked_nine_outer exact",co.result,"boundaryPairs.all (fun pq => decide (pq.1 ∈ nineTargets → pq.2.headD 0 = 4)) = true");
 eq("checked_nine_outer kernel decision",co.body,"by decide");
 ck("no False or exclusion public conclusion",n.result!=="False"&&!n.result.includes("≠")&&!n.result.includes("¬"));
 term("map witness extraction",s.body,"List.mem_map.mp hp",["hp"],"∃ row, row ∈ boundaryRows ∧ Prod.fst row = p");
 ck("map witness rewrites same p",s.body.includes("obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp"));
 term("row all-equality application",s.body,"((List.all_eq_true.mp checked_rows) row hrow)",["checked_rows","row","hrow"],"decide (prefixPredecessors row.1 = row.2) = true");
 term("decide equality elimination",s.body,"of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)",["((List.all_eq_true.mp checked_rows) row hrow)"],"prefixPredecessors row.1 = row.2");
 ck("same predecessor membership rewritten",compact(s.body).includes(compact("have hMember : q ∈ row.2 := by rw [← hExact] exact hq")));
 term("flatMap pair witness",s.body,"List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩",["⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩"],"(row.1,q) ∈ boundaryPairs");
 term("map pair witness",s.body,"List.mem_map.mpr ⟨q, hMember, rfl⟩",["⟨q, hMember, rfl⟩"],"(row.1,q) ∈ row.2.map (fun z => (row.1,z))");
 term("nine target all application",n.body,"((List.all_eq_true.mp checked_nine_targets) p hp)",["checked_nine_targets","p","hp"],"decide (p ∈ boundaryTargets) = true");
 term("nine target decide elimination",n.body,"of_decide_eq_true ((List.all_eq_true.mp checked_nine_targets) p hp)",["((List.all_eq_true.mp checked_nine_targets) p hp)"],"p ∈ boundaryTargets");
 term("support full4 application",n.body,"predecessor_supported p q hTarget hq",["p","q","hTarget","hq"],"(p,q) ∈ boundaryPairs");
 term("outer all application",n.body,"((List.all_eq_true.mp checked_nine_outer) (p, q) hPair)",["checked_nine_outer","(p,q)","hPair"],"decide (p ∈ nineTargets → q.headD 0=4) = true");
 term("outer decide elimination",n.body,"of_decide_eq_true ((List.all_eq_true.mp checked_nine_outer) (p, q) hPair)",["((List.all_eq_true.mp checked_nine_outer) (p,q) hPair)"],"p ∈ nineTargets → q.headD 0=4");
 term("outer necessary implication",n.body,"exact hOuter hp",["hp"],"q.headD 0=4");
 let start=0;for(const [i,t]of[c,s,n].entries()){
   const a=declaration(A,"example",start);start=a.start+7;
   eq("audit domain "+i,a.domain,t.domain);eq("audit conclusion "+i,a.result,t.result);
   const name=t.marker.replace("theorem ","");
   eq("audit complete application "+i,a.body,[name,...t.names].join(" "));
   term("audit call "+i,a.body,[name,...t.names].join(" "),t.names,t.result);
   ck("audit exact axiom query "+name,A.includes("#print axioms Direct196Nongrowth.FifthBoundaryPredecessors."+name));
 }
 ck("all3 audit examples",A.match(/^example\b/gm).length===3);
 ck("sole original provider import in audit",A.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.FifthBoundaryPredecessors");
 findings.push(
 "The literal boundaryRows table matches all ten saved targets and all26 saved predecessor entries in exact order.",
 "Saved nongrowth and growth lists concatenate in the same order as the pinned prefixPredecessors definition; no inverse algorithm is evaluated.",
 "The r4 mixed target retains its head4 predecessor and all16 head18 predecessors.",
 "The five nineTargets are exactly the saved r9-labeled targets; each retains a nonempty head4 predecessor entry.",
 "checked_rows is a planned kernel-decide equality certificate over the new table only; this review does not claim its compilation.",
 "predecessor_supported has exactly4 arguments and derives pair membership through the existing exact-row equality and List map/flatMap interfaces.",
 "nine_parent_outer_four has exactly4 arguments and concludes only q.headD0=4; it does not assert False or eliminate r9.",
 "All3 audit examples preserve the complete public types and arguments, with exact namespace-qualified axiom queries.",
 "The PrefixInverse provider's unconstrained-inner-carry overapproximation remains explicit; no full-word realizability is inferred.",
 "Root's actual SAMEa,b,V,H consumer and its canonical/clock transport remain outside this review.",
 "Reviewer386 authored adjacent incoming/history/crop work, not the candidate table/proofs.",
 "One scoped source/table/API comparison; no inverse computation, old20-row check, certificate replay, provider execution or native run."
 );
 return {schema:"p196-fifth-boundary-table-independent-report-v1",status:"PASS_SOURCE_TABLE_FIDELITY_API",reviewer:386,owner:370,checks:records.length,findings:findings.length,calls:calls.length,operands:calls.reduce((sum,x)=>sum+x.operands.length,0),records,callLedger:calls,findingsText:findings,selected:{source:I.source.pin,audit:I.audit.pin},savedComputation:I.savedResult.pin,provider:I.provider.pin,table:{targets:10,parentEntries:26,nonOverflowEntries:10,overflowEntries:16,r9ParentHeads:supportedNine.map(x=>x[1][0])},comparisonInvocations:1,inverseExecutions:0,oldRowReplays:0,nativeExecutions:0,adjacentAuthorship:I.adjacentAuthorship,qualification:I.qualification};
}
