const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const inspectMath=(function(){
return function verifySixCertificate(packet,U){
 const f=packet.files,gs=f["generic/OlderThirdSixPrefixHistoryCuts.lean.txt"].content,as=f["actual/ActualElevenOlderThirdSixPrefixHistory.lean.txt"].content,ds=U.declarations(gs),ad=U.declarations(as),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w),wordCode=w=>w.reduce((n,d)=>19*n+d,1);
 function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 function inverse(p){
 let no=[{word:[],low:0,back:0}];
 for(const v of p){const next=[];for(const s of no)for(let q=0;q<=18;q++)for(let z=0;z<=1;z++){
  const low=q+s.low,high=q+z;
  if(Math.floor(high/10)===s.back&&low%10+high%10===v)next.push({word:[...s.word,q],low:Math.floor(low/10),back:z});
 }no=next;}
 const ng=no.filter(s=>s.word[0]>0).map(s=>s.word);
 let gr=[];
 if(p.length&&0<p[0]&&p[0]<=10){
  const first=p[0]<=9?p[0]+9:9;let states=[{word:[first],previous:first,low:Math.floor(first/10),back:1}];
  for(const v of p.slice(1)){const next=[];for(const s of states)for(let q=0;q<=18;q++)for(let z=0;z<=1;z++){
   const low=q+s.low,high=s.previous+z;
   if(Math.floor(high/10)===s.back&&low%10+high%10===v)next.push({word:[...s.word,q],previous:q,low:Math.floor(low/10),back:z});
  }states=next;}
  gr=states.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.back)).map(s=>s.word);
 }
 return [...ng,...gr];
}
 const treeRaw=ds.rankTree.text,tokens=treeRaw.slice(treeRaw.indexOf(":=")+2).match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g);let at=0;
 function parse(){if(tokens[at]==="("){at++;const t=parse();if(tokens[at++]!==")")throw Error("Rank tree delimiter");return t;}if(tokens[at]==="RankTree.empty"){at++;return null;}if(tokens[at++]!=="RankTree.node")throw Error("Rank tree node");
 const code=+tokens[at++];if(tokens[at++]!=="[")throw Error("Rank word start");const word=[];while(tokens[at]!=="]"){if(tokens[at]!==",")word.push(+tokens[at]);at++;}at++;const rank=+tokens[at++];return{code,word,rank,left:parse(),right:parse()};}
 const root=parse();check("Entire actual Lean251-node tree parsed",at===tokens.length);
 const nodes=[];function walk(t){if(!t)return;walk(t.left);nodes.push(t);walk(t.right);}walk(root);
 function lookup(w){const k=wordCode(w);let t=root;while(t){if(k<t.code)t=t.left;else if(t.code<k)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
 check("Actual source tree251 unique nodes",nodes.length===251&&new Set(nodes.map(n=>key(n.word))).size===251);
 const saved=JSON.parse(f["COMPLETE_RANK_ROWS.json"].content).nodes,rows=[],nodeMap=Object.fromEntries(nodes.map((n,i)=>[key(n.word),{...n,index:i}]));
 check("Data certificate exactly251 rows",saved.length===251);
 for(let i=0;i<nodes.length;i++){
  const n=nodes[i],p=inverse(n.word),stored=saved.find(r=>same(r.word,n.word));
  check("Node exact valid six-prefix "+i,n.word.length===6&&n.word.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&n.code===wordCode(n.word));
  check("Actual lookup gives declared rank "+i,lookup(n.word)===n.rank&&Number.isInteger(n.rank)&&n.rank>=0&&n.rank<=6);
  check("Complete accepted inverse row "+i,!!stored&&stored.rank===n.rank&&same(p,stored.predecessors),{word:n.word,rank:n.rank,predecessors:p});
  check("All predecessors decrease stored rank "+i,p.every(w=>lookup(w)!==null&&lookup(w)<n.rank));
  check("Exact width6 symmetry conflict "+i,n.word[0]!==n.word[5]||n.word[1]!==n.word[4]||n.word[2]!==n.word[3]);
  const expected="private theorem checked_node_"+i+" :\n    checkRow rankTree SevenColumn.prefixPredecessors "+key(n.word)+" "+n.rank+" = true := by\n  decide\n";
  check("Actual individual complete-row proof "+i,ds["checked_node_"+i]?.text===expected);
  rows.push({word:n.word,rank:n.rank,predecessors:p});
 }
 function assembly(t){return t?"⟨"+assembly(t.left)+", checked_node_"+nodeMap[key(t.word)].index+", "+assembly(t.right)+"⟩":"True.intro";}
 check("Whole251-row conjunction assembly matches tree",ds.checked_rows.body===" by\n  unfold CheckedRows rankTree\n  exact "+assembly(root)+"\n");
 check("Exactly251 separately checked row declarations",Object.keys(ds).filter(k=>/^checked_node_\d+$/.test(k)).length===251);
 const cuts=JSON.parse(/^def cutRoots : List Word := (\[.*\])$/m.exec(gs)[1]);
 check("Exact34 roots/maxrank6",cuts.length===34&&new Set(cuts.map(key)).size===34&&cuts.every(w=>lookup(w)!==null&&lookup(w)<=6)&&Math.max(...nodes.map(n=>n.rank))===6);
 check("Root source matches frozen certificate summary",same(cuts,packet.fixed_certificate.cut_roots));
 const forkText=f["context/OldestFiveIncomingFork.lean.txt"].content,forks=JSON.parse(/^def forkSources : List Word := (\[.*\])$/m.exec(forkText)[1]),allM=forks.flatMap(w=>[6,15].map(d=>[...w,d])),cutSet=new Set(cuts.map(key)),mSet=new Set(allM.map(key)),
 excludedM=allM.filter(w=>cutSet.has(key(w))),excludedS=cuts.filter(w=>!mSet.has(key(w))),remainingM=allM.filter(w=>!cutSet.has(key(w)));
 check("Exact32 original six-prefix roots",allM.length===32&&new Set(allM.map(key)).size===32);
 check("Exactly27 M and7 additional S exclusions",excludedM.length===27&&excludedS.length===7&&remainingM.length===5);
 const fixed=JSON.parse(f["FIXED_PREFIX_PAIRS.json"].content),pairs=[],fullRows=[];
 for(let i=0;i<allM.length;i++){
  const w=allM[i],pred=inverse(w),savedRow=fixed.all32_M_rows.find(r=>same(r.M,w));
  check("Complete inverse of fixed M root "+i,!!savedRow&&same(pred,savedRow.S));
  if(!cutSet.has(key(w)))for(const s of pred)if(!cutSet.has(key(s)))pairs.push([w,s]);
  fullRows.push({M:w,S:pred});
 }
 const pairLiteral=/^def sixPairs : List \(Word × Word\) := (\[.*\])$/m.exec(as)[1],parsePairData=pairLiteral.replaceAll("(","[").replaceAll(")","]"),declaredPairs=JSON.parse(parsePairData);
 check("All six surviving pairs exact source/metadata/data",pairs.length===6&&same(pairs,declaredPairs)&&same(pairs,fixed.remaining_pairs)&&same(pairs,packet.fixed_certificate.remaining_correlated_pairs));
 check("Excluded S rows belong to surviving M inverse domain",excludedS.every(w=>remainingM.some(m=>inverse(m).some(s=>same(s,w)))));
 const summaries=[];
 for(let i=0;i<pairs.length;i++){
  const[m,s]=pairs[i],growth=m[1]===2;
  check("Correlated surviving pair clock "+i,growth?(m[5]===15&&s[0]===9&&(s[5]===9||s[5]===18)):(m[1]===11&&s[0]===5));
  check("Surviving M second interior coefficient8 "+i,m[2]===8);
  summaries.push({M:m,S:s,outer_clock:growth?"GROWING":"NONGROWING",width_relation:growth?"N=P+1":"P=N"});
 }
 check("Both silent-nine sixth values retained",same(pairs.filter(p=>p[0][1]===2).map(p=>p[1][5]),[9,18]));
 check("Four nongrowth pairs retained",pairs.filter(p=>p[0][1]===11).length===4);
 const reach=new Set();function descend(w){const k=key(w);if(reach.has(k))return;reach.add(k);const r=rows.find(x=>key(x.word)===k);if(!r)throw Error("Missing reachable row");r.predecessors.forEach(descend);}cuts.forEach(descend);
 return {checks,rank_rows:rows,root_count:cuts.length,cut_roots:cuts,excluded_M:excludedM,excluded_S:excludedS,remaining_M:remainingM,complete_M_inverses:fullRows,remaining_pairs:pairs,correlated_clocks:summaries,reachable_certificate_nodes:reach.size,total_certificate_nodes:nodes.length,max_rank:6,complete_inverse_edges:rows.reduce((n,r)=>n+r.predecessors.length,0),scope:"Only the frozen251 certificate nodes and original32 six-prefix roots are evaluated; no graph discovery, width search or full-word construction."};
};
})();

const transportRecipes=[["theorem numeric_time_le_rank","private theorem numeric_six_time_le_rank"],["w.length = 5 ∧ shortWidthConflict w = true","w.length = 6 ∧ sixWidthConflict w = true"],["Canonical (orbit n t) d L → 5 ≤ L →","Canonical (orbit n t) d L → 6 ≤ L →"],["lookup tree (wordPrefix (columnSum d L) 5)","lookup tree (wordPrefix (columnSum d L) 6)"],["wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5","wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6"],["nextColumns q W 3, nextColumns q W 4]","nextColumns q W 3, nextColumns q W 4, nextColumns q W 5]"],["columnSum d L 3, columnSum d L 4]","columnSum d L 3, columnSum d L 4, columnSum d L 5]"],["hagree 3 (by omega), hagree 4 (by omega)]","hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)]"],["have hmem : wordPrefix q 5 ∈","have hmem : wordPrefix q 6 ∈"],["SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5)","SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6)"],["actual_mem_prefixPredecessors q W 5 ha","actual_mem_prefixPredecessors q W 6 ha"]];

return function reviewThirdSix(input) {
const checks=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), compact=s=>s.replace(/\s+/g,"");
function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Third-six independent review: "+id);}
function bind(id,raw,p){const a=U.pin(raw);ok(id,["bytes","sha256","git_blob"].every(k=>a[k]===p[k]),{actual:a,expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}});return a;}
function need(id,text,part){ok(id,text.includes(part),{required:part});}
function uniqueReplace(s,a,b,id){ok(id+" unique origin",s.split(a).length===2);return s.replace(a,b);}
const packetPin={bytes:1462099,sha256:"3c2afd615c0d646e0c3f095d2301d292ac522a1ae9b3dd5b594a606bfbd31786",git_blob:"c8ada8272c9c5682f84cf489b8fae3440b1212c9"};
bind("Exact frozen genuine source packet",input.packet_raw,packetPin);
const packet=JSON.parse(input.packet_raw),files=packet.files;
ok("Exact27 complete members",Object.keys(files).length===27);
for(const[path,f]of Object.entries(files))bind("Whole packet member "+path,f.content,f);
const bi=JSON.parse(files["BUILD_INPUTS.json"].content);
const parentReviewPin={bytes:114706,sha256:"924e769bf1457866fabc66de0059876cceb3d773e1d0dae1dfd6752c30525dbd",git_blob:"0d5bed99a2370ccc0302ea6ee436fa36ee7504e2"};
bind("Completed immediate-parent319+22 report",input.parent_review_raw,parentReviewPin);
const prior=JSON.parse(input.parent_review_raw);
ok("Parent verdict remains source-only319+22",prior.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&prior.passed===319&&prior.failed===0&&prior.findings_count===22);
ok("Parent review not reexecuted",input.scope.parent_review_reexecuted===false);
bind("Entire literal immediate-parent source",files["context/Parent.lean.txt"].content,prior.actual.source);
bind("Entire expanded immediate-parent audit",files["context/ParentImportedAudit.lean.txt"].content,prior.actual.audit);
ok("Frozen pending status retained as historical",packet.parent_independent_review===null&&packet.parent_review_status.includes("PENDING"));
const acceptedPin={bytes:125641,sha256:"be075f1c2c2cda577848186c17045fb1ecdd332a17830956b3b1583741ce11ab",git_blob:"c72f6b7233c3eb8b051727174eafedaaf939e162"};
bind("Held immutable old31 source context",input.accepted_closure_manifest_raw,acceptedPin);
const closure=JSON.parse(input.accepted_closure_manifest_raw),accepted=Object.fromEntries(closure.accepted_copy_only_order.map(r=>[r.module,r]));
ok("Existing old31 remains31 without native",closure.counts.accepted_old_modules===31&&closure.old_context.carrier.commit==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
for(const[module,r]of Object.entries(bi.accepted_api_sources)){
 ok("Accepted source slot exists "+module,!!accepted[module]);
 bind("API body declared pin "+module,r.text,r.pin);
 bind("API body actual accepted old31 pin "+module,r.text,accepted[module].source);
}
const paths={genericSource:"generic/OlderThirdSixPrefixHistoryCuts.lean.txt",genericAudit:"generic/ImportedAudit.lean.txt",actualSource:"actual/ActualElevenOlderThirdSixPrefixHistory.lean.txt",actualAudit:"actual/ImportedAudit.lean.txt"};
const gs=files[paths.genericSource].content,ga=files[paths.genericAudit].content,as=files[paths.actualSource].content,aa=files[paths.actualAudit].content;
const gname="numeric_after_seven_excludes",aname="actual196_older_third_six_prefix_history";
const gd=U.declarations(gs),ad=U.declarations(as),g=signature(gs,gname),a=signature(as,aname),gx=signature(ga,"",true),ax=signature(aa,"",true);
const ps=files["context/Parent.lean.txt"].content,pa=files["context/ParentImportedAudit.lean.txt"].content,p=signature(ps,"actual196_older_third_earlier_history"),px=signature(pa,"",true);
const gmeta=JSON.parse(files["generic/ENDPOINTS.json"].content),ameta=JSON.parse(files["actual/ENDPOINTS.json"].content);
for(const[k,src,aud,sg,ex,meta,name,nargs]of[
 ["generic",gs,ga,g,gx,gmeta,gname,8],["actual",as,aa,a,ax,ameta,aname,24]]){
 bind(k+" current source metadata",src,meta.source);
 bind(k+" current full audit metadata",aud,meta.audit);
 const args=U.args(sg.header,name);
 ok(k+" complete argument count",args.length===nargs&&same(meta.public_argument_counts,[nargs]));
 ok(k+" all argument names/order exact",same(args,meta.endpoints[0].argument_names));
 ok(k+" complete actual public header exact",sg.header===meta.endpoints[0].complete_public_header);
 ok(k+" entire declared source type exact",sg.type===meta.endpoints[0].source_type);
 ok(k+" source/audit binder text exact",sg.binders===ex.binders);
 ok(k+" exactly one public theorem",Object.values(k==="generic"?gd:ad).filter(d=>d.kind==="theorem"&&!d.private).length===1);
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ok(k+" complete literal imports",same(imports,meta.literal_imports));
 ok(k+" full expanded example metadata",aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n"===meta.endpoints[0].definition_expanded_imported_example);
 const call=meta.module+"."+name+" "+args.join(" ");
 need(k+" literal full-arity audit application",aud,":=\n  "+call+"\n");
 need(k+" exact axiom suffix",aud,"#print axioms "+meta.module+"."+name+"\n");
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])need(k+" source option "+opt,src,opt);
 const code=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok(k+" no proof bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
}
ok("Generic sole accepted import",same(gmeta.literal_imports,["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
ok("Actual exactly parent and new generic imports",same(ameta.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdEarlierHistory","P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
ok("All24 parent binders unchanged",a.binders===p.binders&&ax.binders===px.binders);
const [retained,freshRaw]=split(a.result,"∧"),[retainedAudit,freshAuditRaw]=split(ax.result,"∧");
ok("Whole parent return retained literally",strip(retained)===strip(p.result));
ok("Whole literal expanded parent audit retained",strip(retainedAudit)===strip(px.result));
const oldExtra=strip(split(p.result,"∧")[1]),fresh=strip(freshRaw),oldAuditExtra=strip(split(px.result,"∧")[1]),freshAudit=strip(freshAuditRaw);
const snode="∃ (s : Nat → Nat) (P : Nat),";
ok("One fresh S witness under same inherited scope",fresh.split(snode).length===2&&oldExtra.split(snode).length===2);
const s0=oldExtra.indexOf(snode)+snode.length,s1=fresh.indexOf(snode)+snode.length;
ok("All inherited J/K/M and guards preceding S exact",oldExtra.slice(0,s0)===fresh.slice(0,s1));
const oldS=oldExtra.slice(s0).trim(),[newS,newAddition]=split(fresh.slice(s1),"∧");
ok("Whole old S record retained exactly",oldS===strip(newS));
const as0=oldAuditExtra.indexOf(snode)+snode.length,as1=freshAudit.indexOf(snode)+snode.length;
ok("All inherited expanded guards preceding S exact",oldAuditExtra.slice(0,as0)===freshAudit.slice(0,as1));
ok("Whole literal old S audit record retained",oldAuditExtra.slice(as0).trim()===strip(split(freshAudit.slice(as1),"∧")[0]));
const forks=parseLiteral(files["context/OldestFiveIncomingFork.lean.txt"].content,"forkSources"),pairs=parseLiteral(as,"sixPairs");
ok("Fresh source retains one M fork and six-pair table",fresh.split("OldestFiveIncomingFork.forkSources").length===2&&fresh.split("sixPairs").length===2);
const forkLiteral=JSON.stringify(forks),pairLiteral="["+pairs.map(([m,s])=>"("+JSON.stringify(m)+","+JSON.stringify(s)+")").join(",")+"]";
ok("Complete new audit expansion exact",fresh.replace("OldestFiveIncomingFork.forkSources",forkLiteral).replace("sixPairs",pairLiteral)===freshAudit);
ok("New audit contains neither unexpanded fork nor sixPairs",!freshAudit.includes("OldestFiveIncomingFork.forkSources")&&!freshAudit.includes("sixPairs"));
const cuts=parseLiteral(gs,"cutRoots");
ok("Generic audit expands all34 exact cut roots",g.result.replace("cutRoots",JSON.stringify(cuts))===gx.result);
ok("No new actual public premise",same(U.args(a.header,aname),U.args(p.header,"actual196_older_third_earlier_history")));
need("Conclusion-side r6/D5/H8 guards",fresh,"r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →");
need("Both original F5 alternatives retained",fresh,"columnSum f U 5 = 6 ∧");
need("Other original F5 alternative retained",fresh,"columnSum f U 5 = 15 ∧");
ok("M back6 remains unassigned",!fresh.includes("backCarry (columnSum m N) N 6")&&!a.binders.includes("backCarry"));
need("S remains canonical at same t-9",oldS,"Canonical (orbit 196 (t-9)) s P");
need("Complete six-column S to M relation retained",oldS,"wordPrefix (columnSum s P) 6 ∈\n              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6)");
need("Both clocks retained literally",oldS,"carry (columnSum s P) P = 0 ∧ P = N");
need("Growing clock retained literally",oldS,"carry (columnSum s P) P = 1 ∧ N = P+1");
const math=inspectMath(packet,U);
for(const c of math.checks)ok("Independent fixed certificate: "+c.id,c.pass,c.detail);
ok("All251 nodes actually reachable",math.reachable_certificate_nodes===251&&math.total_certificate_nodes===251);
ok("Complete224 edges and maximum rank6",math.complete_inverse_edges===224&&math.max_rank===6);

const rankSupplier=bi.accepted_api_sources["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"].text;
const rankOriginal=U.declarations(rankSupplier).numeric_time_le_rank.text;
const delta=JSON.parse(files["NUMERIC_TRANSPORT_DELTA.json"].content);
let changed=rankOriginal;
for(let i=0;i<transportRecipes.length;i++)changed=uniqueReplace(changed,transportRecipes[i][0],transportRecipes[i][1],"Numeric transport forward "+i);
ok("Only eleven declared adapter replacements",transportRecipes.length===11&&changed===gd.numeric_six_time_le_rank.text);
let inverse=gd.numeric_six_time_le_rank.text;
for(let i=transportRecipes.length-1;i>=0;i--)inverse=uniqueReplace(inverse,transportRecipes[i][1],transportRecipes[i][0],"Numeric transport inverse "+i);
ok("Whole inverse to accepted five-prefix proof",inverse===rankOriginal);
ok("Author inverse record equals actual source bodies",delta.original_function===rankOriginal&&delta.current_function===changed&&delta.new_width_lemma===gd.conflict_width_seven.text);
const exactWidth=String.raw`private theorem conflict_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hconf : sixWidthConflict (wordPrefix q 6) = true) : 7 ≤ L := by
  change decide (q 0 ≠ q 5 ∨ q 1 ≠ q 4 ∨ q 2 ≠ q 3) = true at hconf
  have hc := of_decide_eq_true hconf
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have he0 : q 0 = q 5 := by simpa only [hsix] using hs0
    have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
    have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
    rcases hc with h | h | h
    · exact False.elim (h he0)
    · exact False.elim (h he1)
    · exact False.elim (h he2)
`;
ok("Complete new width-six symmetry contradiction inspected",gd.conflict_width_seven.text===exactWidth);
ok("Definitional width6 reflection indices",6-1-0===5&&6-1-1===4&&6-1-2===3);
need("Exactly three reflected conflict comparisons",gd.sixWidthConflict.text,"(w[0]! ≠ w[5]! ∨ w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)");
need("All certificate rows require six-width conflict",gd.checked_widths.text,"rankTree.All (fun w _r => w.length = 6 ∧ sixWidthConflict w = true)");
need("Root ranks bounded by six",gd.checked_initials.text,"cutRoots.all (checkInitial rankTree 6) = true");
const transport=gd.numeric_six_time_le_rank.text;
need("Induction keeps actual positive numeric orbit",transport,"canonical_exists (orbit n t) (orbit_positive n hn t)");
need("Same actual canonical successor join",transport,"(step (orbit n t)) f d (nextWidth q W) L hf hdStep");
need("Previous width derived by both exact clocks",transport,"have hW6 : 6 ≤ W := by\n        unfold nextWidth at hw\n        split at hw <;> omega");
need("Pointwise column agreement has correct orientation",transport,"(hrep i (by omega)).symm.trans (hcols i (by omega))");
need("All six literal numeric indices transported",transport,"hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)");
need("Complete accepted six-prefix inverse API used",transport,"exact actual_mem_prefixPredecessors q W 6 ha (by decide) (by omega)");
need("Actual tree rank strictly decreases",transport,"obtain ⟨s,hs,hsr⟩ := checkedRows_closed hrows hr hmem");
need("Induction is on actual prior canonical object",transport,"have htime : t ≤ s := ih e W s he (by omega) hs");
need("Public exclusion receives actual time and rank",gd[gname].text,"rankTree checked_rows checked_widths n hn t d L r hd hL hRank");
const foundation=bi.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text;
need("Accepted admissibility includes exact reflection",foundation,"q i = q (L-1-i)");
need("Accepted numeric width bound connects current age",foundation,"K+11 ≤ 4*W ∧ 2*W ≤ K+7");
const cert=bi.accepted_api_sources["P196.Agent104P620Witness.PrefixCertificate"].text;
need("Accepted rank closure remains quantified over every predecessor",cert,"(hp : lookup tree p = some r) (hq : q ∈ pred p) :\n    ∃ s, lookup tree q = some s ∧ s < r");
const actualInverse=bi.accepted_api_sources["P196.Agent104P620Witness.ActualPrefix"].text;
need("Accepted inverse API has exact physical length condition",actualInverse,"(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)");
need("Accepted inverse API applies nextColumns at same width",actualInverse,"wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)");
const inv=bi.accepted_api_sources["P196.Agent104P620Witness.PrefixInverse"].text;
need("Both accepted predecessor clocks included",inv,"(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p");
need("NG inverse covers all19 columns and both carry bits",inv,"(List.range 19).flatMap fun a =>\n      (List.range 2).flatMap fun z =>");
need("NG inverse exact digit/carry test",inv,"if carry a z = y ∧ v = lowDigit a x + lowDigit a z then");
need("Overflow initial range retains silent nine",inv,"if 0 < v ∧ v ≤ 10 then");
const proof=ad[aname].body;
need("Exactly the parent24 call with all same arguments",proof,"ActualElevenOlderThirdEarlierHistory.actual196_older_third_earlier_history\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
need("Whole parent result directly returned",proof,"refine ⟨hCurrent, ?_⟩");
need("Existing same J/K/M/S returned before new work",proof,"refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,\n    hMNot0, hMNot1, hMNot2, hCorner, s, P, hS, ?_⟩");
ok("No new canonical witness chosen in actual proof",!/\bcanonical_exists\b/.test(proof));
need("Both M fifth cases extracted without selection",proof,"rcases hMCases with h | h\n    · exact Or.inl h.1\n    · exact Or.inr h.1");
need("Current canonical width compared at same time",proof,"(orbit 196 t) d z L Q hd hz).1");
need("Time bound derived internally",proof,"have ht19 : 19 ≤ t := by omega");
ok("Retained L>=17 numerically entails sufficient time",2*17-7>=19&&19-8>=7&&19-9>=7);
need("M exclusion uses same t-8 canonical witness",proof,"196 (t-8) (by decide) (by omega) m N hm (by omega)");
need("S exclusion uses same t-9 canonical witness",proof,"196 (t-9) (by decide) (by omega) s P hs (by omega)");
need("Actual M six-prefix formed from exact previous five",proof,"wordPrefix (columnSum m N) 5 ++ [columnSum m N 5] =\n        wordPrefix (columnSum m N) 6 := rfl");
need("Complete inverse guard applied to actual S prefix",proof,"((List.all_eq_true.mp hX) (wordPrefix (columnSum s P) 6) hPred6)");
need("Both complete numeric exclusions used for pair",proof,"hPairImp hNoM hNoS");
need("Clock projection follows retained growing record",proof,"exact Or.inl ⟨hM1, hOne.2.1, hOne.2.2.1, hM15, hS5⟩");
need("Clock projection follows retained nongrowing record",proof,"exact Or.inr ⟨hM11, hZero.2.1, hZero.2.2.1⟩");
need("Opposite zero clock refuted by typed exact digits",proof,"(by decide : (9 : Nat) ≠ 5) (hS9.symm.trans hZero.1)");
need("Opposite growth clock refuted by typed exact digits",proof,"(by decide : (5 : Nat) ≠ 9) (hS5.symm.trans hOne.1)");
ok("No branch requires M back6",!proof.includes("backCarry (columnSum m N) N 6"));
const oldClock=split(oldS,"∧");let last=oldS;for(let n=0;n<6;n++)last=split(last,"∧")[1];
const [ngrow,grow]=split(last,"∨");
need("Old nongrowing clock projection .2.1",project(ngrow,[2,1]),"carry (columnSum s P) P = 0");
need("Old nongrowing clock projection .2.2.1",project(ngrow,[2,2,1]),"P = N");
need("Old growing clock projection .2.1",project(grow,[2,1]),"carry (columnSum s P) P = 1");
need("Old growing clock projection .2.2.1",project(grow,[2,2,1]),"N = P+1");
ok("Exactly six fixed pairs in source",pairs.length===6&&same(pairs,math.remaining_pairs));
ok("Both growing S5=9/18 remain",same(pairs.filter(([m])=>m[1]===2).map(([,s])=>s[5]),[9,18]));
ok("Four nongrowth correlated M5=6/15 arms remain",pairs.filter(([m])=>m[1]===11).length===4&&same([...new Set(pairs.filter(([m])=>m[1]===11).map(([m])=>m[5]))],[6,15]));
const builder=new Function(files["build_source.js"].content)(),authorChecker=new Function(files["check_source.js"].content)();
const built=builder(bi),author=authorChecker(bi,built),authorRaw=JSON.stringify(author,null,2)+"\n";
const outPaths={...paths,genericMetadataRaw:"generic/ENDPOINTS.json",actualMetadataRaw:"actual/ENDPOINTS.json"};
for(const[k,path]of Object.entries(outPaths))ok("Current author construction whole output "+k,built[k]===files[path].content,{pin:U.pin(built[k])});
ok("Current author report whole-byte reproduction",authorRaw===files["AUTHOR_CHECKS.json"].content&&author.checks_passed===1687&&author.findings_count===23,{pin:U.pin(authorRaw)});
ok("Current author-only reproduction performs no native",author.execution.cloud_data===true&&author.execution.native===0&&author.execution.host===0);
ok("No fixed15/full18 native closure extension",same(input.scope,{source_only:true,parent_review_reexecuted:false,unchanged_fixed_native_closure:{modules:15,full_endpoints:18},host:0,native:0,provider_original:0,controller:0,refs:0}));
ok("Preserved reviewer shape error is documentary only",input.review_history.math_harness_error.error==="Error: Data certificate exactly251 rows"&&input.review_history.corrected_data_shape==="COMPLETE_RANK_ROWS.json is an object; use its nodes array.");
const findings=[
 "The exact genuine c8ada pair contains two source-only endpoints, full8 and full24; no source or audit correction is requested.",
 "The completed immediate-parent319+22 source/API review is bound by full raw bytes and not reexecuted. The frozen author's earlier pending label remains historical.",
 "All eight accepted API source bodies match their existing old31 source records; no binary read, provider acquisition or accepted-module replay is performed.",
 "The independent inverse uses separate nongrowing and growing carry recurrences, including the silent-nine first coefficient, rather than trusting the author's predecessor lists.",
 "All251 actual Lean tree nodes, complete inverse lists,224edges, exact lookup keys and decreasing ranks pass independently; every node is reachable from the34 claimed roots.",
 "All251 individual private row proof texts and their complete checked_rows assembly match the actual tree and predecessor API.",
 "The34 cut roots consist of27 of the32 original M six-prefixes and7 additional S six-prefixes. The rank bound is6.",
 "The six-column numeric transport is a new private adaptation of an accepted five-column induction, with eleven exact forward/inverse replacements; it is not relabeled as an already compiled theorem.",
 "The new width lemma excludes target width6 using the three actual reflected equalities q0=q5, q1=q4, q2=q3. It does not assume an odd center or an unrelated position bound.",
 "The target width at least7 forces the actual predecessor width at least6 under either nextWidth clock, so the accepted six-prefix inverse API has all its domain premises.",
 "The canonical predecessor is joined to the same numeric successor by the accepted exact column-agreement API; the rank induction advances on the original orbit time.",
 "Public time at least7 contradicts the certified rank at most6; no fixed-width realization or eventual-history claim is inferred.",
 "The complete actual24 caller interface and entire parent return survive as a literal first conjunction, including both F5=6 and F5=15 alternatives.",
 "The new conclusion reuses exactly the existing J/K/M/S witnesses and every old record, including the full t-9 S canonical witness, both clocks and the complete six-column S to M relation.",
 "Current L>=17 and the accepted numeric width bound supply the internal age needed at t-8 and t-9; no extra time, width, future coefficient or public premise is added.",
 "All16 prior M five-prefix alternatives and both M5=6/15 choices are checked through the complete32 fixed six-prefix inverse rows.",
 "Exactly six correlated M/S pairs survive these necessary exclusions, representing five distinct M prefixes; no missing pair is silently discarded.",
 "The growing M1=2 family keeps both S5=9 and S5=18, the same S carry1 and N=P+1. The four M1=11 pairs retain S nongrowth and P=N.",
 "Clock selection uses actual S0=9 versus5 and the retained old clock records; no G/F or M/S carry identification is invented.",
 "M-back6 remains unassigned. The six-prefix table adds no unproved current cut equality or future A-history constraint.",
 "The generic audit literally expands all34 cut roots. The actual audit retains the full old expansion and expands the fresh16-row M table and exact six-pair table.",
 "Both full public headers, all argument names/order, complete imported examples and exact endpoint axiom-print suffixes are retained in the report.",
 "The current author builder and1687+23 report reproduce byte-for-byte. This DATA reproduction is separate from the independent certificate and composition checks.",
 "Two reviewer-only harness assertions were corrected: the rank-row object is read through nodes, and a Foundation expected substring now uses the actual unchanged spacing. Both failed programs and errors are retained; no source or contract changed.",
 "Native elaboration, kernel checking, resource behavior and original admission remain pending. The independently frozen15-module/full18 native closure is unchanged."
];
const endpointTable=[["generic",gs,ga,g,gx,gmeta],["actual",as,aa,a,ax,ameta]].map(([kind,src,aud,sg,ex,md])=>({kind,module:md.module,endpoint:md.endpoints[0].fully_qualified_name,argument_count:md.public_argument_counts[0],argument_names:md.endpoints[0].argument_names,source:U.pin(src),audit:U.pin(aud),complete_public_header:sg.header,complete_public_return:sg.result,complete_literal_audit:aud}));
const certificate={...math};delete certificate.checks;
return{schema:"p196-independent-third-six-prefix-history-source-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,failed:0,findings_count:findings.length,packet:packetPin,generic:{module:gmeta.module,source:U.pin(gs),audit:U.pin(ga)},actual:{module:ameta.module,source:U.pin(as),audit:U.pin(aa)},parent_review:parentReviewPin,parent_review_reexecuted:false,full_endpoint_table:endpointTable,checks,findings:findings.map((text,i)=>({id:i+1,text})),independent_fixed_certificate:certificate,numeric_transport:{forward_inverse_exact:true,recipes:transportRecipes,original:U.pin(rankOriginal),current:U.pin(changed),new_width_proof:gd.conflict_width_seven.text},author_reproduction:{checks:author.checks_passed,findings:author.findings_count,report:U.pin(authorRaw),six_outputs_whole_exact:true},reviewer_history:input.review_history,qualification:input.scope};
};
