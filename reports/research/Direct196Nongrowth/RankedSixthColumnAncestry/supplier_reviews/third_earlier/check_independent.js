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
return function independentlyInspectEarlier(input) {
const files=input.packet.files,bi=JSON.parse(files["BUILD_INPUTS.json"].content),gs=files["generic/OlderThirdEarlierHistoryCuts.lean.txt"].content;
const observations=[];
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function requireRow(id,ok,detail){observations.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);}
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
const start=gs.indexOf(":=",gs.indexOf("private def rankTree")),end=gs.indexOf("\ndef cutRoots",start),tokens=gs.slice(start+2,end).match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g);let at=0;
function tree(){if(tokens[at]==="("){at++;const r=tree();if(tokens[at++]!==")")throw Error("Unbalanced tree");return r;}if(tokens[at]==="RankTree.empty"){at++;return null;}
if(tokens[at++]!=="RankTree.node")throw Error("Tree token");const code=+tokens[at++];if(tokens[at++]!=="[")throw Error("Tree list");const word=[];while(tokens[at]!=="]"){if(tokens[at]!==",")word.push(+tokens[at]);at++;}at++;
const rank=+tokens[at++];return {code,word,rank,left:tree(),right:tree()};}
const root=tree();requireRow("Parsed entire actual Lean rank tree",at===tokens.length);
const nodes=[];function walk(t){if(!t)return;walk(t.left);nodes.push(t);walk(t.right);}walk(root);
const wordCode=w=>w.reduce((a,d)=>19*a+d,1),key=w=>JSON.stringify(w);
function lookup(w){const k=wordCode(w);let t=root;while(t){if(k<t.code)t=t.left;else if(t.code<k)t=t.right;else return same(t.word,w)?t.rank:null;}return null;}
requireRow("Exactly11 actual tree nodes",nodes.length===11&&new Set(nodes.map(n=>key(n.word))).size===11);
const saved=JSON.parse(files["COMPLETE_RANK_ROWS.json"].content);
const rows=[];
for(const n of nodes){
 requireRow("Actual tree key "+key(n.word),n.code===wordCode(n.word),{code:n.code});
 requireRow("Actual executable lookup "+key(n.word),lookup(n.word)===n.rank);
 const pred=inverse(n.word),declared=saved.find(r=>same(r.word,n.word));
 requireRow("Complete inverse row "+key(n.word),!!declared&&declared.rank===n.rank&&same(pred,declared.predecessors),{predecessors:pred});
 requireRow("Every complete inverse edge decreases rank "+key(n.word),pred.every(w=>lookup(w)!==null&&lookup(w)<n.rank));
 requireRow("Exact short-width exclusion predicate "+key(n.word),n.word.length===5&&(n.word[0]!==n.word[4]||n.word[1]!==n.word[3]||n.word[2]%2!==0)&&(n.word[1]!==n.word[4]||n.word[2]!==n.word[3]));
 rows.push({word:n.word,rank:n.rank,predecessors:pred});
}
const cuts=JSON.parse(/^def cutRoots : List Word := (\[.*\])$/m.exec(gs)[1]);
requireRow("Five roots with rank at most2",cuts.length===5&&cuts.every(w=>lookup(w)!==null&&lookup(w)<=2)&&nodes.every(n=>n.rank<=2));
const forks=JSON.parse(/^def forkSources : List Word := (\[.*\])$/m.exec(bi.fork_source)[1]),forkRows=[];
for(const p of forks){
 const pred=inverse(p),savedFive=bi.fixed_inputs.five_inverse.find(x=>same(x.M,p));
 requireRow("Complete fork inverse "+key(p),!!savedFive&&same(pred,savedFive.S));
 requireRow("Growing source keeps correlated target shape "+key(p),pred.every(s=>s[0]!==9||(p[1]===2&&p[2]===8&&((p[3]===5&&p[4]===6)||(p[3]===14&&p[4]===15)))));
 requireRow("Corner four alternatives "+key(p),p[2]!==17||p[3]!==14||same(p,[10,2,17,14,6])||same(p,[10,2,17,14,15])||same(p,[10,11,17,14,6])||same(p,[10,11,17,14,15]));
 forkRows.push({M:p,S:pred});
}
const survivors=forks.filter(w=>!cuts.some(c=>same(c,w)));
requireRow("Exactly13 necessary M candidates",forks.length===16&&survivors.length===13);
requireRow("Unique retained17/14 corner",same(survivors.filter(w=>w[2]===17&&w[3]===14),[[10,11,17,14,6]]));
let sixEdges=0;const sixRows=[];
for(const row of bi.fixed_inputs.six_inverse){const pred=inverse(row.M);sixEdges+=pred.length;requireRow("Six-prefix exact necessary relation "+key(row.M),same(pred,row.S));sixRows.push({M:row.M,S:pred});}
requireRow("Complete32 retained six-prefix inputs/62edges",sixRows.length===32&&sixEdges===62&&new Set(sixRows.map(r=>key(r.M))).size===32);
requireRow("Six-prefix inputs preserve both M5 choices for every16 fork",forks.every(p=>[6,15].every(d=>sixRows.some(r=>same(r.M,[...p,d])))));
const outer=[];
for(let q=1;q<=18;q++)for(let back1=0;back1<=1;back1++){const low1=Math.floor(q/10),outerCarry=Math.floor((q+back1)/10),out=q%10,backOut=(q+back1)%10,emitted=outerCarry===0?out+backOut:out+1;if(emitted===10)outer.push({q,outerCarry,low1,back1});}
requireRow("Actual output10 has exactly both claimed clocks",same(outer,[{q:5,outerCarry:0,low1:0,back1:0},{q:9,outerCarry:1,low1:0,back1:1}]),outer);
return {checks:observations,rows,cut_roots:cuts,fork_rows:forkRows,six_rows:sixRows,surviving_M:survivors,outer_clocks:outer,scope:"Fixed11 rank rows and existing16 fork prefixes only; no full-word or width search."};
};
})();
return function reviewEarlier(input){
const checks=[];
function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Independent earlier-history review: "+id);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function bind(id,raw,p){const a=U.pin(raw);ok(id,["bytes","sha256","git_blob"].every(k=>a[k]===p[k]),{actual:a,expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}});return a;}
function one(s,a,b){ok("Unique substitution "+a,s.split(a).length===2);return s.replace(a,b);}
const expectedPacket={bytes:1239700,sha256:"ffed1aaf6566b81367fabd79207fd777e5a56fc79cae12dba0e16be839684966",git_blob:"8a789165320a334f30dea8221b1b34daefc03541"};
bind("Exact genuine frozen packet",input.packet_raw,expectedPacket);
const packet=JSON.parse(input.packet_raw),files=packet.files;
ok("Exactly24 complete packet members",Object.keys(files).length===24);
for(const[path,f]of Object.entries(files))bind("Packet whole member "+path,f.content,f);
const bi=JSON.parse(files["BUILD_INPUTS.json"].content),closure=JSON.parse(input.accepted_closure_manifest_raw);
bind("Genuine exact previously sealed dependency map",input.accepted_closure_manifest_raw,{bytes:125641,sha256:"be075f1c2c2cda577848186c17045fb1ecdd332a17830956b3b1583741ce11ab",git_blob:"c72f6b7233c3eb8b051727174eafedaaf939e162"});
const accepted=Object.fromEntries(closure.accepted_copy_only_order.map(r=>[r.module,r]));
ok("Exact old31 accepted source context",closure.counts.accepted_old_modules===31&&closure.old_context.carrier.commit==="98c6166493cf90d3bf9b4cc801612fe01043f5fd");
for(const[module,record]of Object.entries(bi.accepted_api_sources)){
 ok("API source present in accepted old31 "+module,!!accepted[module]);
 bind("Accepted supplier exact "+module,record.content,accepted[module].source);
}
bind("Exact Foundation numerical and carry APIs",bi.foundation,accepted["P196.Foundations.LychrelDigitSums"].source);
bind("Exact canonical agreement supplier",input.canonical_agreement_raw,accepted["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"].source);
bind("Exact original24 accepted source",bi.original_accepted_source,accepted["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].source);
bind("Exact accepted16 fork supplier",bi.fork_source,accepted["P196.Direct196Nongrowth.OldestFiveIncomingFork"].source);
const parentReview=JSON.parse(bi.parent_independent_review);
bind("Exact previous335+22 review",bi.parent_independent_review,{bytes:205733,sha256:"a7dd42d1cfc3b09c5df4760875d7b0bdc5e34cfe77c6a66e17b95f41514e4638",git_blob:"df91270bbaf7086558df873501d096a77e84f47d"});
ok("Parent source review reused without rerun",parentReview.passed===335&&parentReview.findings_count===22);
bind("Exact current parent source",bi.parent_source,bi.authorities.parent_source);
bind("Exact corrected parent audit",bi.parent_audit,bi.authorities.parent_audit);
ok("Parent current source and expanded audit selected",U.pin(bi.parent_source).git_blob==="5f5bc7468821cf7c5b89569ed8e6ca5285811832"&&U.pin(bi.parent_audit).git_blob==="88b2b1ee4af487533ae996bded0681ecbad966c5");
ok("Raw parent review is exact packet member",bi.parent_independent_review===files["context/ParentIndependentReview.json"].content);
ok("Source parent context exact",bi.parent_source===files["context/Parent.lean.txt"].content&&bi.parent_audit===files["context/ParentImportedAudit.lean.txt"].content);
const gsrc=files[packet.modules[0].source_path].content,gau=files[packet.modules[0].audit_path].content,
 asrc=files[packet.modules[1].source_path].content,aau=files[packet.modules[1].audit_path].content;
const full=[];
for(let n=0;n<2;n++){
 const cfg=packet.modules[n],src=n?asrc:gsrc,audit=n?aau:gau,meta=JSON.parse(files[cfg.endpoints_path].content),sig=signature(src,cfg.endpoint),ex=signature(audit,"",true),decls=Object.values(U.declarations(src)).filter(d=>d.kind==="theorem"&&!d.private),names=U.args(sig.header,cfg.endpoint),expectedArgs=n?24:8;
 bind("Current source "+cfg.module,src,cfg.source);bind("Current audit "+cfg.module,audit,cfg.audit);
 ok("One whole public endpoint "+cfg.module,decls.length===1&&decls[0].name===cfg.endpoint&&meta.full_endpoint_count===1);
 ok("Exact full arity "+cfg.module,names.length===expectedArgs&&eq(meta.public_argument_counts,[expectedArgs])&&eq(cfg.public_argument_counts,[expectedArgs]));
 ok("Metadata complete public header "+cfg.module,meta.endpoints[0].complete_public_header===sig.header&&eq(meta.endpoints[0].argument_names,names));
 ok("Metadata exact full source type "+cfg.module,meta.endpoints[0].source_type===sig.type);
 ok("Audit exact all public binders "+cfg.module,ex.binders===sig.binders);
 ok("Metadata complete expanded imported example "+cfg.module,meta.endpoints[0].definition_expanded_imported_example===audit.slice(audit.indexOf("example"),audit.indexOf("\n#print")).trimEnd()+"\n");
 ok("Exact public audit application "+cfg.module,audit.includes(cfg.module+"."+cfg.endpoint+" "+names.join(" ")));
 ok("Complete fully-qualified axiom request "+cfg.module,audit.endsWith("#print axioms "+cfg.module+"."+cfg.endpoint+"\n"));
 ok("Audit sole exact module import "+cfg.module,eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[cfg.module]));
 ok("Source public theorem queried "+cfg.module,src.includes("#print axioms "+cfg.endpoint));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok("Source option "+cfg.module+"/"+opt,src.includes(opt));
 ok("No source proof bypass "+cfg.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|Lean\.ofReduceBool/.test(src));
 bind("Metadata source pin "+cfg.module,src,meta.source);bind("Metadata audit pin "+cfg.module,audit,meta.audit);
 full.push({module:cfg.module,endpoint:cfg.endpoint,fully_qualified_name:cfg.module+"."+cfg.endpoint,source:cfg.source,audit:cfg.audit,argument_count:names.length,argument_names:names,complete_public_header:sig.header,complete_literal_audit:audit});
}
const g=signature(gsrc,packet.modules[0].endpoint),a=signature(asrc,packet.modules[1].endpoint),
 ps=signature(bi.parent_source,"actual196_older_third_growing_sixth"),
 oa=signature(bi.original_accepted_source,"actual196_older_incoming_forks"),
 pa=signature(bi.parent_audit,"",true),aa=signature(aau,"",true),ga=signature(gau,"",true);
ok("Generic only accepted numeric-rank import",eq([...gsrc.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
ok("Actual only current parent and new generic",eq([...asrc.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingSixth",packet.modules[0].module]));
ok("All original24 caller binders unchanged",a.binders===ps.binders&&a.binders===oa.binders);
ok("Complete parent conclusion exact first conjunct",strip(split(a.result,"∧")[0])===strip(ps.result));
ok("Complete parent literal audit exact first conjunct",strip(split(aa.result,"∧")[0])===strip(pa.result));
const extra=strip(split(a.result,"∧")[1]),oldExtra=strip(split(ps.result,"∧")[1]),auditExtra=strip(split(aa.result,"∧")[1]),marker="∃ (m : Nat → Nat) (N : Nat),",mStart=extra.indexOf(marker),oldMStart=oldExtra.indexOf(marker);
ok("Unique M witness node in appended branch",mStart>=0&&extra.indexOf(marker,mStart+1)===-1);
ok("Whole guarded J/K prefix unchanged",extra.slice(0,mStart)===oldExtra.slice(0,oldMStart));
const mBody=extra.slice(mStart+marker.length).trim(),oldMBody=oldExtra.slice(oldMStart+marker.length).trim(),mOld=strip(split(mBody,"∧")[0]),newHistory=strip(split(mBody,"∧")[1]);
ok("Whole SAME M record retained exactly",mOld===strip(oldMBody));
const forkLiteral=/^def forkSources : List Word := (\[.*\])$/m.exec(bi.fork_source)[1];
ok("Full new audit expansion exact",auditExtra===extra.replace("OldestFiveIncomingFork.forkSources",forkLiteral));
ok("Exactly one fresh M table source occurrence",extra.split("OldestFiveIncomingFork.forkSources").length===2);
ok("All M audit tables expanded literally",!aau.includes("OldestFiveIncomingFork.forkSources"));
ok("No fresh premise for source or history",!a.binders.includes("t-9")&&!a.binders.includes("(s :")&&!a.binders.includes("columnSum d L 5"));
ok("Guard remains conclusion-side r6/D5=14/H8",extra.startsWith("r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
ok("No extra M back6 assignment",!newHistory.includes("backCarry (columnSum m N) N 6"));
ok("Both inherited F5 alternatives preserved",extra.includes("columnSum f U 5 = 6")&&extra.includes("columnSum f U 5 = 15"));
ok("Both inherited M5 alternatives preserved",mOld.includes("columnSum m N 5 = 6")&&mOld.includes("columnSum m N 5 = 15"));
ok("Exact eight generic arguments",eq(U.args(g.header,packet.modules[0].endpoint),["n","t","hn","ht","d","L","hd","hL"]));
ok("Generic actual numeric domain remains positive/age3/width5",g.binders.includes("(hn : 0 < n) (ht : 3 ≤ t)")&&g.binders.includes("(hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)"));
const math=inspectMath({packet});checks.push(...math.checks);
ok("Generic literal five roots exact imported audit",ga.result==="wordPrefix (columnSum d L) 5 ∉ "+JSON.stringify(math.cut_roots));
ok("Generic source uses complete CheckedRows relation",gsrc.includes("CheckedRows rankTree SevenColumn.prefixPredecessors"));
ok("Generic width check uses exact accepted short-width predicate",gsrc.includes("w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true"));
ok("Initial rank bound2 exact",gsrc.includes("cutRoots.all (checkInitial rankTree 2) = true"));
ok("Rank proof calls accepted numeric theorem with whole premises",gsrc.includes("EarlierFiveAncestryCuts.numeric_time_le_rank\n    rankTree checked_rows checked_widths n hn t d L r hd hL hRank"));
ok("Numeric time bound closes3<=t<=rank<=2",gsrc.includes("obtain ⟨r, hRank, hBound⟩ := checkInitial_sound hInitial")&&gsrc.includes("  omega\n\n#print"));
const rankApi=bi.accepted_api_sources["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"].content,
 certApi=bi.accepted_api_sources["P196.Agent104P620Witness.PrefixCertificate"].content,
 inverseApi=bi.accepted_api_sources["P196.Agent104P620Witness.PrefixInverse"].content,
 actualApi=bi.accepted_api_sources["P196.Agent104P620Witness.ActualPrefix"].content;
ok("Accepted numeric-rank API quantifies actual arbitrary positive n",signature(rankApi,"numeric_time_le_rank").header.includes("(n : Nat) (hn : 0 < n) (t : Nat)"));
ok("Accepted numeric-rank API returns t<=rank for exact lookup",signature(rankApi,"numeric_time_le_rank").result.includes("lookup tree (wordPrefix (columnSum d L) 5) = some r →\n      t ≤ r"));
ok("Accepted checkRow covers all executable predecessors",certApi.includes("(pred p).all (checkBelow tree r)"));
ok("Accepted lookup verifies whole stored word",certApi.includes("else if w = p then some r else none"));
ok("Accepted overflow terminal carry check present",inverseApi.includes("if (List.range 2).any (fun z => carry a z == y) then [[]] else []"));
ok("Accepted inverse combines both clocks",inverseApi.includes("(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"));
ok("Accepted actual inverse permits overlapping prefixes",signature(actualApi,"actual_mem_prefixPredecessors").header.includes("(hk : k ≤ L)"));
const declarations=U.declarations(asrc),clock=declarations.outer_ten_clocks.text,proof=declarations[packet.modules[1].endpoint].body;
ok("Actual lexical backCarry scope present in source and audit",asrc.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&aau.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ok("Only three private helper proofs added",Object.values(declarations).filter(d=>d.private&&d.kind==="theorem").map(d=>d.name).join(",")==="outer_ten_clocks,fork_corner_cases,growing_source_shape");
const clockChecks=[
 ["low0 equation", "change output q 0 + 10 * carry q 1 = q 0 at hLow"],
 ["reflected0 equation", "change backOutput q P 0 + 10 * carry q P = q 0 + backCarry q P 1 at hBack"],
 ["outer bounds", "have hBound := carry_bounded q P ha.2.2.1 P (Nat.le_refl P)"],
 ["back1 bound", "have hBack1 := backCarry_bounded q P 1 ha.2.2.1"],
 ["no-growth API", "next_column_no_overflow q P 0 ha.1 ha.2.2.2.1 hZero"],
 ["growth API", "next_column_overflow_outer q P ha.1 hOne"],
 ["growth-or-no-growth split", "have hCases : carry q P = 0 ∨ carry q P = 1 := by omega"],
 ["actual back output bounded", "have hOutBack : backOutput q P 0 ≤ 9 := output_bounded q (P-1-0)"],
 ["explicit nongrowth numeral atoms", "change nextColumns q P 0 + 10 * (carry q 1 + carry q P) =\n      2 * q 0 + 0 + backCarry q P 1 at hEmit"]
];
for(const[id,text]of clockChecks)ok("Outer actual clock proof "+id,clock.includes(text));
const proofChecks=[
 ["whole prior parent call", "ActualElevenOlderThirdGrowingSixth.actual196_older_third_growing_sixth\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
 ["whole parent first", "refine ⟨hCurrent, ?_⟩"],
 ["same witness extraction", "hCurrent.2 hr6 hD5 hThird"],
 ["same complete J/K/M records returned", "refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, ?_⟩"],
 ["original M record decomposition", "obtain ⟨hm, _hKN, _hLN, hN13, hL17, hMP, _hmG, _hMK,\n    _hMatch, _hM5, _hMNext, _hMCases⟩ := hM"],
 ["canonical current width identification", "(orbit 196 t) d z L Q hd hz"],
 ["internal time bound", "have ht19 : 19 ≤ t := by omega"],
 ["numeric M call at t-8", "196 (t-8) (by decide) (by omega) m N hm (by omega)"],
 ["numeric S call at t-9", "196 (t-9) (by decide) (by omega) s P hs (by omega)"],
 ["actual S existence", "canonical_exists (orbit 196 (t-9))\n    (orbit_positive 196 (by decide) (t-9))"],
 ["exact time successor rewrite", "rw [show t-9+1 = t-8 by omega]"],
 ["same canonical M next row", "have hmStep : Canonical (step (orbit 196 (t-9))) m N := by\n    rw [hstepSM]\n    exact hm"],
 ["actual S representation", "(orbit 196 (t-9)) s (columnSum s P) P hs (fun _ _ => rfl)"],
 ["canonical join to same M", "(step (orbit 196 (t-9))) v m (nextWidth (columnSum s P) P) N hv hmStep"],
 ["both possible widths", "have hP12 : 12 ≤ P := by\n    unfold nextWidth at hw\n    split at hw <;> omega"],
 ["correct column transport direction", "(hrep i (by omega)).symm.trans (hcols i (by omega))"],
 ["actual admissibility", "NormalizationBridge.canonical_admissible (orbit 196 (t-9)) s P hs"],
 ["exact existing five-column necessity", "actual_mem_prefixPredecessors (columnSum s P) P 5 hsAdm (by decide) (by omega)"],
 ["exact existing six-column necessity", "actual_mem_prefixPredecessors (columnSum s P) P 6 hsAdm (by decide) (by omega)"],
 ["growth target shape from original complete inverse", "(wordPrefix (columnSum s P) 5) hPred5)"],
 ["nongrowth equality orientation", "have hPN : P = N := by simpa [nextWidth, hSZ] using hw"],
 ["growth equality orientation", "have hNP : N = P+1 := by simpa [nextWidth, hSG] using hw.symm"],
 ["retained returned complete six relation", "hMNot0, hMNot1, hMNot2, hCorner, s, P, hs, hP12, hSM, hPred6,"],
 ["growth correlation returned", "exact Or.inr ⟨hS0, hSG, hNP, hSLow, hSBack, hShape hS0⟩"]
];
for(const[id,text]of proofChecks)ok("Actual proof "+id,proof.includes(text));
ok("Current width upper bound sufficient internally",bi.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&proof.includes("hL17")&&17*2-7>=19);
ok("Internal age sufficient for both rank calls",19-8>=3&&19-9>=3);
ok("Width lower13 gives12 in both clocks",13>=12&&13-1>=12);
ok("All next-column index0..5 covered by N13",Array.from({length:6},(_,i)=>i).every(i=>proof.includes("hSM "+i+" (by omega)")));
ok("Six-column relation full and same S/M",newHistory.includes("wordPrefix (columnSum s P) 6 ∈\n              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6)"));
ok("New S actual time and width retained",newHistory.includes("Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P"));
ok("Both S clock alternatives retained",newHistory.includes("columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N")&&newHistory.includes("columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1"));
for(const[i,w]of math.cut_roots.entries())ok("Exact new history exclusion "+JSON.stringify(w),newHistory.includes("wordPrefix (columnSum "+(i<3?"m N":"s P")+") 5 ≠ "+JSON.stringify(w)));
ok("M corner retains both antecedents",newHistory.includes("columnSum m N 2 = 17 → columnSum m N 3 = 14 →"));
ok("No assertion that whole words realizing finite prefixes exist",packet.fixed_certificate.full_word_realizability_claim===false&&packet.scope.no_full_word_realizability_claim===true);
const rebuilt=new Function(files["build_source.js"].content)()(bi),author=new Function(files["check_source.js"].content)()(bi,rebuilt);
for(const[k,p]of Object.entries({genericSource:packet.modules[0].source_path,genericAudit:packet.modules[0].audit_path,actualSource:packet.modules[1].source_path,actualAudit:packet.modules[1].audit_path,genericMetadataRaw:packet.modules[0].endpoints_path,actualMetadataRaw:packet.modules[1].endpoints_path}))ok("Exact author deterministic reconstruction "+k,rebuilt[k]===files[p].content);
ok("Exact complete295+22 author report reproduced",JSON.stringify(author,null,2)+"\n"===files["AUTHOR_CHECKS.json"].content&&author.passed===295&&author.findings_count===22);
const findings=[
 {id:1,topic:"Exact scope",finding:"Both exact source/audit pairs have full public8/24 interfaces. They remain source-only and uncompiled."},
 {id:2,topic:"Accepted supplier reuse",finding:"Complete inverse, actual projection, numeric rank, fork, Foundation and canonical agreement sources match the genuine accepted old31 source pins."},
 {id:3,topic:"Parent authority",finding:"The corrected15ad parent source5f5 and expanded audit88b2 match the existing335+22 review; that earlier source suite was not rerun."},
 {id:4,topic:"Whole public domain",finding:"Every original24 input is byte-identical to the immediate parent and accepted OlderForks domain; no S row, growth, future digit or D5 premise was added."},
 {id:5,topic:"Whole parent",finding:"Removing the new top-level conjunction recovers the entire exact parent return type and its literal expanded imported audit."},
 {id:6,topic:"Same witnesses",finding:"The appended result retains the exact guarded J/K prefix and complete M record before adding the new canonical S witness."},
 {id:7,topic:"Rank completeness",finding:"An independent state-transition evaluation covers all predecessors of the eleven actual Lean tree nodes, not a selected edge list. Every edge reaches a strictly smaller stored rank."},
 {id:8,topic:"Actual tree lookup",finding:"The exact tree was parsed from source. All word codes and actual search paths return the declared ranks, and every cut root is found with rank at most2."},
 {id:9,topic:"Width obligations",finding:"All eleven nodes satisfy the accepted five-prefix short-width conflict predicate. The accepted numeric theorem therefore applies to actual positive-number orbits at width at least5."},
 {id:10,topic:"Generic obstruction",finding:"The exact call gives t<=rank<=2, contradicting the public3<=t. No new Foundation-to-prefix necessity argument is introduced."},
 {id:11,topic:"M exclusions",finding:"Exactly three original16 M prefixes are excluded. Thirteen necessary candidates remain; M2=17 and M3=14 leave only[10,11,17,14,6]."},
 {id:12,topic:"Canonical age",finding:"The current canonical width bounds and retained L>=17 imply the used t>=19 internally. Both t-8 and t-9 then exceed the generic rank threshold3."},
 {id:13,topic:"Exact canonical transport",finding:"Canonical existence at t-9, the explicit time equality, representation_next and canonical_columns_agree identify the SAME retained M at t-8 with nextWidth(S)=N and all i<N output columns."},
 {id:14,topic:"Earlier width",finding:"N>=13 gives P>=12 in both nextWidth cases. Thus all five- and six-column projection calls satisfy their actual width domains."},
 {id:15,topic:"Both clocks",finding:"The exact outer coefficient10 equations have precisely S0=5/NG/low1=back1=0 or S0=9/growth/low1=0/back1=1. The growth alternative is preserved."},
 {id:16,topic:"Growing correlation",finding:"Complete inverse evaluation of all sixteen original fork prefixes verifies the growth implication M1=2,M2=8 and correlated(M3,M4)=(5,6) or(14,15)."},
 {id:17,topic:"Six-column evidence",finding:"The return type includes full necessary six-column predecessor membership for SAME S/M. Independent evaluation matches all32 retained six-prefix inputs and62 edges without claiming full-word realizability."},
 {id:18,topic:"Silent-nine exclusions",finding:"Only the two explicit S prefixes[9,12,14,18,6] and[9,12,14,18,15] are removed by the rank certificate; other growth and nongrowth cases remain."},
 {id:19,topic:"Carry freedom",finding:"Both inherited F5=6/15 and matched M5=6/15 alternatives remain. No value for M-back6 is added."},
 {id:20,topic:"Literal audit",finding:"Both audits retain all public binders and full applications; the new cut roots and fresh sixteen-row M table are expanded literally. The old parent audit is recovered exactly."},
 {id:21,topic:"Elaboration inspection",finding:"The source explicitly normalizes outer low/reflected index0 equations and the t-9 successor, and opens DecimalZeroGap for the bare backCarry uses. No bypass, native_decide or added axiom occurs."},
 {id:22,topic:"Reproduction and limit",finding:"The complete author295+22 result and all six generated source/audit/metadata outputs reproduce exactly as data. Independent checks and analytical inspection do not replace original Lean compile, same-object replay, full-type or axiom verification."}
];
return {schema:"p196-third-earlier-history-independent-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,failed:0,findings_count:findings.length,packet:expectedPacket,generic:{module:packet.modules[0].module,source:packet.modules[0].source,audit:packet.modules[0].audit},actual:{module:packet.modules[1].module,source:packet.modules[1].source,audit:packet.modules[1].audit},parent_review:U.pin(bi.parent_independent_review),parent_review_reexecuted:false,full_endpoint_table:full,checks,findings,independent_fixed_certificate:{complete_rank_rows:math.rows,cut_roots:math.cut_roots,remaining_M:math.surviving_M,outer_clocks:math.outer_clocks,five_inverse:math.fork_rows,six_inverse:math.six_rows},author_reproduction:{checks:295,findings:22,report:U.pin(files["AUTHOR_CHECKS.json"].content),whole_report_exact:true},qualification:{source_only:true,native:0,host:0,provider_original:0,controller:0,refs:0,accepted_modules_added:0,finite_inverse_scope:"Existing fixed11 certificate nodes and existing16 fork prefixes only, including their32 retained sixth-prefix alternatives; no width or full-word search."}};
};