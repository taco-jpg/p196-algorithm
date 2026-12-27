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

const X={signature,strip,split,project,parseLiteral,subst};
const inspectRankThree=(function(){
return function inspectRankThree(input,U,X){
 const gs=input.generic_source,as=input.actual_source,gd=U.declarations(gs),ad=U.declarations(as),parent=JSON.parse(input.parent_packet),files=Object.fromEntries(parent.files.map(f=>[f.path,f])),bi=JSON.parse(files["AUTHOR_INPUTS.json"].content),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>JSON.stringify(w);
 function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 function inverse(p){
  let no=[{word:[],low:0,back:0}];
  for(const v of p){const next=[];for(const s of no)for(let q=0;q<=18;q++)for(let z=0;z<=1;z++){
   const lo=q+s.low,hi=q+z;if(Math.floor(hi/10)===s.back&&lo%10+hi%10===v)next.push({word:[...s.word,q],low:Math.floor(lo/10),back:z});
  }no=next;}const ng=no.filter(s=>s.word[0]>0).map(s=>s.word);let gr=[];
  if(p.length&&p[0]>0&&p[0]<=10){const q0=p[0]<=9?p[0]+9:9;let states=[{word:[q0],q:q0,low:Math.floor(q0/10),back:1}];
   for(const v of p.slice(1)){const next=[];for(const s of states)for(let q=0;q<=18;q++)for(let z=0;z<=1;z++){
    const lo=q+s.low,hi=s.q+z;if(Math.floor(hi/10)===s.back&&lo%10+hi%10===v)next.push({word:[...s.word,q],q,low:Math.floor(lo/10),back:z});
   }states=next;}gr=states.filter(s=>[0,1].some(z=>Math.floor((s.q+z)/10)===s.back)).map(s=>s.word);
  }return [...ng,...gr];
 }
 const body=gd.rankTree.text.slice(gd.rankTree.text.indexOf(":=")+2),tokens=body.match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g);let cursor=0;
 function parse(){if(tokens[cursor]==="("){cursor++;const t=parse();if(tokens[cursor++]!==")")throw Error("Tree closing");return t;}if(tokens[cursor]==="RankTree.empty"){cursor++;return null;}if(tokens[cursor++]!=="RankTree.node")throw Error("Tree node");const code=+tokens[cursor++];if(tokens[cursor++]!=="[")throw Error("Tree word");const word=[];while(tokens[cursor]!=="]"){if(tokens[cursor]!==",")word.push(+tokens[cursor]);cursor++;}cursor++;const rank=+tokens[cursor++];return{code,word,rank,left:parse(),right:parse()};}
 const tree=parse(),nodes=[];function walk(t){if(!t)return;walk(t.left);nodes.push(t);walk(t.right);}walk(tree);
 const wordCode=w=>w.reduce((v,d)=>19*v+d,1);function lookup(w){const c=wordCode(w);let t=tree;while(t){if(c<t.code)t=t.left;else if(c>t.code)t=t.right;else return same(t.word,w)?t.rank:null;}return null;}
 ok("Complete51-node actual syntax parsed",cursor===tokens.length&&nodes.length===51&&new Set(nodes.map(n=>key(n.word))).size===51);
 const rows=[];for(let i=0;i<nodes.length;i++){const n=nodes[i],pred=inverse(n.word);
  ok("Exact word key "+i,n.code===wordCode(n.word));
  ok("Actual lookup same rank "+i,lookup(n.word)===n.rank);
  ok("Full accepted inverse closes every edge "+i,pred.every(w=>lookup(w)!==null&&lookup(w)<n.rank),{word:n.word,rank:n.rank,predecessors:pred});
  ok("Five-column short width conflict "+i,n.word.length===5&&(n.word[0]!==n.word[4]||n.word[1]!==n.word[3]||n.word[2]%2!==0)&&(n.word[1]!==n.word[4]||n.word[2]!==n.word[3]));
  const expected="private theorem checked_node_"+i+" :\n    checkRow rankTree SevenColumn.prefixPredecessors "+key(n.word)+" "+n.rank+" = true := by\n  decide\n";
  ok("Exact individual checked row proof "+i,gd["checked_node_"+i].text===expected);
  rows.push({word:n.word,rank:n.rank,predecessors:pred});
 }
 const assembly=t=>t?"⟨"+assembly(t.left)+", checked_node_"+nodes.indexOf(t)+", "+assembly(t.right)+"⟩":"True.intro";
 ok("Whole checked_rows assembly exact",gd.checked_rows.text==="private theorem checked_rows :\n    CheckedRows rankTree SevenColumn.prefixPredecessors := by\n  unfold CheckedRows rankTree\n  exact "+assembly(tree)+"\n");
 const cuts=X.parseLiteral(gs,"cutRoots");
 ok("Exactly17 rank<=3 cuts",cuts.length===17&&new Set(cuts.map(key)).size===17&&cuts.every(w=>lookup(w)!==null&&lookup(w)<=3)&&Math.max(...nodes.map(n=>n.rank))===3);
 const pairs=X.parseLiteral(files["generic/FirstOlderRankTwoPredecessor.lean.txt"].content,"secondPredecessorPairs"),cutSet=new Set(cuts.map(key)),survivors=pairs.filter(([,p])=>!cutSet.has(key(p)));
 ok("All18 P roots accounted for",pairs.length===18&&new Set(pairs.map(([,p])=>key(p))).size===18&&cuts.every(w=>pairs.some(([,p])=>same(w,p))));
 ok("Unique P5/K5 survivor",same(survivors,[[[6,13,13,10,14],[15,7,6,4,9]]]));
 const firstPairs=X.parseLiteral(bi.parent.generic.source,"firstPredecessorPairs"),first=firstPairs.filter(([,k])=>same(k,survivors[0][0]));
 ok("Unique J5 for actual retained K5",same(first,[[[13,7,8,2,9],[6,13,13,10,14]]]));
 const targets=X.parseLiteral(as,"sixthTargets"),sixRows=[];
 ok("Exactly four actual necessary K6 candidates",same(targets,[[6,13,13,10,14,0],[6,13,13,10,14,10],[6,13,13,10,14,1],[6,13,13,10,14,11]]));
 for(let i=0;i<targets.length;i++){const pred=inverse(targets[i]),kept=pred.filter(p=>same(p.slice(0,5),[15,7,6,4,9]));
  const expected=i===0?[[15,7,6,4,9,10]]:i===2?[[15,7,6,4,9,11]]:[];
  ok("Complete K6 inverse with fixed P5 "+i,same(kept,expected),{target:targets[i],complete_predecessors:pred,matching_prefix:kept});
  sixRows.push({K:targets[i],allP:pred,kept});
 }
 let low=0;const lows=[0];for(const q of [6,13,13,10,14]){low=Math.floor((q+low)/10);lows.push(low);}
 ok("Exact actual K low5 recurrence",same(lows,[0,0,1,1,1,1]));
 const choices=[];for(const J5 of [2,4])for(const back of [0,1]){const K5=J5/2+10*back-low;choices.push({J5,back5:back,K5});}
 ok("Four balance alternatives exact",same(choices.map(c=>c.K5),[0,10,1,11]));
 const correlated=sixRows.flatMap(r=>r.kept.map(P=>({F5:r.K[5]===0?6:15,J5:r.K[5]===0?2:4,K5:r.K[5],P5:P[5],P})));
 ok("Exactly2 guarded correlated rows",same(correlated,[{F5:6,J5:2,K5:0,P5:10,P:[15,7,6,4,9,10]},{F5:15,J5:4,K5:1,P5:11,P:[15,7,6,4,9,11]}]));
 const reachable=new Set();function visit(w){const k=key(w);if(reachable.has(k))return;reachable.add(k);const r=rows.find(x=>key(x.word)===k);if(!r)throw Error("Missing rank row");r.predecessors.forEach(visit);}cuts.forEach(visit);
 ok("All51 rows reachable from claimed17 roots",reachable.size===51);
 return{checks,rows,cut_roots:cuts,surviving_KP:survivors,surviving_JK:first,complete_six_inverse:sixRows,actual_K_low_carries:lows,guarded_correlated_rows:correlated,node_count:51,reachable_nodes:reachable.size,edge_count:rows.reduce((n,r)=>n+r.predecessors.length,0),max_rank:3,scope:"Complete fixed51-node certificate and four fixed six-prefix inverses only; no exploration of the surviving P6 histories and no native proof execution."};
};})();

return function reviewFirstRankThree(I){
 const checks=[],findings=[];
 const norm=s=>s.replace(/\s+/g,"").trim(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Independent review failed: "+id);}
 function pin(id,raw,expected){const actual=U.pin(raw);ok(id,same(actual,expected),{actual,expected});return actual;}
 function q(s){s=X.strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;if(s[i]===","&&!d)return{head:s.slice(0,i),body:s.slice(i+1).trim()};}throw Error("Quantifier boundary");}
 function includes(id,src,terms){ok(id,terms.every(t=>src.includes(t)),{required:terms});}
 function declarationHead(src,name){return X.signature(src,name).header;}
 const P=JSON.parse(I.source_packet),parent=JSON.parse(I.parent_packet),parentFiles=Object.fromEntries(parent.files.map(f=>[f.path,f])),B=JSON.parse(parentFiles["AUTHOR_INPUTS.json"].content),ctx=Object.fromEntries(B.contexts.map(c=>[c.path,c])),G=I.generic_source,A=I.actual_source,GA=I.generic_audit,AA=I.actual_audit,gd=U.declarations(G),ad=U.declarations(A);
 const expected={
 source_packet:{bytes:7373,sha256:"7eee4449144aa56189c0cf64831bf2c5e8479551b1f532af5ab89692457c47cf",git_blob:"d3d1ec220fef9ba21fe095b0500d71b855450527"},
 generic_source:{bytes:14216,sha256:"1609fd40ab913d5eae0a3876e0311c7888234bd5cb2e46c9a7dbc562fdda803d",git_blob:"a383d29d441c85446fd78356a34af308d9d32e4e"},
 generic_audit:{bytes:898,sha256:"7feadced8e3cf8eb48282874cf6e8b42ca6073d5ab3169ab9a437151ae59e734",git_blob:"462e440f63d41218bed6a10adb2067e5461e1841"},
 actual_source:{bytes:27752,sha256:"313c25ca7c85cdb7568a65aba513474a005da340b6784ad9d09974dc89ae1d43",git_blob:"f853e2a17e1f255c2846b741788ec3c0c0a6379d"},
 actual_audit:{bytes:27399,sha256:"12e48420d51a09434203ed12b0d5a84fe8969616b65c63a1388e0d7d459b5f4d",git_blob:"7a6de9218dc676a1a9bb0e8475a6f8dec2f5fd72"},
 parent_packet:{bytes:1181003,sha256:"fc39644a14787ddd9a4477a8c6ca20c555a1d5b93bada84d3df05a29ed02fade",git_blob:"75d380da939811593418ba9c1697ae6fac10e8f1"},
 parent_review:{bytes:33125,sha256:"f5938b5be67983906f345728eedbb2e8c828b528fec8956263a57ee18b8271f4",git_blob:"59097b2aa7bec53feca7ccd6e7c0f21fae74970f"},
 parent_reproduction:{bytes:2273,sha256:"9711905dda944b5ae577c9e2e1457b6fc5b6496e123c2d0b34aab8365137e8b7",git_blob:"667e139fe1baf919abafe9cdbfd2cb08c24c74b7"},
 first_actual_review:{bytes:95581,sha256:"7358ebbb95fde19757b0058c76e3817130b49cc1c84904d543a5dfc17774d4d2",git_blob:"448a775d23f4a55b7fa044173e0f5ddea8c02389"},
 accepted_rank_source:{bytes:30389,sha256:"a703efdbaca4d40590e2f0adbaa663a3d2f4b81d327c0c01fd3ff22525f4c8cb",git_blob:"85a538837b8a211fca4c8a3357781cf8473a3860"},
 accepted_certificate_source:{bytes:7753,sha256:"2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9",git_blob:"ad2f0d745b82ac796e7008894254f753ee396817"},
 author_report:{bytes:43142,sha256:"fedbb4f096f08ad9f3afb4f082f8ba4695ea62674a334148a8df3d6b912a6efc",git_blob:"0f458a38e349d2e2b8b6b8177d53f817aa49631d"},
 author_reproduction:{bytes:4490,sha256:"10d2c91699a7814c78dc442c26a910c9bfef0b0e44aca0a8c10209927ab17ea3",git_blob:"3dc6d90669649f66ce40951d605223f5bde15351"}
 };
 for(const [k,v] of Object.entries(expected))pin("Immutable input "+k,I[k],v);
 ok("Current packet is source-only two endpoints8/24",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.modules.length===2&&P.full_endpoint_count===2&&same(P.public_argument_counts,[8,24])&&P.native===false&&P.host===false&&P.provider_originals===0&&P.refs===0);
 ok("Exactly13 genuine packet members",P.files.length===13&&new Set(P.files.map(f=>f.path)).size===13&&P.files.every(f=>f.created===true&&f.whole_readback_exact===true));
 for(const [i,sk,ak] of [[0,"generic_source","generic_audit"],[1,"actual_source","actual_audit"]])for(const [kind,k] of [["source",sk],["audit",ak]])ok("Packet current "+k,["bytes","sha256","git_blob"].every(t=>P.modules[i][kind][t]===expected[k][t]));
 ok("Current packet preserves exact parent74+7 authority",P.dependencies.parent_packet===expected.parent_packet.git_blob&&P.dependencies.parent_source==="1c2e36abb180285b42d4c8fde2ccf60e9ead5256"&&P.dependencies.parent_audit==="da53bdb11283d242b282e72d0de95755a61e72a9"&&P.dependencies.reused_parent_review===expected.parent_review.git_blob&&P.dependencies.parent_review_reexecuted===false);
 for(const f of parent.files)pin("Complete retained parent member "+f.path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 for(const c of B.contexts)pin("Retained dependency body "+c.path,c.text,c.pin);
 const R=JSON.parse(I.parent_review),AR=JSON.parse(I.author_report),FR=JSON.parse(I.first_actual_review);
 ok("Prior full parent review74+7 reused only",R.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&R.checks_passed===74&&R.findings_count===7);
 ok("Distinct first-wrapper253+22 authority retained",FR.passed===253&&FR.failed===0&&FR.findings_count===22&&FR.status==="PASS_SOURCE_API_MATHEMATICS_ONLY"&&B.contexts.find(c=>c.path.includes("ActualElevenFirstOlderSixthColumn.lean")).review===expected.first_actual_review.git_blob);
 ok("Author303+24 remains author evidence",AR.passed===303&&AR.failed===0&&AR.findings_count===24&&P.author_checks.report===expected.author_report.git_blob&&P.author_checks.reproduction===expected.author_reproduction.git_blob);
 const rp=JSON.parse(I.author_reproduction);
 ok("Author complete-input transfer qualified",rp.input_parts.length===3&&rp.complete_inputs.bytes===2112502&&rp.complete_inputs.git_object_status==="COMPUTED_ONLY_PARTS_ARE_GENUINE"&&rp.expected_outputs.length===6);
 ok("Accepted31 source context binding unchanged",P.dependencies.accepted_context31_carrier==="98c6166493cf90d3bf9b4cc801612fe01043f5fd"&&P.dependencies.accepted_numeric_rank_source===expected.accepted_rank_source.git_blob);
 ok("Separate fixed15/full18/native0 scope",P.frozen_native_closure.modules===15&&P.frozen_native_closure.full_endpoints===18&&P.frozen_native_closure.unchanged===true&&I.scope.native===0&&I.scope.host===0&&I.scope.provider_originals===0&&I.scope.refs===0&&I.scope.accepted_parent_reproof===0&&I.scope.direct_later_P6_obstruction==="EXCLUDED");
 const imports=s=>Array.from(s.matchAll(/^import (\S+)$/gm),m=>m[1]);
 ok("Generic exact sole accepted rank import",same(imports(G),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 ok("Actual exact parent plus new rank import",same(imports(A),["P196.Direct196Nongrowth.ActualElevenFirstOlderRankTwo","P196.Direct196Nongrowth.FirstOlderRankThreeCuts"]));
 ok("Audit imports exact target modules",same(imports(GA),[P.modules[0].module])&&same(imports(AA),[P.modules[1].module]));
 for(const [k,s] of [["generic",G],["actual",A],["generic audit",GA],["actual audit",AA]]){
  ok(k+" strict options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  ok(k+" no unsupported proof escape",!/^\s*(?:axiom|opaque)\b/m.test(s)&&! /\b(?:sorry|admit|sorryAx|unsafe|native_decide)\b/.test(s));
 }
 ok("Generic public theorem inventory exact",same(Object.values(gd).filter(d=>!d.private&&d.kind==="theorem").map(d=>d.name),["numeric_after_four_excludes"]));
 ok("Actual public theorem inventory exact",same(Object.values(ad).filter(d=>!d.private&&d.kind==="theorem").map(d=>d.name),["actual196_first_older_rank_three"]));
 ok("Generic cutRoots remains public and proof data private",gd.cutRoots.private===false&&gd.rankTree.private===true&&Object.values(gd).filter(d=>d.name.startsWith("checked_")).every(d=>d.private));
 const GS=X.signature(G,"numeric_after_four_excludes"),AS=X.signature(A,"actual196_first_older_rank_three"),GAS=X.signature(GA,"",true),AAS=X.signature(AA,"",true),PS=X.signature(parentFiles["actual/ActualElevenFirstOlderRankTwo.lean.txt"].content,"actual196_first_older_rank_two"),PAS=X.signature(parentFiles["actual/ImportedAudit.lean.txt"].content,"",true);
 ok("Generic8 complete public binders",same(U.args(GS.header,"numeric_after_four_excludes"),["n","t","hn","ht","d","L","hd","hL"]));
 const args24=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 ok("Actual24 complete public binders",same(U.args(AS.header,"actual196_first_older_rank_three"),args24));
 ok("Actual domain identical modulo binder line breaks",norm(AS.binders)===norm(PS.binders)&&AS.binders!==PS.binders,{source_bytes:U.pin(AS.binders).bytes,parent_bytes:U.pin(PS.binders).bytes,qualification:"Grouped binder line breaks changed; complete typed domain is unchanged."});
 ok("Both imported examples retain every binder exactly",GS.binders===GAS.binders&&AS.binders===AAS.binders);
 const parentParts=X.split(AS.result,"∧"),auditParts=X.split(AAS.result,"∧");
 ok("Complete original parent return is retained",X.strip(parentParts[0])===X.strip(PS.result));
 ok("Complete original expanded parent audit is retained",X.strip(auditParts[0])===X.strip(PAS.result));

 const pt=q(X.split(PS.result,"∧")[1]),nt=q(parentParts[1]),pa=X.split(pt.body,"→"),na=X.split(nt.body,"→"),pb=X.split(pa[1],"→"),nb=X.split(na[1],"→"),pk=q(pb[1]),nk=q(nb[1]),pks=X.split(pk.body,"∧"),nks=X.split(nk.body,"∧"),pp=q(pks[1]),np=q(nks[1]),newp=X.split(np.body,"∧");
 ok("Same universal j/J",pt.head===nt.head);
 ok("Same canonical j time and antecedent",pa[0]===na[0]&&pb[0]===nb[0]);
 ok("Same existential k/K and complete old K record",pk.head===nk.head&&pks[0]===nks[0]);
 ok("Same existential p/P and complete old P record",pp.head===np.head&&X.strip(pp.body)===X.strip(newp[0]));
 const growthSource=B.contexts.find(c=>c.path.includes("ElevenOlderIncomingBranches.lean")).text;
 const tables={growth:X.parseLiteral(growthSource,"growthSources"),first:X.parseLiteral(B.parent.generic.source,"firstPredecessorPairs"),second:X.parseLiteral(parentFiles["generic/FirstOlderRankTwoPredecessor.lean.txt"].content,"secondPredecessorPairs")};
 const fmt=x=>typeof x==="number"?String(x):"["+x.map(fmt).join(",")+"]",pairFmt=x=>"["+x.map(([a,b])=>"("+fmt(a)+","+fmt(b)+")").join(",")+"]";
 ok("Three complete inherited table sizes",tables.growth.length===12&&tables.first.length===12&&tables.second.length===18);
 const expanded=parentParts[1].replaceAll("ElevenOlderIncomingBranches.growthSources","(("+fmt(tables.growth)+" : List Word) : List Word)").replaceAll("FirstOlderNongrowingPredecessor.firstPredecessorPairs","("+pairFmt(tables.first)+" : List (Word × Word))").replaceAll("FirstOlderRankTwoPredecessor.secondPredecessorPairs","("+pairFmt(tables.second)+" : List (Word × Word))");
 ok("Whole fresh actual audit is literal expansion",expanded===auditParts[1]);
 ok("No fresh finite-table alias survives audit",!/(?:growthSources|firstPredecessorPairs|secondPredecessorPairs)/.test(auditParts[1]));
 const math=inspectRankThree(I,U,X);
 checks.push(...math.checks.map(c=>({...c,id:"Finite certificate: "+c.id})));
 ok("Independent finite certificate exact claimed scope",math.node_count===51&&math.reachable_nodes===51&&math.edge_count===35&&math.max_rank===3&&P.certificate.nodes===51&&P.certificate.edges===35&&P.certificate.roots===17&&P.certificate.max_rank===3);
 ok("Generic complete literal audit exact",GS.result.replace(/\bcutRoots\b/g,"("+fmt(math.cut_roots)+" : List Word)")===GAS.result);
 includes("Generic audit applies all8 arguments",GA,["exact P196.Direct196Nongrowth.FirstOlderRankThreeCuts.numeric_after_four_excludes\n    n t hn ht d L hd hL","#print axioms P196.Direct196Nongrowth.FirstOlderRankThreeCuts.numeric_after_four_excludes"]);
 includes("Actual audit applies all24 arguments",AA,["exact P196.Direct196Nongrowth.ActualElevenFirstOlderRankThree.actual196_first_older_rank_three\n    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","#print axioms P196.Direct196Nongrowth.ActualElevenFirstOlderRankThree.actual196_first_older_rank_three"]);
 ok("Both actual scopes open DecimalZeroGap",A.includes("DecimalZeroGap")&&AA.includes("DecimalZeroGap"));
 const inverse=B.contexts.find(c=>c.path.includes("PrefixInverse.lean")).text,actualInverse=B.contexts.find(c=>c.path.includes("ActualPrefix.lean")).text,foundation=B.contexts.find(c=>c.path.includes("Foundations/Lychrel")).text,obstruction=B.contexts.find(c=>c.path.includes("PrefixObstruction.lean")).text;
 includes("Complete nongrowth inverse equations retained",inverse,["(List.range 19).flatMap fun a =>","(List.range 2).flatMap fun z =>","if carry a z = y ∧ v = lowDigit a x + lowDigit a z then","(noOverflowPred p (carry a x) z).map (a :: ·)","(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"]);
 includes("Complete growing inverse and terminal carry retained",inverse,["if carry prev z = y ∧ v = lowDigit a x + lowDigit prev z then","(overflowTailPred p a (carry a x) z).map (a :: ·)","| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []","def overflowFirst (v : Nat) : Nat := if v ≤ 9 then v + 9 else 9","if 0 < v ∧ v ≤ 10 then"]);
 includes("Actual inverse exact public prefix interface",actualInverse,["theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)","(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)","wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"]);
 includes("Accepted rank actual lookup and whole word equality",I.accepted_certificate_source,["def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1","if key < k then lookupKey left key w","else if k < key then lookupKey right key w","else if w = p then some r else none","(pred p).all (checkBelow tree r)","tree.All (fun p r => checkRow tree pred p r = true)"]);
 includes("Accepted numeric rank exact full interface",I.accepted_rank_source,["theorem numeric_time_le_rank (tree : RankTree)","(hrows : CheckedRows tree SevenColumn.prefixPredecessors)","(hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))","(n : Nat) (hn : 0 < n) (t : Nat)","Canonical (orbit n t) d L → 5 ≤ L →","lookup tree (wordPrefix (columnSum d L) 5) = some r →","t ≤ r := by"]);
 includes("Generic exact accepted numeric rank call",gd.numeric_after_four_excludes.text,["have hInitial := (List.all_eq_true.mp checked_initials)\n    (wordPrefix (columnSum d L) 5) hBad","obtain ⟨r,hRank,hBound⟩ := checkInitial_sound hInitial","have hTime := EarlierFiveAncestryCuts.numeric_time_le_rank\n    rankTree checked_rows checked_widths n hn t d L r hd hL hRank\n  omega"]);
 ok("Generic fresh premise only numeric age4 and width5",norm(GS.binders)===norm("(n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)"));
 includes("Actual parent call and same-witness extraction",ad.actual196_first_older_rank_three.text,["ActualElevenFirstOlderRankTwo.actual196_first_older_rank_two\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","refine ⟨hParent,?_⟩","obtain ⟨k,K,hOldK,p,P,hOldP⟩ := hParent.2 j J hj hFirst","have hOldKFields := hOldK","have hOldPFields := hOldP","refine ⟨k,K,hOldK,p,P,hOldP,hPPrefix,hKPrefix,hJPrefix,hPGrowth,hKP,hLP,?_⟩"]);
 const secondProjection=X.project(X.strip(pp.body),[2,2,2,2,1,2,2,2,2,1]);
 ok("hRank second-table projection exact",norm(secondProjection)===norm("(wordPrefix (columnSum k K) 5,wordPrefix (columnSum p P) 5) ∈ FirstOlderRankTwoPredecessor.secondPredecessorPairs"));
 includes("Internal time bound from SAME original current width",A,["DecimalWidthGrowth.numeric196_width_bounds t","(DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L N hd hz).1","have ht19 : 19≤t := by omega","FirstOlderRankThreeCuts.numeric_after_four_excludes\n      196 (t-8) (by decide) (by omega) p P hp (by omega)"]);
 includes("Actual accepted time/width APIs are exact",foundation,["theorem numeric196_width_bounds (K : Nat)","K+11 ≤ 4*W ∧ 2*W ≤ K+7"]);
 includes("Canonical width equality exact API",obstruction,["theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)","L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"]);
 ok("Internal19 bound numerically sufficient",9+4===13&&2*13-7===19&&19-8>=4&&X.strip(pb[0]).includes("9 ≤ J ∧ C = J+1 ∧ L = J+4"));
 includes("Unique P/K/J table applications use current actual words",A,["have hSecondPairs := hRank.2.2.2.2.1","(wordPrefix (columnSum k K) 5,wordPrefix (columnSum p P) 5)\n      hSecondPairs","obtain ⟨hKPrefix,hPPrefix⟩ := hSecondSurvivor hNoCut","(wordPrefix (columnSum j J) 5,wordPrefix (columnSum k K) 5)\n      hFirstPairs","have hJPrefix := hFirstSurvivor hKPrefix"]);
 includes("P growth uses actual outer coefficient",A,["NormalizationBridge.canonical_admissible (orbit 196 (t-8)) p P hp","have hP0 := congrArg (fun w : List Nat => w[0]!) hPPrefix","change columnSum p P 0=15 at hP0","OverflowNormalizationNine.outer_large_overflow (columnSum p P) P\n      hPAdm (by omega)"]);
 includes("Accepted outer-large theorem has no extra clock premise",foundation,["theorem outer_large_overflow (q : Nat → Nat) (L : Nat)","(ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"]);
 includes("Exact resulting width rewrites",A,["have hKP : K=P+1 := by","simpa only [nextWidth,hPGrowth,show (1:Nat) ≠ 0 by decide,ite_false]\n      using hPKWidth.symm","have hLP : L=P+5 := by omega"]);
 const refined=X.project(PS.result,[1,1,2]);
 ok("Existing conditional refinement projection preserved",norm(refined.slice(0,refined.indexOf("∀")))==="r=6→columnSumdL5=14→");
 includes("J small branch uses exact old refinement",A,["hParent.1.1.2 hr hD5 j J hj hFirst","change columnSum j J 4=9 at hJ4","rcases hJCore.2.2.2.1 with hSmall | hWrap | hLarge","have hImpossible := hWrap.1","have hImpossible := hLarge.1"]);
 includes("Both rejected J branches actually require fourth18",refined,["((columnSum j J) 4 = 18 ∧ (columnSum j J) 5 = 9","((columnSum j J) 4 = 18 ∧ 10 ≤ (columnSum j J) 5","((columnSum j J) 5 ≤ 5"]);
 includes("Both F choices and J alternatives inherited",refined,["columnSum f U 5 = 6","columnSum j J 5 = 2 ∨ columnSum j J 5 = 11","columnSum f U 5 = 15","columnSum j J 5 = 4 ∨ columnSum j J 5 = 13"]);
 for(let j=0;j<5;j++)includes("Explicit actual K index normalization "+j,A,["have hK"+j+" := congrArg (fun w : List Nat => w["+j+"]!) hKPrefix","change columnSum k K "+j+"="+[6,13,13,10,14][j]+" at hK"+j]);
 includes("Actual K low5 and reflected bound",A,["have hKLow5 : carry (columnSum k K) 5=1 := by\n    simp [carry,hK0,hK1,hK2,hK3,hK4]","have hKBack5 : backCarry (columnSum k K) K 5≤1 :=","carry_bounded (columnSum k K) K hKAdm.2.2.1 (K-5) (Nat.sub_le K 5)"]);
 includes("Accepted carry recurrence and cap",foundation,["def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10","theorem carry_bounded (q : Nat → Nat) (L : Nat)","∀ i, i ≤ L → carry q i ≤ 1"]);
 const six=X.project(X.strip(pks[0]),[2,2,2,2,2,2,2,1]);
 includes("Retained exact even sixth-column balances",six,["(columnSum j J) 5=2 →","(columnSum k K) 5+carry (columnSum k K) 5 = 1+10*backCarry (columnSum k K) K 5","(columnSum j J) 5=4 →","(columnSum k K) 5+carry (columnSum k K) 5 = 2+10*backCarry (columnSum k K) K 5"]);
 includes("Six-column actual transport is pointwise same p to k",A,["have hPKPrefixSix :","rw [hPK 0 (by omega),hPK 1 (by omega),hPK 2 (by omega),\n      hPK 3 (by omega),hPK 4 (by omega),hPK 5 (by omega)]","have hActualSix := actual_mem_prefixPredecessors\n    (columnSum p P) P 6 hPAdm (by decide) (by omega)","rw [hPKPrefixSix] at hActualSix"]);
 includes("Prefix take5 and actual inverse membership reused exactly",A,["(wordPrefix (columnSum p P) 6) hActualSix","have hPTake : (wordPrefix (columnSum p P) 6).take 5 = [15,7,6,4,9] := by","change wordPrefix (columnSum p P) 5 = [15,7,6,4,9]","exact hPPrefix","have hCorrelated := hSixImplication hPTake"]);
 includes("Both final F/J/K/P rows use same retained cases",A,["rcases hCases with hLeft | hRight","have hJTwo : columnSum j J 5=2 := by omega","have hJFour : columnSum j J 5=4 := by omega","exact Or.inl ⟨hF6,hJTwoPrefix,hKZero,hPTen⟩","exact Or.inr ⟨hF15,hJFourPrefix,hKOne,hPEleven⟩"]);
 includes("Wrong even-carry matches explicitly contradicted",A,["change columnSum k K 5=1 at hKOneValue","have hBalance := (hSix.1 hJTwo).1","change columnSum k K 5=0 at hKZeroValue","have hBalance := (hSix.2.1 hJFour).1"]);
 const freshExpected="wordPrefix (columnSum p P) 5 = [15,7,6,4,9] ∧ wordPrefix (columnSum k K) 5 = [6,13,13,10,14] ∧ wordPrefix (columnSum j J) 5 = [13,7,8,2,9] ∧ carry (columnSum p P) P = 1 ∧ K = P+1 ∧ L = P+5 ∧ (r = 6 → columnSum d L 5 = 14 → ((columnSum f U 5 = 6 ∧ wordPrefix (columnSum j J) 6 = [13,7,8,2,9,2] ∧ wordPrefix (columnSum k K) 6 = [6,13,13,10,14,0] ∧ wordPrefix (columnSum p P) 6 = [15,7,6,4,9,10]) ∨ (columnSum f U 5 = 15 ∧ wordPrefix (columnSum j J) 6 = [13,7,8,2,9,4] ∧ wordPrefix (columnSum k K) 6 = [6,13,13,10,14,1] ∧ wordPrefix (columnSum p P) 6 = [15,7,6,4,9,11])))";
 ok("Entire appended public result exactly intended",norm(X.strip(newp[1]))===norm(freshExpected));
 ok("No extra reflected P carry assigned",!newp[1].includes("backCarry")&&!newp[1].includes("carry (columnSum p P) 6"));
 ok("No subsequent P6 elimination included",math.guarded_correlated_rows.length===2&&!newp[1].includes("False"));

 findings.push(
 {id:"scope",finding:"PASS is independent source/API/mathematics review only. No Lean elaboration, kernel replay, imported audit execution, native run or original admission was performed."},
 {id:"frozen",finding:"The complete genuine metadata packet and all four current source/audit bodies are pinned. Its author303+24 evidence is kept distinct from this independent review."},
 {id:"reused_parent",finding:"The prior complete rank2 source review74+7 and first actual wrapper253+22 are reused as authorities; their accepted suites were not reexecuted."},
 {id:"certificate",finding:"The actual Lean rankTree syntax contains exactly51 nodes and35 complete predecessor edges, all reachable from the17 claimed roots. Every edge strictly decreases rank and every node has maximum rank3."},
 {id:"complete_inverse",finding:"Both nongrowth and growing inverse recurrences, including the final growing reflected carry condition, were independently evaluated for all51 fixed nodes. Stored edges alone were not used as completeness evidence."},
 {id:"lookup",finding:"Each actual tree lookup checks its full word and rank with the accepted base19 key convention. All51 individual by-decide row texts and the complete tree-shaped checked_rows assembly match."},
 {id:"width",finding:"All51 nodes satisfy the exact accepted five-column short-width conflict predicate. The accepted numeric_time_le_rank API is called without rewriting its proof."},
 {id:"age",finding:"The generic full8 theorem excludes its17 roots at numeric time at least4. The actual wrapper derives t>=19 from the SAME current canonical width and J>=9,L=J+4, so its t-8 ancestor meets the age bound internally."},
 {id:"single_five",finding:"The18 retained parent pairs lose exactly17 P5 roots. The surviving P5/K5/J5 are [15,7,6,4,9], [6,13,13,10,14], [13,7,8,2,9]."},
 {id:"domain",finding:"All24 typed caller arguments are unchanged. Three grouped binder lines are reformatted, so domain equivalence is exact modulo whitespace rather than a false claim of whole-header byte identity."},
 {id:"whole_parent",finding:"The complete original parent return is the first conjunct. The whole previous expanded audit return is likewise preserved literally after removing only redundant enclosing parentheses."},
 {id:"same_witness",finding:"The new quantified tail preserves the same universal j/J, canonical antecedent and first-family record, then the same existential k/K and p/P with their complete old records."},
 {id:"growth",finding:"The actual P outer coefficient15 invokes accepted outer_large_overflow. The actual P-to-K width equality then yields K=P+1; inherited K=J,L=J+4 yield L=P+5."},
 {id:"guard",finding:"The sixth-column strengthening remains conclusion-side under the existing r=6 and current D5=14 guards. Other r values and every older conclusion remain available."},
 {id:"j_small",finding:"Actual J4=9 rules out both retained wrap/large J branches, each of which requires J4=18. The remaining J5<=5 selects J5=2 for F5=6 or J5=4 for F5=15."},
 {id:"k_carries",finding:"The actual K prefix evaluates low carries [0,0,1,1,1,1]. The retained even-column balances with actual reflected carry<=1 yield exactly the four necessary K6 targets0,10,1,11."},
 {id:"six_inverse",finding:"The complete inverse lists of those four K6 words were independently evaluated and filtered by the SAME P5. Exactly two P6 survive, with sixth coefficients10 and11."},
 {id:"correlation",finding:"The exact two rows are (F5,J5,K5,P5sixth)=(6,2,0,10) and(15,4,1,11). Wrong row pairings contradict the respective actual even-column balance."},
 {id:"six_transport",finding:"The six pointwise P-to-K equalities use the SAME canonical witnesses and are valid from P>=8 and K=P+1. The public actual_mem_prefixPredecessors API supplies complete membership, with no invented interior hypothesis."},
 {id:"free_carry",finding:"The newly appended result assigns no P reflected carry or P-low6 value. Both surviving six-prefix alternatives remain; no full-word realization or subsequent elimination is claimed."},
 {id:"audit",finding:"The generic full8 literal audit lists all17 excluded roots. The actual full24 literal audit expands all three fresh finite tables from their exact supplier source bodies and preserves the entire inherited audit."},
 {id:"syntax",finding:"Current source and imported audit scopes include DecimalZeroGap for bare backCarry. Explicit column-index change statements and all target endpoint arguments were checked. Native elaboration remains pending."},
 {id:"source_only_dependencies",finding:"The rank2 parent and its new ancestry chain retain their source-only/native-pending status where applicable. Source review does not promote an object or compile result."},
 {id:"qualification",finding:"The broader4283-node author exploration is retained by its immutable packet pins but was not rerun or used as the proof certificate. The bounded31-source absence scan remains an author claim only."},
 {id:"independent_history",finding:"Three preliminary reviewer-printer shape/name errors are preserved as inspection-only history. None produced a source defect, changed the target, or supplied a passing review result."},
 {id:"fixed_closure",finding:"The fixed15-module/full18 native closure, Root accepted258 ledger and Direct's later two-P6 investigation are unchanged and outside this task."}
 );
 return{
 schema:"p196-first-older-rank-three-independent-source-review-v1",
 status:"PASS_SOURCE_API_MATHEMATICS_ONLY",
 reviewer:"verification_route",
 packet:expected.source_packet,
 sources:{generic:expected.generic_source,actual:expected.actual_source},
 audits:{generic:expected.generic_audit,actual:expected.actual_audit},
 public_endpoints:[
  {module:P.modules[0].module,endpoint:"numeric_after_four_excludes",arguments:8,complete_public_header:GS.header,complete_literal_audit_header:GAS.header,proof_status:"SOURCE_ONLY_UNCOMPILED"},
  {module:P.modules[1].module,endpoint:"actual196_first_older_rank_three",arguments:24,complete_public_header:AS.header,complete_literal_audit_header:AAS.header,proof_status:"SOURCE_ONLY_UNCOMPILED"}
 ],
 retained_parent:{packet:expected.parent_packet,source:U.pin(parentFiles["actual/ActualElevenFirstOlderRankTwo.lean.txt"].content),audit:U.pin(parentFiles["actual/ImportedAudit.lean.txt"].content),review:expected.parent_review,checks:74,findings:7,reexecuted:false,whole_return_preserved:true,whole_expanded_audit_preserved:true,domain:"IDENTICAL_TYPED_ARGUMENTS_MODULO_BINDER_LINE_BREAKS"},
 accepted_apis:{numeric_rank:expected.accepted_rank_source,certificate:expected.accepted_certificate_source,inverse:U.pin(inverse),actual_inverse:U.pin(actualInverse),foundation:U.pin(foundation),canonical_transport:U.pin(obstruction)},
 independent_mathematics:{node_count:math.node_count,edge_count:math.edge_count,max_rank:math.max_rank,cut_roots:math.cut_roots,complete_certificate_rows:math.rows,surviving_KP:math.surviving_KP,surviving_JK:math.surviving_JK,complete_six_inverse:math.complete_six_inverse,K_actual_low_carries:math.actual_K_low_carries,guarded_correlated_rows:math.guarded_correlated_rows},
 exact_new_result:X.strip(newp[1]),
 checks,passed:checks.length,failed:0,findings_count:findings.length,findings,
 author_evidence:{report:expected.author_report,reproduction:expected.author_reproduction,author_passed:303,author_findings:24,author_full_exploration_reexecuted:false,independent_checks_are_separate:true},
 reviewer_inspection_history:I.inspection_history,
 scope:{native:0,host:0,provider_originals:0,refs:0,old_source_reproof:0,source_correction:false,fixed_native_modules:15,fixed_full_endpoints:18,root_accepted_lane:258,direct_later_P6_exclusion:"OUTSIDE_SCOPE"},
 limitations:["Lean compilation and kernel checks have not been executed by this review.","Finite inverse prefix membership is necessary, not a claim of full-word realization.","No exclusion of the final two six-prefix rows is part of this pair."]
 };
};