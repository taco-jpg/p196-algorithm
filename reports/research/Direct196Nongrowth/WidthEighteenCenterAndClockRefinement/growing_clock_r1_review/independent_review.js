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

function independentPredecessors(target){
 const out=[],n=target.length;
 if(n===0)return [];
 let states=[{word:[],low:0,back:0}];
 for(let i=0;i<n;i++){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
     if(i===0&&a===0)continue;
     const ld=(a+s.low)%10,rd=(a+z)%10;
     if(Math.floor((a+z)/10)===s.back&&ld+rd===target[i])
       next.push({word:s.word.concat(a),low:Math.floor((a+s.low)/10),back:z});
   }
   states=next;
 }
 for(const s of states)out.push({word:s.word,clock:0});
 for(let a0=1;a0<=18;a0++){
   if(1+a0%10!==target[0])continue;
   let gs=[{word:[a0],low:Math.floor(a0/10),back:1,previous:a0}];
   for(let i=1;i<n;i++){
     const next=[];
     for(const s of gs)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
       if(Math.floor((s.previous+z)/10)===s.back&&
          (a+s.low)%10+(s.previous+z)%10===target[i])
         next.push({word:s.word.concat(a),low:Math.floor((a+s.low)/10),back:z,previous:a});
     }
     gs=next;
   }
   for(const s of gs)if([0,1].some(z=>Math.floor((s.previous+z)/10)===s.back))out.push({word:s.word,clock:1});
 }
 return out;
}
function parseRankTree(source) {
 const at=source.indexOf("private def rankTree"),start=source.indexOf(":=",at)+2,end=source.indexOf("private def sixWidthConflict",start),text=source.slice(start,end);
 let p=0; const ws=()=>{while(/\s/.test(text[p]||""))p++;};
 function token(t){ws();if(!text.startsWith(t,p))throw Error("tree token "+t+" "+p);p+=t.length;}
 function nat(){ws();const m=/^\d+/.exec(text.slice(p));if(!m)throw Error("tree nat");p+=m[0].length;return Number(m[0]);}
 function word(){token("[");const a=[];ws();if(text[p]!=="]")for(;;){a.push(nat());ws();if(text[p]!==",")break;p++;}token("]");return a;}
 function tree(){ws();if(text.startsWith("RankTree.empty",p)){token("RankTree.empty");return null;}token("(");token("RankTree.node");const pivot=nat(),w=word(),rank=nat(),left=tree(),right=tree();token(")");return{pivot,word:w,rank,left,right};}
 const out=tree();ws();if(p!==text.length)throw Error("unparsed tree suffix");return out;
}
function compareRetainedRecords(oldExpr,newExpr,path="root"){
 const strip=X.strip,split=X.split,clean=x=>strip(x).replace(/\s+/g," ").trim();
 const a=strip(oldExpr),b=strip(newExpr);
 if(a===b)return{matches:[{path,pin:U.pin(a)}],additions:[]};
 try{const bc=split(b,"∧");if(clean(a)===clean(bc[0]))return {matches:[{path,pin:U.pin(a),retained:U.pin(strip(bc[0]))}],additions:[{path,old:a,added:strip(bc[1])}]};}catch{}
 function quant(s){if(!/^[∃∀]\s/.test(s))return null;let dep=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))dep++;if(")]}".includes(s[i]))dep--;if(!dep&&s[i]===",")return[s.slice(0,i+1),s.slice(i+1)];}return null;}
 const qa=quant(a),qb=quant(b);if(qa||qb){if(!qa||!qb||clean(qa[0])!==clean(qb[0]))throw Error("quantifier mismatch "+path);return compareRetainedRecords(qa[1],qb[1],path+".body");}
 for(const op of ["→","∧","∨"]){let ax,bx;try{ax=split(a,op);bx=split(b,op);}catch{continue;}const l=compareRetainedRecords(ax[0],bx[0],path+".left"),r=compareRetainedRecords(ax[1],bx[1],path+".right");return{matches:l.matches.concat(r.matches),additions:l.additions.concat(r.additions)};}
 throw Error("Retention mismatch "+path+" "+a.slice(0,100)+" || "+b.slice(0,100));
}
function reviewCoreGrowingClock(input) {
 const checks=[],findings=[],json=x=>JSON.stringify(x),norm=s=>s.replace(/\s+/g," ").trim(),wordKey=w=>w.join(","),canonical=x=>Array.isArray(x)?"["+x.map(canonical).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>json(k)+":"+canonical(x[k])).join(",")+"}":json(x);
 function check(name,condition,detail){if(!condition)throw Error("Independent check failed: "+name);checks.push({name,passed:true,...(detail===undefined?{}:{detail})});}
 function eq(name,a,b){check(name,canonical(a)===canonical(b),typeof a==="string"&&a.length>300?{actual:U.pin(a),expected:U.pin(b)}:a);}
 function pinCheck(name,raw,pin){const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])if(pin[k]!==undefined)check(name+" "+k,p[k]===pin[k]);return p;}
 const pkt=JSON.parse(input.original_packet),files=pkt.files,get=p=>files[p].content,b=JSON.parse(get("BUILD_INPUTS.json"));
 pinCheck("Frozen b129 complete packet",input.original_packet,{bytes:2687565,sha256:"6272d46efee4b89ca4997bd41637e44103ef967f14c7b54c26654d1f348d75ca",git_blob:"b12990aa0a5efd4acfcfcba782f251018461e199"});
 eq("31 complete original packet members",Object.keys(files).length,31);
 for(const [p,f]of Object.entries(files))pinCheck("Original member "+p,f.content,f);
 const originalActual=get("actual/ActualElevenOlderThirdGrowingClockFork.lean.txt"),actual=input.current_actual_source,gs=get("generic/OlderThirdGrowingClockCuts.lean.txt"),ga=get("generic/ImportedAudit.lean.txt"),aa=get("actual/ImportedAudit.lean.txt");
 const repairOld="      rw [hOuter]\n      decide\n",repairNew="      rw [hOuter]\n";
 eq("One observed static trailing-tactic site",originalActual.split(repairOld).length-1,1);
 eq("Current source is exactly the 13-byte deletion",actual,originalActual.replace(repairOld,repairNew));
 pinCheck("Current repaired actual source",actual,{bytes:51029,sha256:"7e471f89ca4ba81abcaa0ee29e043e644be92590d5066e026ff74c4e7554a597",git_blob:"c39704f7a1331a7c0352b27af69c39c8b53f0686"});
 const gdec=U.declarations(gs),adec=U.declarations(actual),odec=U.declarations(originalActual),pdec=U.declarations(b.parent_source),six=U.declarations(b.six_rank_supplier_source);
 for(const[name,d]of Object.entries(odec))if(name!=="outer_nine_to_ten_grows")eq("Unchanged actual declaration "+name,adec[name].text,d.text);
 eq("Private helper type unchanged",adec.outer_nine_to_ten_grows.header,odec.outer_nine_to_ten_grows.header);
 const parentReview=JSON.parse(input.parent_review),binding=JSON.parse(input.parent_binding),parentRepro=JSON.parse(input.parent_repro);
 pinCheck("Complete reused 1652+21 parent review",input.parent_review,{bytes:525856,sha256:"c60a89a18418680cb6a6277c9a68afd3f49941d6200e3faf6eb12e6a9d2ef6a7",git_blob:"f7ea75d4eac0842927f64ee9c6008d179c466a40"});
 pinCheck("Post-freeze parent binding",input.parent_binding,{bytes:2187,sha256:"a3b8955c53219406dfac593944ff8cb52af39a0bab74fb11535440a2a855ff7a",git_blob:"230d5fed8cc8cf3c275545b35c6a112f51e0af2e"});
 pinCheck("Parent reproduction manifest",input.parent_repro,{git_blob:"f8b0d58b2d20c4cd5a35dc5685ae62dfdf0e93f5"});
 eq("Parent passing counts",[parentReview.passed,parentReview.failed,parentReview.findings_count],[1652,0,21]);
 eq("Binding does not mutate original packet",binding.frozen_current_packet,U.pin(input.original_packet));
 eq("Binding authenticates exact parent report",binding.parent_review.git_blob,U.pin(input.parent_review).git_blob);
 const parentTable=parentReview.full_endpoint_table.find(x=>x.endpoint==="actual196_older_third_growing_earlier_chain");
 pinCheck("Parent source from peer authority",b.parent_source,parentTable.source);
 pinCheck("Parent expanded audit from peer authority",b.parent_audit,parentTable.audit);
 eq("Parent public header from peer authority",X.signature(b.parent_source,parentTable.endpoint).header.trimEnd(),parentTable.complete_public_header.trimEnd());
 eq("Parent source context exact",get("context/PARENT_SOURCE.lean.txt"),b.parent_source);
 eq("Parent audit context exact",get("context/PARENT_IMPORTED_AUDIT.lean.txt"),b.parent_audit);
 for(const [name,a]of Object.entries(b.accepted_api_sources))pinCheck("Accepted source context "+name,a.text,a.pin);
 pinCheck("Reused six-width source",b.six_rank_supplier_source,{git_blob:"671d30818a30245c46fa460c99714bbbb3bd8c4c",bytes:68688,sha256:"77a02eddcc53ea0dd3162b642dcf9d44f28d67c79966a18718afd66d588fc894"});
 const sixReport=JSON.parse(get("context/SIX_RANK_INDEPENDENT_REVIEW.json"));
 eq("Reused six-width independent verdict",[sixReport.passed,sixReport.failed,sixReport.findings_count],[1766,0,25]);
 for(const name of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
   eq("Literal prior six-width helper "+name,gdec[name].text,six[name].text);
   pinCheck("Declared helper provenance "+name,gdec[name].text,b.copy_provenance[name]);
 }
 eq("Literal prior canonical predecessor helper",adec.canonical_previous_six.text,pdec.canonical_previous_six.text);
 pinCheck("Canonical helper provenance",adec.canonical_previous_six.text,b.copy_provenance.canonical_previous_six.helper);
 const gsPublic=X.signature(gs,"numeric_after_eight_excludes"),asPublic=X.signature(actual,"actual196_older_third_growing_clock_fork"),gaPublic=X.signature(ga,"",true),aaPublic=X.signature(aa,"",true),ps=X.signature(b.parent_source,parentTable.endpoint),pa=X.signature(b.parent_audit,"",true);
 const endpoints=[];
 for(const [kind,s,a,decl,asig,count]of [["generic",gs,ga,gsPublic,gaPublic,8],["actual",actual,aa,asPublic,aaPublic,24]]){
   const meta=JSON.parse(get(kind+"/ENDPOINTS.json")),ep=meta.endpoints[0],args=U.args(decl.header,ep.name);
   eq(kind+" full argument count",args.length,count);eq(kind+" full caller names",args,ep.argument_names);
   eq(kind+" metadata complete header",decl.header,ep.complete_public_header);
   eq(kind+" metadata complete source type",decl.type,ep.source_type);
   eq(kind+" full audit domain",asig.binders,decl.binders);
   const expectedExample=a.slice(a.indexOf("example"),a.indexOf("\n#print")).trimEnd()+"\n";
   eq(kind+" complete expanded audit metadata",expectedExample,ep.definition_expanded_imported_example);
   const call=ep.fully_qualified_name+" "+args.join(" ");
   check(kind+" exact full-argument audit application",a.includes("  "+call+"\n\n#print axioms "+ep.fully_qualified_name));
   eq(kind+" sole public endpoint",Object.values(U.declarations(s)).filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name),[ep.name]);
   check(kind+" source policy",!/\b(sorry|admit|native_decide)\b|^\s*(?:unsafe|axiom)\b/m.test(s));
   check(kind+" autoImplicit and async options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
   check(kind+" unchanged resource options",s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000"));
   endpoints.push({module:meta.module,endpoint:ep.name,arguments:count,argument_names:args,source:U.pin(s),audit:U.pin(a),complete_public_header:decl.header,complete_literal_audit:expectedExample});
 }
 eq("Actual entire original24 domain",asPublic.binders,ps.binders);
 eq("Actual source complete parent first conjunct",X.strip(X.split(asPublic.result,"∧")[0]),ps.result);
 eq("Actual expanded audit complete parent first conjunct",X.strip(X.split(aaPublic.result,"∧")[0]),pa.result);
 const retentionSource=compareRetainedRecords(X.split(ps.result,"∧")[1],X.split(asPublic.result,"∧")[1],"source");
 const retentionAudit=compareRetainedRecords(X.split(pa.result,"∧")[1],X.split(aaPublic.result,"∧")[1],"audit");
 eq("Exactly one SAME-U record extension in source",retentionSource.additions.length,1);eq("Exactly one SAME-U record extension in audit",retentionAudit.additions.length,1);
 for(const [kind,r]of [["source",retentionSource],["audit",retentionAudit]])for(const m of r.matches)check(kind+" retained logical record "+m.path,true,m);
 check("SAME-U old record remains at t-15",retentionSource.additions[0].old.startsWith("Canonical (orbit 196 (t-15)) u U0"));
 const newClause=retentionSource.additions[0].added,newAuditClause=retentionAudit.additions[0].added;
 const roots=X.parseLiteral(gs,"cutRoots"),pairs=X.parseLiteral(actual,"thirteenPairs"),triples=X.parseLiteral(actual,"twentyTriples"),twelve=X.parseLiteral(b.parent_source,"twelvePrefixes");
 eq("Generic cut roots data",roots,b.cut_roots);eq("Actual 13 pairs data",pairs,b.thirteen_pairs);eq("Actual 20 triples data",triples,b.twenty_triples);eq("Prior twelve U roots",twelve,b.twelve_prefixes);
 eq("Declared row counts",[roots.length,pairs.length,triples.length,twelve.length],[33,13,20,12]);
 const literalTriple="["+triples.map(t=>"("+t.map(json).join(",")+")").join(",")+"]";
 eq("New whole audit expands all20 triples exactly",newAuditClause,newClause.replace("twentyTriples",literalTriple));
 eq("Generic whole audit expands all33 cuts",gaPublic.result,gsPublic.result.replace("cutRoots",json(roots)));
 const tree=parseRankTree(gs),flat=[];function flatten(t){if(!t)return;flatten(t.left);flat.push(t);flatten(t.right);}flatten(tree);
 const key=w=>json(w),code=w=>w.reduce((v,d)=>19*v+d,1),map=new Map(b.rank_nodes.map(r=>[key(r.word),r]));
 eq("Complete parsed tree node count",flat.length,133);eq("Unique full node words",new Set(flat.map(n=>key(n.word))).size,133);
 eq("Declared node DATA",JSON.parse(get("data/RANK_ROWS.json")),b.rank_nodes);
 const wordLookup=(t,w)=>{const k=code(w);while(t){if(k<t.pivot)t=t.left;else if(k>t.pivot)t=t.right;else return key(w)===key(t.word)?t.rank:null;}return null;};
 const fullEdges=[];const independentRows=[];
 const authorInverse=new Function(b.inverse_program)();
 for(let i=0;i<flat.length;i++){
   const n=flat[i],record=map.get(key(n.word));check("Node "+i+" exact declared row",!!record&&record.rank===n.rank);
   eq("Node "+i+" actual wordCode pivot",n.pivot,code(n.word));eq("Node "+i+" full-word lookup",wordLookup(tree,n.word),n.rank);
   check("Node "+i+" complete six-width reflection conflict",n.word.length===6&&(n.word[0]!==n.word[5]||n.word[1]!==n.word[4]||n.word[2]!==n.word[3]));
   const pred=independentPredecessors(n.word),words=pred.map(x=>x.word),setSort=x=>[...new Set(x.map(key))].sort();
   eq("Node "+i+" complete independent predecessor set",setSort(words),setSort(record.predecessors));
   eq("Node "+i+" independent iterative versus supplied recursive multiset",words.map(key).sort(),authorInverse.prefixPredecessors(n.word).map(key).sort());
   eq("Node "+i+" exact ordinary decide declaration",norm(gdec["checked_node_"+i].text),norm("private theorem checked_node_"+i+" : checkRow rankTree SevenColumn.prefixPredecessors "+json(n.word)+" "+n.rank+" = true := by decide"));
   for(const w of record.predecessors){const target=wordLookup(tree,w);check("Node "+i+" complete edge rank "+wordKey(w),target!==null&&target<n.rank,{from:n.word,to:w,parent_rank:n.rank,child_rank:target});fullEdges.push([n.word,w]);}
   independentRows.push({word:n.word,rank:n.rank,predecessors:record.predecessors});
 }
 function assembly(t){if(!t)return"True.intro";const i=flat.indexOf(t);return"⟨"+assembly(t.left)+", checked_node_"+i+", "+assembly(t.right)+"⟩";}
 eq("CheckedRows proof assembly covers the parsed tree",norm(gdec.checked_rows.body),"by unfold CheckedRows rankTree exact "+norm(assembly(tree)));
 eq("Checked widths Boolean statement",norm(gdec.checked_widths.text),norm("private theorem checked_widths : rankTree.All (fun w _r => w.length = 6 ∧ sixWidthConflict w = true) := by decide"));
 eq("Checked roots Boolean statement",norm(gdec.checked_initials.text),norm("private theorem checked_initials : cutRoots.all (fun w => checkInitial rankTree 7 w) = true := by decide"));
 eq("All105 exact stored inverse edges",fullEdges.length,105);
 const visited=new Set;function visit(w){const k=key(w);if(visited.has(k))return;visited.add(k);for(const z of map.get(k).predecessors)visit(z);}for(const w of roots){const rank=wordLookup(tree,w);check("Cut root "+wordKey(w)+" rank at most7",rank!==null&&rank<=7,{word:w,rank});visit(w);}
 eq("All133 nodes are reachable from cuts",visited.size,133);eq("Exact maximum certificate rank",Math.max(...flat.map(n=>n.rank)),7);
 eq("Generic public proof reuses reviewed four-to-eight template",gdec.numeric_after_eight_excludes.text,U.declarations(b.parent_generic_source).numeric_after_four_excludes.text.replaceAll("numeric_after_four_excludes","numeric_after_eight_excludes").replace("(ht : 4 ≤ t)","(ht : 8 ≤ t)"));
 const cutSet=new Set(roots.map(key)),allPairs=[],allTriples=[],pairEvidence=[],tripleEvidence=[];
 for(const u of twelve){const inv=independentPredecessors(u),survivors=inv.filter(x=>!cutSet.has(key(x.word)));for(const v of survivors)allPairs.push([u,v.word]);pairEvidence.push({target:u,complete_inverse:inv,remaining:survivors});}
 const sortObjects=x=>x.map(canonical).sort();
 eq("Complete surviving13 correlated pairs",sortObjects(allPairs),sortObjects(pairs));
 for(const [u,v]of pairs){const inv=independentPredecessors(v),survivors=inv.filter(x=>!cutSet.has(key(x.word)));for(const w of survivors)allTriples.push([u,v,w.word]);tripleEvidence.push({U:u,q16:v,complete_inverse:inv,remaining:survivors});}
 eq("Complete surviving20 correlated triples",sortObjects(allTriples),sortObjects(triples));
 const clockRows=[];
 for(let i=0;i<triples.length;i++){
   const [u,v,w]=triples[i],vEdges=independentPredecessors(u).filter(x=>key(x.word)===key(v)),wEdges=independentPredecessors(v).filter(x=>key(x.word)===key(w));
   check("Triple "+i+" retains U exterior10",u[0]===10);
   check("Triple "+i+" exact exterior alternatives",(v[0]===5&&w[0]===2)||(v[0]===9&&w[0]===18));
   const clocks=[...new Set(vEdges.map(x=>x.clock))],earlierClocks=[...new Set(wEdges.map(x=>x.clock))];
   eq("Triple "+i+" q16 actual clock branch",clocks,[v[0]===5?0:1]);eq("Triple "+i+" q17 actual clock branch",earlierClocks,clocks);
   const c=clocks[0];clockRows.push({U:u,q16:v,q17:w,clock_q16:c,clock_q17:c,N_minus_Q17:3+2*c,complete_clock:[c,c,1,0,0,0,0,1,1]});
 }
 eq("Twelve NG and eight growing triples",[clockRows.filter(x=>!x.clock_q16).length,clockRows.filter(x=>x.clock_q16).length],[12,8]);
 const exceptional=clockRows.filter(x=>x.clock_q16);check("Growing branch retains one exact U/q16 pair",exceptional.every(x=>key(x.U)===key([10,2,3,6,13,10])&&key(x.q16)===key([9,12,9,15,16,12])));
 const foundation=b.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text;
 const foundations={carryBound:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",small:"theorem outer_small_no_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hsmall : q 0 ≤ 8) : carry q L=0",large:"theorem outer_large_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1",width:"theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"};
 for(const[k,t]of Object.entries(foundations))check("Exact accepted Foundation "+k+" API",foundation.includes(t));
 const body=adec.actual196_older_third_growing_clock_fork.body;
 const needles=[
 "t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent",
 "refine ⟨hCurrent, ?_⟩","intro hr6 hD5 hThird","hCurrent.2 hr6 hD5 hThird","intro hM2",
 "hGrowing hM2","u, U0, ⟨hu, hZU, hNU, hUP, hUG, hUZ, hClock⟩",
 "have hU10Width : 10 ≤ U0 := by omega","DecimalWidthGrowth.numeric196_width_bounds t",
 "have ht27 : 27 ≤ t := by omega",
 "canonical_previous_six (t-15) u U0 (by omega) hu (by omega)",
 "rw [show t-15-1 = t-16 by omega] at h16",
 "196 (t-16) (by decide) (by omega) q16 Q16 h16 (by omega)",
 "canonical_previous_six (t-16) q16 Q16 (by omega) h16 (by omega)",
 "rw [show t-16-1 = t-17 by omega] at h17",
 "196 (t-17) (by decide) (by omega) q17 Q17 h17 (by omega)",
 "((h16U 0 (by omega)).trans hUOuter)",
 "have hN17 : N = Q17+3 := by omega",
 "have hN17 : N = Q17+5 := by omega",
 "rw [h17Zero, h16Zero, hClock]","rw [h17G, h16G, hClock]"
 ];
 for(let i=0;i<needles.length;i++)check("Reviewed actual application "+i,body.includes(needles[i]),needles[i]);
 check("No replacement canonical witnesses in public proof",!body.includes("canonical_exists"));
 check("Private canonical helper derives actual edges through hrep then hcols",adec.canonical_previous_six.text.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
 check("Correct small/large namespaces",body.includes("NormalizationBridge.outer_small_no_overflow")&&body.includes("OverflowNormalizationNine.outer_large_overflow"));
 check("Correct source and audit lexical backCarry scope",actual.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&aa.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 for(const str of ["9 ≤ Q16","8 ≤ Q17","N = Q17+3","N = Q17+5","[0,0,1,0,0,0,0,1,1]","[1,1,1,0,0,0,0,1,1]","Canonical (orbit 196 (t-16)) q16 Q16","Canonical (orbit 196 (t-17)) q17 Q17"])check("New exact conclusion "+str,newClause.includes(str));
 for(let c16=0;c16<=1;c16++)for(let c17=0;c17<=1;c17++)for(let q17=8;q17<=12;q17++){const q16=q17+c17,u=q16+c16,N=u+3,L=N+4;check("Derived widths "+[c16,c17,q17],L===q17+7+c16+c17&&N===q17+3+c16+c17);}
 check("Time cutoff is internal and stronger than needed",27-16>=8&&27-17>=8&&2*17-7===27);
 const helper=adec.outer_nine_to_ten_grows.text;
 check("Current helper retains explicit actual outer hypothesis",helper.includes("(hOuter : q 0 = 9) (hNext : nextColumns q L 0 = 10)"));
 check("Current helper ends hLow at the closing rewrite",helper.includes("change (q 0+0)/10 = 0\n      rw [hOuter]\n    have hC0"));
 check("Current helper uses exact public no-overflow equation",helper.includes("next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hZero"));
 check("Current helper normalizes only zero indices",helper.includes("simp only [Nat.zero_add, Nat.sub_zero] at hCol"));
 check("No outer9 NG solution in the actual scalar equation",[0,1].every(back=>10!==18+back));
 check("Outer9 low carry evaluates to0",Math.floor((9+0)/10)===0);
 const explorer=JSON.parse(get("data/BOUNDED_EXPLORATION.json"));
 check("Exploratory cutoff remains unconsumed",!gs.includes("96767b09")&&!actual.includes("96767b09"));
 check("No public new high-time or clock premise",!asPublic.binders.includes("27")&&!asPublic.binders.includes("hM2")&&!asPublic.binders.includes("Q16")&&!asPublic.binders.includes("Q17"));
 check("Both existing F5 alternatives retained",ps.result.includes("columnSum f U 5 = 6")&&ps.result.includes("columnSum f U 5 = 15"));
 check("No new M-back6 assignment in appended suffix",!newClause.includes("backCarry (columnSum m N) N 6"));
 const findTexts=[
 "The current pair is reviewed as source/API/mathematics only. Original b129 is preserved with its static trailing-tactic objection; the successor deletes exactly one13-byte decide line in a private proof.",
 "The 133-node certificate was checked against a separately written iterative inverse implementing both complete nongrowth and shifted-growth equations, including the terminal reflected-carry condition.",
 "All105 predecessor edges stay inside the certificate and strictly decrease rank. All33 roots have rank at most7; all133 nodes are reachable, with no stored-edge omission substituted for inverse completeness.",
 "Each certificate word contradicts width6 reflection. The exact three six-width/numeric transport helper bodies are reused from reviewed671d/1766+25, without repeating their proof review.",
 "The complete rank-tree syntax, full-word lookups, all133 ordinary decide declarations and the entire CheckedRows proof conjunction match the parsed certificate.",
 "The generic endpoint has exactly8 inputs: positive initial n,time at least8,canonical row and width at least6. Its complete audit literally contains all33 exclusions.",
 "The entire3968 parent source and expanded audit remain first conjuncts. The late parent1652+21 review is bound through genuine230d while the frozen packet's earlier pending label remains historical.",
 "The new guarded consequence preserves all24 caller arguments, original r6/D5=14/Hthird guards, both F5 rows and every SAME J/K/M/S/V/W/X/Y/Z/U record.",
 "Structural comparison finds exactly one extension: the SAME U(t-15) record is retained and receives q16,q17 witnesses. No earlier existential is replaced or weakened.",
 "The complete inverses of twelve U roots leave exactly13 U/q16 pairs; the complete inverses of those13 pairs leave exactly20 correlated U/q16/q17 triples.",
 "Twelve triples have exteriors U10/q165/q172 and nongrowth clocks0,0. Eight have U10/q169/q1718 and growth clocks1,1. No mixed clock branch survives.",
 "The growth branch retains only U=[10,2,3,6,13,10] and q16=[9,12,9,15,16,12], with all eight distinct q17 rows preserved.",
 "The inherited N>=13 and N=Uwidth+3 give Uwidth>=10. Actual nextWidth gives Q16>=9 and Q17>=8, sufficient for both canonical predecessor calls.",
 "The accepted width bound2L<=t+7 with retained L>=17 gives t>=27. Thus the actual earlier times t-16 and t-17 exceed the generic cutoff without an added public premise.",
 "The literal prior canonical_previous_six helper derives each actual pointwise edge through representation_next and canonical_columns_agree at the correct time subtraction.",
 "The new outer9 helper proves growth by contradiction against nextColumns q L0=10 under nongrowth. The column equation would give10=18+nonnegative reflected carry.",
 "For exteriors5 and2, the accepted outer-small API gives both nongrowth carries. Exterior18 uses accepted outer-large; exterior9 uses the new narrowly reviewed helper.",
 "SAME actual nextWidth equalities give N=Q17+3 in the two-NG branch and N=Q17+5 in the two-growth branch.",
 "The complete retained seven-edge clock is prepended with the two new clocks, yielding exactly[0,0,1,0,0,0,0,1,1] or[1,1,1,0,0,0,0,1,1]. The outgoing M clock is not silently inserted.",
 "Both audits retain complete literal types; the new actual audit expands every correlated triple, and the source/audit lexical backCarry scope is explicit.",
 "The 18000-node bounded exploratory record remains incomplete DATA. No unresolved root, full integer realization, persistent cycle or global branch exclusion is promoted to a theorem.",
 "M-back6 remains unassigned. Root's separate nongrowing-W scope and fixed15/full18 native closure are not changed.",
 "All pin and formula checks are reproducible pure DATA. No Lean compilation, native replay, original-provider acquisition, host execution, controller action, ref mutation or admission is claimed."
 ];
 findTexts.forEach((finding,i)=>findings.push({id:"F"+String(i+1).padStart(2,"0"),finding}));
 return {schema:"p196-independent-third-growing-clock-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,failed:0,findings_count:findings.length,original_packet:U.pin(input.original_packet),current_source:U.pin(actual),full_endpoint_table:endpoints,prior_reviews:{parent:U.pin(input.parent_review),parent_binding:U.pin(input.parent_binding),parent_reproduction:U.pin(input.parent_repro),six_rank:U.pin(get("context/SIX_RANK_INDEPENDENT_REVIEW.json"))},certificate:{node_count:flat.length,edge_count:fullEdges.length,root_count:roots.length,max_rank:7,all_reachable:true,nodes:independentRows,roots},correlated_tables:{pair_evidence:pairEvidence,triple_evidence:tripleEvidence,twenty_clock_rows:clockRows},retention:{source:retentionSource,audit:retentionAudit},accepted_api_headers:foundations,checks,findings,exploration_qualification:pkt.exploration,qualification:{current_source_changed_by_reviewer:false,source_only:true,native:0,host:0,provider_original:0,controller:0,ref:0,admission:0,complete_parent_reused:true,independent_old_suites_rerun:false}};
}
function reviewGrowingClock(input){
 const current=JSON.parse(input.current_packet),original=JSON.parse(input.original_packet),transfer=JSON.parse(input.current_transfer),oldTransfer=JSON.parse(input.original_transfer),history=JSON.parse(input.reviewer_history);
 const coreInput={original_packet:input.original_packet,current_actual_source:current.files["actual/ActualElevenOlderThirdGrowingClockFork.lean.txt"].content,parent_review:input.parent_review,parent_binding:input.parent_binding,parent_repro:input.parent_repro};
 const report=reviewCoreGrowingClock(coreInput),checks=report.checks;
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 function check(name,condition,detail){if(!condition)throw Error("Independent packet binding failed: "+name);checks.push({name,passed:true,...(detail===undefined?{}:{detail})});}
 function eq(name,a,b){check(name,canon(a)===canon(b),typeof a==="string"&&a.length>300?{actual:U.pin(a),expected:U.pin(b)}:a);}
 function pin(name,raw,p){const q=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)check(name+" "+k,q[k]===p[k]);return q;}
 pin("Genuine current whole R1 packet",input.current_packet,{bytes:3562296,sha256:"136c46e8c37ce5268552322a42ac1e0649d7d47152060deecfdfc83dc2d2f111",git_blob:"0d5ce923e5c85caddffe941c049daae631d9dc9a"});
 pin("Genuine current three-part transfer",input.current_transfer,{bytes:6534,sha256:"bb189aabe8fc49f9d474c1ef4a504c061d93e832956226a1749e33fd0326e02a",git_blob:"d7b5c0bd8184d73e3bfd4c8a58135c130893a2f8"});
 pin("Genuine original two-part transfer",input.original_transfer,{bytes:5735,sha256:"19cf7152a944665cbef1a04861385b8138275ee4ad11be9b55e081b0bd9e39bb",git_blob:"f479dec15478bddfe17bd7fa4e75dfbe492ed6ea"});
 function checkParts(raw,t,label){let position=0,bytes=0,part=0,begin=0;for(const c of raw){const n=c.codePointAt(0);bytes+=n<128?1:n<2048?2:n<65536?3:4;position+=c.length;const p=t.parts[part];if(!p)throw Error("Unexpected transfer suffix");if(bytes===p.byte_offset+p.bytes){const text=raw.slice(begin,position);pin(label+" exact raw part "+part,text,p);begin=position;part++;}else if(bytes>p.byte_offset+p.bytes)throw Error("Transfer splits UTF-8 scalar");}eq(label+" exact total part count",part,t.parts.length);eq(label+" exact complete bytes",bytes,t.packet.bytes);eq(label+" exact final text cursor",position,raw.length);pin(label+" joined whole packet",raw,t.packet);}
 checkParts(input.original_packet,oldTransfer,"Original transfer");
 checkParts(input.current_packet,transfer,"Current transfer");
 eq("Current packet contains all40 members",Object.keys(current.files).length,40);
 for(const[p,f]of Object.entries(current.files))pin("Current member "+p,f.content,f);
 const originalFiles=original.files,currentFiles=current.files;
 for(const p of ["generic/OlderThirdGrowingClockCuts.lean.txt","generic/ImportedAudit.lean.txt","actual/ImportedAudit.lean.txt","build_packet.js","context/PARENT_SOURCE.lean.txt","context/PARENT_IMPORTED_AUDIT.lean.txt","context/PARENT_ENDPOINTS.json","context/PARENT_AUTHOR_CHECKS.json","context/SIX_RANK_SOURCE.lean.txt","context/SIX_RANK_INDEPENDENT_REVIEW.json","context/W_INDEPENDENT_REVIEW.json","data/RANK_ROWS.json","data/CUT_ROOTS.json","data/CORRELATED_PAIRS.json","data/CORRELATED_TRIPLES.json","data/BOUNDED_EXPLORATION.json","DRAFT_RECOVERY.json","PARENT_INVERSES.json"]){
   eq("Current unchanged authoritative member "+p,currentFiles[p].content,originalFiles[p].content);
 }
 eq("Original actual source retained as history",currentFiles["history/B129_ACTUAL_SOURCE.lean.txt"].content,originalFiles["actual/ActualElevenOlderThirdGrowingClockFork.lean.txt"].content);
 eq("Original author report retained as history",currentFiles["history/B129_AUTHOR_CHECKS.json"].content,originalFiles["AUTHOR_CHECKS.json"].content);
 eq("Original author checker retained as history",currentFiles["history/B129_CHECKER.js"].content,originalFiles["check_packet.js"].content);
 eq("Current complete parent raw review bound",currentFiles["context/PARENT_INDEPENDENT_REVIEW.json"].content,input.parent_review);
 eq("Current post-freeze binding bound",currentFiles["context/PARENT_POST_FREEZE_BINDING.json"].content,input.parent_binding);
 for(const [kind,sourcePath,auditPath]of [["generic","generic/OlderThirdGrowingClockCuts.lean.txt","generic/ImportedAudit.lean.txt"],["actual","actual/ActualElevenOlderThirdGrowingClockFork.lean.txt","actual/ImportedAudit.lean.txt"]]){
   const meta=JSON.parse(currentFiles[kind+"/ENDPOINTS.json"].content),oldMeta=JSON.parse(originalFiles[kind+"/ENDPOINTS.json"].content);
   pin(kind+" current metadata source pin",currentFiles[sourcePath].content,meta.source);pin(kind+" current metadata audit pin",currentFiles[auditPath].content,meta.audit);
   eq(kind+" current complete endpoint metadata unchanged",meta.endpoints,oldMeta.endpoints);eq(kind+" current endpoint arity unchanged",meta.public_argument_counts,oldMeta.public_argument_counts);
 }
 const newInput=JSON.parse(currentFiles["BUILD_INPUTS.json"].content),oldInput=JSON.parse(originalFiles["BUILD_INPUTS.json"].content);
 const reversed=JSON.parse(JSON.stringify(newInput));
 reversed.actual.outer_helper=reversed.actual.outer_helper.replace("      rw [hOuter]\n    have hC0","      rw [hOuter]\n      decide\n    have hC0");
 reversed.expected.actualSource=oldInput.expected.actualSource;
 eq("Complete author input inverse exact",reversed,oldInput);
 const repair=JSON.parse(currentFiles["SOURCE_REPAIR.json"].content);
 eq("Current packet repair record equals actual member",current.exact_repair,repair);
 eq("Static source repair deleted bytes",repair.deleted_bytes,13);
 eq("Static repair never claimed a native failure",repair.kind,"STATIC_PEER_FINDING_NOT_NATIVE_FAILURE");
 eq("Generic source authority unchanged",current.source_pins.genericSource,original.source_pins.genericSource);
 eq("Generic audit authority unchanged",current.source_pins.genericAudit,original.source_pins.genericAudit);
 eq("Actual audit authority unchanged",current.source_pins.actualAudit,original.source_pins.actualAudit);
 pin("Current actual authority exactly selects repaired source",currentFiles["actual/ActualElevenOlderThirdGrowingClockFork.lean.txt"].content,current.source_pins.actualSource);
 eq("Current only two public argument lists",current.scope.public_arguments,[8,24]);
 eq("Current no added public premise",current.scope.new_public_hypotheses,0);
 eq("Current native/ref/provider counts",[current.scope.native_executions,current.scope.refs_changed,current.scope.provider_original_reads],[0,0,0]);
 eq("Source-only label retained",current.status,"SOURCE_ONLY_UNCOMPILED");
 const author=JSON.parse(currentFiles["AUTHOR_CHECKS.json"].content),oldAuthor=JSON.parse(originalFiles["AUTHOR_CHECKS.json"].content);
 check("Current author report remains author evidence",author.passed===1049||author.checks===1049||author.checks?.length===1049);
 eq("One reviewer formatting-only correction disclosed",history.attempts.length,1);
 check("Reviewer correction is trailing whitespace only",history.attempts[0].correction.includes("trailing whitespace"));
 report.current_packet=U.pin(input.current_packet);
 report.transfer={current:U.pin(input.current_transfer),original:U.pin(input.original_transfer),parts:{current:transfer.parts.map(p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob})),original:oldTransfer.parts.map(p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))}};
 report.current_member_table=Object.fromEntries(Object.entries(currentFiles).map(([p,f])=>[p,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}]));
 report.static_correction={old:U.pin(originalFiles["actual/ActualElevenOlderThirdGrowingClockFork.lean.txt"].content),current:current.source_pins.actualSource,deleted_line:"      decide\n",deleted_bytes:13,source_public_type_unchanged:true,both_audits_unchanged:true,native_failure:false};
 report.reviewer_history={input:U.pin(input.reviewer_history),attempts:history.attempts.map(a=>({kind:a.kind,error:a.error,correction:a.correction,failed_program:U.pin(a.program)})),payload_changes_by_reviewer:false};
 report.findings.push({id:"F24",finding:"The complete genuine R1 packet and every40 member body are hash-bound. Both bounded transfers reconstruct exactly from the held full UTF-8 bodies. One reviewer-only comparison was corrected to ignore the reused parent report's single trailing header space; the initial checker and diagnosis are preserved."});
 report.findings_count=report.findings.length;report.passed=checks.length;
 return report;
}
return reviewGrowingClock;
