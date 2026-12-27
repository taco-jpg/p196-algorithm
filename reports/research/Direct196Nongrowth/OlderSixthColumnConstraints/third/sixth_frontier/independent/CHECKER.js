function reviewOlderThirdSixthFrontier(input) {
  const U = (function(){const sha256=function sha256Text(s) {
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
  const checks=[], findings=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const ok=(name,condition,evidence=null)=>{
    if(!condition)throw Error("Independent check failed: "+name);
    checks.push({name,passed:true,evidence});
  };
  const packetPin={bytes:1062056,sha256:"b5b5839b80ca2a7c0cee8229492edcf7df0a5e3f8fe9aeb1341f2cfc6c8b6923",git_blob:"714dcd1ea78cc5019cee6f6c5dd8c80e735eaf48"};
  ok("Exact immutable source packet",eq(U.pin(input.packet_raw),packetPin),packetPin);
  const P=JSON.parse(input.packet_raw), F=P.files;
  const text=path=>{if(!F[path]||typeof F[path].content!=="string")throw Error("Missing complete member "+path);return F[path].content;};
  const J=path=>JSON.parse(text(path));
  const paths=Object.keys(F).sort();
  ok("Exactly23 complete packet members",paths.length===23,paths);
  for(const path of paths) {
    const raw=text(path), actual=U.pin(raw), descriptor=F[path];
    ok("Full UTF8 member pin: "+path,["bytes","sha256","git_blob"].every(k=>actual[k]===descriptor[k]),actual);
    const named=P.member_publication.members.filter(x=>x.path===path);
    ok("Unique publication descriptor: "+path,named.length===1&&["bytes","sha256","git_blob"].every(k=>actual[k]===named[0][k]));
  }
  const gn="third_prefix_sixth_frontier",an="actual196_older_third_sixth_frontier",pn="actual196_older_six_thirteen_excluded";
  const gs=text("generic/OlderThirdBranchSixthFrontier.lean.txt"),ga=text("generic/ImportedAudit.lean.txt"),
    as=text("actual/ActualElevenOlderThirdSixthFrontier.lean.txt"),aa=text("actual/ImportedAudit.lean.txt"),
    ps=text("prior/ActualElevenOlderSixThirteenExclusion.lean.txt"),pa=text("prior/ParentImportedAudit.lean.txt"),
    foundation=text("suppliers/Foundation.lean.txt"),twoRank=text("suppliers/ActualElevenTwoRankRefinedClock00111.lean.txt");
  const gd=U.declarations(gs),ad=U.declarations(as),pd=U.declarations(ps);
  function signature(s,name,example=false) {
    const marker=example?"example":"theorem "+name;
    const re=new RegExp("^"+marker+"\\b","m"),match=re.exec(s);
    if(!match)throw Error("Missing signature "+marker);
    const start=match.index, after=start+match[0].length, stack=[],close={")":"(","]":"[","}":"{"};
    let colon=-1,end=-1;
    for(let i=after;i<s.length;i++){
      const c=s[i];
      if(!stack.length&&s.slice(i,i+2)===":="){end=i;break;}
      if(!stack.length&&colon<0&&c===":")colon=i;
      if("([{".includes(c))stack.push(c);
      else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Signature delimiter "+name);
    }
    if(colon<0||end<0)throw Error("Incomplete signature "+name);
    return {header:s.slice(start,end),binders:s.slice(after,colon),type:s.slice(after,end).trim(),result:s.slice(colon+1,end).trim(),
      application:example?s.slice(end+2,s.indexOf("\n#print",end)).trim():null};
  }
  function strip(s) {
    s=s.trim();
    while(s.startsWith("(")){
      let depth=0,end=-1;
      for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i;break;}}
      if(end!==s.length-1)break;
      s=s.slice(1,-1).trim();
    }
    return s;
  }
  function splitTop(s,op) {
    s=strip(s);const stack=[],close={")":"(","]":"[","}":"{"};
    for(let i=0;i<s.length;i++){
      const c=s[i];
      if(!stack.length&&s.startsWith(op,i))return [s.slice(0,i).trim(),s.slice(i+op.length).trim()];
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Split delimiter");
    }
    throw Error("No top-level "+op);
  }
  function project(s,path){for(const i of path)s=splitTop(s,"∧")[i-1];return strip(s);}
  function literalTable(s,name){
    let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);
    function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}
    function read(){ws();const c=s[p];if(c==="["||c==="("){const close=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==close){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==close)throw Error("Literal table separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral retained table");p+=m[0].length;return +m[0];}
    return read();
  }
  function replaceOnce(s,oldText,newText){if(s.split(oldText).length!==2)throw Error("Expected one exact expansion");return s.replace(oldText,newText);}
  function instantiate(s,keys,values){const m=Object.fromEntries(keys.map((k,i)=>[k,values[i]]));return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(m,k)?m[k]:k);}
  const G=signature(gs,gn),A=signature(as,an),Parent=signature(ps,pn),GA=signature(ga,"",true),AA=signature(aa,"",true),PA=signature(pa,"",true);
  const gNames=["k","j","h","g","f","W","hk","hj","hh","hg","hW","hkNG","hjNG","hhNG","hgNG","hkj","hjh","hhg","hgf","hkp","hjp","hhp","hgp","hf4"];
  const aNames=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
  ok("Generic exact24-argument public domain",eq(U.args(gs,gn),gNames),gNames);
  ok("Actual exact original24-argument public domain",eq(U.args(as,an),aNames)&&eq(U.args(ps,pn),aNames),aNames);
  ok("Entire original actual binder bytes retained",A.binders===Parent.binders);
  ok("Generic audit entire binder bytes retained",GA.binders===G.binders);
  ok("Actual audit entire original binder bytes retained",AA.binders===PA.binders&&AA.binders===A.binders);
  const sourceParts=splitTop(A.result,"∧"),auditParts=splitTop(AA.result,"∧");
  ok("Whole prior source result inverse exact",strip(sourceParts[0])===strip(Parent.result),U.pin(Parent.result));
  ok("Whole prior expanded audit result inverse exact",strip(auditParts[0])===strip(PA.result),U.pin(PA.result));
  const guard=strip(sourceParts[1]);
  ok("Only conclusion-side r6/H8 guard",guard.startsWith("r = 6 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
  ok("No r6 or H8 premise added",!A.binders.includes("r = 6")&&!A.binders.includes("[4,14,2,16,8]"));
  ok("No current sixth-column or future constraint added",!/\bcolumnSum d L 5\b|\bSeventh\b|\bselected\b/.test(A.binders+guard+ad[an].body));
  ok("Exact prior guarded G4=13 implication retained",Parent.result.includes("(columnSum b B 4 = 13 → wordPrefix (columnSum c C) 5 ≠ [4,14,2,16,6])"));
  ok("Parent proof application unchanged24 arguments",as.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n  refine ⟨hCurrent, ?_⟩"));
  const gApp1="SixthProfile (k 5) (j 5) (h 5) (g 5) (f 5)\n      (carry k 6) (carry j 6) (carry h 6) (carry g 6)\n      (backCarry k W 6) (backCarry j W 6)\n      (backCarry h W 6) (backCarry g W 6)";
  const gApp2="PublicSixthProfile (h 5) (g 5) (f 5)\n      (carry h 6) (carry g 6) (backCarry h W 6) (backCarry g W 6)";
  const aApp="OlderThirdBranchSixthFrontier.PublicSixthProfile\n        (columnSum c C 5) (columnSum b B 5) (columnSum f U 5)\n        (carry (columnSum c C) 6) (carry (columnSum b B) 6)\n        (backCarry (columnSum c C) C 6) (backCarry (columnSum b B) B 6)";
  const fullKeys=["x","y","z","w","v","lk","lj","lh","lg","bk","bj","bh","bg"],pubKeys=["z","w","v","lh","lg","bh","bg"];
  const fullTerms=["(k 5)","(j 5)","(h 5)","(g 5)","(f 5)","(carry k 6)","(carry j 6)","(carry h 6)","(carry g 6)","(backCarry k W 6)","(backCarry j W 6)","(backCarry h W 6)","(backCarry g W 6)"];
  const pubTerms=["(h 5)","(g 5)","(f 5)","(carry h 6)","(carry g 6)","(backCarry h W 6)","(backCarry g W 6)"];
  const actualTerms=["(columnSum c C 5)","(columnSum b B 5)","(columnSum f U 5)","(carry (columnSum c C) 6)","(carry (columnSum b B) 6)","(backCarry (columnSum c C) C 6)","(backCarry (columnSum b B) B 6)"];
  let expandedG=replaceOnce(G.result,gApp1,"("+instantiate(gd.SixthProfile.body.trim(),fullKeys,fullTerms)+")");
  expandedG=replaceOnce(expandedG,gApp2,"("+instantiate(gd.PublicSixthProfile.body.trim(),pubKeys,pubTerms)+")");
  const expandedExtra=replaceOnce(sourceParts[1],aApp,"("+instantiate(gd.PublicSixthProfile.body.trim(),pubKeys,actualTerms)+")");
  ok("Generic full audit expansion independently exact",GA.result===expandedG);
  ok("Actual full new profile audit expansion independently exact",auditParts[1]===expandedExtra);
  ok("No newly named predicate left opaque in either audit",!/\b(?:SixthProfile|PublicSixthProfile)\b/.test(ga+aa));
  const gm=J("generic/ENDPOINTS.json"),am=J("actual/ENDPOINTS.json");
  for(const [label,s,a,m,sig,aud,names] of [["generic",gs,ga,gm,G,GA,gNames],["actual",as,aa,am,A,AA,aNames]]){
    ok(label+" exactly one public theorem",(s.match(/^theorem /gm)||[]).length===1);
    ok(label+" exactly one complete imported example",(a.match(/^example\b/gm)||[]).length===1);
    ok(label+" single fully qualified axiom query",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+m.module+"."+m.endpoints[0].name));
    ok(label+" full source pin in endpoint metadata",eq(m.source,U.pin(s)));
    ok(label+" full audit pin in endpoint metadata",eq(m.audit,U.pin(a)));
    ok(label+" literal public header not truncated",m.endpoints[0].complete_public_header===sig.header);
    ok(label+" complete type and all arguments",m.endpoints[0].source_type===sig.type&&eq(m.endpoints[0].argument_names,names)&&m.endpoints[0].argument_count===24);
    ok(label+" metadata full literal imported example exact",m.endpoints[0].definition_expanded_imported_example===a.slice(a.indexOf("example"),a.indexOf("\n#print")).trimEnd()+"\n");
    ok(label+" imported proof applies exactly24 arguments",aud.application===m.module+"."+m.endpoints[0].name+" "+names.join(" "));
    ok(label+" DecimalZeroGap in both lexical scopes",/^open .*DecimalZeroGap/m.test(s)&&/^open .*DecimalZeroGap/m.test(a));
    ok(label+" strict source options retained",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
    ok(label+" no proof shortcut or unchecked native decision",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|Lean\.ofReduceBool|set_option\s+(?:maxHeartbeats|maxRecDepth)\s+0\b/.test(s));
    ok(label+" source-only metadata",m.status==="SOURCE_ONLY_UNCOMPILED"&&m.native===0&&m.host===0&&m.provider_original===0&&m.refs===0);
  }
  ok("Generic literal sole Foundation import",eq([...gs.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  ok("Actual literal imports exactly parent and new leaf",eq([...as.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderSixThirteenExclusion",gm.module]));
  ok("Literal nongrowing helper body reused",gd.nongrowing_pair.text===U.declarations(text("suppliers/OlderBranchSixthEighteen.lean.txt")).nongrowing_pair.text);
  ok("Literal canonical transport helper reused",ad.canonical_next_columns.text===pd.canonical_next_columns.text);
  const peer=J("prior/PARENT_INDEPENDENT_164_20.json"),binding=J("prior/OLDER_FORKS_EXACT_FULL24_BINDING.json"),accepted=J("prior/OLDER_FORKS_ACCEPTED_RECORD.json");
  ok("Genuine prior parent164+20 authority",U.pin(text("prior/PARENT_INDEPENDENT_164_20.json")).git_blob==="33eae24e7d1a6246459d49370a844e66566aca33"&&peer.passed===164&&peer.failed===0&&peer.findings_count===20);
  ok("Prior peer binds exact whole source and audit",eq(peer.source,U.pin(ps))&&eq(peer.audit,U.pin(pa)));
  ok("Accepted OlderForks source and corrected24 binding retained",U.pin(text("prior/ActualElevenOlderIncomingForks.lean.txt")).git_blob==="d067bee0694afb3281454df90e9d1fd12998c798"&&binding.argument_count===24&&binding.accepted_audit_argument_count===24&&binding.public_binders_exact===true);
  ok("Historical FULL16 label remains disclosed",binding.legacy_status_label==="ACCEPTED_INDEPENDENT_FULL16_ROOT_BINDINGS_PASS"&&binding.qualification.includes("24 explicit arguments"));
  ok("Exact Foundation and TwoRank body identities",U.pin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&U.pin(twoRank).git_blob==="8cf6490d54ae995a1fa09c303dc949511e426189");
  
  const baseParent=strip(splitTop(Parent.result,"∧")[0]);
  const projected={
    parent_A_prefix:project(baseParent,[1,1,1,2,1]),
    same_width_and_nongrowth:project(baseParent,[1,1,2,1]),
    retained_quadruple:project(baseParent,[1,2,2,1]),
    current_width:project(baseParent,[2,1]),
    same_older_witness:project(baseParent,[2,2])
  };
  ok("Parent A-prefix projection exact",projected.parent_A_prefix==="wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7]",projected.parent_A_prefix);
  ok("Same-row width projection exact",projected.same_width_and_nongrowth.startsWith("6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧")&&projected.same_width_and_nongrowth.includes("carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0"),projected.same_width_and_nongrowth);
  ok("Retained quadruple projection exact",norm(projected.retained_quadruple)==="(wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5, wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenTwoRankRefinedClock00111.retainedQuadruples",projected.retained_quadruple);
  ok("Parent13 and SAME older canonical witness retained",projected.current_width==="13 ≤ L"&&projected.same_older_witness.startsWith("∃ (j : Nat → Nat) (J : Nat),")&&projected.same_older_witness.includes("Canonical (orbit 196 (t-6)) j J"));
  ok("Internal time lower bound derives from actual width theorem",foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&as.includes("have ht19 : 19 ≤ t := by omega")&&as.includes("(orbit 196 t) d z L N hd hz).1"));
  ok("Width13 forces time19 arithmetically",2*13-7===19,{minimum_width:13,inequality:"2*N <= t+7",minimum_time:19});
  const quad=literalTable(twoRank,"retainedQuadruples"),gA=[9,16,11,9,13],gH=[4,14,2,16,8];
  ok("Entire accepted eleven-quadruple table inspected",quad.length===11);
  const matches=quad.map((row,i)=>({i,row})).filter(({row})=>eq(row[0],gA)&&eq(row[3],gH));
  ok("r6 and H8 select exactly the intended existing table row",matches.length===1&&eq(matches[0].row,[[9,16,11,9,13],[18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]]),matches);
  for(let i=0;i<quad.length;i++){
    const row=quad[i],guarded=eq(row[0],gA)&&eq(row[3],gH);
    ok("Existing retained-quadruple implication "+i,!guarded||(eq(row[1],[18,16,13,5,17])&&eq(row[2],[9,8,6,12,18])),{row,guarded});
  }
  const r7wrap=quad.filter(row=>row[0][4]===14&&eq(row[3],gH));
  ok("r7 F4=18 alternative stays outside the new r6 guard",r7wrap.length===1&&r7wrap[0][1][4]===18,{retained:r7wrap});
  ok("Exact F4=17 supplier premise preserved",G.binders.includes("(hf4 : f 4 = 17)")&&!G.binders.includes("f 4 = 18"));
  ok("No fourth-column table substitution by unguarded triple",ad.retained_third_sixth_ports.text.includes("p.1 = [9,16,11,9,13] → p.2.2.2 = [4,14,2,16,8] →")&&as.includes("hParent.1.2.2.1")&&as.includes("exact hAt hAP hThird"));
  ok("SAME existing J and K/M witnesses are destructured",as.includes("obtain ⟨j, J, hj, hBranch⟩ := hParent.2.2")&&as.includes("obtain ⟨g, h, G, H, hg, _hh, _hf1, _hf2,")&&!as.includes("canonical_exists"));
  ok("Only inconsistent alternate prefixes are discharged",as.includes("(11 : Nat) ≠ 14")&&as.includes("(6 : Nat) ≠ 8")&&as.includes("hGrowing.2.2.1.symm.trans hThird")&&as.includes("hSix.1.symm.trans hThird"));
  const edges=[
    ["K->J","t-7","t-6","g j G J hg hjStep","hGJedge","hGC"],
    ["J->H","t-6","t-5","j c J C hj hcStep","hJCedge","hJC"],
    ["H->G","t-5","t-4","c b C B hc hbStep","hCB",null],
    ["G->F","t-4","t-3","b f B U hb hfStep","hBF","hBC"]
  ];
  for(const [label,from,to,call,edge,width] of edges){
    ok(label+" exact adjacent canonical time equality",as.includes("step (orbit 196 ("+from+")) = orbit 196 ("+to+")")&&as.includes("rw [show "+from+"+1 = "+to+" by omega]"));
    ok(label+" existing SAME-row canonical transport call",as.includes("canonical_next_columns (orbit 196 ("+from+")) "+call));
    ok(label+" exact original coefficient function retained",as.includes("have "+edge+" := canonical_next_columns"));
    if(width)ok(label+" actual width substitution explicit",as.includes("simpa only ["+width+"] using hAt"));
  }
  ok("Width chain uses only same original witnesses",as.includes("have hGC : G = C := hGJ.trans hJC")&&projected.same_older_witness.includes("J = C ∧ G = J"));
  const actualCall="OlderThirdBranchSixthFrontier.third_prefix_sixth_frontier\n      (columnSum g G) (columnSum j J) (columnSum c C) (columnSum b B)\n      (columnSum f U) C hKAdmissible hJAdmissible\n      (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)\n      hBAdmissible hC6 hKTerminal hJTerminal hcNG hBTerminal\n      hKJ hJH hHG hGF hGP hJP hCP hBP hF4";
  ok("Exact complete24-argument physical application",as.includes(actualCall),actualCall);
  ok("Admissibility and terminal carries transported by actual width equalities",["simpa only [hGC] using hgNG","simpa only [hJC] using hjNG","simpa only [hBC] using hbNG"].every(x=>as.includes(x)));
  ok("H output projection preserves actual C back carry and B back carry",as.includes("have hBBack : backCarry (columnSum b B) B 5 = 0 := by\n      simpa only [hBC] using hBBackC")&&as.includes("simpa only [hBC] using hData.2.2"));
  function foundationHeader(name){
    const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=re.exec(foundation);
    if(!m)throw Error("Missing named Foundation API "+name);
    const end=foundation.indexOf(":=",m.index);return foundation.slice(m.index,end).trim();
  }
  const foundationAPIs={};
  for(const name of ["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded","canonical_admissible","numeric196_width_bounds"]){
    foundationAPIs[name]=foundationHeader(name);
    ok("Exact named Foundation API available: "+name,foundationAPIs[name].length>0,foundationAPIs[name]);
  }
  ok("Reflected equation uses same-row symmetry and interior index",foundationAPIs.back_column_equation.includes("(hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L)")&&foundationAPIs.back_column_equation.includes("backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"));
  ok("Actual carry bounds use only admissibility and six<=width",G.binders.includes("(hW : 6 ≤ W)")&&["k","j","h","g"].every(q=>gs.includes("carry_bounded "+q+" W h"+q+".2.2.1 6 hW")));
  ok("Current generic does not add an F admissibility premise",!G.binders.includes("Admissible W f"));
  const prefixes=[[1,3,10,13,11],[2,7,1,8,4],[4,14,2,16,8],[9,8,6,12,18]],rowNames=["K","J","H","G"],qNames=["k","j","h","g"],next4=[4,8,18,17],actualFourth=[];
  for(let r=0;r<4;r++){
    const p=prefixes[r],c=[0];for(const x of p)c.push(Math.floor((x+c[c.length-1])/10));
    const out=p[4]+c[4]-10*c[5],backOut=next4[r]-out,candidates=[];
    for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++)if(backOut+10*b4===p[4]+b5)candidates.push([b4,b5]);
    ok(rowNames[r]+" actual low4/5 cuts from exact prefix",c[4]===[1,0,1,1][r]&&c[5]===[1,0,0,1][r],{prefix:p,carry:c});
    ok(rowNames[r]+" reflected5 carry uniquely fixed by actual next fourth value",candidates.length===1&&candidates[0][1]===[1,0,1,0][r],{output4:out,backOutput4:backOut,backPairs:candidates});
    actualFourth.push({row:rowNames[r],prefix:p,low4:c[4],low5:c[5],output4:out,backOutput4:backOut,back4:candidates[0][0],back5:candidates[0][1]});
    const q=qNames[r];
    ok(rowNames[r]+" explicit4-to5 low normalization",gs.includes("change output "+q+" 4 + 10 * carry "+q+" 5 = "+q+" 4 + carry "+q+" 4 at hLow"));
    ok(rowNames[r]+" explicit4-to5 reflected normalization",gs.includes("change backOutput "+q+" W 4 + 10 * backCarry "+q+" W 4 =\n      "+q+" 4 + backCarry "+q+" W 5 at hBack"));
    ok(rowNames[r]+" explicit5-to6 low normalization",gs.includes("change output "+q+" 5 + 10 * carry "+q+" 6 = "+q+" 5 + carry "+q+" 5 at hAt"));
    ok(rowNames[r]+" explicit5-to6 reflected normalization",gs.includes("change backOutput "+q+" W 5 + 10 * backCarry "+q+" W 5 =\n      "+q+" 5 + backCarry "+q+" W 6 at hAt"));
    ok(rowNames[r]+" point equations use actual admissibility symmetry",gs.includes("back_column_equation "+q+" W 4 h"+q+".2.2.2.1 (by omega)")&&gs.includes("back_column_equation "+q+" W 5 h"+q+".2.2.2.1 (by omega)"));
  }
  const lowEquations=[
    {ok:1,lk:10,x:-1,c:-1},{oj:1,lj:10,y:-1},
    {oh:1,lh:10,z:-1},{og:1,lg:10,w:-1,c:-1}
  ],backEquations=[
    {rk:1,c:10,x:-1,bk:-1},{rj:1,y:-1,bj:-1},
    {rh:1,c:10,z:-1,bh:-1},{rg:1,w:-1,bg:-1}
  ],joins=[
    {y:1,ok:-1,rk:-1},{z:1,oj:-1,rj:-1},
    {w:1,oh:-1,rh:-1},{v:1,og:-1,rg:-1}
  ],expectedEliminations=[
    {y:1,lk:10,x:-2,bk:-1,c:9},{z:1,lj:10,y:-2,bj:-1},
    {w:1,lh:10,z:-2,bh:-1,c:10},{v:1,lg:10,w:-2,bg:-1,c:-1}
  ];
  const canonicalVector=v=>Object.fromEntries(Object.entries(v).filter(([k,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));
  const sumVec=(...terms)=>{const v={};for(const t of terms)for(const[k,n]of Object.entries(t))v[k]=(v[k]||0)+n;return canonicalVector(v);};
  for(let i=0;i<4;i++)ok("Exact linear elimination of "+rowNames[i]+" output pair",eq(sumVec(lowEquations[i],backEquations[i],joins[i]),canonicalVector(expectedEliminations[i])),expectedEliminations[i]);
  const bounds={
    zLower:10-1,zUpper:Math.floor((9+10*1+10)/2),
    yLower:Math.ceil((9-1)/2),yUpper:Math.floor(14/2),
    xLower:Math.ceil((4+19-1)/2),xUpper:Math.floor((7+19)/2)
  };
  ok("Integer bounds from four exact eliminated equations",eq(bounds,{zLower:9,zUpper:14,yLower:4,yUpper:7,xLower:11,xUpper:13}),bounds);
  for(const textFragment of [
    "have hyUpper : y ≤ 9 := by omega","have hwUpper : w ≤ 9 := by omega",
    "have hzLower : 9 ≤ z := by omega","have hxLower : 9 ≤ x := by omega",
    "have hlkOne : lk = 1 := by omega","have hljZero : lj = 0 := by omega",
    "have hzUpper : z ≤ 14 := by omega","have hyRange : 4 ≤ y ∧ y ≤ 7 := by omega",
    "have hxRange : 11 ≤ x ∧ x ≤ 13 := by omega",
    "have hxCases : x = 11 ∨ x = 12 ∨ x = 13 := by omega"
  ])ok("Analytic proof step retained: "+textFragment,gd.sixth_arithmetic.body.includes(textFragment));
  const boundary1={x:11,y:4,z:9,w:9,v:9,lk:1,lj:0,lh:0,lg:1,bk:1,bj:1,bh:1,bg:0};
  const boundary2={x:13,y:7,z:14,w:9,v:9,lk:1,lj:0,lh:1,lg:1,bk:0,bj:0,bh:1,bg:0};
  function witness(r){
    const low=[r.x+1-10*r.lk,r.y-10*r.lj,r.z-10*r.lh,r.w+1-10*r.lg];
    const back=[r.x+r.bk-10,r.y+r.bj,r.z+r.bh-10,r.w+r.bg];
    const joins=[r.y,r.z,r.w,r.v];
    return {row:r,low,back,valid:[...low,...back].every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&low.every((x,i)=>x+back[i]===joins[i])};
  }
  for(const [name,r]of[["H5=G5=F5=9 boundary",boundary1],["H5=14 and G5=F5=9 wrap",boundary2]]){
    const w=witness(r);ok(name+" has exact natural output/carry equations",w.valid,w);
  }
  ok("Both boundary clauses remain literal in full profile",gd.SixthProfile.body.includes("x = 11 ∧ y = 4 ∧ z = 9 ∧ w = 9 ∧ v = 9")&&gd.SixthProfile.body.includes("w = 8+bh ∧ bh+bg ≤ 1 ∧ v+8*bh = 17+bg"));
  ok("Both boundary clauses remain literal in public projection",gd.PublicSixthProfile.body.includes("z = 9 ∧ w = 9 ∧ v = 9")&&gd.PublicSixthProfile.body.includes("z = 14 ∧ w = 8+bh ∧ bh+bg ≤ 1")&&gd.PublicSixthProfile.body.includes("v+8*bh = 17+bg"));
  ok("Middle branch keeps all four actual reflected bits",gd.SixthProfile.body.includes("y = 5+bk ∧ z = 10+2*bk+bj")&&gd.SixthProfile.body.includes("w = 4*bk+2*bj+bh ∧ v = 1+8*bk+4*bj+2*bh+bg"));
  ok("Projection uses only true inherited bk/bj upper bounds",gd.project_sixth_profile.header.includes("(hbk : bk ≤ 1) (hbj : bj ≤ 1)")&&gs.includes("hKBackBound hJBackBound hProfile"));
  ok("No finite-width enumeration supplies the Lean proof",!/\binterval_cases\b|\bFinset\b|\bdecide\s*\+/g.test(gd.sixth_arithmetic.text)&&!gd.sixth_arithmetic.text.includes("native_decide"));
  const authorInput=J("BUILD_INPUTS.json"),before=JSON.stringify(authorInput);
  const built=new Function(text("build_source.js"))()(authorInput);
  const author=new Function(text("check_source.js"))()(authorInput,built);
  ok("Author input immutable under reproduction",JSON.stringify(authorInput)===before);
  for(const [key,path]of[
    ["generic_source","generic/OlderThirdBranchSixthFrontier.lean.txt"],["generic_audit","generic/ImportedAudit.lean.txt"],
    ["actual_source","actual/ActualElevenOlderThirdSixthFrontier.lean.txt"],["actual_audit","actual/ImportedAudit.lean.txt"],
    ["generic_metadata_raw","generic/ENDPOINTS.json"],["actual_metadata_raw","actual/ENDPOINTS.json"]
  ])ok("Published author whole reconstruction exact: "+key,built[key]===text(path),U.pin(built[key]));
  ok("Published author98+16 report reproduces whole bytes",author.passed===98&&author.failed===0&&author.findings_count===16&&JSON.stringify(author,null,2)+"\n"===text("AUTHOR_CHECKS.json"));
  const construction=J("CONSTRUCTION.json");
  ok("Complete supplier application ledger exact24 positions",construction.physical_call.length===24&&eq(construction.physical_call.map(x=>x[0]),gNames));
  ok("Whole parent and both pending new modules remain correctly qualified",am.source_dependencies[0].status==="INDEPENDENT_SOURCE_REVIEWED_NATIVE_PENDING"&&am.source_dependencies[1].status==="NEW_SOURCE_ONLY_UNCOMPILED"&&peer.scope.native===0);
  findings.push(
    "The exact714d packet and all23 complete raw members are bound; neither source nor audit was changed by this review.",
    "The generic endpoint has24 explicit arguments: four admissible SAME-width predecessor rows, four actual nongrowing edges, four full prefixes, and the indispensable F4=17 value. It does not assume an admissible F row.",
    "The actual endpoint preserves all24 original public binders and the entire prior0e661 result; the extra r=6/H-prefix8 restriction occurs only in the appended implication.",
    "Removing the appended outer conjunct recovers the full prior source result and full literal audit result exactly, including the earlier G4=13 guarded exclusion.",
    "The exact eleven retained quadruples, with A4=r+7 and r=6, select F4=17/G4=18. The r7 F4=18 alternative is retained outside this guard.",
    "The SAME original older witnesses are destructured. No new canonical witness, A-history, current D5, future-Q premise, or global actual196 exclusion is introduced.",
    "Parent width13 and the accepted numerical width estimate yield t>=19, so all four predecessor time equalities are interior and correctly oriented.",
    "The K->J->H->G->F joins use the existing canonical transport helper literally. The actual widths G=J=C=B=U are rewritten explicitly; no carry identity across different rows is asserted.",
    "Four actual low prefixes produce cut5 low carries1,0,0,1. The actual fourth outputs4,8,18,17 uniquely produce reflected cut5 carries1,0,1,0.",
    "Every fourth-to-fifth and fifth-to-sixth carry expression is explicitly normalized with change before arithmetic. This avoids leaving numeral additions inside uninterpreted carry atoms.",
    "The eight sixth-column equations are exactly the actual Foundation forward and reflected equations. The four joins are checked by independent linear coefficient cancellation.",
    "The analytic range proof derives K5 in11..13, J5 in4..7, H5 in9..14; no finite-width search or numerical model construction is used.",
    "The x=11 branch retains H5=G5=F5=9 with its actual six carry assignments.",
    "The x=12 branch retains every correlated reflected bit and its affine H/G/F values; it is not collapsed to a single row.",
    "The x=13 branch retains H5=14, G5=8+bh, bh+bg<=1, and F5+8*bh=17+bg. Its G5=F5=9 wrap remains present.",
    "The two nine-valued boundary assignments satisfy all eight actual digit equations and four row joins; these are local formula checks, not claims that arbitrary complete actual196 words realize them.",
    "The actual added conclusion projects only the original H/G/F functions and their actual low/reflected carries; the older full witness stays in the unchanged parent.",
    "Both new profile definitions are independently expanded byte-for-byte in the generic audit; the actual PublicSixthProfile expansion and whole inherited audit are independently exact.",
    "The actual audit preserves the original lexical scopes, including DecimalZeroGap and P196.Direct196Nongrowth. The full headers are terminated at top-level assignment, not an inner premise.",
    "Both source modules contain only checked theorem syntax and existing public APIs. Their strict options are unchanged; no unsafe shortcut, sorry, axiom declaration, or native_decide is introduced.",
    "The prior independent164+20 parent review and the original accepted full24 OlderForks binding are retained. The old FULL16 label remains explicitly historical and is not used as the current arity.",
    "The author's98+16 checks and all six rendered source/audit/metadata outputs reproduce byte-for-byte from the genuine input corpus; this is separate from the independent semantic checks.",
    "This is a source/API/mathematics review. It claims no Lean elaboration, compiled object, kernel replay, native performance, actual occurrence, or final admission."
  );
  return {
    schema:"p196-older-third-sixth-independent-source-api-review-v1",
    status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
    reviewer:"/root/verification_route",
    source_packet:packetPin,
    independent_checks:checks.length,passed:checks.length,failed:0,checks,
    findings_count:findings.length,findings,
    generic:{module:gm.module,source:U.pin(gs),audit:U.pin(ga),full_endpoints:1,explicit_arguments:24},
    actual:{module:am.module,source:U.pin(as),audit:U.pin(aa),full_endpoints:1,explicit_arguments:24},
    full_endpoint_table:[gm.endpoints[0],am.endpoints[0]],
    parent_authority:{packet:construction.parent.packet,source:U.pin(ps),audit:U.pin(pa),independent_review:U.pin(text("prior/PARENT_INDEPENDENT_164_20.json")),accepted_binding:U.pin(text("prior/OLDER_FORKS_EXACT_FULL24_BINDING.json"))},
    exact_parent_projections:projected,actual_physical_application:actualCall,
    existing_retained_quadruple:matches[0],actual_fourth_cuts:actualFourth,
    symbolic_eliminations:expectedEliminations,derived_integer_ranges:bounds,
    preserved_boundary_checks:[witness(boundary1),witness(boundary2)],
    foundation_api_headers:foundationAPIs,
    author_reproduction:{checks:98,findings:16,report:U.pin(text("AUTHOR_CHECKS.json")),all_six_outputs_exact:true},
    scope:{new_source_modules:2,full_endpoints:2,explicit_arguments:[24,24],new_public_actual_hypotheses:0,host:0,native:0,provider_original:0,refs:0,new_model_search:0,independent_lean_execution:false,source_corrections:0}
  };

}
