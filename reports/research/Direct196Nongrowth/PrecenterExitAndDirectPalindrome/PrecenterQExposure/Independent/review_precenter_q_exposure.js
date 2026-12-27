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

function reviewPrecenterQExposure(I){
 const checks=[],findings=[],json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
 function bind(e,n){check(n+" complete raw pin",eq(U.pin(e.raw),e.pin),e.pin);return e.raw;}
 function same(n,a,b){check(n,norm(a)===norm(b),{actual:U.pin(a),expected:U.pin(b)});}
 function has(n,s,t){check(n,s.includes(t),t.length<500?t:U.pin(t));}
 function block(s,n){const start=s.indexOf("theorem "+n+" "),tail=s.slice(start),m=/\n(?:theorem|end|#print)\b/.exec(tail);if(start<0)throw Error(n);return tail.slice(0,m?m.index:tail.length).trimEnd()+"\n";}
 const src=bind(I.current.source,"current source"),audit=bind(I.current.audit,"current complete full3 audit"),meta=JSON.parse(bind(I.current.metadata,"current metadata")),packet=JSON.parse(bind(I.current.packet,"current packet")),delta=JSON.parse(bind(I.delta,"exact source delta"));
 const old=bind(I.base.source,"reviewed full2 source"),oldAudit=bind(I.base.audit,"reviewed full2 audit"),oldMeta=JSON.parse(bind(I.base.metadata,"reviewed metadata"));
 const prior=JSON.parse(bind(I.base.review,"independent1606 report")),priorRepro=bind(I.base.reproduction,"independent1606 reproduction");
 const foundation=bind(I.foundation,"exact Foundation source");
 check("prior full source review bound",I.base.review.pin.git_blob==="b3d2a00105867412b8d019fa4459cb246e812a38"&&prior.checks_count===1606&&prior.findings_count===20);
 check("prior source and audit identities",eq(prior.candidate.source,I.base.source.pin)&&eq(prior.candidate.audit,I.base.audit.pin));
 check("prior review only reused",I.replay_base===false);
 check("exact current Foundation identity",I.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("sole source import unchanged",eq(src.match(/^import .*$/gm),old.match(/^import .*$/gm))&&src.startsWith("import P196.Foundations.LychrelDigitSums\n"));
 check("no new unsafe or unproved mechanism",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(src));
 const ns="P196.Direct196Nongrowth.GroupThreePrecenterFuture",end="end "+ns+"\n";
 check("single final namespace end",old.endsWith(end)&&old.split(end).length===2);
 check("new source is exact additive insertion",old.replace(end,delta.source_insertion.text+end)===src);
 check("whole source inverse exact",src.replace(delta.source_insertion.text,"")===old);
 check("whole old source prefix retained",src.startsWith(old.slice(0,-end.length)));
 check("old complete audit prefix retained",audit.startsWith(oldAudit));
 check("audit exact additive inverse",oldAudit+delta.audit_append===audit);
 check("delta baseline pins",eq(delta.baseline.source,I.base.source.pin)&&eq(delta.baseline.audit,I.base.audit.pin));
 check("delta current pins",eq(delta.current.source,I.current.source.pin)&&eq(delta.current.audit,I.current.audit.pin));
 const oldNames=["precenter_six_large_exit","precenter_fifteen_high_exit"],newName="precenter_six_large_exit_q_prefix",expectedNames=[...oldNames,newName];
 check("exact three public endpoints",eq([...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),expectedNames));
 for(const n of oldNames){check(n+" whole declaration retained",block(src,n)===block(old,n));check(n+" metadata unchanged",eq(meta.endpoints.find(x=>x.name===n),oldMeta.endpoints.find(x=>x.name===n)));}
 const oldSig=X.signature(old,oldNames[0]),sig=X.signature(src,newName);
 check("new full14 explicit domain identical",sig.binders===oldSig.binders);
 check("all fourteen caller names identical",eq(U.args(sig.header,newName),U.args(oldSig.header,oldNames[0])));
 check("fourteen explicit arguments",U.args(sig.header,newName).length===14);
 check("same original full2 first result is first conjunct",norm(X.strip(X.project(sig.result,[1])))===norm(X.strip(oldSig.result)));
 const suffix=X.project(sig.result,[2]);
 same("SAME Q width",(X.split(suffix,"∧"))[0],"(iterPairs f L 6).1 = L + 3");
 same("SAME Q admissibility",X.project(suffix,[2,1]),"Admissible (L + 3) (iterPairs f L 6).2");
 same("SAME Q complete six-prefix",X.project(suffix,[2,2]),"[(iterPairs f L 6).2 0, (iterPairs f L 6).2 1, (iterPairs f L 6).2 2, (iterPairs f L 6).2 3, (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11, 2, 7, 16, 17, 15]");
 const oldBlock=block(old,oldNames[0]),newBlock=block(src,newName),sep=":= by\n",oldBody=oldBlock.slice(oldBlock.indexOf(sep)+sep.length),newBody=newBlock.slice(newBlock.indexOf(sep)+sep.length);
 const tailAt=oldBody.lastIndexOf("  refine ⟨?_, ?_⟩");
 check("old final pair assembly located",tailAt>=0);
 const prefix=oldBody.slice(0,tailAt),newTail=newBody.slice(prefix.length);
 check("entire old derivation copied literally",newBody.startsWith(prefix),U.pin(prefix));
 check("old exact final-tail record",oldBody.slice(tailAt)===delta.proof.old_tail);
 check("new exact exposure-tail record",newTail===delta.proof.new_tail);
 check("literal proof inverse",prefix+delta.proof.old_tail===oldBody);
 has("SAME six-step pair identity",newTail,"have hSameQ : iterPairs f L 6 = (L + 3, q) := by\n    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]");
 has("six-prefix from SAME old hQPrefix",newTail,"have he := congrArg (fun xs : List Nat => xs.take 6) hQPrefix");
 has("exact exposed Q values",newTail,"have hQPrefix6 : [q 0, q 1, q 2, q 3, q 4, q 5] = [11, 2, 7, 16, 17, 15]");
 has("five-field conjunction assembly",newTail,"refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩");
 has("original S width retained",newTail,"exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame");
 has("original S6 retained",newTail,"exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 6) hSame).trans hSValue");
 has("Q width uses SAME pair projection",newTail,"exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ");
 has("Q admissibility transported from old actual successor",newTail,"simpa only [hSameQ] using hAdmQ");
 has("Q prefix transported from old actual successor",newTail,"simpa only [hSameQ] using hQPrefix6");

 const alias=[
  "let a := nextColumns f (L)","let e := nextColumns a (L + 1)","let d := nextColumns e (L + 2)",
  "let u := nextColumns d (L + 3)","let r := nextColumns u (L + 3)","let q := nextColumns r (L + 3)","let s := nextColumns q (L + 3)"
 ];
 for(let i=0;i<alias.length;i++)has("copied actual alias "+i,prefix,alias[i]);
 const widths=[["F","f","L","L + 1"],["A","a","L + 1","L + 2"],["E","e","L + 2","L + 3"],["D","d","L + 3","L + 3"],["U","u","L + 3","L + 3"],["R","r","L + 3","L + 3"]];
 for(const[tag,row,w,next]of widths)has("copied actual width "+tag,prefix,"have hw"+tag+" : nextWidth "+row+" ("+w+") = "+next+" := by");
 has("old actual Q admissibility retained",prefix,"have hAdmQ : Admissible (L + 3) q := by\n    have he := NormalizationBridge.admissible_next r (L + 3) hAdmR");
 has("old actual Q full twelve coefficients retained",prefix,"change [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11] = [11, 2, 7, 16, 17, 15, 7, 9, 11, 0, 0, 0] at hQPrefix");
 const oldQ=[11,2,7,16,17,15,7,9,11,0,0,0];
 check("six-prefix projection is exact",eq(oldQ.slice(0,6),[11,2,7,16,17,15]));
 has("Foundation actual iterPairs definition",foundation,"def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)");
 has("Foundation actual recursive width/column pair",foundation,"(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)");
 has("Foundation actual admissibility successor",foundation,"Admissible (nextWidth q L) (nextColumns q L)");
 check("no fresh private helper or scalar proof",eq(src.match(/^private (?:theorem|def) [A-Za-z0-9_']+/gm),old.match(/^private (?:theorem|def) [A-Za-z0-9_']+/gm)));
 check("new tail has no chosen word or width",!/\b(choose|choose_spec|exists)\b|∃/.test(newTail));
 check("new tail references only same old rows",!/\b(terminal|selected|Canonical|FullProfiledRun)\b/.test(newTail));
 const expectedAudit="example : ∀ "+sig.binders.trim()+",\n    "+sig.result+" := @"+ns+"."+newName+"\n\n#print axioms "+ns+"."+newName+"\n\n";
 same("new entire literal audit",delta.audit_append,expectedAudit);
 check("three complete audit endpoints",audit.split("#print axioms ").length-1===3);
 check("metadata current source and audit bound",eq(meta.source,I.current.source.pin)&&eq(meta.audit,I.current.audit.pin));
 check("metadata complete full3",meta.full_endpoints===3&&meta.endpoints.length===3);
 const e=meta.endpoints.find(x=>x.name===newName);
 check("metadata exact new count",e.arguments===14);
 check("metadata exact new argument names",eq(e.argument_names,U.args(sig.header,newName)));
 same("metadata whole new type",e.full_type||e.complete_type,"∀ "+sig.binders.trim()+",\n    "+sig.result);
 check("packet current source/audit pins",packet.source.git_blob===I.current.source.pin.git_blob&&packet.audit.git_blob===I.current.audit.pin.git_blob);
 findings.push(
 "This is an additive source/API exposure. Both previous public theorem declarations, all private helpers, all options and all existing source bytes remain literal.",
 "The entire old full2 imported audit is retained as the prefix of the complete current full3 audit.",
 "The new endpoint has exactly the same fourteen callers as precenter_six_large_exit; no new carry, width, future-prefix or actual-history premise is introduced.",
 "Its first conjunct is exactly the old S-width and S6 result.",
 "The rest exposes the actual sixth iterPairs row Q: width L+3, admissibility at that width and prefix [11,2,7,16,17,15].",
 "The complete existing F6 derivation is copied byte-for-byte up to the old final tuple assembly. The 1606+20 mathematical review is reused, not rerun.",
 "The six-step identity uses precisely the existing F,A,E,D,U,R width equalities and the same aliases; no Q witness is reselected.",
 "The old Q admissibility is transported through that exact pair identity.",
 "List.take 6 projects the first six entries from the existing full twelve-entry Q prefix.",
 "The final nested conjunction preserves the seventh-row result and adds three sixth-row fields with the correct projections.",
 "All private names used by the copied derivation remain locally declared in the same module; no imported-private visibility assumption is introduced.",
 "The exact Foundation module import remains the corrected P196.Foundations.LychrelDigitSums identity.",
 "The new complete literal audit and endpoint metadata expose the full unchanged domain and exact result.",
 "No new recurrence, census, graph, source producer, old review suite, native execution, provider-original intake or reference action occurred.",
 "This source-only review does not claim native elaboration, kernel acceptance, actual196 reachability or a palindrome exclusion."
 );
 return {report:json({schema:"p196-independent-precenter-q-exposure-review-v1",status:"PASS_FOCUSED_SOURCE_API_DELTA_UNCOMPILED",passed:true,checks_count:checks.length,findings_count:findings.length,checks,findings,candidate:{packet:I.current.packet.pin,source:I.current.source.pin,audit:I.current.audit.pin,metadata:I.current.metadata.pin},baseline:{source:I.base.source.pin,audit:I.base.audit.pin,review:I.base.review.pin,reproduction:I.base.reproduction.pin,reused_checks:1606,reused_findings:20,replayed:false},complete_public_header:sig.header,complete_literal_audit:delta.audit_append,copied_derivation_pin:U.pin(prefix),new_tail:newTail,whole_source_inverse:true,whole_audit_inverse:true,actions:{native:0,host:0,provider_original:0,ref:0,author_builder:0,old_review:0,graph:0,census:0}})};
}
