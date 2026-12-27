function reviewBackward19NumeralNormalizationR1(input) {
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
return {declarations,pin,args};})(),checks=[];
  const ok=(name,b,evidence=null)=>{if(!b)throw Error("Focused delta check failed: "+name);checks.push({name,passed:true,evidence});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const packetPin={bytes:15848,sha256:"4592d94c99162ccd13ecdbfe52ff7fb559f8e90500f1b01319e56260515ddcf3",git_blob:"767a73ba4e3ee820d708e1b3ee7b4bdc240f09df"};
  const oldPacketPin={bytes:254408,sha256:"7022883be1f6210b74fa9762276a1fe68a2c579cd892a85e5b8971ed9a0e0e7e",git_blob:"d8fa8813bb921a430d1488aefe9ba70190a44254"};
  const peerPin={bytes:22726,sha256:"d56e5d1b1cc40a7bfa229e577803d88768c8c0dce4fb7f8599a79bc545deed64",git_blob:"394c4488d20e6f7d67f3a24d6346c52802bc479d"};
  ok("Exact current preventive repair packet",eq(U.pin(input.packet_raw),packetPin),packetPin);
  ok("Complete original source packet retained",eq(U.pin(input.original_packet_raw),oldPacketPin),oldPacketPin);
  ok("Exact genuine prior117+12 independent review",eq(U.pin(input.prior_review_raw),peerPin),peerPin);
  const P=JSON.parse(input.packet_raw),O=JSON.parse(input.original_packet_raw),R=JSON.parse(input.prior_review_raw);
  const F=Object.fromEntries(P.files.map(x=>[x.path,x])),OF=Object.fromEntries(O.files.map(x=>[x.path,x]));
  ok("Exactly four current packet members",P.files.length===4);
  for(const f of P.files)ok("Whole current raw member "+f.path,["bytes","sha256","git_blob"].every(k=>U.pin(f.content)[k]===f[k]),U.pin(f.content));
  const old=F["SOURCE_R0.lean.txt"].content,cur=F["SOURCE_R1.lean.txt"].content,audit=F["ImportedAudit.lean.txt"].content,diagnostic=F["SAVED_N4_COMPILER_DIAGNOSTIC.txt"].content;
  const name="two_nongrowing_after_growth_sixth_eighteen";
  const inserted="  simp only [Nat.reduceAdd] at ej4 ebj4 ej5 ebj5 ek4 ebk4 ek5 ebk5 ebm4\n";
  const anchor="  have bj4 := backCarry_bounded j (N+1) 4 hj.2.2.1";
  ok("Frozen original source matches prior packet byte-for-byte",old===OF["SOURCE.lean.txt"].content);
  ok("Frozen current audit matches entire prior audit byte-for-byte",audit===OF["ImportedAudit.lean.txt"].content);
  ok("Prior source review passed117+12 without native credit",R.passed===117&&R.failed===0&&R.findings_count===12&&R.scope.native===0);
  ok("Prior independent report binds exactly original source",eq(R.pins.source,U.pin(old)));
  ok("Prior independent report binds exactly unchanged audit",eq(R.pins.audit,U.pin(audit)));
  ok("Packet prior independent descriptor exact",eq(P.prior_independent,peerPin));
  ok("Packet original source/audit/current source descriptors exact",eq(P.old_source,U.pin(old))&&eq(P.new_source,U.pin(cur))&&eq(P.audit,U.pin(audit)));
  ok("The addition is precisely72 UTF8 bytes",U.pin(inserted).bytes===72&&U.pin(cur).bytes-U.pin(old).bytes===72);
  ok("Single exact insertion",cur.split(inserted).length===2&&!old.includes(inserted));
  ok("Exact forward delta at existing anchor",old.split(anchor).length===2&&old.replace(anchor,inserted+anchor)===cur);
  ok("Exact inverse recovers every original source byte",cur.replace(inserted,"")===old);
  ok("Packet exact delta descriptors agree",P.delta.inserted_text===inserted&&P.delta.anchor===anchor&&P.delta.inverse_byte_exact===true);
  const d0=U.declarations(old),d1=U.declarations(cur),names0=Object.keys(d0),names1=Object.keys(d1);
  ok("No declaration added or removed",eq(names0,names1),names1);
  for(const n of names0)ok("Complete declaration header unchanged: "+n,d0[n].header===d1[n].header);
  for(const n of names0.filter(n=>n!==name))ok("Complete private helper unchanged: "+n,d0[n].text===d1[n].text);
  ok("Only public proof body changed by the exact line",d1[name].body.replace(inserted,"")===d0[name].body);
  const args=["m","k","j","N","hm","hk","hj","hN","hmG","hkNG","hjNG","hmk","hkj","hm4","hk4","hj4","hck4","hcj4","hH4"];
  ok("All19 public arguments retained",eq(U.args(old,name),args)&&eq(U.args(cur,name),args),args);
  ok("Entire public result remains nextColumns J5=18",d1[name].header.endsWith("nextColumns j (N+1) 5 = 18"));
  ok("Literal sole Foundation import unchanged",eq([...old.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...cur.matchAll(/^import (.+)$/gm)].map(m=>m[1]))&&/^import P196\.Foundations\.LychrelDigitSums$/m.test(cur));
  ok("Lexical namespace opens unchanged",eq([...old.matchAll(/^open (.+)$/gm)].map(m=>m[1]),[...cur.matchAll(/^open (.+)$/gm)].map(m=>m[1])));
  ok("All resource and strict options unchanged",eq([...old.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),[...cur.matchAll(/^set_option (.+)$/gm)].map(m=>m[1])));
  ok("Complete audit retains fully qualified application and all19 arguments",audit.includes("P196.Direct196Nongrowth.OlderBranchSixthEighteen."+name+"\n    "+args.join(" ")));
  ok("Complete audit retains endpoint axiom query",audit.includes("#print axioms P196.Direct196Nongrowth.OlderBranchSixthEighteen."+name));
  const targets=[
    ["ej4","column_equation","j","4","5"],
    ["ebj4","back_column_equation","j","4","5"],
    ["ej5","column_equation","j","5","6"],
    ["ebj5","back_column_equation","j","5","6"],
    ["ek4","column_equation","k","4","5"],
    ["ebk4","back_column_equation","k","4","5"],
    ["ek5","column_equation","k","5","6"],
    ["ebk5","back_column_equation","k","5","6"],
    ["ebm4","back_column_equation","m","4","5"]
  ];
  const point=cur.indexOf(inserted),normalization=[];
  for(const [h,api,q,i,succ]of targets){
    const re=new RegExp("^  have "+h+" := (.+)$","m"),m=re.exec(cur);
    const width=q==="m"?"N":"(N+1)";
    const expected=api==="column_equation"?"column_equation "+q+" "+i:
      "back_column_equation "+q+" "+width+" "+i+" h"+q+".2.2.2.1 (by omega)";
    ok("Existing targeted hypothesis is in scope: "+h,!!m&&m.index<point&&m[1]===expected,m?m[1]:null);
    ok("Target "+h+" needs only closed numeral-successor reduction",Number(i)+1===Number(succ),{original_index:i+" + 1",normalized_index:succ,width_unchanged:width});
    normalization.push({hypothesis:h,api,actual_row:q,index:i,successor_expression:i+" + 1",normalized_successor:succ,opaque_function:api==="column_equation"?"carry":"backCarry",width});
  }
  ok("Only the nine named hypotheses are simplified",inserted.trim()==="simp only [Nat.reduceAdd] at "+targets.map(t=>t[0]).join(" "));
  ok("No index equality or premise is asserted by the repair",!/\bhave\b|\bby_cases\b|\bdecide\b|\bomega\b|\bsorry\b|\baxiom\b/.test(inserted));
  ok("Normalization precedes arithmetic carry deductions",point<cur.indexOf("  have hcj5 : carry j 5 = 0 := by omega"));
  ok("Saved N4 diagnostic exact bytes and descriptor",U.pin(diagnostic).git_blob==="f1166d94a6cee5047124d4484956d1261807200d"&&eq(P.diagnostic,U.pin(diagnostic)));
  ok("Diagnostic visibly contains unreduced numeric opaque arguments",diagnostic.includes("v (1 + 1)")&&diagnostic.includes("carry v (V - (1 + 1))"));
  ok("Diagnostic belongs only to the separate N4 module",diagnostic.includes("ZeroGapOneSixHighThirdFourthBound.lean")&&!diagnostic.includes("OlderBranchSixthEighteen.lean"));
  ok("Failed elaboration sorryAx remains diagnostic history only",diagnostic.includes("[sorryAx]")&&!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b/.test(cur));
  ok("Preventive revision is not relabeled a backward19 native failure",P.old_failed_module_is_different===true&&P.native===0&&P.provider_original_acquisitions===0&&P.reason.includes("NOT had a native failure"));
  const findings=[
    "The exact one-line72-byte insertion is the only source change; its forward construction and inverse both reproduce the entire frozen source.",
    "All19 public arguments, the full result, both private helper bodies, imports, lexical opens, and strict/resource options remain byte-identical.",
    "The complete1061-byte audit and fully qualified19-argument application remain exactly ec071; the prior117+12 review remains the authority for the unchanged mathematical proof.",
    "Each of the nine named hypotheses already exists before the insertion and comes from a literal4 or5 specialization of Foundation column_equation or back_column_equation.",
    "Nat.reduceAdd normalizes only the closed additions4+1 and5+1 in those opaque carry/backCarry arguments. It does not assert a new row equality, alter symbolic N+1 widths, or add a premise.",
    "The insertion is located before the existing omega carry deductions, so those hypotheses expose numeral5/6 consistently with the already literal bound hypotheses.",
    "The saved N4 diagnostic is genuine evidence of unreduced1+1/2+1 atoms in a different module. Its failed-elaboration sorryAx remains historical and is not attributed to backward19.",
    "This focused preventive proof-delta review requests no source correction and claims no backward19 compiler result, kernel replay, runtime improvement, or final admission."
  ];
  return {schema:"p196-backward19-numeral-normalization-r1-independent-delta-v1",status:"PASS_FOCUSED_SOURCE_API_DELTA_NATIVE_PENDING",reviewer:"/root/verification_route",
    source_packet:packetPin,prior_source_packet:oldPacketPin,prior_independent:peerPin,
    current_source:U.pin(cur),original_source:U.pin(old),audit:U.pin(audit),diagnostic:U.pin(diagnostic),
    independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,
    exact_delta:{added_bytes:72,added_lines:1,inserted_text:inserted,anchor,inverse_exact:true},
    module:P.module,endpoint:P.endpoint,full_endpoint_count:1,explicit_arguments:19,argument_names:args,
    complete_public_header:d1[name].header,complete_literal_audit:audit,normalization,
    scope:{source_corrections_requested:0,full_prior_proof_re_review:false,prior_117_review_reused:true,new_public_premises:0,native:0,host:0,provider_original:0,refs:0,backward19_native_failure_claimed:false}
  };
}
