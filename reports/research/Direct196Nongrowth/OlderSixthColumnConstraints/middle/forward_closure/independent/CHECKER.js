function reviewMiddleEighteenForwardClosure(input){
 const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()"),P=JSON.parse(input.packet_raw),files=Array.isArray(P.files)?Object.fromEntries(P.files.map(x=>[x.path,x])):P.files,checks=[];
 const compact=x=>JSON.stringify(x).length>2200?{serialized_pin:U.pin(JSON.stringify(x))}:x;
 const check=(id,ok,details)=>{checks.push({id,pass:!!ok,details});if(!ok)throw Error(id);};
 const eq=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
 const descriptor=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 eq("whole-packet-identity",U.pin(input.packet_raw),{bytes:270009,sha256:"48a378677ef213df6bbe7bb798698b90f51cf7be85ce13842e26f33819574c6e",git_blob:"9386aa4847c0d354ad0ab3d2198e373587d9e126"});
 eq("seven-exact-members",Object.keys(files).sort(),["SOURCE.lean.txt","ImportedAudit.lean.txt","ENDPOINTS.json","PROOF.md","LOCAL_ARITHMETIC.js","LOCAL_ARITHMETIC.json","COMPLETE_INPUTS.json"].sort());
 for(const [name,x] of Object.entries(files))eq("raw-member:"+name,U.pin(x.content),descriptor(x));
 const S=files["SOURCE.lean.txt"].content,A=files["ImportedAudit.lean.txt"].content,M=JSON.parse(files["ENDPOINTS.json"].content),I=JSON.parse(files["COMPLETE_INPUTS.json"].content),F=I.foundation;
 const module="P196.Direct196Nongrowth.MiddleEighteenForwardClosure",name="middle_eighteen_forces_fifteen",args=["h","g","f","W","hh","hg","hf","hW","hhNG","hgNG","hfG","hHG","hGF","hh4","hh5","hg4","hf3","hf4"];
 eq("current-source",U.pin(S).git_blob,"09c4db6c5e2096a2b89745ad0cc879f472c596c1");
 eq("current-audit",U.pin(A).git_blob,"75e63c33fe253f083002edd582b361bbeea3131b");
 eq("Foundation-complete-body",U.pin(F),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
 eq("complete-input-source",I.source,S);eq("complete-input-audit",I.audit,A);eq("complete-input-arithmetic",I.local_arithmetic_program,files["LOCAL_ARITHMETIC.js"].content);
 eq("module",[P.module,M.module],[module,module]);
 eq("full-public-arity",[P.full_endpoint_count,P.public_argument_counts,M.full_endpoint_count,M.public_argument_counts],[1,[18],1,[18]]);
 eq("all-public-names",Array.from(S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),[name]);
 eq("zero-new-private-theorems",(S.match(/^private theorem /gm)||[]).length,0);
 eq("source-only-Foundation-import",Array.from(S.matchAll(/^import (.+)$/gm),x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("audit-only-current-import",Array.from(A.matchAll(/^import (.+)$/gm),x=>x[1]),[module]);
 eq("all18-explicit-arguments",U.args(S,name),args);
 eq("metadata-argument-order",M.endpoints[0].arguments,args);
 const start=S.indexOf("theorem "+name),end=S.indexOf(" := by",start),head=S.slice(start,end);
 eq("metadata-complete-full-type",M.endpoints[0].full_type,head);
 const expected="theorem middle_eighteen_forces_fifteen\n    (h g f : Nat → Nat) (W : Nat)\n    (hh : Admissible W h) (hg : Admissible W g) (hf : Admissible W f)\n    (hW : 6 ≤ W)\n    (hhNG : carry h W = 0) (hgNG : carry g W = 0)\n    (hfG : carry f W = 1)\n    (hHG : ∀ i, i < W → nextColumns h W i = g i)\n    (hGF : ∀ i, i < W → nextColumns g W i = f i)\n    (hh4 : h 4 = 6) (hh5 : h 5 = 18)\n    (hg4 : g 4 = 14) (hf3 : f 3 = 5) (hf4 : f 4 = 9) :\n    (16 ≤ g 5 ∧ g 5 ≤ 17) ∧\n    (13 ≤ f 5 ∧ f 5 ≤ 16) ∧ nextColumns f W 4 = 15";
 eq("independent-complete-18-type",head,expected);
 const auditHead=head.replace("theorem "+name,"example");
 const ix=A.indexOf("example\n"),ae=A.indexOf("\n#print axioms",ix),auditExample=A.slice(ix,ae).trimEnd();
 eq("full-literal-example-and-exact-call",auditExample,auditHead+" := by\n  exact "+module+"."+name+"\n    "+args.join(" "));
 eq("one-example",(A.match(/^example/gm)||[]).length,1);
 eq("full-axiom-query",Array.from(A.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),[module+"."+name]);
 eq("source-axiom-query",Array.from(S.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),[name]);
 for(const [n,x] of [["source",S],["audit",A]]){check(n+"-scope",x.includes("open DecimalDigits FoldedDecimal"),"Exact lexical namespaces are explicit.");check(n+"-implicit-false",x.includes("set_option autoImplicit false"),"No undeclared implicit inputs.");check(n+"-no-admission",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(x),"No proof hole or custom axiom.");}
 for(const option of ["Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("source-resource:"+option,S.includes("set_option "+option),option);
 const api={
 carry:"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
 bound:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
 emit_ng:"theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
 carry_back:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
 delay:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
 emit_g:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)"
 };
 for(const [n,t] of Object.entries(api))check("exact-Foundation:"+n,F.includes(t),t);
 const spans={
 hlow4:"carry_bounded h W hh.2.2.1 4 (by omega)",
 glow4:"carry_bounded g W hg.2.2.1 4 (by omega)",
 flow3:"carry_bounded f W hf.2.2.1 3 (by omega)",
 hlow5:"change (h 4 + carry h 4) / 10 = 0\n    rw [hh4]\n    omega",
 glow5:"change (g 4 + carry g 4) / 10 = 1\n    rw [hg4]\n    omega",
 flow4:"change (f 3 + carry f 3) / 10 = 0\n    rw [hf3]\n    omega",
 hback6:"carry_bounded h W hh.2.2.1 (W-1-5) (by omega)",
 hexactng:"folded_emission_no_overflow h W 5 (by omega) hh.2.2.2.1 hhNG",
 hexactedge:"rw [hHG 5 (by omega), hh5, hLowH5] at hEmitH",
 grange:"have hGRange : 16 ≤ g 5 ∧ g 5 ≤ 17 := by omega",
 gback6:"carry_bounded g W hg.2.2.1 (W-1-5) (by omega)",
 gexactng:"folded_emission_no_overflow g W 5 (by omega) hg.2.2.2.1 hgNG",
 gexactedge:"rw [hGF 5 (by omega), hLowG5] at hEmitG",
 frange:"have hFRange : 13 ≤ f 5 ∧ f 5 ≤ 16 := by omega",
 fback6:"carry_bounded f W hf.2.2.1 (W-1-5) (by omega)",
 fback5:"(folded_carry_transition f W 5 (by omega) hf.2.2.2.1).2",
 b5:"have hBackF5 : carry f (W-5) = 1 := by omega",
 index4:"have hIndex4 : W-1-4 = W-5 := by omega",
 fback4:"(folded_carry_transition f W 4 (by omega) hf.2.2.2.1).2",
 sameback5:"rw [hf4, hIndex4, hBackF5] at hFoldF4",
 b4:"have hBackF4 : carry f (W-4) = 1 := by omega",
 index3:"have hIndex3 : W-1-3 = W-4 := by omega",
 delay3:"folded_delay_update f W 3 (by omega) hf.2.2.2.1",
 delayedindex:"simp only [Nat.reduceAdd] at hDelay",
 delayrewrite:"rw [hf3, hIndex3, hBackF4] at hDelay",
 six:"have hDelayed : extended f W (W-4) = 6 := by omega",
 growing4:"have hEmitF := folded_emission_overflow f W 4 (by omega) hfG",
 fifteen:"rw [hf4, hLowF4, hDelayed] at hEmitF",
 entire_result:"exact ⟨hGRange, hFRange, hFifteen⟩"
 };
 for(const [n,s] of Object.entries(spans))check("proof-step:"+n,S.includes(s),s);
 const lows=[0,1].map(b=>({b,cH5:Math.floor((6+b)/10),cG5:Math.floor((14+b)/10),cF4:Math.floor((5+b)/10)}));
 eq("independent-low-carry-intervals",lows,[{b:0,cH5:0,cG5:1,cF4:0},{b:1,cH5:0,cG5:1,cF4:0}]);
 const gs=[0,1].map(b=>(18+0)%10+(18+b)%10);
 eq("independent-G5-values",gs,[16,17]);
 const frows=[];for(const g5 of [16,17])for(const bg of [0,1])frows.push({g5,bg,f5:(g5+1)%10+(g5+bg)%10});
 eq("independent-F5-values",frows,[{g5:16,bg:0,f5:13},{g5:16,bg:1,f5:14},{g5:17,bg:0,f5:15},{g5:17,bg:1,f5:16}]);
 const br=[];for(let f5=13;f5<=16;f5++)for(const b6 of [0,1]){const b5=Math.floor((f5+b6)/10),b4=Math.floor((9+b5)/10),delayed=(5+b4)%10,out=(9+0)%10+delayed;br.push({f5,b6,b5,b4,delayed,out});}
 check("independent-two-reflected-ones-and-fifteen",br.every(x=>x.b5===1&&x.b4===1&&x.delayed===6&&x.out===15),br);
 const indices=[6,7,8,19,1000].map(W=>({W,room5:5<W,b6:Math.max(0,W-1-5),b5:Math.max(0,W-5),b5from4:Math.max(0,W-1-4),b4:Math.max(0,W-4),b4from3:Math.max(0,W-1-3),delay:Math.max(0,W-(3+1))}));
 check("exact-reflected-index-fixtures",indices.every(x=>x.room5&&x.b5===x.b5from4&&x.b4===x.b4from3&&x.b4===x.delay),indices);
 const arithmetic=new Function(files["LOCAL_ARITHMETIC.js"].content+"\nreturn checkMiddleClosureArithmetic;")()();
 eq("author64-entire-raw-reproduction",JSON.stringify(arithmetic,null,2)+"\n",files["LOCAL_ARITHMETIC.json"].content);
 eq("author64-scoped-result",[arithmetic.cases,arithmetic.G5,arithmetic.F5,arithmetic.A4,arithmetic.native],[64,[16,17],[13,14,15,16],[15],0]);
 eq("explicit-source-only-scope",[P.native,M.native,M.actual196_claim],[0,0,false]);
 check("no-free-cut-or-selected-premise",!/\((eta|theta|phi|selected|backCarry|lowCarry)\s*:/.test(head),"Every carry is derived from the SAME actual row.");
 check("same-three-row-width-domain",head.includes("(hh : Admissible W h) (hg : Admissible W g) (hf : Admissible W f)"),"No implicit different width is substituted at either nongrowth edge.");
 const findings=[
 {name:"Full18 interface",status:"PASS",detail:"The complete source statement and literal audit have exactly18 explicit inputs, with actual admissibility and clocks for all three SAME-width rows."},
 {name:"Correct clock order",status:"PASS",detail:"The proof uses H nongrowth, G nongrowth and F growth in that order. Its two actual pointwise relations are used at index5; no extra source realization is assumed."},
 {name:"Derived low cuts",status:"PASS",detail:"Actual carry bounds and coefficients6,14,5 derive cH5=0,cG5=1,cF4=0. None is a public free bit."},
 {name:"First propagated interval",status:"PASS",detail:"The accepted H nongrowth emission at5 gives G5=8+(18+bH6)%10, soG5 is16 or17 for the bounded actual reflected carry."},
 {name:"Second propagated interval",status:"PASS",detail:"The accepted G nongrowth emission gives F5 in13..16 fromG5 in16..17 and actual cG5=1."},
 {name:"Reflected carry direction",status:"PASS",detail:"The second conjunct of folded_carry_transition gives the backwards carry. F5>=13 and<=16 force bF5=1; coefficientF4=9 then forces bF4=1."},
 {name:"Delayed growing digit",status:"PASS",detail:"folded_delay_update at3 normalizes3+1 to4 and W-1-3 toW-4, producing delayed digit6. The actual growing emission at4 is9+6=15."},
 {name:"Nat subtraction room",status:"PASS",detail:"W>=6 places all indices3,4,5 inside the row. The two explicit subtraction equalities bind the same reflected cuts; there is no unproved center or terminal-index assumption."},
 {name:"Whole conclusion retained",status:"PASS",detail:"Both propagated intervals and nextColumns f W4=15 are returned together; the full audit repeats the entire conclusion and all18 arguments."},
 {name:"Exact Foundation APIs",status:"PASS_SOURCE_ONLY",detail:"All five carry/emission/transport contracts and actual admissibility projections match the complete pinned Foundation source. Static review does not claim elaboration or a runtime performance result."},
 {name:"Supplemental arithmetic",status:"PASS_DATA",detail:"Independent short interval computations corroborate the analytic proof, and the supplied64-row local arithmetic report reproduces exactly. No finite-width or arbitrary-history search was performed."},
 {name:"Actual consumer boundary",status:"REQUIRED_SCOPE",detail:"This generic theorem does not itself prove actual196 or r=8. The consumer must transport the SAME canonical rows, derive H5=18/G4=14/F4=9 and compare actual growing A4 with r+7."},
 {name:"Execution",status:"SOURCE_ONLY",detail:"Two deterministic cloud DATA reproductions are available from complete raw inputs. No Lean/host/native execution, provider-original acquisition or ref action occurred."}
 ];
 return {schema:"p196-middle-eighteen-forward-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"verification_route",source_packet:U.pin(input.packet_raw),source:U.pin(S),audit:U.pin(A),foundation:U.pin(F),independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,full_endpoint_table:[{module,endpoint:name,fully_qualified_name:module+"."+name,explicit_argument_count:18,explicit_arguments:args,complete_public_header:head,complete_literal_audit:auditExample}],independent_arithmetic:{lows,gs,frows,br,indices},scope:{full_endpoints:1,arguments:18,native:0,host:0,provider_originals:0,refs:0,actual196_claim:false}};
}
