function reviewNongrowingSixThirteenPrefix(input) {
  const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()");
  const checks=[];
  const check=(id,pass,details)=>{checks.push({id,pass:!!pass,details});if(!pass)throw Error(id);};
  const eq=(id,actual,expected)=>check(id,JSON.stringify(actual)===JSON.stringify(expected),{actual,expected});
  const descriptor=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const P=JSON.parse(input.packet_raw);
  eq("complete-immutable-packet",U.pin(input.packet_raw),{bytes:316973,sha256:"9211dbb647d56e1969d59489ba6f667dd4c645816783d91f1e17305c0808d63c",git_blob:"437aed3d6605e83fc5b7f009239d8cebfb456c8c"});
  const paths=Object.keys(P.files).sort();
  eq("exact-ten-member-inventory",paths,["AUTHOR_DATA_REPORT.json","CHECK_SOURCE.js","COMPLETE_INPUTS.json","ENDPOINTS.json","EXECUTION_RECEIPT.json","ImportedAudit.lean.txt","NongrowingSixThirteenPrefix.lean.txt","PROOF.md","REPRODUCTION.json","reproduce.js"].sort());
  for(const path of paths)eq("whole-member:"+path,U.pin(P.files[path].content),descriptor(P.files[path]));
  const S=P.files[P.source_file].content,A=P.files[P.audit_file].content,M=JSON.parse(P.files[P.metadata_file].content),AI=JSON.parse(P.files["COMPLETE_INPUTS.json"].content);
  const F=AI.foundation.content,module="P196.Direct196Nongrowth.NongrowingSixThirteenPrefix";
  eq("source-exact-authority",U.pin(S),{bytes:2489,sha256:"20adc0cf20d552c92d69d16b66ba196841ae03e3a1b534fbac45638d0cd88900",git_blob:"cef1a9a9cf6960ee54e21b123230095cb0172397"});
  eq("full-audit-exact-authority",U.pin(A),{bytes:1156,sha256:"1696bbca104c8c3bd3c801175caaa4af286d2cf5937b8114dffd69e349fdf9de",git_blob:"726b1e45ecf74a3c318567907eb3b0eeeac8bd7e"});
  eq("Foundation-exact-whole-body",U.pin(F),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
  for(const [n,s] of [["source",S],["audit",A]]){eq("author-input:"+n,AI[n].content,s);eq("author-input-pin:"+n,U.pin(AI[n].content),descriptor(AI[n]));}
  eq("author-input-metadata",AI.metadata,M);
  eq("packet-module",P.module,module);eq("metadata-module",M.module,module);
  eq("public-scope-counts",[P.full_endpoint_count,P.public_argument_counts,M.full_endpoint_count,M.public_argument_counts],[2,[8,8],2,[8,8]]);
  eq("only-import",Array.from(S.matchAll(/^import (.+)$/gm),x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
  eq("audit-only-target-import",Array.from(A.matchAll(/^import (.+)$/gm),x=>x[1]),[module]);
  eq("no-pending-import",P.source_only_dependencies,[]);
  eq("all-public-names",Array.from(S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),["nongrowing_six_to_thirteen_forces_next_upper_nine","nongrowing_six_with_eighteen_forces_fourteen"]);
  eq("all-private-names",Array.from(S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),["low_four_of_sixteen","reflected_next_carry"]);
  for(const [label,body] of [["source",S],["audit",A]]){
    check(label+"-actual-open",body.includes("open DecimalDigits FoldedDecimal"),"Both used namespaces are explicitly in lexical scope.");
    for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check(label+"-option:"+opt,body.includes("set_option "+opt),opt);
    check(label+"-no-proof-hole-or-custom-axiom",!/\b(sorry|admit|native_decide|unsafe|partial|axiom)\b/.test(body),"No proof admissions or native computation bypass.");
    check(label+"-no-linter-limit-bypass",!/(warningAsError\s+false|maxHeartbeats\s+0|linter\.)/.test(body),"Strict compiler settings are not relaxed.");
  }
  const names=["nongrowing_six_to_thirteen_forces_next_upper_nine","nongrowing_six_with_eighteen_forces_fourteen"];
  const argLists=[["h","W","hh","hW","hNG","hThird","hFourth","hNext"],["h","W","hh","hW","hNG","hThird","hFourth","hFifth"]];
  const publicHeads=names.map(n=>{const start=S.indexOf("theorem "+n+"\n"),end=S.indexOf(" := by",start);check("complete-header-terminator:"+n,start>=0&&end>start,"Terminate only at theorem proof boundary.");return S.slice(start,end);});
  const expectedHeads=[
"theorem nongrowing_six_to_thirteen_forces_next_upper_nine\n    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)\n    (hW : 6≤W) (hNG : carry h W=0)\n    (hThird : h 3=16) (hFourth : h 4=6)\n    (hNext : nextColumns h W 4=13) :\n    h 5≤9 ∧ carry h (W-5)=0 ∧ carry h 4=1",
"theorem nongrowing_six_with_eighteen_forces_fourteen\n    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)\n    (hW : 6≤W) (hNG : carry h W=0)\n    (hThird : h 3=16) (hFourth : h 4=6)\n    (hFifth : h 5=18) :\n    nextColumns h W 4=14"];
  const auditExamples=Array.from(A.matchAll(/^example[\s\S]*?(?=^#print axioms)/gm),x=>x[0].trimEnd());
  eq("two-complete-example-bodies",auditExamples.length,2);
  eq("all-two-axiom-queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),names.map(n=>module+"."+n));
  const fullEndpointTable=[];
  for(let i=0;i<2;i++){
    const n=names[i],head=publicHeads[i],auditType=head.replace("theorem "+n,"example"),call="  exact "+module+"."+n+" "+argLists[i].join(" ");
    eq("literal-complete-public-type:"+i,head,expectedHeads[i]);
    eq("independent-argument-parser:"+i,U.args(S,n),argLists[i]);
    eq("endpoint-metadata-name:"+i,M.endpoints[i].name,n);
    eq("endpoint-metadata-arguments:"+i,M.endpoints[i].argument_names,argLists[i]);
    eq("endpoint-metadata-complete-header:"+i,M.endpoints[i].complete_public_header,head);
    eq("endpoint-metadata-literal-audit:"+i,M.endpoints[i].complete_literal_audit_type,auditType);
    eq("entire-audit-example-and-exact-call:"+i,auditExamples[i],auditType+" := by\n"+call);
    fullEndpointTable.push({module,endpoint:n,fully_qualified_name:module+"."+n,explicit_argument_count:8,explicit_arguments:argLists[i],complete_public_header:head,complete_literal_audit:auditExamples[i]});
  }
  const requiredFoundation={
    carry:"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
    admissible:"def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)",
    folded:"theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"
  };
  for(const [n,t] of Object.entries(requiredFoundation))check("exact-Foundation-contract:"+n,F.includes(t),t);
  const foldedPosition=F.indexOf(requiredFoundation.folded);
  check("FoldedDecimal-emission-lexical-scope",F.lastIndexOf("namespace FoldedDecimal",foldedPosition)>F.lastIndexOf("end FoldedDecimal",foldedPosition),"The unqualified theorem is supplied by the explicit open.");
  const spans={
    "low-carry-bound":"carry_bounded h W hh.2.2.1 3 (by omega)",
    "low-carry-definition":"change (h 3+carry h 3)/10=1\n  rw [hThird]\n  omega",
    "reflection-index":"have hIndex : W-1-5=W-6 := by omega",
    "successor-index":"have hSucc : W-6+1=W-5 := by omega",
    "actual-symmetry":"have hSym := hh.2.2.2.1 5 (by omega)\n  rw [hIndex] at hSym",
    "carry-congruence-direction":"congrArg (carry h) hSucc.symm",
    "carry-definitional-recursion":"_=(h (W-6)+carry h (W-6))/10 := rfl",
    "reflected-coefficient-direction":"_=(h 5+carry h (W-6))/10 := by rw [←hSym]",
    "first-reflected-bit-bound":"carry_bounded h W hh.2.2.1 (W-5) (Nat.sub_le _ _)",
    "first-emission-normalization":"rw [hFourth,hLow,hIndex,hNext] at hEmit",
    "actual-reflected-zero":"have hBackZero : carry h (W-5)=0 := by omega",
    "upper-nine-from-reflected-quotient":"have hBack := reflected_next_carry h W hh hW\n  have hUpper : h 5≤9 := by omega",
    "complete-three-result":"exact ⟨hUpper,hBackZero,hLow⟩",
    "second-inner-bit-bound":"carry_bounded h W hh.2.2.1 (W-6) (Nat.sub_le _ _)",
    "eighteen-normalization":"rw [hFifth] at hBack\n  have hBackOne : carry h (W-5)=1 := by omega",
    "second-emission-normalization":"rw [hFourth,hLow,hIndex,hBackOne] at hEmit\n  exact hEmit"
  };
  for(const [n,t] of Object.entries(spans))check("proof-span:"+n,S.includes(t),t);
  eq("exact-two-Foundation-emission-calls",(S.match(/folded_emission_no_overflow h W 4 \(by omega\) hh\.2\.2\.2\.1 hNG/g)||[]).length,2);
  check("no-free-carry-arguments",publicHeads.every(x=>!/\((?:eta|theta|phi|alpha|beta|gamma|c|b|z)\s*:/.test(x)),"All low and reflected cuts are computed from h.");
  check("no-future-or-selected-or-ancestry-premise",publicHeads.every(x=>!/(selected|Canonical|wordPrefix|step|iterate)/.test(x)),"Generic forward scope needs neither a future Q cut nor historical witnesses.");
  const indexFixtures=[6,7,8,9,10,19,20,100000].map(W=>({W,four_inside:4<W,five_inside:5<W,reflected5:Math.max(0,W-1-5),inner:Math.max(0,W-6),inner_successor:Math.max(0,W-6)+1,reflected4:Math.max(0,W-1-4),cut:Math.max(0,W-5)}));
  check("index-boundary-fixtures",indexFixtures.every(r=>r.four_inside&&r.five_inside&&r.reflected5===r.inner&&r.inner_successor===r.cut&&r.reflected4===r.cut),indexFixtures);
  const lowBits=[0,1].map(c=>({carry3:c,carry4:Math.floor((16+c)/10)}));
  eq("low-carry-interval",lowBits,[{carry3:0,carry4:1},{carry3:1,carry4:1}]);
  const outputs=[0,1].map(b=>({actual_reflected:b,output:(6+1)%10+(6+b)%10}));
  eq("actual-nongrowing-fourth-emission",outputs,[{actual_reflected:0,output:13},{actual_reflected:1,output:14}]);
  const fifthChecks=[];
  for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
    const b=Math.floor((x+z)/10),g4=7+(6+b)%10;
    fifthChecks.push({x,z,b,g4});
  }
  check("supplemental-bounded-zero-quotient-implication",fifthChecks.filter(x=>x.g4===13).every(x=>x.b===0&&x.x<=9),"All38 bounded fifth-column fixtures satisfy the analytic implication.");
  eq("eighteen-two-inner-cuts",fifthChecks.filter(x=>x.x===18),[{x:18,z:0,b:1,g4:14},{x:18,z:1,b:1,g4:14}]);
  eq("unbounded-natural-zero-quotient-upper-end",10*0+9,9);
  eq("companion-final-definitional-numeral",(6+1)%10+(6+1)%10,14);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const decimal=BigInt(AI.actual_new_diagnostic.new_H),successor=decimal+reverse(decimal);
  const digits=decimal.toString().split("").reverse().map(Number),gd=successor.toString().split("").reverse().map(Number);
  const q=digits.map((d,i)=>d+digits[digits.length-1-i]),gq=gd.map((d,i)=>d+gd[gd.length-1-i]),c=[0];
  for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));
  const diag=AI.actual_new_diagnostic;
  eq("fixed-diagnostic-direct-decimal-next",successor.toString(),diag.new_G);
  eq("fixed-diagnostic-column-prefixes",[q.slice(0,6),gq.slice(0,5)],[diag.H_first6,diag.G_first5]);
  eq("fixed-diagnostic-actual-carries",[c[digits.length],c[4],c[digits.length-5]],[0,1,1]);
  eq("fixed-diagnostic-fourteen-retained",gq[4],14);
  const author=new Function(P.files["CHECK_SOURCE.js"].content+"\nreturn run;")()(AI);
  eq("entire-author-report-exact-reproduction",author.report_text,P.files["AUTHOR_DATA_REPORT.json"].content);
  eq("author-count-and-findings",[author.report.checks_passed,author.report.findings_count],[83,11]);
  const receipt=JSON.parse(P.files["EXECUTION_RECEIPT.json"].content),recipe=JSON.parse(P.files["REPRODUCTION.json"].content);
  eq("author-receipt-source-counts",[receipt.actual_cloud_runs,receipt.whole_report_byte_identical,receipt.checks,receipt.findings],[2,true,83,11]);
  for(const [key,path] of [["checker","CHECK_SOURCE.js"],["inputs","COMPLETE_INPUTS.json"],["report","AUTHOR_DATA_REPORT.json"]])eq("execution-receipt-identity:"+key,receipt[key],descriptor(P.files[path]));
  for(const [path,pin] of Object.entries(recipe.files))eq("author-reproduction-member:"+path,pin,descriptor(P.files[path]));
  eq("author-no-native-provider-ref",[P.native,P.host,P.provider_originals,P.refs,P.carry_assignment_search],[0,0,0,0,0]);
  const findings=[
    {name:"Exact forward clock",status:"PASS",detail:"Both endpoints require carry h W=0 and use the accepted nongrowing emission API. No growing predecessor equation is substituted."},
    {name:"Minimal actual prefix",status:"PASS",detail:"Only h3=16 and h4=6 are used from the retained prefix; admissibility and W>=6 provide all bit bounds, symmetry and interior positions."},
    {name:"Actual low cut",status:"PASS",detail:"carry h4=floor((16+carry h3)/10)=1 for the bounded actual predecessor carry."},
    {name:"Exact reflected recurrence",status:"PASS",detail:"W-1-5=W-6 and W-6+1=W-5 transport admissible symmetry and carry recursion to the exact cut carry h(W-5). The congruence and symmetry rewrites have the required directions."},
    {name:"Universal forward bound",status:"PASS",detail:"The accepted emission gives output4=7+(6+b)%10=13+b for actual b<=1. Output13 implies b=0. The reflected recurrence then implies h5+inner<10, so h5<=9 without any additional inner-cut premise."},
    {name:"Compatible fourteen arm",status:"PASS",detail:"h5=18 and inner<=1 imply b=1 and output4=14. This arm is explicitly proved and must remain in the actual full24 wrapper."},
    {name:"No invented carry or room",status:"PASS",detail:"No free bit, selected index, future Q cut, center assumption, chosen model interior or canonical ancestor hypothesis is introduced in the eight-argument interfaces."},
    {name:"Literal full audits",status:"PASS",detail:"Both complete public statements, all eight argument positions, exact theorem calls and axiom queries match the independent extraction and metadata."},
    {name:"Proof syntax and index scope",status:"PASS_SOURCE_ONLY",detail:"Both helper bodies and both public proof compositions are inspected against exact Foundation definitions. The final exact hEmit closes by definitional numeral reduction; source review is not a Lean elaboration or native-performance claim."},
    {name:"Supplemental arithmetic",status:"PASS_DATA",detail:"Small bounded equation fixtures and exact minimum-width index fixtures corroborate the universal analytic proof. They are neither arbitrary-word enumeration nor a replacement for the Lean proof."},
    {name:"Fixed diagnostic qualification",status:"PASS_DATA",detail:"Independent BigInt reverse-and-add checks the one provided H5=18 example and its output14. No new model was searched and no actual196 or backward-chain satisfaction is inferred."},
    {name:"Separate backward authority",status:"REQUIRED_SCOPE",detail:"The independent backward theorem supplies H5=18 under its own19 hypotheses. The contradiction with this forward theorem additionally requires G4=13; a bare H-prefix exclusion in the unchanged full24 domain would be too strong."},
    {name:"Author reproducibility",status:"PASS",detail:"The complete author83+11 report and all ten member pins, metadata, execution receipt and reproduction references reproduce exactly from the included raw inputs."},
    {name:"Execution boundary",status:"SOURCE_ONLY",detail:"This independent report uses cloud JavaScript DATA checks only. No host/Python/Lean/native run, provider-original acquisition or ref mutation occurred."}
  ];
  return {schema:"p196-nongrowing-six-thirteen-prefix-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"verification_route",source_packet:U.pin(input.packet_raw),source:U.pin(S),audit:U.pin(A),foundation:U.pin(F),independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,full_endpoint_table:fullEndpointTable,arithmetic_crosschecks:{indexFixtures,lowBits,outputs,fifthChecks,provided_fixed_diagnostic:{H:decimal.toString(),G:successor.toString(),Hfirst6:q.slice(0,6),Gfirst5:gq.slice(0,5),actual_carries:[c[digits.length],c[4],c[digits.length-5]]}},scope:{full_endpoints:2,explicit_arguments:[8,8],imports:["P196.Foundations.LychrelDigitSums"],native:0,host:0,provider_originals:0,refs:0,actual196_claim:false}};
}
