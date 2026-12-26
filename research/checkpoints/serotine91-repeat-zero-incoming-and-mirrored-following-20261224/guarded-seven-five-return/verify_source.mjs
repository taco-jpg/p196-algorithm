function utf8(s){
 let n=0;for(const c of s){let p=c.codePointAt(0);if(p>=0xD800&&p<=0xDFFF)p=0xFFFD;n+=p<0x80?1:p<0x800?2:p<0x10000?3:4;}
 const b=new Uint8Array(n);let i=0;for(const c of s){let p=c.codePointAt(0);if(p>=0xD800&&p<=0xDFFF)p=0xFFFD;if(p<0x80)b[i++]=p;else if(p<0x800){b[i++]=0xC0|(p>>>6);b[i++]=0x80|(p&63);}else if(p<0x10000){b[i++]=0xE0|(p>>>12);b[i++]=0x80|((p>>>6)&63);b[i++]=0x80|(p&63);}else{b[i++]=0xF0|(p>>>18);b[i++]=0x80|((p>>>12)&63);b[i++]=0x80|((p>>>6)&63);b[i++]=0x80|(p&63);}}return b;
}
function padHash(b){
 const n=Math.ceil((b.length+9)/64)*64,p=new Uint8Array(n);p.set(b);p[b.length]=128;
 const hi=Math.floor(b.length/0x20000000),lo=(b.length*8)>>>0;
 for(let j=0;j<4;j++){p[n-8+j]=(hi>>>(24-8*j))&255;p[n-4+j]=(lo>>>(24-8*j))&255;}return p;
}
function hexWords(a){return Array.from(a,x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256(b){
 const K=new Uint32Array([0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]);
 const H=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),p=padHash(b),w=new Uint32Array(64),rr=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<p.length;o+=64){
  for(let j=0;j<16;j++){const q=o+4*j;w[j]=(p[q]<<24)|(p[q+1]<<16)|(p[q+2]<<8)|p[q+3];}
  for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2],s0=rr(x,7)^rr(x,18)^(x>>>3),s1=rr(y,17)^rr(y,19)^(y>>>10);w[j]=(w[j-16]+s0+w[j-7]+s1)>>>0;}
  let[a,c,d,e,f,g,h,i]=H;
  for(let j=0;j<64;j++){const s1=rr(f,6)^rr(f,11)^rr(f,25),ch=(f&g)^(~f&h),t1=(i+s1+ch+K[j]+w[j])>>>0,s0=rr(a,2)^rr(a,13)^rr(a,22),maj=(a&c)^(a&d)^(c&d),t2=(s0+maj)>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
  const v=[a,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;
 }return hexWords(H);
}
function sha1(b){
 const H=new Uint32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]),p=padHash(b),w=new Uint32Array(80),rl=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let o=0;o<p.length;o+=64){
  for(let j=0;j<16;j++){const q=o+4*j;w[j]=(p[q]<<24)|(p[q+1]<<16)|(p[q+2]<<8)|p[q+3];}
  for(let j=16;j<80;j++)w[j]=rl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);
  let[a,c,d,e,f]=H;
  for(let j=0;j<80;j++){let fn,k;if(j<20){fn=(c&d)|(~c&e);k=0x5a827999;}else if(j<40){fn=c^d^e;k=0x6ed9eba1;}else if(j<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}const t=(rl(a,5)+fn+f+k+w[j])>>>0;f=e;e=d;d=rl(c,30);c=a;a=t;}
  const v=[a,c,d,e,f];for(let j=0;j<5;j++)H[j]=(H[j]+v[j])>>>0;
 }return hexWords(H);
}
function gitBlob(b){const x=typeof b==="string"?utf8(b):b,h=utf8("blob "+x.length+"\0"),z=new Uint8Array(h.length+x.length);z.set(h);z.set(x,h.length);return sha1(z);}
function pin(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}

export function verifyFiles(files) {
 const checks=[];const ck=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};const same=(id,a,b)=>ck(id,a===b,{actual:pin(a),expected:pin(b)});
 const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]),old=JSON.parse(files["context/UpperElevenInlet.CONSTRUCTION.json"]);
 const source=files[m.source.path],audit=files["ImportedAudit.lean.txt"],owner=files["context/IncomingModes.lean.txt"];
 same("dependency-complete-source",files["context/UpperElevenInlet.lean.txt"],old.source);
 ck("dependency-source-pin",pin(old.source).sha256==="4ef81c75d26a2e8b31dc2387660dbb22f9f7280b398ba5006042e01e0e6ac614",pin(old.source));
 ck("sole-literal-import",c.imports.length===1&&c.imports[0]===old.module&&source.split("\n")[0]==="import "+old.module,c.imports);
 for(const [name,raw]of Object.entries(c.copied_helpers)){
   const start=owner.indexOf("private theorem "+name),end=owner.indexOf("\nprivate theorem ",start+1);
   const expected=owner.slice(start,end<0?owner.indexOf("\ntheorem ",start):end).trimEnd()+"\n\n";
   ck("copy-name-found-"+name,start>=0,name);same("copy-body-"+name,raw,expected);same("copy-file-"+name,files["copied/"+name+".lean.txt"],raw);
 }
 const point=old.goals[0].replace(/\bi\b/g,"p"),next=old.goals[1].replace(/\bi\b/g,"q");
 ck("first-whole-point",c.goals[0].includes("("+point+")"),pin(point));
 ck("second-whole-inlet",c.goals[0].includes("("+next+")"),pin(next));
 ck("A-result-whole-pair",c.goals[1].startsWith("    ("+c.goals[0]+") ∧\n"),true);
 ck("point-no-Q9-premise",!/\bhQ9\b/.test(c.arguments[0]),true);
 ck("actual-U9-explicit",c.arguments.every(a=>a.includes("(hUNine : u (k+1)=9)")),true);
 ck("physical-room-first",c.arguments[0].includes("(hRoom : k+2<E)"),true);
 ck("physical-room-second",c.arguments[1].includes("(hRoom : k+2<A)"),true);
 ck("base-five-seven-only",c.arguments[1].includes("(hBase : base=5 ∨ base=7)"),true);
 for(const [index,n]of c.names.entries()){
   ck("public-name-"+index,source.includes("\ntheorem "+n+"\n"+c.arguments[index]+" :\n"+c.goals[index]+" := by\n"),n);
   ck("public-no-omega-"+index,!/\bomega\b/.test(c.proofs[index]),true);
   ck("argument-count-"+index,c.call_arguments[index].split(" ").length===[23,33][index],[23,33][index]);
   const example="example\n"+c.arguments[index]+" :\n"+c.goals[index]+" := by\n  exact "+c.module+"."+n+" "+c.call_arguments[index]+"\n";
   same("full-expanded-example-"+index,m.type_examples[index],example);
 }
 let rendered=c.header+Object.values(c.copied_helpers).join("")+c.small_helpers+c.e_helper+c.a_helper;
 for(let i=0;i<c.names.length;i++)rendered+="theorem "+c.names[i]+"\n"+c.arguments[i]+" :\n"+c.goals[i]+" := by\n"+c.proofs[i]+"\n";
 rendered+=c.prints+"\nend "+c.module+"\n";
 same("complete-source-render",source,rendered);
 same("audit-native-render",audit,m.audit_header+m.type_examples.join("\n")+"\n"+c.prints);
 same("audit-normalized-render",audit,m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.prints);
 ck("source-pin",JSON.stringify(pin(source))===JSON.stringify(c.source),c.source);
 ck("audit-pin",JSON.stringify(pin(audit))===JSON.stringify(c.audit),c.audit);
 ck("full2-queries",(source.match(/^#print axioms /gm)||[]).length===2&&(audit.match(/^#print axioms /gm)||[]).length===2,2);
 ck("full2-examples",(audit.match(/^example$/gm)||[]).length===2,2);
 ck("no-placeholder",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|\baxiom\s/.test(source),true);
 ck("runtime-settings-unmodified",c.settings==="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n",true);

 const eProof=c.proofs[0],aProof=c.proofs[1];
 for(const phrase of [
  "pair_room_e E L k hLE hRoom",
  "have hValue : u p=9 := hUNine",
  "ElevenFiveFourMirroredFourNineInlet.actual_reflected_one_upper_eleven",
  "u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper",
  "eight_seventeen_one_ten e u E L k he hLE heg heu",
  "hpE hEPrevious hELow hUNine",
  "hUBNext,hTBNext,hRBNext,",
  "hULNext,hTLNext,hRLNext",
  "q-1=p := Nat.add_sub_cancel p 1",
  "ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine",
  "e u E L q he hu hLE heg heu (Nat.zero_lt_succ p) hqE",
  "hPreviousQ hLowQ hU0 hT0 hR0",
  "hULNext hUBNext hTLNext hTBNext hRLNext hRBNext",
  "exact ⟨hFirst,hEProfile,hSecond⟩"
 ])ck("first-proof-"+checks.length,eProof.includes(phrase),phrase);
 for(const phrase of [
  "base_parameters base hBase",
  "have hPair := physical_eight_seventeen_nine_pair",
  "hRoomE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine",
  "have hFirstECopy := hPair.2.1",
  "have hSecondECopy := hPair.2.2",
  "regular_incoming_data a e A E k base",
  "ha hEA hag hae hpA hAPrevious hALow",
  "one_or_ten_offset (a p)",
  "base (10-base) hAP hAlpha hInnerP hOffset hFirstBase hFirstBase8 hSum",
  "regular_incoming_data a e A E p (10-base)",
  "ha hEA hag hae hqA hFirst.2.1 hFirst.2.2",
  "terminal_bounded_offset (a q)",
  "(10-base) (base-2) hAQ hBackP hInnerQ hBackQ hLastBase hLastBase8",
  "hLastSum hRefQ hLowQ hSecondECover hBalanceAQ",
  "hFirst.1 hFirstECases",
  "hSecond.1 hSecondECases",
  "incoming_column_balance a e A E k ha hEA hag hae hpA",
  "incoming_column_balance a e A E p ha hEA hag hae hqA",
  "exact ⟨hPair,hAlpha,hBackP,hBackQ,hInnerQ,hOriginalP,hOriginalQ,"
 ])ck("second-proof-"+checks.length,aProof.includes(phrase),phrase);
 for(const phrase of [
  "have hGrowth := growth_identity e E p he heg hp0 hpE",
  "rw [hPrev,heu p hpL,hEPrevious,hUP] at hGrowth",
  "have hColumn := column_equation e p",
  "rw [hEP] at hColumn",
  "e p+carry e (E-p)=1+10*carry e (p+1)",
  "have hRef := back_equation e E p he hpE",
  "(he.2.2.1 p hpE) hPreviousBound hInnerBound (by decide) (by decide)",
  "hRef hLow hBalance",
  "hProfile.1,hProfile.2,hCases"
 ])ck("E-helper-"+checks.length,c.e_helper.includes(phrase),phrase);
 for(const phrase of [
  "incoming_column_balance a e A E k ha hEA hag hae hRoom",
  "shifted_balance (a p) (a k)",
  "hPrevious hLowP hOriginal",
  "back_equation a A p ha hpA",
  "change (a p+carry a p)/10=(a p+carry a (A-k))/10",
  "rw [hLowP]"
 ])ck("A-helper-"+checks.length,c.a_helper.includes(phrase),phrase);
 for(const phrase of [
  "have hSmall : a≤8 := by omega",
  "have hDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)",
  "rw [hDiv] at hLow",
  "have hBalance' : a+back=base+10*low := by omega"
 ])ck("scoped-first-scalar-"+checks.length,c.small_helpers.includes(phrase),phrase);
 for(const b of [5,7]) {
  ck("parameter-"+b,3<=b&&1<=10-b&&10-b<=8&&(10-b)+b===10&&2<=b-2&&b-2<=8&&(b-2)+(10-b)===8,{base:b,first_A_base:10-b,second_A_base:b-2});
 }
 ck("A-both-original-balances",c.goals[1].includes("a p+carry a p+a k+carry a (A-p)=")&&c.goals[1].includes("a q+carry a q+a p+carry a (A-q)="),true);
 ck("A-actual-cut-correlations",c.goals[1].includes("carry e (E-p)=1 ∧ carry e q=1")&&c.goals[1].includes("carry e (E-q)=0 ∧ carry e (q+1)=0"),true);
 ck("A-both-matching-lows",c.goals[1].includes("carry a q=carry a (A-p)")&&c.goals[1].includes("carry a (q+1)=carry a (A-q)"),true);
 const p=JSON.parse(files["PROVENANCE.json"]);
 ck("no-native-no-enumeration",!p.execution.native&&!p.execution.assignment_search&&!p.execution.provider_log_acquisition,p.execution);
 ck("no-closed-run",p.public_contract.actual_U9_guard&&!p.public_contract.free_bit_replacement&&!p.public_contract.closed_recurrence,p.public_contract);
 return {schema:"p196-author-seven-five-static-v1",status:"PASS",execution:"Portable JavaScript executed in functions, no host or native invocation",checks_passed:checks.length,checks_total:checks.length,source:pin(source),audit:pin(audit),full_endpoints:2,public_argument_counts:[23,33],checks,mathematical_notes:[
  "The first step requires the supplied actual U9 equality; neither matching ports nor Q9 alone implies it.",
  "The unchanged base1 helper is applied to the actual E reflected and low recurrences.",
  "The first old all-nine point and complete second old E/inlet point are both returned.",
  "The A-to-E identities use the same actual rows and growth, with no predecessor substitution.",
  "Only base5 and base7 are selected; both are explicit physical input alternatives.",
  "E1 is excluded by offset>=3 and the actual next low recurrence.",
  "E17 is excluded by the copied terminal_bounded_offset, not by dropping its branch.",
  "The source keeps both original A column balances and actual reflected/low correlations.",
  "Base7 returns A3 then A5, and base5 returns A5 then A3.",
  "The two fixed base arithmetic checks are parameter normalization, not an assignment census.",
  "An actual consumer must retain all other modes, selected exits and conclusion-side U9 guards.",
  "No global realization, unbounded recurrence or native acceptance is asserted."
 ]};
}

if(typeof process!=="undefined"&&process.argv[2]){const fs=await import("node:fs");const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const f=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));const report=verifyFiles(f);const raw=JSON.stringify(report,null,2)+"\n";if(process.argv[3])fs.writeFileSync(process.argv[3],raw);else process.stdout.write(raw);}
