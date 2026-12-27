function reviewOlderBranchSixthEighteen(input) {
 const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()");
 const pins={"source":{"bytes":4413,"sha256":"a33b3207470ac902e89a60ae8852ebffeb91f5a0f3eaf6badfcd096bae4259a1","git_blob":"aad299f44891cd1d43a17f5b86b105f9aa3f2312"},"audit":{"bytes":1061,"sha256":"a023bcc11e337d7caa66ee97345a97ea9d971682d8aea17e48b751316584cc65","git_blob":"ec071cf8f53167a96ff441360b94c6be3bebfeb2"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"}};
 const checks=[],fixtures=[];
 const check=(name,pass,evidence)=>{const x={name,pass:pass===true};if(evidence!==undefined)x.evidence=evidence;checks.push(x);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const key of ["source","audit","foundation"])check("Complete exact "+key,same(U.pin(input[key]),pins[key]),pins[key]);
 const s=input.source,a=input.audit,f=input.foundation;
 const module="P196.Direct196Nongrowth.OlderBranchSixthEighteen";
 const endpoint="two_nongrowing_after_growth_sixth_eighteen";
 const at=s.indexOf("theorem "+endpoint+"\n"),end=s.indexOf(":= by",at),header=s.slice(at,end).trimEnd();
 const ai=a.indexOf("example\n"),ae=a.indexOf(":= by",ai),auditHeader=a.slice(ai,ae).trimEnd();
 check("One full literal public statement",at>=0&&end>at&&ai>=0&&ae>ai&&header.replace("theorem "+endpoint,"example")===auditHeader);
 const args=U.args(s,endpoint),expectedArgs=["m","k","j","N","hm","hk","hj","hN","hmG","hkNG","hjNG","hmk","hkj","hm4","hk4","hj4","hck4","hcj4","hH4"];
 check("All19 explicit binders exactly",same(args,expectedArgs),args);
 check("Only Foundation direct import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("Only selected module audit import",same(a.match(/^import .+$/gm),["import "+module]));
 check("Source and audit expose all three required namespaces",[s,a].every(x=>x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
 for(const setting of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("Same exact source/audit option "+setting,s.includes(setting)&&a.includes(setting));
 check("No axiom/sorry/admit/native_decide/unsafe workaround",![s,a].some(x=>/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(x)));
 check("Only three theorem declarations",s.match(/^(?:private )?theorem /gm).length===3);
 check("Two private helpers and one public theorem",s.match(/^private theorem /gm).length===2&&s.match(/^theorem /gm).length===1);
 check("Complete audit19-argument application",a.includes("exact "+module+"."+endpoint+"\n    "+expectedArgs.join(" ")));
 check("Exact single full theorem axiom query",same(a.match(/^#print axioms .+$/gm),["#print axioms "+module+"."+endpoint]));
 const premiseTexts=[
 "(m k j : Nat → Nat) (N : Nat)",
 "(hm : Admissible N m)","(hk : Admissible (N+1) k)","(hj : Admissible (N+1) j)",
 "(hN : 6 ≤ N)","(hmG : carry m N = 1)","(hkNG : carry k (N+1) = 0)","(hjNG : carry j (N+1) = 0)",
 "(hmk : ∀ i, i < N+1 → nextColumns m N i = k i)",
 "(hkj : ∀ i, i < N+1 → nextColumns k (N+1) i = j i)",
 "(hm4 : m 4 = 6 ∨ m 4 = 15)","(hk4 : k 4 = 11)","(hj4 : j 4 = 3)",
 "(hck4 : carry k 4 = 1)","(hcj4 : carry j 4 = 0)",
 "(hH4 : nextColumns j (N+1) 4 = 6)"
 ];
 for(const p of premiseTexts)check("Exact retained premise "+p,header.includes(p));
 check("Conclusion concerns same J successor fifth index",header.endsWith("nextColumns j (N+1) 5 = 18"));
 check("No extra row H/free low or reflected-carry premise",!header.includes("backCarry")&&!header.includes("backOutput")&&args.length===19);
 check("No canonical/orbit/selected/center restriction in generic interface",!/(?:Canonical|orbit|selected|center|wordPrefix)/.test(header));
 const foundationContracts=[
 "def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
 "def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
 "def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
 "def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)",
 "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
 "output q i + 10 * carry q (i + 1) = q i + carry q i",
 "backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
 "theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9",
 "theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)\n    (hq : ∀ j, j < L → q j ≤ 18) : backCarry q L i ≤ 1",
 "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"
 ];
 for(let n=0;n<foundationContracts.length;n++)check("Literal accepted Foundation API "+n,f.includes(foundationContracts[n]));
 check("Nongrowth helper uses exact original width branch",s.includes("nextColumns q L i = output q i + backOutput q L i := by\n  simp only [nextColumns, hNG, if_pos rfl, columnSum, reflected, backOutput]"));
 check("Growth helper states original6width and correct next-width reflection",s.includes("nextColumns q N 5 = output q 5 + backOutput q N 4")&&s.includes("have h5 : 5 < N := by omega")&&s.includes("have hmirror : N-5 < N := by omega")&&s.includes("have hindex : N-5 = N-1-4 := by omega"));
 check("Growth helper explicitly selects growing branch and original extended digits",s.includes("rw [nextColumns, if_neg hnz, columnSum, reflected]")&&s.includes("simp only [Nat.add_sub_cancel, extended, if_pos h5, if_pos hmirror,\n    backOutput, hindex]"));
 for(const row of ["j","k"]){
  for(const i of [4,5]){
   check("Actual forward column equation "+row+i,s.includes("column_equation "+row+" "+i));
   check("Actual reflected symmetric column equation "+row+i,s.includes("back_column_equation "+row+" (N+1) "+i+" h"+row+".2.2.2.1 (by omega)"));
   check("Actual reflected output bound "+row+i,s.includes("output_bounded "+row+" ((N+1)-1-"+i+")"));
  }
  for(const i of [4,5,6])check("Actual bounded reflected carry "+row+i,s.includes("backCarry_bounded "+row+" (N+1) "+i+" h"+row+".2.2.1"));
 }
 check("Actual growing predecessor symmetry and two carry bounds",s.includes("back_column_equation m N 4 hm.2.2.2.1 (by omega)")&&s.includes("backCarry_bounded m N 4 hm.2.2.1")&&s.includes("backCarry_bounded m N 5 hm.2.2.1"));
 check("Both actual nongrowing edge applications use same width and indices",s.includes("rw [← hkj 4 (by omega)]")&&s.includes("rw [← hkj 5 (by omega)]")&&s.includes("nongrowing_pair k (N+1) 4 hkNG")&&s.includes("nongrowing_pair k (N+1) 5 hkNG"));
 check("Actual growing edge only used at index5",s.includes("rw [← hmk 5 (by omega)]")&&s.includes("growing_fifth_pair m N hN hmG"));
 const j4=[],k4=[],m4=[];
 for(let out=0;out<=9;out++)for(let c5=0;c5<=2;c5++)for(let backOut=0;backOut<=9;backOut++)for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++){
  if(out+10*c5===3&&out+backOut===6&&backOut+10*b4===3+b5)j4.push({out,c5,backOut,b4,b5});
  if(out+10*c5===12&&out+backOut===3&&backOut+10*b4===11+b5)k4.push({out,c5,backOut,b4,b5});
 }
 check("Independent bounded model J4 forces low5/back5 zero",same(j4,[{out:3,c5:0,backOut:3,b4:0,b5:0}]),j4);
 check("Independent bounded model K4 forces low5 one/back5 zero",same(k4,[{out:2,c5:1,backOut:1,b4:1,b5:0}]),k4);
 for(const q4 of [6,15])for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++)for(let out=0;out<=9;out++)if(out+10*b4===q4+b5)m4.push({q4,b4,b5,out});
 check("Independent reflected-M bound covers both6and15",m4.length===4&&m4.every(x=>x.out>=5),m4);
 const fifth=[];
 for(let k5=5;k5<=9;k5++)for(let bk6=0;bk6<=1;bk6++){
  if(Math.floor((k5+bk6)/10)!==0)continue;
  const ok5=(k5+1)%10,obk5=k5+bk6,j5=ok5+obk5;
  if(j5<=9)fifth.push({k5,bk6,ok5,obk5,j5});
 }
 check("Independent K5/J5 derivation has the unique9/9 solution",same(fifth,[{k5:9,bk6:0,ok5:0,obk5:9,j5:9}]),fifth);
 const final=[];
 for(let bj6=0;bj6<=1;bj6++)if(Math.floor((9+bj6)/10)===0)final.push({j5:9,cj5:0,bj5:0,bj6,output:9,backOutput:9+bj6,next:18+bj6});
 check("Independent same-row final output uniquely18",same(final,[{j5:9,cj5:0,bj5:0,bj6:0,output:9,backOutput:9,next:18}]),final);
 for(const N of [6,7,8,9,15,22,23,24,100]){const m=N-5,r=(N-1)-4;fixtures.push({N,output_width:N+1,reflected_at5:(N+1)-1-5,backOutput_at4:r});check("Boundary index model N="+N,5<N&&m<N&&m===r&&(N+1)-1-5===r);}
 const derived=[
 "have hcj5 : carry j 5 = 0 := by omega","have hck5 : carry k 5 = 1 := by omega",
 "have hbj5 : backCarry j (N+1) 5 = 0 := by omega","have hbk5 : backCarry k (N+1) 5 = 0 := by omega",
 "have hj5le : j 5 ≤ 9 := by omega","have hk5le : k 5 ≤ 9 := by omega",
 "have hbmLower : 5 ≤ backOutput m N 4 := by","rcases hm4 with hm4 | hm4 <;> omega",
 "have hk5Lower : 5 ≤ k 5 := by omega","have hk5nine : k 5 = 9 := by omega","have hj5nine : j 5 = 9 := by omega",
 "have hoj5 : output j 5 = 9 := by omega","have hobj5 : backOutput j (N+1) 5 = 9 := by omega",
 "rw [nongrowing_pair j (N+1) 5 hjNG, hoj5, hobj5]"
 ];for(const text of derived)check("Source matches analytic step "+text,s.includes(text));

 const packet=JSON.parse(input.packet),fileMap=new Map(packet.files.map(x=>[x.path,x]));
 const packetPin=U.pin(input.packet);
 check("Complete actual Root packet",packetPin.git_blob==="d8fa8813bb921a430d1488aefe9ba70190a44254"&&packetPin.sha256==="7022883be1f6210b74fa9762276a1fe68a2c579cd892a85e5b8971ed9a0e0e7e"&&packetPin.bytes===254408);
 check("Eight exact nonduplicate packet members",packet.files.length===8&&fileMap.size===8);
 for(const item of packet.files)check("Full packet member "+item.path,same(U.pin(item.content),{bytes:item.bytes,sha256:item.sha256,git_blob:item.git_blob}));
 const complete=JSON.parse(fileMap.get("COMPLETE_INPUTS.json").content),metadata=JSON.parse(fileMap.get("ENDPOINTS.json").content);
 for(const key of ["source","audit","foundation"])check("Complete constructor input "+key,complete[key].content===input[key]&&same(U.pin(complete[key].content),pins[key]));
 check("Metadata complete public header and all19 names",metadata.endpoints.length===1&&metadata.endpoints[0].complete_public_header===header&&same(metadata.endpoints[0].argument_names,expectedArgs));
 check("Metadata entire literal audit type",metadata.endpoints[0].complete_literal_audit_type===auditHeader);
 check("Packet full1/19 source-only dependency status",packet.full_endpoint_count===1&&same(packet.public_argument_counts,[19])&&packet.native===0&&packet.source_only_dependencies.length===0);
 check("Author scope explicitly retains G4=14",packet.scope_guard.includes("G4=13")&&packet.scope_guard.includes("G4=14")&&packet.scope_guard.includes("no bare H-prefix exclusion"));
 const authorArithmetic=Function(fileMap.get("LOCAL_ARITHMETIC_CHECK.js").content+";return checkLocalSixth;")()();
 check("Whole author160-candidate arithmetic report reproduced",JSON.stringify(authorArithmetic,null,2)+"\n"===fileMap.get("LOCAL_ARITHMETIC_RESULT.json").content&&authorArithmetic.candidates===160&&authorArithmetic.states.length===4);
 check("All sixteen inherited M prefix alternatives give only6or15 at4",complete.retained_fork_prefixes.length===16&&complete.retained_fork_prefixes.every(x=>x.length===5&&(x[4]===6||x[4]===15)));
 
 const findings=[
 {name:"Complete full19 generic contract",result:"PASS",details:"One public theorem takes the exact19 inputs. It concerns a single growing M→K edge followed by K→J and the actual nextColumns of J, with widths N→N+1→N+1 and N≥6. It makes no canonical-orbit, marked-v, center or actual196 occurrence claim."},
 {name:"Actual predecessor bindings",result:"PASS",details:"All admissibility, forward pointwise equalities, low carries and reflected carry values refer to the same three supplied functions. No free reflected bit or selected-history premise replaces an actual carry."},
 {name:"Growing reflected index",result:"PASS",details:"At successor width N+1, column5 reflects to (N+1)-1-5=N-5=N-1-4, exactly backOutput m N4. N≥6 makes both5 and N-5 genuine original interior indices. The source rewrites the growing branch and extended digits explicitly."},
 {name:"Same-width nongrowth equations",result:"PASS",details:"The private nongrowing helper is a literal unfolding of the accepted nextColumns/output/backOutput definitions. Both K→J applications use the supplied equality at the same indices4 and5."},
 {name:"Derived low and reflected carry zeros",result:"PASS",details:"J4=3 with carryJ4=0 gives outputJ4=3 and carryJ5=0. The H4=6 output sum gives reflected output3, hence backCarryJ5=0. K4=11 with carryK4=1 gives outputK4=2 and carryK5=1; J4=3 then gives reflected output1 and backCarryK5=0."},
 {name:"Only uniform predecessor lower bound required",result:"PASS",details:"M4=6 or15 and its actual reflected bit bounds give backOutputM4≥5. The growing column identity yields K5≥5 without using a chosen center, fixed18 model or any additional M coefficient."},
 {name:"Analytic9/9 collapse and output18",result:"PASS",details:"The reflected zero cuts bound J5 and K5 by9. Combining the actual K5 forward/reflected equations with carryK5=1 and K5≥5 leaves K5=J5=9. J's next low carry remains0 and its two output digits are9, so its successor coefficient is18."},
 {name:"Independent arithmetic crosscheck",result:"PASS",details:"The checker independently enumerates only the tiny bounded equation systems used in the proof, recording the unique4th-column cuts, all four M reflected outcomes and the unique fifth-column solution. This is supplemental DATA, not a Lean kernel run or a new arbitrary-word model search."},
 {name:"Literal full audit",result:"PASS",details:"The audit repeats the complete public statement byte-for-byte after replacing the theorem declaration by example, applies exactly the19 named inputs and queries only that complete public endpoint's axioms."},
 {name:"Exact Foundation and syntax boundary",result:"PASS",details:"All used definitions, theorem names and admissibility projections are checked against exact Foundation8a865. DecimalZeroGap is explicitly open in source and audit. Static mathematical/API inspection does not certify elaboration, performance or native acceptance."},
 {name:"Full24 consumer qualification",result:"REQUIRED_SCOPE",details:"The theorem does not by itself exclude all canonical H-prefix[4,14,2,16,6] branches. The contradiction additionally requires forward G4=13. The accepted full24 contract retains a G4=14 arm for current r7/8; that arm must remain in any unchanged-domain composition."},
 {name:"Execution status",result:"SOURCE_ONLY",details:"Complete raw inputs and this deterministic review are preserved. No Lean/Python/host/native execution, original provider acquisition or reference mutation occurred."}
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-older-branch-sixth-eighteen-independent-review-v1",status:failed.length?"FAIL":"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"verification_route",source_packet:packetPin,pins,independent_checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,findings_count:findings.length,findings,full_endpoint_table:[{module,endpoint,fully_qualified_name:module+"."+endpoint,explicit_argument_count:19,explicit_arguments:args,complete_public_header:header,complete_literal_audit:a}],arithmetic_crosschecks:{j4,k4,m4,fifth,final,index_fixtures:fixtures},scope:{full_endpoints:1,explicit_arguments:19,direct_imports:["P196.Foundations.LychrelDigitSums"],native:0,provider_originals:0,refs:0,actual196_claim:false}};
}
