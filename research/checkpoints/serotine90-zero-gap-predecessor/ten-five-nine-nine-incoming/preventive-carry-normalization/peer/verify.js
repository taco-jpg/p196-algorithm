"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyPreventive37eaIndependent(input, source, apiText, foundation) {
 const checks=[],records=[];
 const check=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...(evidence===undefined?{}:{evidence})});};
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const end=/\n(?:private )?(?:theorem|def) |\n#print axioms |\nend P196\./.exec(s.slice(m.index));return s.slice(m.index,end?m.index+end.index:s.length);};
 const old=input.delta.files[0].before,neu=input.delta.files[0].after,api=JSON.parse(apiText);
 check("Selected exact generic and old source identities",git(old)==="37ea4aad1ae90e2a65699c4c32abfac387da3ad4"&&git(neu)==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb"&&source===neu);
 check("Selected exact API identity",git(apiText)==="e06dbcf7f67e01a25f1f60549b8cc8eb9ccc04e7"&&apiText===input.delta.files[1].after);
 for(const f of input.delta.files){
  let text=f.before;
  for(const st of f.stages){
   if(git(text)!==st.before_git_blob)throw Error("forward identity");
   let after="",at=0;
   for(const p of st.positions){if(p<at||text.slice(p,p+st.old.length)!==st.old)throw Error("forward source span");after+=text.slice(at,p)+st.new;at=p+st.old.length;}
   text=after+text.slice(at);if(git(text)!==st.after_git_blob)throw Error("forward hash");
  }
  if(text!==f.after)throw Error("whole forward");
  for(const st of [...f.stages].reverse()){
   let before="",at=0;
   for(let j=0;j<st.positions.length;j++){const p=st.positions[j]+j*(st.new.length-st.old.length);if(p<at||text.slice(p,p+st.new.length)!==st.new)throw Error("inverse span");before+=text.slice(at,p)+st.old;at=p+st.new.length;}
   text=before+text.slice(at);if(git(text)!==st.before_git_blob)throw Error("inverse hash");
  }
  if(text!==f.before)throw Error("whole inverse");
  records.push({file:f.name,stages:f.stages.length,positions:f.stages.reduce((n,z)=>n+z.positions.length,0),whole_forward_exact:true,whole_inverse_exact:true});
 }
 check("Complete source14/16 and API1/2 stage-position inverses",records[0].stages===14&&records[0].positions===16&&records[1].stages===1&&records[1].positions===2,records);
 const inserted=/^\s*(?:have hlow[1-4] := carry_bounded q L hq\.2\.2\.1 [1-4] \(by omega\)|rw \[hl[1-3]\] at (?:he[1-3] hl[2-4]eq|hl4eq))\n/gm;
 check("Removing exactly25 inserted lines recovers every original source byte",neu.replace(inserted,"")===old&&(neu.match(inserted)||[]).length===25);
 check("Source options, imports and complete public predicate prefix are exact",old.slice(0,old.indexOf("private theorem actual_column_bounds"))===neu.slice(0,neu.indexOf("private theorem actual_column_bounds")));
 for(const name of ["NongrowingProfile","GrowingProfile","SecondTail","SecondProfile","TwoIncomingCases"])
  check("Complete correlated predicate retained: "+name,decl(old,name)===decl(neu,name));
 for(const name of ["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror","nearest_all_clock_profile"])
  check("Existing local/clock/width proof retained: "+name,decl(old,name)===decl(neu,name));
 check("Entire public generic theorem proof and full13 type retained",decl(old,"two_incoming_ten_five_nine_nine_cases")===decl(neu,"two_incoming_ten_five_nine_nine_cases"));
 check("Foundation carry recursion and bounded-cut API are exact retained authority",git(foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&foundation.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10")&&foundation.includes("(hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 := by"));
 for(const name of ["nearest_nongrowing_profile","nearest_growing_profile","second_nongrowing_profile"]){
  const before=decl(old,name),after=decl(neu,name);
  check("Unchanged full private header and derived12 low-cut bounds: "+name,before.slice(0,before.indexOf(" := by"))===after.slice(0,after.indexOf(" := by"))&&before.includes("(hL : 4 ≤ L)")&&[1,2,3,4].every(i=>after.includes("have hlow"+i+" := carry_bounded q L hq.2.2.1 "+i+" (by omega)")));
 }
 const nearest=decl(neu,"nearest_nongrowing_profile"),second=decl(neu,"second_nongrowing_profile"),growing=decl(neu,"nearest_growing_profile");
 check("Both nongrowing profiles normalize established low1 before cell1/recurrence2",[nearest,second].every(s=>s.includes("have hl1 : carry q 1 = 0 := by omega\n  rw [hl1] at he1 hl2eq")));
 check("Both nongrowing profiles normalize low2 before cell2/recurrence3",nearest.includes("have hl2 : carry q 2 = 0 := by omega\n  rw [hl2] at he2 hl3eq")&&second.includes("have hl2 : carry q 2 = 1 := by omega\n  rw [hl2] at he2 hl3eq"));
 check("All seven nongrowing final branches normalize actual low3 in cell3/recurrence4",(nearest.match(/rw \[hl3\] at he3 hl4eq/g)||[]).length===2&&(second.match(/rw \[hl3\] at he3 hl4eq/g)||[]).length===5);
 check("Both growing third-cell alternatives normalize fourth recurrence without replacing delayed physical emission",(growing.match(/rw \[hq2, hl3\] at he3\n      rw \[hl3\] at hl4eq/g)||[]).length===2&&growing.includes("growing_successor_emission q L 2 hq (by omega) hG"));
 check("Every normalized recurrence already contains exactly the rewritten carry term",[nearest,second].every(s=>[2,3,4].every(i=>s.includes("have hl"+i+"eq : carry q "+i+" = (q "+(i-1)+" + carry q "+(i-1)+") / 10 := rfl")))&&growing.includes("have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl"));
 check("No unproved input, new declaration, proof hole, resource or metaprogramming change",!/\b(sorry|admit|axiom|native_decide|unsafe|elab)\b/.test(neu)&&JSON.stringify([...old.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]))===JSON.stringify([...neu.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1])));
 check("Numeric source and both full imported audit sources remain byte-exact",git(input.numeric)==="a721abf6a487bf1b5b31e2ccbb5b186e5252f22d"&&git(input.generic_audit)==="04638cc88502ae6fe37c3a1510f53cbc68f4eaa8"&&git(input.numeric_audit)==="5a8d4d809a62c957fc46894eb2736386f7dbe5c8");
 check("Only two generic dependency pins change in full API",input.delta.files[1].before.replaceAll("37ea4aad1ae90e2a65699c4c32abfac387da3ad4","ba788edc1f94f8abe57de6ec3d8a7662e0111fbb")===apiText);
 const endpoints=api.endpoints;
 check("Full13/10/10 names, source headers and imported example calls match",JSON.stringify(endpoints.map(e=>e.args.length))==="[13,10,10]"&&endpoints.every((e,i)=>{const s=i===0?neu:input.numeric,a=i===0?input.generic_audit:input.numeric_audit,head=e.header.replace(/^theorem \w+/,"example");return s.includes(e.header+" := by")&&a.includes(head+" := by")&&a.includes("exact "+e.fully_qualified+" "+e.args.join(" "));}));
 check("Source was not a211 target or observed failure; this remains preventive native-pending",input.delta.context.this_source_observed_native_failure===false&&input.delta.preserved.native_runs===0&&input.delta.preserved.scalar_enumerations===0);
 return {schema:"p196-37ea-preventive-normalization-independent-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,inverses:records,scope:{public_arguments:[13,10,10],changed_private_proofs:3,derived_lowcarry_facts:12,known_low_normalizations:13,inserted_lines:25,source_stages:14,source_positions:16,api_stages:1,api_positions:2,actual_failed211_module:false},limits:{native_executions:0,new_scalar_queries:0,provider_acquisitions:0,ref_actions:0}};
}
