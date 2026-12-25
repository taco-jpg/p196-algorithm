// Data-only source and metadata validator. It contains no Lean or mathematical search execution.
function utf8(s){return Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));}
function sha256(s){
const b=utf8(s),n=b.length;
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
b.push(128);while(b.length%64!==56)b.push(0);
const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;
for(let j=3;j>=0;j--)b.push((hi>>>(j*8))&255);
for(let j=3;j>=0;j--)b.push((lo>>>(j*8))&255);
const R=(x,k)=>(x>>>k)|(x<<(32-k));
for(let off=0;off<b.length;off+=64){
const w=new Array(64);
for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2],a=R(x,7)^R(x,18)^(x>>>3),c=R(y,17)^R(y,19)^(y>>>10);w[t]=(w[t-16]+a+w[t-7]+c)>>>0;}
let [a,c,d,e,f,g,h,i]=H;
for(let t=0;t<64;t++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0;const t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
H=H.map((v,j)=>(v+[a,c,d,e,f,g,h,i][j])>>>0);
}return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
"use strict";
function stripLeanCommentsAndStrings(text) {
  let out = "", depth = 0, quoted = false, escaped = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], n = text[i + 1];
    if (depth) {
      if (c === "/" && n === "-") { depth++; out += "  "; i++; }
      else if (c === "-" && n === "/") { depth--; out += "  "; i++; }
      else out += c === "\n" ? "\n" : " ";
    } else if (quoted) {
      out += c === "\n" ? "\n" : " ";
      if (escaped) escaped = false;
      else if (c === "\\") escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === "/" && n === "-") { depth = 1; out += "  "; i++; }
    else if (c === "-" && n === "-") {
      while (i < text.length && text[i] !== "\n") { out += " "; i++; }
      if (i < text.length) out += "\n";
    } else if (c === '"') { quoted = true; out += " "; }
    else out += c;
  }
  if (depth || quoted) throw new Error("Unterminated Lean comment or string");
  return out;
}
function inspectLeanSource(text) {
  const clean = stripLeanCommentsAndStrings(text), imports = [], audits = [], declarations = {};
  const stack = [];
  let offset = 0;
  for (const line of clean.split("\n")) {
    let m;
    if ((m = /^\s*import\s+(.+?)\s*$/.exec(line))) imports.push(...m[1].split(/\s+/));
    if ((m = /^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) stack.push(m[1]);
    else if (/^\s*section(?:\s|$)/.test(line)) stack.push("");
    else if (/^\s*end(?:\s|$)/.test(line)) {
      if (!stack.length) throw new Error("Unbalanced namespace end");
      stack.pop();
    } else if ((m = /^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/.exec(line))) {
      const ns = stack.filter(Boolean).join(".");
      audits.push(m[1].startsWith("_root_.") ? m[1].slice(7) : ns ? ns + "." + m[1] : m[1]);
    }
    if ((m = /^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)(?=\s|:|\(|$)/.exec(line))) {
      const start = offset + line.search(/\S/), rest = clean.slice(start);
      const body = /:=\s*by\b/.exec(rest);
      if (!body) throw new Error("No explicit by proof at declaration " + m[1]);
      const ns = stack.filter(Boolean).join(".");
      const name = ns ? ns + "." + m[1] : m[1];
      declarations[name] = {header:text.slice(start,start + body.index + 2),start};
    }
    offset += line.length + 1;
  }
  if (stack.length) throw new Error("Unclosed namespace");
  return {imports,audits,declarations};
}




function sha1Bytes(bytes){const n=bytes.length,a=Array.from(bytes);a.push(128);while(a.length%64!==56)a.push(0);const bits=n*8;for(let j=7;j>=0;j--)a.push(j>=4?Math.floor(bits/Math.pow(256,j))&255:(bits>>> (j*8))&255);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let j=0;j<16;j++)w[j]=((a[off+4*j]<<24)|(a[off+4*j+1]<<16)|(a[off+4*j+2]<<8)|a[off+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1)>>>0;let A=h0,B=h1,C=h2,D=h3,E=h4;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[j])>>>0;E=D;D=C;C=rol(B,30)>>>0;B=A;A=t;}h0=(h0+A)>>>0;h1=(h1+B)>>>0;h2=(h2+C)>>>0;h3=(h3+D)>>>0;h4=(h4+E)>>>0;}return[h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");}
function gitBlobOfText(text,utf8){const body=utf8(text);return sha1Bytes([...utf8("blob "+body.length+"\u0000"),...body]);}
function validate(d,H){
 const results=[]; const check=(name,ok)=>results.push({name,passed:!!ok});
 const s=d.source,inf=H.inspectLeanSource(s),old=H.inspectLeanSource(d.original_source);
 check("exact current source digest",H.sha256(s)===d.expected_source_sha256);
 check("exact current source byte count",H.utf8(s).length===d.expected_utf8_bytes);
 check("exact original f45 source",H.sha256(d.original_source)==="f45fd94122b78e1c7c2d055bc3401db09c7f377ce75ff439ac73bb73d1dfd9f5");
 check("one-line inverse recovers original",s.replace("    simp only [← Nat.add_assoc,Nat.reduceAdd]\n","")===d.original_source);
 check("all three complete headers unchanged",Object.keys(inf.declarations).length===3&&Object.entries(inf.declarations).every(([k,v])=>old.declarations[k]?.header===v.header));
 check("direct import unchanged",JSON.stringify(inf.imports)===JSON.stringify(old.imports)&&inf.imports.length===1);
 check("both audits unchanged",JSON.stringify(inf.audits)===JSON.stringify(old.audits)&&inf.audits.length===2);
 check("private fourth-cell terminal guard",s.includes("(hlen : 4≤A.length)")&&s.includes("fourth_append_four A (u%10+1) hAlen hfourth"));
 check("raw full phase16 word",s.includes("E=phase16Prefix (6::0::0::k::N)"));
 check("raw full phase18 terminal4",s.includes("phase18Prefix U=A++[4]"));
 check("raw actual intermediate alignment",s.includes("U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1"));
 check("original physical trace returned",s.includes("exact ⟨htrace,zero_zero_high_phase19_fourth"));
 check("explicit same original B fourth17",s.includes("(hBword : B=12::9::9::17::J)"));
 check("no675c earlier bridge assumed",!s.includes("ElevenThirteen")&&!s.includes("675c5006"));
 for(const q of ["let d := exitCarry N.reverse 1","let g := exitCarry G.reverse 1","let r := exitCarry H.reverse 0","let c := exitCarry J.reverse 1"])check("actual carry "+q,s.includes(q));
 for(const q of ["have hEword : E=9::6::0::e::G","have hUword : U=9::13::0::u::H","let e := k%10+1","let u := 2*e+g","have hu12 : 12≤u","have hu15 : u≤15"])check("full-word relation "+q,s.includes(q));
 check("G complete terminal retained",s.includes("(digits N 1++[4+exitCarry N 1])"));
 check("G length includes terminal",s.includes("G.length=N.length+1"));
 check("H length includes terminal",s.includes("H.length=N.length+1"));
 check("target length from complete equality",s.includes("have hh := congrArg List.length hmap18"));
 check("fourth coordinate before terminal removal",s.includes("(A++[4]).tail.tail.tail.headD 0=u%10+1"));
 check("same trace projections",s.includes("have ht := htrace.2.1")&&s.includes("have ht19 := htrace.2.2.1.1"));
 check("same Q17 Q18 identities",s.includes("simpa only [hDword] using h17")&&s.includes("simpa only [h17] using h18")&&s.includes("simpa only [h18] using hmap18"));
 for(const q of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("unchanged option "+q,s.includes(q)&&d.original_source.includes(q));
 check("no source sorry or admit",!/(^|\s)(sorry|admit)(\s|$)/m.test(s));
 check("no unsafe or new axiom",!/^\s*(unsafe|axiom)\b/m.test(s));
 check("no by_contra tactic",!/^\s*by_contra\b/m.test(s));
 check("no simplifier procedure in rewrite tactic",!/^.*\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/m.test(s));
 const pairs=JSON.parse(d.evidence["accepted514_core.json"]).pairs;
 check("exact514 API context",pairs.length===514);
 for(const p of d.accepted){const n=p.tuple.module.split(".").pop(),t=d.support[n+".lean"];check("accepted digest "+n,H.sha256(t)===p.tuple.source_sha256);check("accepted import order "+n,JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(p.tuple.imports));check("accepted exact tuple "+n,pairs.some(x=>JSON.stringify(x)===JSON.stringify(p.tuple)));}
 for(const[path,t]of Object.entries(d.support)){check("support present "+path,typeof t==="string"&&t.length>0);check("support declaration inventory "+path,Object.keys(H.inspectLeanSource(t).declarations).length>0);}
 const direct=JSON.parse(d.evidence["direct_import_original_receipt.json"]);
 check("direct import receipt module",direct.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeNineNineSecond");
 check("direct receipt exact b145 source",direct.source_sha256===H.sha256(d.support["RootEightPhaseTwentyThreeNineNineSecond.lean"]));
 check("direct original compile replay recorded",direct.passed===true&&direct.source_unchanged===true&&direct.steps.length===2&&direct.steps.every(x=>x.exit_code===0));
 check("direct original two audits recorded",direct.axiom_audit_passed===true&&Object.keys(direct.axioms).length===2);
 const third=JSON.parse(d.evidence["third_four_original_receipt.json"]);
 check("third-four source binding",third.source_sha256===H.sha256(d.support["RootEightPhaseNineteenThirdFour.lean"]));
 check("third-four original native receipt",third.passed===true&&third.axiom_audit_passed===true);
 const later=JSON.parse(d.evidence["twelve_nine_nine_original_receipt.json"]);
 check("62b source binding",later.source_sha256===H.sha256(d.support["RootEightPhaseFifteenTwelveNineNineLater.lean"]));
 check("62b original native receipt",later.passed===true&&later.axiom_audit_passed===true);
 const rc=JSON.parse(d.evidence["history/seventeen_original_receipt.json"]),log=d.evidence["history/seventeen_original_compile.log"];
 check("f45 original receipt exact source",rc.source_sha256===H.sha256(d.original_source));
 check("f45 whole module is failed",rc.passed===false&&rc.steps.length===1&&rc.steps[0].exit_code===1);
 check("f45 log digest exact original receipt",H.sha256(log)===rc.steps[0].log_sha256);
 check("f45 displayed scalar leaf matches repair",log.includes("(8 + (7 + exitCarry J.reverse 1))")&&log.includes("(15 + exitCarry J.reverse 1)"));
 check("f45 sorryAx diagnostic retained",log.includes("sorryAx"));
 check("f45 full source evidence exact",d.evidence["history/SeventeenFourth_f45fd941_failed.lean.txt"]===d.original_source);
 const failures=results.filter(x=>!x.passed);return{schema:"p196-root43-seventeen-fourth-peer-validation/v1",status:failures.length?"FAIL":"PASS_SOURCE_DELTA_API_AND_ORIGINAL_EVIDENCE",passed:results.length-failures.length,failed:failures,results,execution:{cloud_v8_text:true,local_source_and_existing_evidence_reads:true,candidate_execution:0,lean:0,kernel_replay:0,intake:0,object_reads:0,new_acceptance:0}};
}
