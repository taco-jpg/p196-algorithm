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
const reviewThirdPacket = function reviewThirdPacket(input,H){
 const out=[]; const check=(name,condition)=>out.push({name,pass:!!condition});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>eq(canonical(a),canonical(b));
 const {docs,binding,manifest,commit,tree,reads,ancestors}=input;
 const s=docs["RootEightThirteenTwelveSixteenTwelveOneThird.lean"];
 const dep=JSON.parse(docs["dependency_bindings.json"]),hd=JSON.parse(docs["complete_headers.json"]);
 const core=JSON.parse(docs["evidence/accepted514_core.json"]),own=H.inspectLeanSource(s);
 const parent=docs["support/RootEightThirteenTwelveSixteenTwelveOneLater.lean"],pi=H.inspectLeanSource(parent);
 check("exact current source SHA256",H.sha256(s)==="7412fd1c0c4a1e0cef8b925ee54543d15b4898b37c0e11fa1bbdc2b37df80bc3");
 check("exact current source Git blob",H.gitBlobOfText(s,H.utf8)==="4b69eec3b9febfa4d06be1250277738378584b80");
 check("exact current source UTF8 size",H.utf8(s).length===27930);
 check("actual author commit",commit.sha==="be25c8c96c40dd907019e43f040d85ed696e3cd0");
 check("actual author tree",commit.tree.sha==="6c07e68a6b9ad97b2c070808049a26c6f155e812");
 check("actual sole parent is exact adopted Later review",eq(commit.parents.map(x=>x.sha),["8e76d0c248451a42ed0eec01c7c44fcc65a3b139"]));
 check("author binding source/commit/tree agree",binding.commit===commit.sha&&binding.tree===commit.tree.sha&&binding.source_sha256===H.sha256(s));
 check("author packet subtree matches actual ancestry",ancestors[3].current_child.sha===binding.source_subtree&&binding.source_subtree==="b720471159b3c9679a6d7f687e506cd63f5baf15");
 for(const a of ancestors)check("unchanged sibling tree at ancestor "+a.depth,a.siblings_exact&&a.untruncated);
 check("only new packet path at terminal ancestor",ancestors[3].prior_child===null);
 check("actual packet tree untruncated",tree.truncated===false);
 const leaves=tree.tree.filter(x=>x.type==="blob"),rows=binding.actual_tree_file_readbacks;
 check("exact 37 author files and readbacks",Object.keys(docs).length===37&&reads.length===37&&rows.length===37&&leaves.length===37);
 check("exact author packet byte count",Object.values(docs).reduce((n,t)=>n+H.utf8(t).length,0)===656569&&binding.utf8_bytes===656569);
 for(const row of rows){
  const text=docs[row.relative_path],leaf=leaves.find(x=>x.path===row.relative_path),read=reads.find(x=>x.relative_path===row.relative_path);
  check("full current bytes "+row.relative_path,typeof text==="string"&&H.sha256(text)===row.sha256&&H.gitBlobOfText(text,H.utf8)===row.git_blob&&H.utf8(text).length===row.utf8_bytes&&read?.exact===true);
  check("actual Git path/blob/size "+row.relative_path,leaf?.sha===row.git_blob&&leaf?.size===row.utf8_bytes&&leaf?.mode==="100644"&&row.path===binding.source_prefix+"/"+row.relative_path&&row.git_blob_sha===row.git_blob&&row.source_sha256===row.sha256);
 }
 check("manifest exact SHA256",H.sha256(docs["manifest.json"])==="9d61ca5ae3e2d22d39fd4ba2c4d3e9870bdd543ca7a28e2c74baaeadbbf4f6a3");
 check("manifest exact 36 members plus itself",manifest.files_excluding_manifest.length===36&&manifest.file_count_including_manifest===37);
 for(const row of manifest.files_excluding_manifest)check("manifest content pin "+row.path,H.sha256(docs[row.path])===row.sha256&&H.utf8(docs[row.path]).length===row.utf8_bytes);
 check("retained API boundary is exact514",core.pairs.length===514&&H.sha256(docs["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a");
 check("one direct import exact parent source",eq(own.imports,["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOneLater"])&&dep.direct_imports.length===1&&H.sha256(parent)===dep.direct_imports[0].source_sha256);
 check("15 exact accepted tuples",dep.exact_accepted_api_tuples.length===15);
 for(const row of dep.source_snapshots){
  check("dependency source "+row.module,H.sha256(docs[row.path])===row.source_sha256&&H.utf8(docs[row.path]).length===row.utf8_bytes);
  if(row.accepted_tuple){
   const actual=core.pairs.find(x=>x.module===row.module);
   check("accepted tuple and import order "+row.module,same(actual,row.accepted_tuple)&&same(actual,dep.exact_accepted_api_tuples.find(x=>x.module===row.module))&&eq(H.inspectLeanSource(docs[row.path]).imports,actual?.imports));
  }
 }
 const adopted=[
 ["adopted_reviews/twelve_one_later_tail_review.json","6797faa425d701be52c1c246bdeab739cb90f9461dd866d6f4e138ff9344c1fc"],
 ["adopted_reviews/twelve_one_tail_review.json","0c4c907f6a681bd7f06cb48668ed16c01d4ea271d3f0fee62b81d3289af76f14"],
 ["adopted_reviews/current_carry_successors_root_review.json","4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d"],
 ["adopted_reviews/late_correlations_environment_review.json","7ff817f8eeb58b5dbc915cfb2fc68dab10c62eb6725223132df946a0bc45f7db"]];
 for(const [f,h]of adopted)check("exact adopted review "+f,H.sha256(docs[f])===h);
 check("six complete current theorem headers",Object.keys(own.declarations).length===6&&Object.keys(hd.all_headers).length===6);
 for(const [n,h]of Object.entries(hd.all_headers))check("header "+n,own.declarations[n]?.header===h);
 check("three actual endpoints and audit order",eq(own.audits,manifest.endpoints)&&own.audits.length===3&&eq(own.audits,hd.audits));
 const ph=pi.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_later"].header;
 const ch=own.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_third"].header;
 check("complete parent and current metadata headers",ph===hd.parent_header&&ch===hd.current_header);
 const normalize=h=>h.replace(/^theorem\s+\w+/,"theorem PHYSICAL").replace(/\s*:=\s*$/,"").trimEnd();
 check("entire parent result is literal type prefix",normalize(ch).startsWith(normalize(ph)+" ∧"));
 const tuple=t=>Array.from(t.matchAll(/exact ⟨([^⟨⟩]*)⟩/g)).at(-1)[1].split(",").map(x=>x.trim());
 check("76 parent witnesses preserved exactly",eq(tuple(parent),hd.parent_witness_names)&&hd.parent_witness_names.length===76);
 check("77 current witnesses append only hthird23",eq(tuple(s),hd.current_witness_names)&&hd.current_witness_names.length===77&&eq(hd.current_witness_names.slice(0,-1),hd.parent_witness_names)&&hd.current_witness_names.at(-1)==="hthird23");
 check("single parent physical invocation",(s.match(/\n    returning_phase10_twelve_one_sixteen_twelve_one_later\n/g)||[]).length===1);
 check("new private residual exact definition",s.includes(hd.private_definition));
 check("unchanged standard options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&parent.includes(x)));
 check("Accounting namespace is explicitly open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 check("no unchecked proof or executable tactic",!/\b(?:sorry|admit|native_decide|by_contra|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 check("no reduce procedures passed to rw/rewrite",!/^\s*(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/m.test(s));
 const anchors=[
 ["actual J reverse inlet1","let c := exitCarry J.reverse 1"],
 ["actual full first image","have hDword : D=6::1::d::K"],
 ["complete phase16 residual","(digits K 0++[4+exitCarry K 0])\n    ((d+q)::(digits K.reverse 1).reverse)"],
 ["actual second image","have hEword : E=9::7::e::G"],
 ["actual full phase17","have hUword : U=9::15::u::H"],
 ["actual phase18 quotient","have hrq : r=(u+cH)/10"],
 ["complete phase18 terminal","(hmap18 : phase18Prefix U=A++[4])"],
 ["third-cell terminal guard","have hApr : (A++[4]).tail.tail.headD 0=A.tail.tail.headD 0"],
 ["actual phase18 third equation","have hthirdEq : (u+1)%10+(5+r)=A.tail.tail.headD 0"],
 ["phase18 range restriction","have hu8 : u=8 := by omega"],
 ["neutral residual true low1","(digits Z 1++[8+exitCarry Z 1])"],
 ["neutral residual true reverse0","(9::(digits Z.reverse 0).reverse)"],
 ["finite source induction with generalized target","induction Z generalizing J with"],
 ["zero-source boundary18","have hx : (18:Nat)=16"],
 ["actual source reverse quotient","have hsource : (x+exitCarry K.reverse 0)/10=0"],
 ["actual target reverse quotient","have htarget : (b+exitCarry L.reverse 1)/10=0"],
 ["neutral9 exact factor","have hstep : phase14NineResidual (9::K)=9::phase14NineResidual K"],
 ["same shorter source and target","exact ih L hKr htail hLr"],
 ["phase14 input complete word","(2::4::5::f::H) 0 0"],
 ["phase14 complete target same J","(hmap : phase14Prefix U=(11::12::10::1::J)++[16])"],
 ["phase14 actual fourth scalar","have hthird : (j+1)%10+(1+r)=1"],
 ["full phase14 factor","have hfactor : phase14Prefix U=11::12::10::1::phase14NineResidual Z"],
 ["unchanged target terminal16","have hres : phase14NineResidual Z=J++[16]"],
 ["one actual B suffix","obtain ⟨J,hBj⟩ := hBprefix"],
 ["dependent original B witness reflexive","exact ⟨J,rfl⟩"],
 ["dependent original Q13 witness reflexive","exact ⟨f,H,rfl,hf⟩"],
 ["actual phase18 trace projection","have ht18 := htrace15.2.2.1.1"],
 ["same J phase16 theorem","have hJzero := phase16_ten_one_following_zero\n    J"],
 ["same J phase14 contradiction","f H (Q 14) J hH hU14 hf hfr hUexact hm14 hJzero"],
 ["parent actual phase19 lower projection","have h19lo : 9≤(Q 19).tail.tail.headD 0 := hlate.2.2.2.2.2.1"],
 ["actual late third5 projection","Q h V B hold hVbound hlate10.2.2 hfourth h13r hB10 h19lo"],
 ["only third1 removed","rcases hBsmall with h1|h2|h3\n    · exact False.elim (hnotone h1)\n    · exact Or.inl h2\n    · exact Or.inr h3"]];
 for(const [n,t]of anchors)check(n,s.includes(t));
 const nine=docs["support/RootEightThirteenTwelveSixteenNineExclusion.lean"],following=docs["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"];
 check("inherited reverse digits API is exact",nine.includes("private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :\n    (digits (a::A).reverse c).reverse=\n      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse"));
 check("late-ten private API exact actual projection",nine.includes("(hd : d=10) : t=10 ∧ n=0 ∧ q=5"));
 for(const n of ["reverse_digits_cons","late_ten_ports"])check("macro resolves exact NineExclusion private "+n,following.includes('macro "ffba_sixteen_following_'+n+'"')&&following.includes("`UniformCapLeftTailDynamics.ThirteenTwelveSixteenNineExclusion."+n));
 check("phase16 source definition low0/reverse1",docs["support/RootEightPhaseSixteenPrefix.lean"].includes("(digits D 0++[4+exitCarry D 0])\n    ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)"));
 check("phase18 source definition low0/reverse0",docs["support/RootEightPhaseEighteenPrefix.lean"].includes("(digits U 0++[2+exitCarry U 0])\n    ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)"));
 check("phase14 source definition full8/7 collar",docs["support/RootEightPhaseFourteenPrefix.lean"].includes("(digits U 0++[8+exitCarry U 0])\n    ((7+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)"));
 check("exact nested nineteenth trace starts with actual phase18",docs["support/RootEightPhaseNineteenHeadPhysical.lean"].includes("PhaseEighteenTwentyTrace Q U ∧"));
 check("exact actual phase18 full-map field",docs["support/RootEightPhaseEighteenPhysical.lean"].includes("bounded U ∧ Q 18=U ∧ bounded (Q 19) ∧ Q 19≠[] ∧\n    phase18Prefix U=Q 19++[4]"));
 check("same actual B phase16 trace",docs["support/RootEightPhaseSixteenPhysical.lean"].includes("let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1"));
 check("same original Q15 full phase14 target",docs["support/RootEightPhaseFourteenEnds.lean"].includes("phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=\n      Q 15++[16]"));
 const av=JSON.parse(docs["author_validation.json"]);
 check("author121 text checks are passed, no source execution",av.passed===121&&Array.isArray(av.failed)&&av.failed.length===0&&Object.values(av.execution).every(x=>x===0));
 check("author records corrected paper low-inlet observation",JSON.parse(docs["author_source_report.json"]).history.corrected_paper_observation.includes("low inlet1"));
 return {schema:"p196-independent-source-text-api-validation/v1",status:out.every(x=>x.pass)?"PASS_TEXT_HASH_TREE_AND_API_ONLY":"FAIL_TEXT_HASH_TREE_OR_API",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),checks:out,execution_context:"CLOUD_V8_TEXT_HASH_JSON_ONLY",native:false,lean:false,proof:false,intake:false,object_reads:false,numerical_enumeration:false};
};
// Input: author_packet files plus the exact review commit/tree/binding/readback records.
// This script performs text/hash/JSON checks only. No Lean or native process is invoked.
