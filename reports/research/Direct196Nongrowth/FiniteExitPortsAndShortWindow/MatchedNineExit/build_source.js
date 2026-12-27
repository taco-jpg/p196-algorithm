const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);





function construct(input) {
  const s=input.spec, files={};
  for (const [p,r] of Object.entries(input.source_inputs)) files[p]=r;
  const byGit={};
  for (const [p,r] of Object.entries(input.source_inputs))
    if (p.endsWith(".lean.txt")) byGit[H.textPin(r).git_blob]=r;
  const helpers=input.helper_plan.map(h=>({
    name:h.name,donor_git:h.donor_git,
    text:U.decl(byGit[h.donor_git],h.name),expected:h.pin
  }));
  const defs=
    "private def NineFrame (k j c b : Nat → Nat) (L i : Nat) : Prop :=\n  "+s.frame+"\n\n"+
    "private def ExitPortRows (K J C B F lk lj lc lb bk bj bc bb : Nat) : Prop :=\n  "+
    s.portRows.map(r=>"("+r+")").join(" ∨\n  ")+"\n\n";
  const frameCut=U.replaceNames(s.frame,{L:"(N+1)"});
  const portMap={
    K:"(k cut)",J:"(j cut)",C:"(c cut)",B:"(b cut)",F:"(f cut)",
    lk:"(carry k (cut+1))",lj:"(carry j (cut+1))",
    lc:"(carry c (cut+1))",lb:"(carry b (cut+1))",
    bk:"(backCarry k (N+1) (cut+1))",bj:"(backCarry j (N+1) (cut+1))",
    bc:"(backCarry c (N+1) (cut+1))",bb:"(backCarry b (N+1) (cut+1))"
  };
  const exitPorts=s.portRows.map(r=>"("+U.replaceNames(r,portMap)+")").join(" ∨\n        ");
  const phaseName="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (cut-7)";
  const result="("+s.old35+") ∧\n    ("+s.old10+") ∧\n    ∃ cut, ("+s.phaseBodyCut+") ∧\n"+
    "      cut<N-5 ∧\n"+
    "      (∀ i, 7≤i → i≤cut →\n        "+frameCut+") ∧\n"+
    "      (∀ i, 7≤i → i<cut →\n        k i=9 ∧ j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9) ∧\n"+
    "      (k cut=4 ∨ k cut=5 ∨ k cut=6) ∧\n"+
    "      ("+exitPorts+") ∧\n"+
    "      ("+phaseName+"=3 →\n        "+U.replaceNames(s.mThree,{i:"cut"})+") ∧\n"+
    "      ("+phaseName+"=6 →\n        "+U.replaceNames(s.mSix,{i:"cut"})+")";
  const options="set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const header="theorem "+s.endpoint+"\n"+s.binders+" :\n    "+result;
  const source=s.imports.map(x=>"import "+x).join("\n")+"\n\n"+
    "/-!\nSOURCE_ONLY_UNCOMPILED.\n"+
    "The first non-nine K column carries the complete inherited K/J/C/B frame.\n"+
    "The earlier interval and every wrap boundary are retained. Correlated exits\n"+
    "are necessary physical ports, not a claim of integer or actual196 realizability.\n"+
    "-/\n"+options+"open DecimalDigits FoldedDecimal DecimalZeroGap\n"+
    "namespace "+s.module+"\n\n"+
    helpers.map(h=>h.text).join("\n")+"\n"+defs+
    input.fragments.scalar+"\n"+input.fragments.frame_step+"\n"+
    input.fragments.physical_exit+"\n"+input.fragments.matched_exit+"\n"+
    header+" := "+input.fragments.public_proof+
    "\n#print axioms "+s.endpoint+"\nend "+s.module+"\n";
  const qualified=s.module+"."+s.endpoint;
  const audit="import "+s.module+"\n\n"+options+
    "open DecimalDigits FoldedDecimal DecimalZeroGap\n\n"+
    "example\n"+s.binders+" :\n    "+result+" := by\n"+
    "  exact "+qualified+" "+s.arguments.join(" ")+"\n\n"+
    "#check @"+qualified+"\n#print "+qualified+"\n#print axioms "+qualified+"\n";
  files["ResidualThirdMatchedNineExit.lean.txt"]=source;
  files["ImportedAudit.lean.txt"]=audit;
  const sourcePin=H.textPin(source),auditPin=H.textPin(audit);
  const metadata={
    schema:"p196-residual-third-matched-nine-exit-endpoints-v1",
    status:"SOURCE_ONLY_UNCOMPILED",module:s.module,
    source_path:"ResidualThirdMatchedNineExit.lean.txt",audit_path:"ImportedAudit.lean.txt",
    source:sourcePin,audit:auditPin,full_endpoints:1,full_arguments:37,
    imports:s.imports,endpoints:[{
      name:s.endpoint,fully_qualified_name:qualified,argument_count:37,
      arguments:s.arguments,complete_header:header,complete_statement:result,
      audit_mode:"one_definition_expanded_example_then_check_print_axioms"
    }],
    qualifications:input.qualifications
  };
  files["ENDPOINTS.json"]=U.json(metadata);
  files["HELPER_PROVENANCE.json"]=U.json({
    schema:"p196-matched-nine-exit-literal-helper-provenance-v1",
    helpers:helpers.map(h=>({name:h.name,donor_git:h.donor_git,helper:H.textPin(h.text),
      extraction:"exact declaration with one canonical terminal LF",
      body_status:"literal donor bytes; no changed helper body"})),
    no_scalar_supplier_reclassification:true
  });
  files["PARENT_INVERSES.json"]=U.json({
    schema:"p196-matched-nine-exit-parent-inverses-v1",
    original35:input.authority.three_twelve.source,
    current_source:sourcePin,first35_binders_exact:true,
    extra_generic_binders:s.arguments.slice(35),
    parent35_conclusion:s.old35,parent35_projection:"result.1",
    original10:input.authority.phase.source,phase10_conclusion:s.old10,
    phase10_projection:"result.2.1",phase10_calls:1,
    strengthened_witness_projection:"result.2.2",
    selected_witness_relation:"The single full10 result is copied then destructured; the same cut and all six original fields are returned in the stronger existential.",
    original35_audit:input.authority.three_twelve.audit,
    phase10_audit:input.authority.phase.audit
  });
  files["DEPENDENCIES.json"]=U.json({
    schema:"p196-matched-nine-exit-dependencies-v1",
    literal_imports:s.imports,authorities:input.authority,
    foundation:H.textPin(input.source_inputs["parents/Foundation.lean.txt"]),
    new_native_acceptance:false,old_native_reexecution:0
  });
  files["API_MAP.json"]=U.json({
    schema:"p196-matched-nine-exit-api-map-v1",
    new_public_arguments:s.arguments,
    full35_call:s.arguments.slice(0,35),
    full10_call:["m","k","N","hm","hk","hN13","hMGrow","hMK","hK5","hM6"],
    matched14_exit_calls:[1,2,3].map(c=>({
      base:3,offset:c,arguments:["m","N","i","3",String(c),"(carry m i)","hm","hRoom","hGrow","hPreviousThree","rfl","hBackPrevious","hOut","⟨by decide,by decide⟩"]
    })),
    base6_literal_helper:"six_forward_window",
    canonical_native_scope:{new_modules:1,full_endpoints:1,arguments:37,native:0},
    actual_row_maps:["M[N] → K[N+1] grows","K → J nongrows","J → C nongrows","C → B nongrows","B → F nongrows"],
    frame_interval:"7 ≤ i ≤ cut",nine_coefficient_interval:"7 ≤ i < cut",
    first_exit:"K cut = 4 or 5 or 6; cut < N-5",
    actual196_claim:false
  });
  files["SCOPE.md"]=
    "# Matched-nine finite exit\n\n"+
    "Source-only Lean candidate. The original full35 result 和 unchanged full10 result are returned, together with the same first non-nine witness.\n\n"+
    "The new generic interface retains the original 35 binders literally 和 appends N ≥ 13 plus K5 = 12. An eventual actual caller must derive these two facts from its retained history.\n\n"+
    "The K/J/C/B lower carries stay 1010 和 reflected carries stay 0101 through the exit. Every preceding K/J/C/B/F coefficient is nine. The exit has K = 4, 5, or 6, with eight correlated families expressed using actual inner carries.\n\n"+
    "Phase 3 uses matched offset14 with offsets 1, 2, 3. Phase 6 retains M = 0/K = 6 和 both M = 9 wrap alternatives. The inherited even-center bound permits equality. This source asserts necessary local ports; it does not assert recurrence, integer realizability, actual196 occurrence, or exclusion of the whole branch.\n\n"+
    "The 48 inner-bit checks corroborate only the new exit algebra after the inherited corner theorem restricts K. No finite word or chosen-width search is used. No native execution is claimed.\n";
  return {files,source,audit,metadata,result,helpers};
}
function reviewConstruction(input,built) {
  const checks=[], findings=[];
  function check(name,ok,evidence){checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
  const T=new Function(input.balanced_parser+"return T;")();
  const P=new Function("U",input.signature_parser+"return {sig,body,args};")(U);
  const s=input.spec,ss=U.signature(built.source,s.endpoint),as=P.sig(built.audit,"","example");
  check("One public endpoint with exactly 37 explicit arguments",ss.names.length===37&&ss.names.join("|")===s.arguments.join("|"));
  check("Entire imported audit header matches all source binders",as.binderText.trim()===ss.binderText.trim());
  check("Imported audit checks the entire literal source conclusion",as.returnType.trim()===ss.returnType.trim());
  check("Audit contains no private result predicate",!/\b(?:NineFrame|ExitPortRows)\b/.test(as.returnType));
  check("Public source result contains no private result predicate",!/\b(?:NineFrame|ExitPortRows)\b/.test(ss.returnType));
  const old35=U.signature(input.source_inputs["parents/ThreeTwelveColumnSeven.lean.txt"],"physical_three_twelve_column_seven");
  check("First 35 binder groups are preserved literally",ss.groups.slice(0,old35.groups.length).join("\n")===old35.groups.join("\n"));
  check("New generic inputs are exactly N>=13 and K5=12",ss.names.slice(35).join("|")==="hN13|hK5");
  const parts=T.split(ss.returnType,"∧");
  check("Whole full35 conclusion is the first conjunct",T.strip(parts[0])===old35.returnType);
  check("Whole full10 conclusion is the second conjunct",T.strip(parts[1])===s.old10);
  check("The strengthened existential retains every original phase field",ss.returnType.includes("∃ cut, ("+s.phaseBodyCut+")"));
  check("First-exit reflection is strict in the new consequence",ss.returnType.includes("cut<N-5"));
  check("Even-center equality is retained in the whole phase result",s.old10.includes("N=2*h → j≤h")&&s.phaseBodyCut.includes("N=2*h → cut≤h"));
  check("All five earlier rows are explicitly nine",ss.returnType.includes("k i=9 ∧ j i=9 ∧ c i=9 ∧ b i=9 ∧ f i=9"));
  check("Carry interval includes the exit itself",ss.returnType.includes("7≤i → i≤cut"));
  check("Coefficient interval excludes the first non-nine exit",ss.returnType.includes("7≤i → i<cut"));
  const expectedImports=s.imports.map(x=>"import "+x);
  check("Exactly the two intended project imports",built.source.split("\n").filter(x=>x.startsWith("import ")).join("|")===expectedImports.join("|"));
  const phaseCall="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.physical_three_twelve_first_non_nine";
  const old35Call="P196.Direct196Nongrowth.ResidualThirdThreeTwelveColumnSeven.physical_three_twelve_column_seven";
  check("Exactly one call to unchanged full10",U.count(input.fragments.public_proof,phaseCall)===1);
  check("Exactly one call to unchanged full35",U.count(input.fragments.public_proof,old35Call)===1);
  check("Full10 witness is copied before destructuring",input.fragments.public_proof.includes("have hOriginalPhase := hPhase\n  rcases hPhase with\n    ⟨cut,hLower,hUpper,hNotNine,hBefore,hRows,hEven⟩"));
  check("Original phase fields are returned without replacement",input.fragments.public_proof.includes("⟨hLower,hUpper,hNotNine,hBefore,hRows,hEven⟩"));
  const byGit={};for(const [p,r] of Object.entries(input.source_inputs)){if(p.endsWith(".lean.txt"))byGit[H.textPin(r).git_blob]=r;check("Exact retained input: "+p,built.files[p]===r,H.textPin(r));}
  for(const h of input.helper_plan){
    const current=U.decl(built.source,h.name),donor=U.decl(byGit[h.donor_git],h.name);
    check("Literal helper: "+h.name,current===donor&&H.textPin(current).git_blob===h.pin.git_blob,h.pin);
  }
  for(const [label,a]of Object.entries(input.authority)){
    const raw=Object.values(input.source_inputs).find(r=>H.textPin(r).git_blob===a.source.git_blob);
    check("Exact supplier source identity: "+label,!!raw&&H.textPin(raw).sha256===a.source.sha256,a.source);
    const pr=Object.values(input.source_inputs).find(r=>H.textPin(r).git_blob===a.peer.git_blob);
    check("Exact inherited peer record: "+label,!!pr&&H.textPin(pr).sha256===a.peer.sha256,a.peer);
  }
  const stripped=built.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("No source admission or unsafe evaluator",!/\b(?:sorry|admit|unsafe|axiom|native_decide|run_tac)\b/.test(stripped));
  check("No bare by_contra dependency",!/\bby_contra\b/.test(stripped));
  check("Fixed native-independent options preserved",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>built.source.includes("set_option "+x)));
  check("No selected cursor or orbit is newly assumed",!/\b(?:orbit|selected|Canonical)\b/.test(ss.binderText));
  check("Finite frame proof is ordinary induction on the offset",input.fragments.public_proof.includes("induction n with"));
  check("All four interval row maps remain actual equality inputs",["hKJ","hJC","hCB","hBF"].every(x=>input.fragments.public_proof.includes("("+x+" (7+n) hAtRoom)")));
  check("No shifted-Admissible fiction is used",!/\bAdmissible\b/.test(input.fragments.public_proof.split("have hFramesByOffset")[1].split("have hFrames :")[0]));
  check("M phase 3 calls matched14 exactly three times",U.count(input.fragments.matched_exit,"GrowingMatchedOffset.physical_matched_growing_offset")===3);
  for(const n of [1,2,3])check("Matched14 offset "+n+" is explicit",input.fragments.matched_exit.includes("m N i 3 "+n+" (carry m i) hm hRoom hGrow"));
  check("M phase 6 reuses literal common30 scalar window",input.fragments.matched_exit.includes("have hWindow := six_forward_window"));
  check("M zero exit is retained",s.mSix.includes("m i=0 ∧ k i=6"));
  check("Both actual M9 wrap alternatives are retained",s.mSix.includes("backCarry m N i=0 ∧ k i=5")&&s.mSix.includes("backCarry m N i=1 ∧ k i=6"));
  check("Current M back carry is not fixed in callers",!ss.binderText.includes("backCarry m N"));
  check("New K exit uses inherited corner supplier",input.fragments.physical_exit.includes("have hCorner := four_six_nine_corner"));
  check("Nine-valued J/C/B exit boundaries remain explicit",s.portRows[0].includes("J=9 ∧ C=9 ∧ B=9")&&s.portRows[7].includes("C=9 ∧ B=9"));
  check("All eight port families are present literally",s.portRows.length===8&&s.portRows.every(r=>built.source.includes("("+r+")")));
  const fields=["K","J","C","B","F","lk","lj","lc","lb","bk","bj","bc","bb"];
  const predicates=s.portRows.map(r=>new Function(...fields,"return ("+r.replace(/∧/g,"&&").replace(/(?<![=!<>])=(?!=)/g,"===")+");"));
  const normalized=[],corroboration=[],counts=Array(8).fill(0);
  for(const K of [4,5,6])for(let mask=0;mask<16;mask++){
    const bk=mask&1,bj=(mask>>1)&1,bc=(mask>>2)&1,bb=(mask>>3)&1;
    const lk=Math.floor((K+1)/10),J=2*K+1+bk-10*lk;
    const lj=Math.floor(J/10),C=2*J+bj-10*(lj+1);
    const lc=Math.floor((C+1)/10),B=2*C+1+bc-10*lc;
    const lb=Math.floor(B/10),F=2*B+bb-10*(lb+1);
    const row={K,J,C,B,F,lk,lj,lc,lb,bk,bj,bc,bb};
    const valid=[K,J,C,B,F].every(x=>0<=x&&x<=18)&&K+bk<=9&&10<=J+bj&&J+bj<=19&&C+bc<=9&&10<=B+bb&&B+bb<=19;
    const hits=predicates.map((p,i)=>p(...fields.map(k=>row[k]))?i:-1).filter(i=>i>=0);
    check("Exit algebra coverage K="+K+", inner mask="+mask,valid?hits.length===1:hits.length===0,{valid,row,families:hits});
    corroboration.push({row,valid,families:hits});
    if(valid){normalized.push({...row,family:hits[0]});counts[hits[0]]++;}
  }
  check("Exactly 21 normalized correlated exit ports",normalized.length===21);
  check("Every family has the expected free-port multiplicity",counts.join(",")==="1,1,2,4,4,4,4,1",{counts});
  const addFinding=(id,text)=>findings.push({id,text});
  addFinding("scope","One generic full37 endpoint; all35 original callers plus the two explicit finite-phase inputs. No actual196 claim.");
  addFinding("parent35","The entire full35 result is returned literally; its caller groups and source/audit authority are retained.");
  addFinding("phase10","The unchanged full10 is called once, copied, then destructured. The same cut and every earlier phase are strengthened.");
  addFinding("interval","K/J/C/B lower1010 and reflected0101 are transported to every index through cut; all five coefficients are nine strictly before cut.");
  addFinding("finite_reflection","K5=12 reflects to K(N-5)=12. The inherited corner gives exit4/5/6, so cut<N-5.");
  addFinding("center","The original N=2h -> cut<=h conclusion remains literal, including equality.");
  addFinding("corner","No new broad scalar classification: the literal four_six_nine_corner supplies K4/5/6/9, and first-exit excludes9.");
  addFinding("ports","Eight complete correlated exit families use actual inner carries. The 21 normalized rows are DATA corroboration only.");
  addFinding("wraps","J/C/B nine-valued wrap boundaries remain, including K4 and K6/C9/B9 cases.");
  addFinding("phase3","The three base3 exits invoke reviewed matched14 at offsets1/2/3 with all fourteen arguments.");
  addFinding("phase6","The literal common30 six_forward_window retains M0/K6 and both M9 wrap choices; M3/12 are excluded only because they imply K9 at the first exit.");
  addFinding("actual_bits","Unconstrained actual M/inner carries stay free. No chosen carry assignment is promoted to a hypothesis.");
  addFinding("room","Every row application uses cut<=N-5 and its current index. No future room or selected-index hypothesis is introduced.");
  addFinding("index_normalization","The offset induction and phase projection use explicit 7+(i-7)=i and 6+(cut-7)=cut-1 identities.");
  addFinding("helper_custody","Eleven private helper declarations are exact donor copies; canonical terminal LF extraction is documented.");
  addFinding("audit","The imported example expands both new private predicates and includes the entire source conclusion plus all37 arguments.");
  addFinding("reproduction","Complete raw supplier texts, inherited peer records, proof fragments, builder and DATA checker are sufficient for exact reconstruction.");
  addFinding("native","Source-only/uncompiled; no Lean, kernel, imported audit, host, provider-original, ref, or admission action.");
  const report={
    schema:"p196-matched-nine-exit-author-data-review-v1",status:"PASS_SOURCE_ONLY",
    module:s.module,endpoint:s.module+"."+s.endpoint,
    source:H.textPin(built.source),audit:H.textPin(built.audit),
    full_endpoints:1,arguments:37,passed:checks.length,failed:0,
    finding_count:findings.length,checks,findings,
    normalized_exit_rows:normalized,inner_port_corroboration:corroboration,
    reused_authorities:input.authority,
    old_scalar_supplier_replays:0,native_runs:0,host_runs:0,provider_original_reads:0,ref_mutations:0,
    qualifications:input.qualifications
  };
  return report;
}
function run(input){
 const built=construct(input),report=reviewConstruction(input,built);
 built.files["AUTHOR_DATA_REVIEW.json"]=U.json(report);
 return {files:built.files,report,source:built.source,audit:built.audit,metadata:built.metadata};
}
