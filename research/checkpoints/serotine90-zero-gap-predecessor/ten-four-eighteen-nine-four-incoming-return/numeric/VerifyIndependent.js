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


function verifyFourIncomingWrapper(input) {
  const checks=[],details={};
  const ck=(name,condition,evidence={})=>{if(!condition)throw Error(name);checks.push({id:checks.length+1,name,status:"PASS",evidence});};
  const compact=s=>s.replace(/\s+/g,"");
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  function declaration(source,name) {
    const m=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m").exec(source);
    if(!m)throw Error("Missing declaration "+name);
    const rest=source.slice(m.index),end=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(rest);
    return rest.slice(0,end?end.index:rest.length).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  }
  function binders(header) {
    const out=[];let depth=0,start=0;
    for(let i=header.indexOf("\n");i<header.length;i++){
      const c=header[i];if(c===":"&&depth===0)break;
      if(c==="("){if(!depth)start=i;depth++;}
      if(c===")"){depth--;if(depth===0)out.push(...header.slice(start+1,i).split(":")[0].trim().split(/\s+/));}
    }
    if(depth!==0)throw Error("Unbalanced binders");return out;
  }
  function terms(s) {
    const out=[];let depth=0,start=null;
    for(let i=0;i<=s.length;i++){
      const c=s[i];if(i===s.length||(/\s/.test(c)&&!depth)){if(start!==null){out.push(s.slice(start,i));start=null;}continue;}
      if(start===null)start=i;if(c==="(")depth++;else if(c===")")depth--;
      if(depth<0)throw Error("Negative application depth");
    }if(depth)throw Error("Unclosed application");return out;
  }
  function norm(s){
    s=compact(s);
    while(s[0]==="("&&s[s.length-1]===")"){
      let n=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;else if(s[i]===")")n--;if(!n&&i<s.length-1){whole=false;break;}}
      if(!whole)break;s=s.slice(1,-1);
    }return s;
  }
  for(const [name,entry]of Object.entries(input.files)){
    ck("Exact immutable "+name,git(entry.text)===entry.pin,{git_blob:entry.pin,utf8_bytes:utf8(entry.text).length});
  }
  const S=input.files.source.text,B=input.files.baseline.text,F=input.files.foundation.text,
    P=input.files.rawParent.text,A=JSON.parse(input.files.api.text),
    T=JSON.parse(input.files.types.text),U=input.files.audit.text,
    PA=JSON.parse(input.files.rawApi.text),IX=JSON.parse(input.files.index.text),
    J=JSON.parse(input.files.inverse.text);
  const names=["four_reverse_add_ten_four_eighteen_nine_return","actual196_ten_four_eighteen_nine_return"];
  const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn";
  const parent="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn";
  const options=[...S.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
  ck("Only reviewed raw parent imported; namespace exact",
    same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[parent])&&
    S.includes("namespace "+module+"\n")&&S.trimEnd().endsWith("end "+module)&&A.module===module&&same(A.imports,[parent]));
  ck("Options unchanged; no proof escape or imported-private access",
    same(options,[...B.matchAll(/^set_option .+$/gm)].map(m=>m[0]))&&
    !/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|mkPrivateNameCore|mkConst|by_contra)\b/.test(S.replace(/#print axioms/g,"")));
  ck("Exactly two public theorems, one local helper, one result definition",
    same([...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),names)&&
    count(S,"\nprivate theorem ")===1&&count(S,"\ndef ")===1);
  const expectedOrders=[["n","d","L","hn","hd","hL","h0","h1","h2","h3"],["k","d","L","hk","hd","hL","h0","h1","h2","h3"]];
  for(let i=0;i<2;i++){
    const e=A.endpoints[i],head=declaration(S,names[i]).split(" := by")[0];
    ck("Exact full public header "+names[i],
      e.short_name===names[i]&&e.name===module+"."+names[i]&&e.explicit_argument_count===10&&
      head===e.full_public_type&&same(binders(head),expectedOrders[i])&&same(e.argument_order,expectedOrders[i])&&T.types[e.name]===head,
      {explicit_arguments:10,argument_order:expectedOrders[i],full_type:head});
    ck("Exact four supplied paired coefficients "+names[i],
      [10,4,18,9].every((n,j)=>head.includes("(h"+j+" : columnSum d L "+j+" = "+n+")")));
  }
  ck("Numeric caller has only positivity, actual four-step target, width and prefix",
    A.endpoints[0].full_public_type.includes("(hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)")&&
    A.endpoints[0].full_public_type.endsWith("CanonicalFourIncoming n d L"));
  ck("Actual caller preserves supplied d/L and only existing age-four guard",
    A.endpoints[1].full_public_type.includes("(hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)")&&
    A.endpoints[1].full_public_type.endsWith("CanonicalFourIncoming (orbit 196 (k-4)) d L"));
  const D=declaration(S,"CanonicalFourIncoming"),expectedWitnesses=["a","A","b","B","c","C","v","V"];
  const expectedFields=[
    "Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V",
    "Admissible A (columnSum a A)","Admissible B (columnSum b B)","Admissible C (columnSum c C)","Admissible V (columnSum v V)",
    "nextWidth (columnSum a A) A = L",
    "∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i",
    "nextWidth (columnSum b B) B = A",
    "∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i",
    "nextWidth (columnSum c C) C = B",
    "∀ i, i < B → nextColumns (columnSum c C) C i = columnSum b B i",
    "nextWidth (columnSum v V) V = C",
    "∀ i, i < C → nextColumns (columnSum v V) V i = columnSum c C i",
    "FourIncomingReturn (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A) V C B A"
  ];
  const expectedBindings=["ha","hb","hc","hv","haAdm","hbAdm","hcAdm","hvAdm","hAL","hda","hBA","hba","hCB","hcb","hVC","hvc","hreturn"];
  const witnesses=D.match(/∃ ([^,]+),/)[1].trim().split(/\s+/);
  const fields=D.slice(D.indexOf(",")+1).split("∧").map(norm);
  ck("Eight genuine canonical witnesses and all17 fields exact",
    same(witnesses,expectedWitnesses)&&same(fields,expectedFields.map(norm))&&
    A.full_support_definitions.CanonicalFourIncoming===D&&T.full_support_definitions.CanonicalFourIncoming===D,
    {witnesses,fields:expectedFields});
  ck("API field bindings and result parameter correctly instantiate both endpoints",
    A.endpoints.every((e,i)=>same(e.witnesses.map(w=>w.name),expectedWitnesses)&&
      same(e.output_conjuncts.map(f=>norm(f.type)),expectedFields.map(norm))&&
      same(e.output_conjuncts.map(f=>f.binding),expectedBindings)&&e.result_parameter===(i?"orbit 196 (k-4)":"n"))&&
    same(T.explicit_argument_counts,[10,10])&&same(T.output_conjunct_counts,[17,17])&&same(T.witness_counts,[8,8]));
  const helper=declaration(S,"canonical_step_pair_predecessor");
  ck("Complete local canonical helper is byte-exact donor",
    helper===declaration(B,"canonical_step_pair_predecessor")&&
    helper===A.private_support_declarations[0].full_declaration&&
    git(helper)==="61f2ed3a80bc7440a4ae1777edc1af3ed1a7444f",
    {helper_git_blob:git(helper),baseline:input.files.baseline.pin});
  ck("Nine public Foundation signatures match actual accepted source",
    Object.keys(A.accepted_api_signatures).length===9&&Object.values(A.accepted_api_signatures).every(v=>F.includes(v)),
    {foundation_git_blob:input.files.foundation.pin,names:Object.keys(A.accepted_api_signatures)});
  ck("Canonical helper chooses predecessor at same positive numeric value",
    helper.includes("DecimalDigits.canonical_exists n hn")&&
    helper.includes("NormalizationBridge.canonical_admissible n a V ha")&&
    helper.includes("FoldedDecimal.representation_next\n    n a (columnSum a V) V ha (fun _ _ => rfl)"));
  ck("Canonical width comparison direction is nextWidth to supplied L",
    helper.includes("(DecimalQuantitativeMass.decimalLength_of_canonical\n      (step n) e (nextWidth (columnSum a V) V) he).symm.trans\n        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)")&&
    helper.includes("rw [hW] at he hrep"));
  ck("Same numeric successor yields full supplied target pair row",
    helper.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&
    helper.includes("exact (hsame i hi).trans (hrep i hi)")&&helper.endsWith("exact ⟨a, V, ha, hv, hW, hjoin⟩"));
  const N=declaration(S,names[0]),O=declaration(S,names[1]);
  const expectedConstructions=[
    "canonical_step_pair_predecessor (orbit n 3) d L\n      (DecimalDigits.orbit_positive n hn 3) hd",
    "canonical_step_pair_predecessor (orbit n 2) a A\n      (DecimalDigits.orbit_positive n hn 2) ha",
    "canonical_step_pair_predecessor (orbit n 1) b B\n      (DecimalDigits.orbit_positive n hn 1) hb",
    "canonical_step_pair_predecessor n c C hn hc"
  ];
  ck("Exactly four internally constructed predecessor rows",
    count(N,"canonical_step_pair_predecessor")===4&&expectedConstructions.every(s=>N.includes(s)),
    {numeric_times:["orbit n 3","orbit n 2","orbit n 1","n"],target:"orbit n 4"});
  ck("Orbit recursion supplies each exact step boundary definitionally",
    F.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)")&&
    ["⟨a, A, ha, haAdm, hAL, hda⟩","⟨b, B, hb, hbAdm, hBA, hab⟩",
     "⟨c, C, hc, hcAdm, hCB, hbc⟩","⟨v, V, hv, hvAdm, hVC, hcv⟩"].every(t=>N.includes(t)));
  ck("Three inner joins are exact finite symmetries without extra row assumption",
    N.includes("have hba : ∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i :=\n    fun i hi => (hab i hi).symm")&&
    N.includes("have hcb : ∀ i, i < B → nextColumns (columnSum c C) C i = columnSum b B i :=\n    fun i hi => (hbc i hi).symm")&&
    N.includes("have hvc : ∀ i, i < C → nextColumns (columnSum v V) V i = columnSum c C i :=\n    fun i hi => (hcv i hi).symm"));
  ck("Raw profile and full23 signature exactly preserved from reviewed parent",
    P.includes(PA.endpoints[0].full_public_type+" := by")&&A.raw_full23_type===PA.endpoints[0].full_public_type&&
    A.raw_full_support_definitions===PA.full_support_definitions&&
    T.raw_full_support_definitions===PA.full_support_definitions&&P.includes(PA.full_support_definitions),
    {raw_source:input.files.rawParent.pin,raw_api:input.files.rawApi.pin,scope:"Interface comparison only; existing scalar proof peer not repeated."});
  const call=N.slice(N.indexOf("have hreturn := ")+16,N.lastIndexOf("\n  exact ⟨")).trim();
  const application=terms(call);
  const rawExpected=[
    "(columnSum v V)","(columnSum c C)","(columnSum b B)","(columnSum a A)",
    "V","C","B","A","hvAdm","hcAdm","hbAdm","haAdm","hVC","hCB","hBA","hvc","hcb","hba",
    "(by rw [hAL]; exact hL)",
    "((hda 0 (by omega)).symm.trans h0)","((hda 1 (by omega)).symm.trans h1)","((hda 2 (by omega)).symm.trans h2)","ha3"
  ];
  ck("Single grouped full23 raw application has exact ordered arguments",
    application[0]==="four_incoming_ten_four_eighteen_nine_return"&&
    same(application.slice(1).map(norm),rawExpected.map(norm))&&
    count(N,"have hreturn := four_incoming_ten_four_eighteen_nine_return")===1,
    {ordered_terms:rawExpected});
  ck("All23 raw named binders map to those same rows and joins",
    binders(PA.endpoints[0].full_public_type).length===23&&
    same(A.raw_argument_binding.map(x=>x.argument),binders(PA.endpoints[0].full_public_type))&&
    same(A.raw_argument_binding.map(x=>norm(x.term)),rawExpected.map(norm)));
  ck("Target width and four coefficients use only same hAL/hda plus hL",
    N.includes("(by rw [hAL]; exact hL)")&&
    N.includes("have ha3 : nextColumns (columnSum a A) A 3 = 9 := by\n    rw [← hda 3 (by omega)]\n    exact h3")&&
    [0,1,2].every(i=>N.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")));
  const constructor=N.slice(N.lastIndexOf("exact ⟨")+7).trim().replace(/⟩$/,"").split(",").map(s=>s.trim());
  ck("Final constructor retains all eight witnesses and seventeen exact bindings",
    same(constructor,[...expectedWitnesses,...expectedBindings]),{constructor});
  ck("Actual time subtraction is guarded; explicit orbit_add direction correct",
    O.includes("have hage : k-4+4 = k := by omega")&&
    O.includes("have htime : orbit (orbit 196 (k-4)) 4 = orbit 196 k := by\n    have h := (LychrelCertificates.orbit_add 196 (k-4) 4).symm\n    simpa only [hage] using h")&&
    F.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b"));
  ck("Actual canonical hcan preserves original d/L exactly",
    O.includes("have hcan : Canonical (orbit (orbit 196 (k-4)) 4) d L := by\n    rw [htime]\n    exact hd")&&
    O.includes("exact four_reverse_add_ten_four_eighteen_nine_return\n    (orbit 196 (k-4)) d L\n    (DecimalDigits.orbit_positive 196 (by decide) (k-4))\n    hcan hL h0 h1 h2 h3"));
  const oldActual=declaration(B,"actual196_ten_fourteen_nine_nine_return");
  ck("Actual proof is byte-exact established transport template after callee rename",
    O.slice(O.indexOf(" := by")+6)===oldActual.slice(oldActual.indexOf(" := by")+6).replaceAll("four_reverse_add_ten_fourteen_nine_nine_return",names[0]));
  for(const e of A.endpoints){
    const head=e.full_public_type.replace(/^theorem [A-Za-z0-9_]+/,"example");
    ck("Complete imported example "+e.short_name,
      count(U,head+" := by")===1&&U.includes("exact "+e.short_name+" "+e.argument_order.join(" "))&&
      U.includes("#check @"+e.name)&&U.includes("#print axioms "+e.name));
  }
  ck("Audit import, source prints and example cardinality exact",
    same([...U.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module])&&count(U,"\nexample\n")===2&&
    same([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names));
  ck("Dependency statuses remain source-reviewed or compiled-only where applicable",
    A.dependencies[0].source_git_blob===input.files.rawParent.pin&&A.dependencies[0].status==="SOURCE_REVIEWED_NATIVE_PENDING"&&
    A.dependencies.find(d=>d.module.endsWith(".ZeroGapTwoElevenFourIncomingFourth")).status==="ORIGINAL215_COMPILED_FIRST_PENDING"&&
    A.dependencies.find(d=>d.module.endsWith(".ZeroGapTenFourEighteenNineIncomingProfile")).status==="SOURCE_REVIEWED_NATIVE_PENDING"&&
    A.dependencies.find(d=>d.module.endsWith(".ZeroGapTwoElevenIncomingClock")).status==="SOURCE_REVIEWED_NATIVE_PENDING");
  const inverseRecords=[];
  function applyStage(text,stage,reverse=false){
    const spans=stage.spans.slice().sort((a,b)=>a.offset-b.offset);let cursor=0,out="",delta=0;
    for(const span of spans){
      const offset=reverse?span.offset+delta:span.offset;
      const before=reverse?span.after:span.before,after=reverse?span.before:span.after;
      if(offset<cursor||text.slice(offset,offset+before.length)!==before)throw Error("Inverse span "+stage.name);
      out+=text.slice(cursor,offset)+after;cursor=offset+before.length;
      delta+=span.after.length-span.before.length;
    }return out+text.slice(cursor);
  }
  const selected=[S,input.files.api.text,input.files.types.text,U];
  for(let f=0;f<J.files.length;f++){
    const file=J.files[f];let cur=file.before;
    if(git(cur)!==file.baseline_git_blob)throw Error("Baseline "+file.filename);
    const stages=[];
    for(const st of file.stages){
      if(git(cur)!==st.before_git_blob)throw Error("Stage before "+st.name);
      const next=applyStage(cur,st);
      if(git(next)!==st.after_git_blob||applyStage(next,st,true)!==cur)throw Error("Stage inverse "+st.name);
      stages.push({name:st.name,positions:st.spans.length,before:st.before_git_blob,after:st.after_git_blob});cur=next;
    }
    if(cur!==file.after||cur!==selected[f]||git(cur)!==file.selected_git_blob)throw Error("Selected "+file.filename);
    for(let s=file.stages.length-1;s>=0;s--)cur=applyStage(cur,file.stages[s],true);
    if(cur!==file.before)throw Error("Whole inverse "+file.filename);
    inverseRecords.push({filename:file.filename,baseline:file.baseline_git_blob,selected:file.selected_git_blob,whole_forward:true,whole_inverse:true,stages});
  }
  ck("Four complete file forward/inverses exact",
    inverseRecords.length===4&&J.files[0].before===B&&J.files.slice(1).every(f=>f.before===""),{files:inverseRecords});
  ck("Source11 stages18 positions; metadata three complete creations",
    J.files[0].stages.length===11&&J.files[0].stages.reduce((n,s)=>n+s.spans.length,0)===18&&
    J.files.slice(1).every(f=>f.stages.length===1&&f.stages[0].spans.length===1),
    {source_stages:11,source_positions:18,metadata_creations:3,total_stages:14,total_positions:21});
  const author=Function("return "+input.files.authorVerifier.text)()(JSON.parse(input.files.authorInput.text));
  const authorText=JSON.stringify(author,null,2)+"\n";
  ck("Author41 pure-JavaScript checks reproduce exact saved bytes",
    author.check_count===41&&authorText===input.files.author.text&&git(authorText)===input.files.author.pin,
    {checks:41,result_git_blob:git(authorText)});
  ck("Index source/full10/10 and native-pending status exact",
    IX.files.source===input.files.source.pin&&IX.files.api===input.files.api.pin&&IX.files.types===input.files.types.pin&&
    IX.files.audit===input.files.audit.pin&&IX.files.inverse===input.files.inverse.pin&&
    same(IX.explicit_arguments,[10,10])&&IX.full_result.witnesses===8&&IX.full_result.conjuncts===17&&IX.full_result.raw_profile_arguments===23&&
    IX.native_status==="PENDING"&&IX.provider_acquisitions===0&&IX.ref_changes===0);
  details.public_types=A.endpoints.map(e=>e.full_public_type);
  details.result_definition=D;
  details.canonical_helper_identity=git(helper);
  details.raw_full23_type=PA.endpoints[0].full_public_type;
  details.canonical_rows=[
    {row:"a",width:"A",numeric:"orbit n 3",actual_time:"k-1",width_join:"hAL",full_join:"hda"},
    {row:"b",width:"B",numeric:"orbit n 2",actual_time:"k-2",width_join:"hBA",full_join:"hba"},
    {row:"c",width:"C",numeric:"orbit n 1",actual_time:"k-3",width_join:"hCB",full_join:"hcb"},
    {row:"v",width:"V",numeric:"n",actual_time:"k-4",width_join:"hVC",full_join:"hvc"}];
  details.actual_time_qualification="Actual times follow from orbit_add with n=orbit196(k-4) and existing hk:4<=k; no new time hypothesis.";
  details.complete_inverses=inverseRecords;
  details.raw_parent_review=input.raw_parent_review;
  details.scope="Only new wrapper/transport interfaces reviewed. No scalar, graph, accepted-proof, native, controller, provider, archive or ref action.";
  return {schema:"p196-independent-104189-four-incoming-wrapper-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,details,execution:{pure_javascript:true,lean:false,python:false,new_scalar_queries:0,graph_queries:0,provider:false,archive:false,refs:false}};
}
