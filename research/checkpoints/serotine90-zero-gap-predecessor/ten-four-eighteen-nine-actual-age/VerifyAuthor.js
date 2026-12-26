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




function verifyActual104189Age(input) {
 const checks=[],check=(name,ok,detail={})=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...detail});};
 const f=input.files,s=f.source.content,a=JSON.parse(f.api.content),ty=JSON.parse(f.types.content),audit=f.audit.content,parent=f.fourIncoming.content,incoming=f.incoming.content,fnd=f.foundation.content;
 for(const [k,row]of Object.entries(f))check("Exact immutable input "+k,git(row.content)===row.git_blob&&utf8(row.content).length===row.utf8_bytes,{git_blob:row.git_blob,bytes:row.utf8_bytes});
 const header=(src,n)=>{const p=src.indexOf("theorem "+n+"\n");if(p<0)throw Error("Missing theorem "+n);return src.slice(p,src.indexOf(" := by",p));};
 const ep=a.endpoints;
 check("Two public endpoints with full nine-input telescope",ep.length===2&&ep.every(e=>e.explicit_argument_count===9&&JSON.stringify(e.argument_order)===JSON.stringify(["k","d","L","hd","hL","h0","h1","h2","h3"])));
 check("Public type and imported example bytes match source",ep.every(e=>e.full_public_type===header(s,e.short_name)&&audit.includes(e.full_public_type.replace(/^theorem \w+/,"example")+" := by")&&audit.includes(e.name+" k d L hd hL h0 h1 h2 h3"))&&JSON.stringify(ty.endpoints)===JSON.stringify(ep));
 check("Exactly two full examples and two source axiom prints",(audit.match(/^example\b/gm)||[]).length===2&&(s.match(/^#print axioms /gm)||[]).length===2&&ep.every(e=>s.includes("#print axioms "+e.short_name)));
 check("No caller age or incoming-existence premise",ep.every(e=>!/\(hk|\(hAge|\(hOld|\(hPred/.test(e.full_public_type)&&e.full_public_type.includes("(hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)")));
 check("Exact four supplied target equations",ep.every(e=>[["0","10"],["1","4"],["2","18"],["3","9"]].every(([i,v])=>e.full_public_type.includes("(h"+i+" : columnSum d L "+i+" = "+v+")"))));
 check("Only expected public imports",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(a.imports)&&a.imports.length===3);
 check("Accepted numeric196 width theorem exact signature",fnd.includes(a.accepted_api_signatures.numeric196_width_bounds+" := by")&&s.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
 check("Accepted canonical width identity exact signature",fnd.includes(a.accepted_api_signatures.decimalLength_of_canonical+" := by")&&s.includes("(orbit 196 k) e W he).symm.trans")&&s.includes("(orbit 196 k) d L hd)"));
 check("Transported width upper bound uses supplied d and L",s.includes("private theorem actual196_canonical_width_upper")&&s.includes("2 * L ≤ k + 7 := by")&&s.includes("have hWL : W = L :=")&&s.includes("simpa only [hWL] using hUpper"));
 check("Initial positive time follows from supplied width",s.includes("have hTargetWidth := actual196_canonical_width_upper k d L hd")&&s.includes("have hk : 1 ≤ k := by omega")&&2*4-7===1);


 check("Incoming result is the exact supplied-target theorem",a.parent_public_types.incoming===header(incoming,"actual196_ten_four_eighteen_nine_incoming_profile")&&s.includes("actual196_ten_four_eighteen_nine_incoming_profile\n      k d L hk hd hL h0 h1 h2 h3"));
 const ia=JSON.parse(f.incomingApi.content).endpoints.find(e=>e.short_name==="actual196_ten_four_eighteen_nine_incoming_profile");
 check("Predecessor time and width are original output fields",ia.output_conjuncts[0].type==="Canonical (orbit 196 (k - 1)) a V"&&ia.output_conjuncts[7].type==="9 ≤ V"&&s.includes("⟨a, V, v, ha, hv, hvAdm, hVL, hW, hjoin, hV4, hV9, hRest⟩"));
 check("Second width application uses SAME predecessor digits and width",s.includes("actual196_canonical_width_upper (k - 1) a V ha")&&ep[0].result_type==="12 ≤ k"&&2*9-7+1===12);
 check("Original four-incoming result type preserved",a.parent_public_types.four_incoming===header(parent,"actual196_ten_four_eighteen_nine_return")&&ep[1].result_type==="CanonicalFourIncoming (orbit 196 (k - 4)) d L"&&parent.includes(a.full_retained_support_definition));
 check("Existing four-row theorem applied once after age derivation",s.split("exact actual196_ten_four_eighteen_nine_return\n").length-1===1&&s.includes("k d L (by omega) hd hL h0 h1 h2 h3")&&s.includes("have hk12 := actual196_ten_four_eighteen_nine_age_at_least_twelve"));
 check("No new canonical choice or trajectory calculation",!s.includes("canonical_exists")&&!s.includes("digits196")&&!s.includes("native_decide")&&!s.includes("of_decide_eq_true")&&!s.includes("List.range"));
 check("Ordinary proof source only",!/^axiom\b|^unsafe\b|^elab\b|^opaque\b|\bsorry\b|\badmit\b|by_contra/gm.test(s)&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 check("Accepted Foundation distinguished from pending suppliers",a.dependencies[0].source_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&a.dependencies[1].status==="SOURCE_REVIEWED_NATIVE_PENDING"&&a.dependencies[2].status==="SOURCE_REVIEWED_NATIVE_PENDING"&&a.native_status==="PENDING");
 const inv=JSON.parse(f.inverse.content);
 for(const row of inv.files)check("Complete creation forward and inverse "+row.path,row.before===""&&row.before_git_blob===git("")&&row.after_git_blob===git(row.after)&&row.positions.length===1&&row.positions[0]===0&&Object.values(f).some(x=>x.content===row.after));
 check("No current source/controller mutation or native action",inv.existing_source_edits===0&&inv.native_actions===0&&inv.ref_actions===0&&a.finite_census_queries===0&&a.compiler_invocations===0);
 return {schema:"p196-actual104189-age-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,count:checks.length,proof_review:"Text/interface/creation verification and direct affine arithmetic only. Lean elaboration and kernel verification remain pending.",actions:{native:0,compiler:0,provider:0,refs:0,census:0}};
}
