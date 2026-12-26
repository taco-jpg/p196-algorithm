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



function verifySharpAge104189(input){
 const checks=[],check=(name,ok,detail={})=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",...detail});};
 const f=input.files,s=f.source.content,a=JSON.parse(f.api.content),ty=JSON.parse(f.types.content),audit=f.audit.content,pa=JSON.parse(f.parentApi.content),sp=f.sharp.content;
 for(const [k,row]of Object.entries(f))check("Exact immutable input "+k,git(row.content)===row.git_blob&&utf8(row.content).length===row.utf8_bytes,{git_blob:row.git_blob,bytes:row.utf8_bytes});
 const e=a.endpoints[0],begin=s.indexOf("theorem "+e.short_name+"\n"),header=s.slice(begin,s.indexOf(" := by",begin));
 check("Full nine caller arguments and exact complete header",a.endpoints.length===1&&e.explicit_argument_count===9&&JSON.stringify(e.argument_order)===JSON.stringify(["k","d","L","hd","hL","h0","h1","h2","h3"])&&e.full_public_type===header&&JSON.stringify(ty.endpoints)===JSON.stringify(a.endpoints));
 check("Full imported example and exact application",audit.includes(header.replace(/^theorem \w+/,"example")+" := by")&&audit.includes(e.name+" k d L hd hL h0 h1 h2 h3")&&(audit.match(/^example\b/gm)||[]).length===1);
 check("No caller age or preconstructed tuple premise",!/\(hk|\(hAge|\(hOld|\(hPred/.test(header)&&header.includes("(hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)"));
 check("Original four target coefficients exact",["(h0 : columnSum d L 0 = 10)","(h1 : columnSum d L 1 = 4)","(h2 : columnSum d L 2 = 18)","(h3 : columnSum d L 3 = 9)"].every(t=>header.includes(t)));
 check("Whole previous canonical-sixth result is first output",JSON.stringify(e.result_conjuncts)===JSON.stringify(["CanonicalFourIncomingSixth (orbit 196 (k - 4)) d L","24 ≤ k","14 ≤ L"])&&s.includes("have hRetained := hOld")&&s.includes("exact ⟨hRetained, hk24, hL14⟩"));
 check("Existing canonical tuple supplied once",s.split("have hOld := actual196_ten_four_eighteen_nine_sixth_column_return").length-1===1&&s.includes("k d L (by omega) hd hL h0 h1 h2 h3")&&!s.includes("canonical_exists"));
 check("Eight witnesses and sixteen old fields preserved literally in metadata",JSON.stringify(a.same_witnesses)===JSON.stringify(pa.witnesses)&&a.same_witnesses.length===8&&JSON.stringify(a.retained_canonical_and_join_fields)===JSON.stringify(pa.retained_fields)&&pa.retained_fields.length===16&&JSON.stringify(a.retained_full_definitions)===JSON.stringify(pa.full_definitions));
 check("Same tuple is unpacked without replacement",s.includes("⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,\n    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,\n    hCB, hcb, hVC, hvc, hSixth⟩ := hOld"));
 check("Raw sharp theorem has exact full23 header",sp.includes(a.sharp_full23_type+" := by")&&a.sharp_call_order.length===23);
 check("Sharp theorem uses same paired functions, widths and full joins",s.includes("(columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)\n    V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba")&&[0,1,2,3].every(i=>s.includes("((hda "+i+" (by omega)).symm.trans h"+i+")")));
 check("Sharp output destructuring keeps eight original slots",s.includes("⟨hRawSixth, hC14, hV13, hCV, hBC, hAC, hTargetEq, hTarget14⟩ := hSharp")&&sp.includes("14 ≤ C ∧ 13 ≤ V ∧ C = V + 1 ∧ B = C ∧ A = C"));

 check("Initial age is derived through exact new full9 endpoint",s.includes("have hk12 := actual196_ten_four_eighteen_nine_age_at_least_twelve\n    k d L hd hL h0 h1 h2 h3")&&f.age.content.includes("theorem actual196_ten_four_eighteen_nine_age_at_least_twelve")&&f.age.content.includes("12 ≤ k := by"));
 check("SAME c retains canonical time one after the oldest row",pa.full_definitions.CanonicalFourIncomingSixth.includes("Canonical (orbit n 1) c C")&&s.includes("have hIndex : k - 4 + 1 = k - 3 := by omega")&&a.exact_time_transport.canonical_c_before==="Canonical (orbit (orbit 196 (k - 4)) 1) c C");
 check("Accepted orbit_add interface and exact reverse orientation",f.foundation.content.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b")&&s.includes("have h := (LychrelCertificates.orbit_add 196 (k - 4) 1).symm\n    simpa only [hIndex] using h"));
 check("Only the canonical time changes in hcActual",s.includes("have hcActual : Canonical (orbit 196 (k - 3)) c C := by\n    rw [← hTime]\n    exact hc")&&s.includes("have hTime : orbit (orbit 196 (k - 4)) 1 = orbit 196 (k - 3) := by"));
 check("Accepted numeric-width theorem is applied at exact k minus three",f.foundation.content.includes("theorem numeric196_width_bounds (K : Nat)")&&s.includes("DecimalWidthGrowth.numeric196_width_bounds (k - 3)")&&s.includes("have hCUpper : 2 * C ≤ (k - 3) + 7 := by\n    simpa only [hWC] using hUpper"));
 check("Canonical width equality uses the same actual value twice",s.includes("have hWC : W = C :=\n    (DecimalQuantitativeMass.decimalLength_of_canonical\n      (orbit 196 (k - 3)) e W he).symm.trans\n        (DecimalQuantitativeMass.decimalLength_of_canonical\n          (orbit 196 (k - 3)) c C hcActual)")&&f.foundation.content.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)"));
 check("Sharp C lower bound implies exact age24 affine consequence",2*14-7+3===24&&s.includes("have hk24 : 24 ≤ k := by omega")&&a.exact_time_transport.sharp_width==="14 ≤ C"&&a.exact_time_transport.accepted_width_upper==="2 * C ≤ (k - 3) + 7"&&a.exact_time_transport.conclusion==="24 ≤ k");
 check("Exact target-width transport retains supplied L",s.includes("have hL14 : 14 ≤ L := by\n    simpa only [hAL] using hTarget14")&&pa.full_definitions.CanonicalFourIncomingSixth.includes("nextWidth (columnSum a A) A = L"));
 check("All support definitions remain exact in types",JSON.stringify(ty.full_support_definitions)===JSON.stringify(a.retained_full_definitions));
 check("Three direct imports exact and all supplier source pins authenticated",JSON.stringify([...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(a.imports)&&a.dependencies.slice(0,3).every((d,i)=>d.source_git_blob===f[["age","parent","sharp"][i]].git_blob));
 check("Accepted Foundation binding is separate from pending sources",a.dependencies[3].source_git_blob===f.foundation.git_blob&&a.dependencies[3].status==="ACCEPTED_TRANSITIVE_DEPENDENCY"&&a.dependencies.slice(0,3).every(d=>d.status.includes("PENDING"))&&a.status==="SOURCE_ONLY_NATIVE_PENDING"&&a.native_status==="PENDING");
 check("No new canonical choice, private import, unsafe axiom or executable tactic",!/(?:\bsorry\b|\badmit\b|^axiom\s|^unsafe\s|^elab\s|^macro\s|native_decide|Classical\.choose|canonical_exists|_private\.)/m.test(s));
 check("Ordinary synchronous proof and single full endpoint audit",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&(s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms "+e.short_name)&&(s.match(/^theorem /gm)||[]).length===1);
 const inv=JSON.parse(f.inverse.content),created=[["source",".lean"],["api","API.json"],["types","PublicTypes.json"],["audit","ImportedAudit.lean"]];
 check("Complete four-file creation coverage",inv.files.length===4&&inv.existing_source_edits===0&&inv.native_actions===0&&inv.ref_actions===0);
 for(let i=0;i<4;i++){const row=inv.files[i],key=created[i][0],before=row.before,after=row.after;
  check("Whole forward and inverse creation "+key,before===""&&after===f[key].content&&row.before_git_blob===git(before)&&row.after_git_blob===f[key].git_blob&&git(after)===row.after_git_blob&&after.slice(0,after.length)===f[key].content,{path:row.path,bytes:utf8(after).length});
 }
 check("Metadata excludes native, replay and census claims",a.new_census_queries===0&&a.compiler_invocations===0&&a.kernel_replay_invocations===0&&a.retention_binding.new_canonical_choice===false);
 return {schema:"p196-actual104189-sharp-age-author-source-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,full_argument_counts:[9],result_fields:3,retained_canonical_witnesses:8,retained_canonical_and_physical_fields:16,age_bound:24,target_width_bound:14,compiler_invocations:0,kernel_replay_invocations:0,census_queries:0,provider_requests:0,ref_actions:0};
}
