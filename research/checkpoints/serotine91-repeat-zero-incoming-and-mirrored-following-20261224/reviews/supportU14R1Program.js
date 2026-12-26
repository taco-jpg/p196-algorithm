
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewFourteenSuccessorR1(packetRaw, foundationRaw) {
  const cache=new Map();
  const P=t=>{if(cache.has(t))return cache.get(t);const b=utf8(t),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(t,p);return p;};
  const equal=(a,b)=>canon(a)===canon(b),onlyPin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob});
  const checks=[],ck=(name,ok,details)=>{if(!ok)throw Error(name);checks.push({name,passed:true,...(details?{details}: {})});};
  const packet=JSON.parse(packetRaw),F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));
  const srcName="ElevenFiveFourMirroredFifteenFourteenFollowing.lean.txt",source=F[srcName],audit=F["ImportedAudit.lean.txt"];
  const meta=JSON.parse(F["ENDPOINTS.json"]),C=JSON.parse(F["CONSTRUCTION.json"]),repair=JSON.parse(F["REPAIR.json"]);
  const orig=JSON.parse(F["history/ORIGINAL_SOURCE_PACKET.json"]),OF=Object.fromEntries(Object.entries(orig.files).map(([k,v])=>[k,typeof v==="string"?v:v.content]));
  const oldSource=F["history/Original_SOURCE.lean.txt"],mod="P196.Direct196Nongrowth.ElevenFiveFourMirroredFifteenFourteenFollowing",name="physical_mirrored_fifteen_fourteen_following";
  ck("exact current packet identity",equal(P(packetRaw),{bytes:819929,sha256:"6748bec25a92e180b852c769891f35f768a345bdfb77e8885e15b0bf350e5174",git_blob:"85b341be5446b101cbabc9b541e8beb2fa1b415b"}));
  ck("exact current source identity",equal(P(source),{bytes:15122,sha256:"10c75470a64e9b163a664cf64dbf151735b7a3e2671f6d278d09ed9f6e5c37dc",git_blob:"ea819769c1fede26c79cffe89f178a328b7ba9d4"}));
  ck("unchanged full1 audit identity",equal(P(audit),{bytes:2944,sha256:"97b1e62522a8fcc5d92e1d40afd6d3263ce24358ecbec8a6434eb427591876a6",git_blob:"fe06f9bd472a78b9758eb667b193cacd7320e1c2"}));
  ck("exact Foundation context identity",equal(P(foundationRaw),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
  ck("current packet has 28 complete raw files",Object.keys(F).length===28);
  for(const [path,item] of Object.entries(packet.files))ck("raw file identity: "+path,equal(P(F[path]),onlyPin(item)));
  const manifest=JSON.parse(F["MANIFEST.json"]);
  ck("manifest covers every nonmanifest file",equal(Object.keys(manifest.files).sort(),Object.keys(F).filter(k=>k!=="MANIFEST.json").sort()));
  ck("manifest descriptors equal independently computed file identities",Object.entries(manifest.files).every(([k,v])=>equal(P(F[k]),onlyPin(v))));
  ck("original complete packet identity",equal(P(F["history/ORIGINAL_SOURCE_PACKET.json"]),{bytes:369607,sha256:"3fa321156d948426e41b415454897e3a37b7669503bbf8303a11b9c1c7f6601c",git_blob:"fb6c137bb3e34266372969707c06828fc28a5a16"}));
  ck("original source identity",equal(P(oldSource),{bytes:15108,sha256:"c73ca61e4898b65bc121c8fa656b1489ede303b3eced76b6b4c6a1b0fb41036c",git_blob:"b54f369beaefc140ae76e17a9a5f5b60e0b58608"}));
  ck("retained original source matches complete original packet",oldSource===OF[srcName]);
  ck("original audit is byte-identical to current audit",audit===OF["ImportedAudit.lean.txt"]);
  const deltas=[
    ["  have hEColumn := column_equation e y","  have hEColumn := (column_equation e y).symm"],
    ["  have hAColumn := column_equation a y","  have hAColumn := (column_equation a y).symm"]
  ];
  const occur=(s,x)=>s.split(x).length-1;
  let forward=oldSource,inverse=source;
  for(const [before,after] of deltas){
    ck("unique original column binding: "+before.trim(),occur(forward,before)===1);
    ck("unique repaired column binding: "+after.trim(),occur(inverse,after)===1);
    forward=forward.replace(before,after);inverse=inverse.replace(after,before);
  }
  ck("two independently specified edits reconstruct the complete current source",forward===source);
  ck("inverse two edits reconstruct the complete original source",inverse===oldSource);
  ck("total source delta is exactly 14 UTF8 bytes",P(source).bytes-P(oldSource).bytes===14);
  ck("documented patch list matches the independent two-site recipe",equal(repair.patches.map(p=>[p.before,p.after]),deltas));
  const headers=t=>[...t.matchAll(/^(?:private )?theorem [A-Za-z0-9_]+[\s\S]*?:= by/gm)].map(m=>m[0]);
  const oldHeaders=headers(oldSource),newHeaders=headers(source);
  ck("all 13 declaration headers are byte-identical",newHeaders.length===13&&equal(newHeaders,oldHeaders));
  ck("exactly one public theorem",([...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1])).join()===name);
  ck("all 12 private declarations retained",([...source.matchAll(/^private theorem /gm)]).length===12);
  ck("all nonproof source parts are unchanged",["prefix","copied_helpers","new_helpers","public_header","suffix"].every(k=>C.parts[k]===JSON.parse(OF["CONSTRUCTION.json"]).parts[k]));
  ck("complete source reconstructs from ordered construction parts",Object.values(C.parts).join("")===source);
  ck("literal public header retained separately",F["PUBLIC.lean.txt"]===C.parts.public_header);
  ck("literal public proof retained separately",F["PUBLIC_PROOF.lean.txt"]===C.parts.public_proof);
  ck("current construction source descriptor matches",equal(C.source,P(source)));
  ck("current construction audit descriptor matches",equal(C.audit,P(audit)));
  ck("metadata module/endpoints/imports match source",meta.module===mod&&equal(meta.endpoints,[mod+"."+name])&&equal(meta.imports,["P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance"]));
  ck("literal source import is the existing FourteenAdvance module only",equal([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),meta.imports));
  ck("metadata source/audit descriptors match",equal(onlyPin(meta.source),P(source))&&equal(onlyPin(meta.audit),P(audit)));
  const arg="a e u A E L z selected ha he hu hEA hLE hag heg hae heu hU0 hT0 hR0 hRoom hUZ hULow hUBack hTLow hTBack hRLow hRBack hBefore hExit hInput";
  ck("full actual caller argument order is exact",C.arguments===arg);
  const header=C.parts.public_header,example=header.replace("theorem "+name+"\n","example\n")+"  exact "+mod+"."+name+" "+arg+"\n";
  ck("full expanded imported type is generated from the complete public header",equal(meta.type_examples,[example]));
  const auditHeader="import "+mod+"\n"+C.opens;
  const canonicalAudit=auditHeader+example+"\n#print axioms "+mod+"."+name+"\n";
  ck("canonical source-based full1 audit renderer is exact",canonicalAudit===audit);
  ck("metadata-based batched full1 audit renderer is exact",meta.audit_header+meta.type_examples.join("\n")+"\n"+meta.endpoints.map(e=>"#print axioms "+e+"\n").join("")===audit);
  ck("audit has one example and one full endpoint axiom print",occur(audit,"\nexample\n")===1&&occur(audit,"#print axioms ")===1);
  const headerNoProof=header.slice(0,header.lastIndexOf(" := by\n"));
  ck("full public header contains no collapsed predicate",!/\b(?:Profile|Frame|Ports|State)\b/.test(headerNoProof));
  const copiedContexts={
    back_equation:"context/ElevenFiveFourMirroredFourteenAdvance.lean.txt",
    growth_identity:"context/ElevenFiveFourMirroredFourteenAdvance.lean.txt",
    incoming_a_base:"context/ElevenFiveFourMirroredFourteenAdvance.lean.txt",
    incoming_a_eight_mismatch:"context/ElevenFiveFourMirroredThirteenFollowing.lean.txt",
    same_exit_after_entry_nine:"context/ElevenFiveFourMirroredFifteenFollowing.lean.txt"
  };
  ck("the five copied helpers are exactly the declared ordered set",equal(C.helper_order,Object.keys(copiedContexts)));
  for(const [n,path] of Object.entries(copiedContexts)){
    ck("byte-exact existing private helper: "+n,F[path].includes(C.copied_helpers[n]));
  }
  ck("copied helper source block reconstructs exactly",C.helper_order.map(n=>C.copied_helpers[n]).join("")===C.parts.copied_helpers);
  const api=F["context/LowerEight.PUBLIC.lean.txt"];
  ck("lower-eight complete public header exists in source context",F["context/ElevenFiveFourMirroredFourteenAdvance.lean.txt"].includes(api));
  ck("lower-eight API has exact actual low110/back001 premises",api.includes("(hULow : carry u i=1) (hUBack : carry u (L-i)=0)")&&api.includes("(hTLow : carry (nextColumns u L) i=1)")&&api.includes("(hTBack : carry (nextColumns u L) (L-i)=0)")&&api.includes("(hRLow : carry (nextColumns (nextColumns u L) L) i=0)")&&api.includes("(hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)"));
  ck("one public lower-eight call uses the same u,L,y and actual cuts",occur(C.parts.public_proof,"ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight")===1&&C.parts.public_proof.includes("u L y hu hyL hU0 hTNG hR0 hULow hUBack hTLow hTBack hRLow hRBack\n      hLowerEight"));
  const priorReview=JSON.parse(F["context/FourteenAdvance.independent_review.json"]);
  ck("lower-eight prior independent review is retained exactly",P(F["context/FourteenAdvance.independent_review.json"]).git_blob==="6d4fc3b64ef83d712a363f5902553df20056fcc7");
  ck("mismatch-helper prior independent review is retained exactly",P(F["context/ThirteenFollowing.independent_review.json"]).git_blob==="e7925ee4270d17d672ba893732bfbd1f7c6e6d32");
  const foundationAPIs=[
   ["column_equation","output q i + 10 * carry q (i + 1) = q i + carry q i"],
   ["carry_bounded","∀ i, i ≤ L → carry q i ≤ 1"],
   ["folded_carry_transition","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
   ["folded_emission_no_overflow","(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"],
   ["next_column_overflow_interior","q i + q (i - 1) + carry q i + carry q (L - i)"]
  ];
  for(const [n,body] of foundationAPIs){
   const at=foundationRaw.indexOf("theorem "+n),end=foundationRaw.indexOf(":= by",at);
   ck("Foundation API statement: "+n,at>=0&&end>at&&foundationRaw.slice(at,end).includes(body));
  }
  ck("correct delayed growth identity uses prior reflected cut",C.copied_helpers.growth_identity.includes("nextColumns q N i + 10 * carry q (N-(i-1)) =\n      output q i + q (i-1) + carry q (N-i)"));
  ck("same E growth rewrites through the supplied agreement",C.parts.public_proof.includes("rw [hyPrevious,heu y hyL] at hEGrowth"));
  ck("same A growth rewrites through the supplied agreement",C.parts.public_proof.includes("rw [hyPrevious,hae y hyE] at hAGrowth"));
  ck("room and predecessor index are explicitly derived on y=z+1",C.parts.public_proof.includes("have hyA : y<A := hRoom")&&C.parts.public_proof.includes("have hyPrevious : y-1=z := Nat.add_sub_cancel z 1"));
  ck("T admissibility uses the genuine U nongrowth",C.parts.public_proof.includes("simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu"));
  ck("lower-seven helper retains both E8/back0 and E17/back1",C.parts.new_helpers.includes("(hPair : (previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1))"));
  ck("U7 exclusion is actual T-back quotient contradiction",C.parts.new_helpers.includes("(hBack : 0=(y+theta)/10)")&&C.parts.new_helpers.includes("have hSeven : x=7 := by omega")&&C.parts.new_helpers.includes("hBack.trans hDiv"));
  ck("selected exit becomes strict only after actual Qy9",C.parts.public_proof.includes("have hYLe : y≤selected := Nat.succ_le_of_lt hBefore")&&C.parts.public_proof.includes("same_exit_after_entry_nine Q y selected\n    hQYNine hYLe hExit"));
  ck("E balance receives exactly the reversed column equation",C.parts.public_proof.includes("have hEColumn := (column_equation e y).symm")&&C.parts.public_proof.includes("hEEntry hEColumn hEGrowthNine"));
  ck("A balance receives exactly the reversed column equation",C.parts.public_proof.includes("have hAColumn := (column_equation a y).symm")&&C.parts.public_proof.includes("change a y+carry a y=output a y+10*ell at hAColumn"));
  ck("E profile is obtained with c1 from actual row quotients",C.parts.public_proof.includes("(e y) (carry e y) (carry e (E-(y+1))) epsilon (carry e (y+1)) 1")&&C.parts.public_proof.includes("hEBackEquation hELRec hEBalance"));
  ck("A2/11 branch retains the E1/A9 mismatch and E10/A8-or17 cases",C.parts.new_helpers.includes("(e=1 ∧ epsilon=0 ∧ alpha=1 ∧ a=9 ∧ gamma=0 ∧ delta=0 ∧ ell=1) ∨")&&C.parts.new_helpers.includes("(e=10 ∧ epsilon=1 ∧ a=8+9*gamma ∧ ell=gamma)"));
  ck("A7 branch retains E10/A3-or12 with actual low=back",C.parts.new_helpers.includes("e=10 ∧ epsilon=1 ∧ a=3+9*gamma ∧ ell=gamma"));
  ck("whole two previous incoming arms remain in the final result",header.includes(C.input_I)&&header.includes(C.input_II)&&header.includes(C.output_I)&&header.includes(C.output_II));
  ck("all six actual successor cuts retained in the full output",[
    "carry u (L-(y+1))=0","carry T (L-(y+1))=0","carry R (L-(y+1))=1",
    "carry u (y+1)=1","carry T (y+1)=1","carry R (y+1)=0"
  ].every(x=>header.includes(x)));
  ck("no fresh selected witness or replacement row",!/\b(?:choose|Classical\.choose|obtain\s+⟨selected)\b/.test(C.parts.public_proof));
  ck("public U14 premise is retained in the public result",header.includes("(hRoom : z+1<A) (hUZ : u z=14)")&&header.includes("u z=14 ∧ z<selected ∧")&&C.parts.public_proof.includes("exact ⟨hUZ,hBefore,hPoint,hYBefore"));
  ck("no admission, axiom, unsafe proof, custom elaborator, or native_decide",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro_rules|partial_fixpoint)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  ck("no heartbeat/depth or linter bypass in the repaired proof",!/(?:maxHeartbeats\s+0|maxRecDepth\s+0|linter\.[A-Za-z]+\s+false|set_option\s+(?:debug|trace))/.test(source));
  ck("guard options remain exactly the original source options",equal([...source.matchAll(/^set_option .*$/gm)].map(x=>x[0]),[...oldSource.matchAll(/^set_option .*$/gm)].map(x=>x[0])));
  ck("packet explicitly records zero native runs and assignment searches",packet.native_runs===0&&packet.assignment_searches===0&&repair.native_runs===0&&repair.assignment_searches===0);
  const argPacket=JSON.parse(F["history/CORRECTED_ARGUMENT_R1_PACKET.json"]);
  ck("corrected argument packet identity",P(F["history/CORRECTED_ARGUMENT_R1_PACKET.json"]).git_blob==="86aee47f615f99591188abf959f2859803a01a73");
  ck("rejected earlier argument remains explicit history",F["history/CORRECTED_ARGUMENT_R1_PACKET.json"].includes("7a11107c47a297e4a27257c4e88d9e8849cda6c9")&&F["history/Original_PROVENANCE.json"].includes('"rejected_argument"'));
  const rows=JSON.parse(F["SUPPLIED_SEVEN_FAMILIES.json"]);
  ck("seven literal supplied families only",rows.length===7&&new Set(rows.map(r=>r.id)).size===7);
  const rowChecks=[];
  for(const r of rows){
    const mod=x=>x%10,div=x=>Math.floor(x/10),range=b=>b==="bit"?[0,1]:[b,b];
    const er=range(r.ebn),ar=range(r.abn);
    const rs={
      incoming_E_growth:9+10*r.ebz===mod(r.ey+r.ely)+r.ez+r.eby,
      incoming_E_low:r.eln===div(r.ey+r.ely),
      incoming_E_balance:r.ey+r.eby===1+10*r.eln,
      incoming_A_growth:r.ey+10*r.abz===mod(r.ay+r.aly)+r.az+r.aby,
      incoming_A_low:r.aln===div(r.ay+r.aly),
      incoming_E_actual_back_interval:10*r.eby<=r.ey+er[0]&&r.ey+er[1]<10*(r.eby+1),
      incoming_A_actual_back_interval:10*r.aby<=r.ay+ar[0]&&r.ay+ar[1]<10*(r.aby+1),
      exact_E_profile:r.ey===1+9*r.eby&&r.eln===r.eby,
      previous_seed_preserved:(r.ez===8&&r.ebz===0&&r.ely===0&&r.az===2+9*r.abz&&r.aly===r.abz)||(r.ez===17&&r.ebz===1&&r.ely===1&&r.az===7&&r.abz===0&&r.aly===0)
    };
    ck("supplied fixed family equations: "+r.id,Object.values(rs).every(Boolean));
    rowChecks.push({id:r.id,equations:rs});
  }
  const findings=[
    {id:"same-rows",finding:"The statement uses the supplied a,e,u, widths A,E,L, genuine growth agreements, all three actual nongrowth clocks, and the original selected exit. No fresh history or carry witness is introduced."},
    {id:"two-site-repair",finding:"Exactly hEColumn and hAColumn acquire .symm. Foundation.column_equation has output+10*nextLow=current+low; both scalar consumers require the reverse orientation. Every declaration header, all private proofs, full audit, and other public proof bytes are unchanged."},
    {id:"room",finding:"y=z+1<A comes from hRoom. E=A+1 and L=E+1 yield y<E,L; y>0 and y-1=z justify both interior growing identities without a new premise."},
    {id:"delayed-growth",finding:"The copied growing identity uses previous reflected carry at N-(i-1). Eprevious8/back0 implies Uy>=8; Eprevious17/back1 implies Uy>=7. The rejected earlier delayed-term argument remains history only."},
    {id:"u7-boundary",finding:"At Uy=7, actual U-low1 gives Ty=15+eta with eta<=1. With theta<=1, Ty+theta lies in [15,17], so its quotient is1, contradicting actual T-back_y0. This supplies lower8 without a Q-cover assumption."},
    {id:"existing-point",finding:"The existing public lower-eight theorem is applied once at the same y with actual low110/back001. It gives Uy=Ty=Ry=Qy=9 and all six next-cut values. Its private scalar proof is not recreated."},
    {id:"same-selected",finding:"z<selected gives y<=selected. The retained selected Q10/11/14 cover excludes equality because Qy=9, hence y<selected for the same selected exit."},
    {id:"e-balance",finding:"The two previous E arms and reversed E column equation give Ey+epsilon=1+10*ELnext. Actual low/back quotients plus the copied base lemma yield Ey=1+9epsilon and ELnext=epsilon."},
    {id:"e-aliases",finding:"epsilon<=1 leaves Ey1 and Ey10. Neither is discarded globally; their A correlations distinguish them."},
    {id:"a-two-balance",finding:"Aprevious=2+9alpha and A-low_y=alpha combine with the actual growing identity to give Ay+gamma+2=Ey+10ell. This is the exact subtraction-free scalar balance."},
    {id:"a-mismatch",finding:"For Ey1, the copied mismatch lemma forces Ay9,gamma0,delta0,ell1,alpha1. This is the E8/Aprevious11 alias and remains explicit."},
    {id:"a-eight",finding:"For Ey10 in the E8 branch, the base8 lemma gives Ay=8+9gamma and ell=gamma, retaining Ay8 and Ay17 for both previous A2 and A11."},
    {id:"a-seven",finding:"In the E17/Aprevious7 branch, alpha=low_y=0 gives Ey=output(Ay)+7+gamma>=7. The E1 option is impossible; Ey10 yields Ay=3+9gamma and ell=gamma."},
    {id:"actual-carries",finding:"alpha,gamma,delta,epsilon and the local eta/theta are the displayed carry functions at actual reflected indices. All bit bounds use Admissible and carry_bounded; quotient recurrences are taken from the same rows."},
    {id:"tuple",finding:"The final tuple keeps U_z14,z<selected, the complete lower-eight point, y<selected, four carry bounds, both E output fields, and the complete previous-branch/correlated-current disjunction."},
    {id:"full-audit",finding:"The sole public theorem's complete let-expanded statement appears in the imported example with the exact 31-term caller block. Both independent audit renderings reproduce all 2944 bytes."},
    {id:"fixed-corroboration",finding:"Only the seven supplied literal incoming families were substituted into nine displayed equations/interval conditions each. Symbolic Lean proofs provide the proposed completeness argument; these checks do not search for assignments or establish global realization."},
    {id:"limits",finding:"This is independent source/API/math review. No Lean/checker/native execution, old-object execution, original-provider read, candidate/ref mutation, acceptance, or performance claim occurred."}
  ];
  return {
    schema:"p196-independent-source-api-review-v1",
    reviewer:"support_witness_lean",
    status:"PASS_FULL1_U14_SUCCESSOR_AND_TWO_SITE_R1_REPAIR_NATIVE_PENDING",
    source_packet:P(packetRaw),module:mod,endpoints:[mod+"."+name],
    current_source:{path:srcName,...P(source)},audit:{path:"ImportedAudit.lean.txt",...P(audit)},
    original_source_packet:P(F["history/ORIGINAL_SOURCE_PACKET.json"]),original_source:P(oldSource),
    foundation_context:P(foundationRaw),public_statement:headerNoProof,
    declaration_headers:newHeaders,
    native_runs:0,old_native_runs:0,provider_requests:0,ref_mutations:0,assignment_searches:0,
    checks_passed:checks.length,checks,
    mathematical_findings:findings.length,findings,
    fixed_supplied_families:rowChecks,
    source_corrections_requested:[],
    baseline_reviews:[
      {purpose:"existing lower-eight public API",...P(F["context/FourteenAdvance.independent_review.json"])},
      {purpose:"existing A9 mismatch helper",...P(F["context/ThirteenFollowing.independent_review.json"])}
    ],
    execution:"This standalone JS program verifies byte identities, explicit inverse edits, source/API bindings, full audit reconstruction, lexical constraints, and supplied literal equations. It executes no Lean, generated controller, author checker, or Python.",
    caveat:"Canonical native verification remains pending. Exact source review does not certify elaboration, runtime behavior, proof-object replay, or actual orbit occurrence."
  };
}
