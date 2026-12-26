function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}


function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}

const ACTUAL_FIFTH_RECORD_PINS = {
  "source": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
  "api": "de74e41265d5f621237db7f3a7cd3c18735e4a5e",
  "types": "fe00a1f8d0b8f6b224d71d2d1e8e9b975682ef8a",
  "audit": "8e8e22215cbc0600cde5c2bd8c121532065cf735",
  "inverse": "e2e7de5194c200bc7305b5a09a0f63131a625447",
  "parent": "91c21b6357253517894d4d87632ff4f4421277b5",
  "parent_api": "270f04d0fe0341cd0cbfb8d35ce6e93f1a1cdc10",
  "parent_types": "99f0b84915d45b34133c031f693cfb0470af60c0",
  "parent_audit": "423ca50f9118b935b942af16f01ec6e5c184f983",
  "parent_peer": "0cb92fe9b76a6e26e831895f8bd0261a4cf62f62",
  "parent_index": "d7bd030b889ee024748793aa8a9c3a53bdc4b928",
  "generic_fifth": "87c5369a17899b931720095896f35c74d5315b80",
  "generic_fifth_header": "d094c316ae9c8aa85d3b7f1429900c195c017b4d",
  "generic_fifth_audit": "ed3c1af9da0c5330501a1b636fe4226c1aa4f01a",
  "actual44dd": "44dd4841e51b088711318cb973336a81a4c92500",
  "generic15e": "15e214da28e9a557f919cde2f104b6cb99f9d033",
  "clock": "5207a3b59edc247497c92b80195729de356335ed",
  "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
  "R134": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
  "earlier_helper_donor": "210ae1c68db4f26908094d3a831105f7bab9fb85"
};
const ACTUAL_FIFTH_OUTER_PINS = {
  "author_input": "aedf9459c17650c80cd21e95494d232109e71c5e",
  "author_verifier": "3aa2083498690a895339a9e149d6bdb1aa208ebd",
  "author_checks": "4217061b1e449b46ef82deb61f68f1adb49b103f",
  "author_index": "0dbd55492679fc3548d546a3f0b5096afb7a6876",
  "author_contract": "e2a44b365a6eefc462a444fc19c8cecb4917a74f"
};

function reviewActual21134HighCutFifth(input) {
  const checks=[];
  function check(name,condition,detail){if(!condition)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const all=(s,parts)=>parts.every(x=>s.includes(x));
  function header(body,name){const pos=body.indexOf("theorem "+name+"\n");if(pos<0)throw Error("Missing "+name);const end=body.indexOf(":= by",pos);return body.slice(pos,end);}
  function binders(h){return [...h.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:/g)].flatMap(m=>m[1].split(/\s+/));}
  function outerConjuncts(result) {
    let depth=0,start=0,out=[];
    for(let i=0;i<result.length;i++){
      const c=result[i];
      if(c==="("||c==="["||c==="{")depth++;
      if(c===")"||c==="]"||c==="}")depth--;
      if(depth<0)throw Error("Negative delimiter depth");
      if(c==="∧"&&depth===0){out.push(result.slice(start,i).trim());start=i+1;}
    }
    if(depth!==0)throw Error("Unclosed result delimiter");
    out.push(result.slice(start).trim());return out;
  }
  function apply(text,stage,backward=false){
    const remove=backward?stage.insert:stage.remove,insert=backward?stage.remove:stage.insert,p=stage.position;
    if(!Number.isSafeInteger(p)||p<0||p>text.length||text.slice(p,p+remove.length)!==remove)throw Error("Positioned inverse mismatch: "+stage.label);
    return text.slice(0,p)+insert+text.slice(p+remove.length);
  }
  check("Independent input schema",input.schema==="p196-actual21134-high-cut-fifth-independent-input-v1");
  for(const [name,pin] of Object.entries(ACTUAL_FIFTH_OUTER_PINS)){
    const r=input.records[name];
    check("Exact outer evidence: "+name,r.git_blob===pin&&gitBlob(r.body)===pin&&utf8(r.body).length===r.bytes);
  }
  const ai=JSON.parse(input.records.author_input.body),r=ai.records;
  check("Twenty complete saved input records",Object.keys(r).length===20&&eq(Object.keys(r),Object.keys(ACTUAL_FIFTH_RECORD_PINS)));
  for(const [name,pin] of Object.entries(ACTUAL_FIFTH_RECORD_PINS)){
    const f=r[name];
    check("Exact saved record: "+name,f.git_blob===pin&&gitBlob(f.content)===pin&&utf8(f.content).length===f.bytes&&sha256Text(f.content)===f.sha256);
  }
  const source=r.source.content,api=JSON.parse(r.api.content),types=JSON.parse(r.types.content),audit=r.audit.content,inv=JSON.parse(r.inverse.content),parent=r.parent.content,parentApi=JSON.parse(r.parent_api.content),generic=r.generic_fifth.content,foundation=r.foundation.content;
  const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile";
  const name="actual196_two_eleven_three_four_high_cut_fifth_profile";
  const parentName="actual196_two_eleven_three_four_high_cut_incoming_profile";
  const genericName="two_incoming_two_eleven_three_four_high_cut_fifth_profile";
  const h=header(source,name),ph=header(parent,parentName),gh=header(generic,genericName);
  check("Selected full source/API/type/audit/inverse pins",Object.entries(input.selected).every(([k,v])=>r[k].git_blob===v));
  check("Public module/endpoint literal identity",api.module===module&&api.endpoint===module+"."+name&&types.module===module&&types.endpoint===api.endpoint&&source.includes("namespace "+module+"\n")&&source.trimEnd().endsWith("end "+module));
  check("One public theorem and one private width helper",source.match(/^theorem /gm)?.length===1&&source.match(/^private theorem /gm)?.length===1&&source.includes("private theorem paired_fifth_high_cut_width"));
  check("No admissions or native tactic additions",!/\b(?:sorry|admit|native_decide)\b|^axiom\b/m.test(source)&&!/\b(?:sorry|admit|native_decide)\b|^axiom\b/m.test(audit));
  check("Full dependent source/type/API boundary",api.full_header===h&&types.full_public_header===h&&api.proof_delimiter===":= by"&&api.header_trailing_space===true&&h.endsWith(" ")&&count(source,h+":= by")===1);
  check("Explicit trailing-space qualification",count(source,h+" := by")===0&&count(source,h.trimEnd()+" := by")===1);
  const caller=h.slice(0,h.indexOf(" :\n    ∃")),pcaller=ph.slice(0,ph.indexOf(" :\n    ∃"));
  const expectedCaller=["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"];
  check("Exactly unchanged10 caller arguments",eq(binders(caller),expectedCaller)&&eq(api.explicit_arguments,expectedCaller)&&api.explicit_argument_count===10&&types.argument_count===10);
  check("Parent caller byte-exact after endpoint rename",caller.replace("theorem "+name,"theorem "+parentName)===pcaller);
  check("No caller age or added width premise",!/\(hk|5 ≤ k|11 ≤ k|17 ≤ k/.test(caller)&&caller.includes("(hL : 4 ≤ L)")&&caller.includes("(hHigh : carry (columnSum d L) (L-4) = 1)"));
  const example=h.replace("theorem "+name,"example");
  check("Full imported example including dependent result",count(audit,example+":= by")===1&&count(audit,"\nexample\n")===1);
  check("Imported call uses exact10 original arguments",audit.includes("  exact "+api.endpoint+"\n    "+expectedCaller.join(" ")));
  check("Exact axiom prints and audit import",count(source,"#print axioms "+name)===1&&count(audit,"#print axioms "+api.endpoint)===1&&audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+module);
  const oldResult=ph.slice(ph.indexOf("    ∃")),newResult=h.slice(h.indexOf("    ∃"));
  const oldBody=oldResult.slice(oldResult.indexOf(",\n")+2).trimEnd(),newBody=newResult.slice(newResult.indexOf(",\n")+2).trimEnd();
  check("SAME seven existential binders byte-exact",oldResult.slice(0,oldResult.indexOf(",\n"))===newResult.slice(0,newResult.indexOf(",\n"))&&eq(api.retained_outer_witnesses,["q","v","V","a","b","c","h"]));
  check("All24 parent propositions exact prefix",newBody.startsWith(oldBody+" ∧\n")&&outerConjuncts(oldBody).length===24);
  const facts=outerConjuncts(newBody);
  check("Exactly35 outer conjuncts",facts.length===35&&api.total_outer_result_conjuncts===35&&types.total_outer_result_conjuncts===35);
  check("All24 prior facts same order",eq(facts.slice(0,24),outerConjuncts(oldBody))&&api.retained_parent_fact_count===24&&api.retained_original44dd_fact_count===22);
  const scalar=["columnSum q L 4 = 14","columnSum v V 3 = 4","columnSum v V 4 = 9","carry (columnSum v V) 4 = 0","carry (columnSum v V) 5 = 0","carry (columnSum v V) (V-4) = 1","carry (columnSum v V) (V-5) = 1","carry (columnSum q L) 5 = 1"];
  const compact=x=>x.replace(/\s+/g," ").trim();
  check("Eight appended scalar facts literal",eq(facts.slice(24,32).map(compact),scalar)&&eq(api.fifth_scalar_facts,scalar));
  check("Correlated e kept as one dependent existential",compact(facts[32])==="(∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧ columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e)"&&types.nested_port_fact_count===4);
  check("Two new bounds are final conjuncts",eq(facts.slice(33),["12 ≤ L","17 ≤ k"])&&eq(api.additional_bounds,["12 ≤ L","17 ≤ k"]));
  const oldBindings=["q","v","V","a","b","c","h","hL8","hk9","hqcan","hvcan","hqAdm","hvAdm","hVQ","hQL","hvQ","hqd","hvq","hclock","hqHead","hqLow","hqHigh","ha","hb","hc","hh","hvHead","hvLow","hvHigh","hL9","hk11"];
  const added=["hq4","hv3","hv4","hvLow4","hvLow5","hvHigh4","hvHigh5","hqLow5","hFifthTarget","hL12","hk17"];
  const destruct=source.match(/obtain ⟨q,([\s\S]*?)⟩ :=\n    actual196_two_eleven_three_four_high_cut_incoming_profile/);
  check("Full31 original constructor bindings consumed unchanged",!!destruct&&eq(("q,"+destruct[1]).split(",").map(x=>x.trim()),oldBindings)&&eq(ai.expected_parent_bindings,oldBindings));
  const final=source.match(/  exact ⟨q,([\s\S]*?)⟩\n\n#print axioms/);
  check("Full31 original bindings plus11 returned",!!final&&eq(("q,"+final[1]).split(",").map(x=>x.trim()),[...oldBindings,...added])&&eq(ai.expected_added_bindings,added));
  check("Parent applied once to SAME caller",count(source,"\n    "+parentName+"\n      "+expectedCaller.join(" "))===1);
  check("No replacement predecessor/clock choice",!source.includes("canonical_exists")&&!source.includes("canonical_step_pair_predecessor")&&!source.includes("orbit_add")&&count(source,"obtain ⟨q, v, V, a, b, c, h")===1);

  check("Target admissibility uses SAME canonical d/L",all(source,["Admissible (nextWidth (columnSum q L) L) (columnSum d L)","simpa only [hQL] using\n      (NormalizationBridge.canonical_admissible (orbit 196 k) d L hd)"]));
  check("Generic room follows from existing width",source.includes("have hRoom : 6 ≤ nextWidth (columnSum q L) L := by omega")&&ph.includes("9 ≤ L")&&ph.includes("V+1 = L")&&ph.includes("nextWidth (columnSum q L) L = L"));
  check("Full target join transported without truncation",source.includes("∀ i, i < nextWidth (columnSum q L) L →\n        nextColumns (columnSum q L) L i = columnSum d L i := by\n    intro i hi\n    exact hqd i (by omega)"));
  check("Target physical high-cut uses only hQL",source.includes("carry (columnSum d L) (nextWidth (columnSum q L) L-4) = 1 := by\n    simpa only [hQL] using hHigh"));
  check("Exact generic17 header selected",api.generic_supplier.source===r.generic_fifth.git_blob&&api.generic_supplier.header_literal===r.generic_fifth_header.content&&gh.trimEnd()===r.generic_fifth_header.content.trimEnd());
  const gcaller=gh.slice(0,gh.indexOf(" :\n    q 4"));
  check("Generic supplier has17 explicit arguments",binders(gcaller).length===17);
  const genericArgs=["columnSum v V","columnSum q L","columnSum d L","V","L","hvAdm","hqAdm","hTarget","hvQ","hvq","hRoom","hTargetJoin","h0","h1","h2","h3","hTargetHigh"];
  check("Exact SAME17 call arguments",eq(api.generic_supplier.arguments,genericArgs)&&source.includes(genericName+"\n      (columnSum v V) (columnSum q L) (columnSum d L) V L\n      hvAdm hqAdm hTarget hvQ hvq hRoom hTargetJoin h0 h1 h2 h3 hTargetHigh"));
  check("One generic application, no scalar reproof",count(source,"\n    "+genericName+"\n")===1&&!source.includes("folded_emission")&&!source.includes("folded_carry_transition"));
  check("Generic nine outputs used unchanged",source.includes("obtain ⟨hq4, hv3, hv4, hvLow4, hvLow5,\n    hvHigh4, hvHigh5, hqLow5, hFifthTarget⟩ :="));
  check("Width helper applies to SAME v/V",source.includes("have hV8 : 8 ≤ V := by omega")&&source.includes("paired_fifth_high_cut_width v V hV8 hv3 hv4 hvLow5 hvHigh5"));
  const helperStart=source.indexOf("private theorem paired_fifth_high_cut_width"),helperEnd=source.indexOf("\ntheorem "+name);
  const widthHelper=source.slice(helperStart,helperEnd).trimEnd();
  check("Exact three short widths and lower bound",all(widthHelper,["(hV : 8 ≤ V)","V = 8 ∨ V = 9 ∨ V = 10","rcases hcases with h8 | h9 | h10","11 ≤ V := by"]));
  check("V8 mirror3=4 contradiction",8-1-3===4&&all(widthHelper,["columnSum_symmetric v V 3 (by omega)","V-1-3 = 4","simpa only [hIndex, h3, h4] using hSym","have hImpossible : (4 : Nat) = 9"]));
  check("V9 genuine center parity contradiction",2*4+1===9&&9%2===1&&all(widthHelper,["columnSum v V 4 = 2 * v 4","simpa only [h9] using odd_center_input v 4"]));
  check("V10 SAME cut5 contradiction",10-5===5&&all(widthHelper,["V-5 = 5","have hImpossible : (0 : Nat) = 1","simpa only [hIndex, hLow] using hHigh"]));
  check("Required symmetry and center APIs exact",foundation.includes("theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L)")&&foundation.includes("theorem odd_center_input (d : Nat → Nat) (k : Nat) :\n    columnSum d (2 * k + 1) k = 2 * d k"));
  check("Oldest11 implies SAME target12",11+1===12&&source.includes("have hL12 : 12 ≤ L := by omega")&&oldBody.includes("V+1 = L"));
  const widthBlock=ai.literal_same_target_width_transport;
  check("Old canonical width block copied exactly",typeof widthBlock==="string"&&count(source,widthBlock)===1&&count(parent,widthBlock)===1&&inv.literal_parent_width_transport===widthBlock);
  check("Numeric width upper bound reused",foundation.includes("theorem numeric196_width_bounds (K : Nat)")&&foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&widthBlock.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
  check("Canonical uniqueness uses SAME target/time",widthBlock.includes("(orbit 196 k) e W he).symm.trans")&&widthBlock.includes("(orbit 196 k) d L hd)"));
  check("SAME actual age17 follows",2*12-7===17&&source.includes("have hk17 : 17 ≤ k := by omega"));
  check("No native/unconditional occurrence claim",api.native===null&&api.accepted_key===null&&api.run===null&&api.base===null&&input.native===null);
  check("Four-file/six-stage inverse inventory",inv.file_count===4&&inv.file_stage_count===4&&inv.header_stage_count===2&&inv.total_stages===6&&inv.files.length===4);
  const selectedBodies=new Map(["source","api","types","audit"].map(k=>[r[k].git_blob,r[k].content]));
  for(const file of inv.files){
    let text=file.before;
    check("Full creation endpoints: "+file.path,file.before===""&&gitBlob(file.before)===file.before_git_blob&&gitBlob(file.after)===file.after_git_blob&&selectedBodies.get(file.after_git_blob)===file.after&&file.stages.length===1);
    for(const stage of file.stages)text=apply(text,stage);
    check("Complete forward creation: "+file.path,text===file.after);
    for(const stage of [...file.stages].reverse())text=apply(text,stage,true);
    check("Complete reverse creation: "+file.path,text===file.before);
  }
  let transformed=inv.public_header.before;
  check("Whole public-header correspondence starts at parent",transformed===ph&&inv.public_header.after===h&&inv.public_header.stages.length===2);
  for(const [i,stage] of inv.public_header.stages.entries()){
    check("Header stage before: "+i,transformed===stage.before);
    transformed=apply(transformed,stage);
    check("Header stage after: "+i,transformed===stage.after);
  }
  check("Full header forward exact",transformed===h);
  for(const stage of [...inv.public_header.stages].reverse())transformed=apply(transformed,stage,true);
  check("Full header inverse restores parent",transformed===ph);
  check("Private helper exactly preserved in inverse",inv.new_private_width_helper.trimEnd()===widthHelper&&ai.private_width_helper.trimEnd()===widthHelper);
  const nodes=new Map(api.source_import_closure.map(x=>[x.module,x]));
  check("Exactly7 source-closure nodes",nodes.size===7&&api.source_import_closure.length===7);
  const recordByPin=new Map(Object.values(r).map(x=>[x.git_blob,x.content]));
  for(const node of api.source_import_closure){
    const b=recordByPin.get(node.source),imports=[...b.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
    check("Exact source imports: "+node.module,eq(imports,node.imports)&&imports.every(m=>m==="Std"||nodes.has(m)));
  }
  const seen=new Set(),active=new Set();
  function visit(module){if(active.has(module))throw Error("Import cycle");if(seen.has(module))return;active.add(module);for(const dep of nodes.get(module).imports)if(dep!=="Std")visit(dep);active.delete(module);seen.add(module);}
  visit(module);
  check("Acyclic complete7-node reachable closure",seen.size===7);
  check("Five pending/two established input boundary",api.source_import_closure.filter(x=>x.status.startsWith("PREVIOUSLY_ACCEPTED")).length===2&&api.source_import_closure.filter(x=>!x.status.startsWith("PREVIOUSLY_ACCEPTED")).length===5);
  check("Zero extra native/provider/census/ref actions",Object.values(input.operations).every(x=>x===0));
  const reproduce=new Function(input.records.author_verifier.body+"\nreturn verifyActual21134HighCutFifth;")()(ai);
  check("Exact author81 reproduction",reproduce.check_count===81&&JSON.stringify(reproduce,null,2)+"\n"===input.records.author_checks.body);
  return {
    schema:"p196-actual21134-high-cut-fifth-independent-checks-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,
    source:r.source.git_blob,api:r.api.git_blob,types:r.types.git_blob,audit:r.audit.git_blob,inverse:r.inverse.git_blob,
    caller_arguments:10,unchanged_outer_witnesses:7,retained_parent_facts:24,retained_original44dd_facts:22,
    added_scalar_facts:8,correlated_port_facts:4,total_outer_result_conjuncts:35,
    same_oldest_width_derived:11,same_target_width:12,same_actual_age:17,
    source_preservation:"All four selected files unchanged; all six inverse/header stages exact.",
    width_cases:[{V:8,identity:"V-1-3=4",contradiction:"4=9"},{V:9,identity:"V=2*4+1",contradiction:"9=2*v4"},{V:10,identity:"V-5=5",contradiction:"same carry5 is0 and1"}],
    interface_qualification:"Stored full header ends with one space; literal proof delimiter is ':= by'.",
    generic_supplier_boundary:"Exact full17 interface and one SAME-row application are checked. Root generic87 scalar proof is independently reviewed in the separate CG lane; this review does not duplicate its enumeration or claim native acceptance.",
    author_checks_reproduced:81,native:null,operations:input.operations
  };
}
