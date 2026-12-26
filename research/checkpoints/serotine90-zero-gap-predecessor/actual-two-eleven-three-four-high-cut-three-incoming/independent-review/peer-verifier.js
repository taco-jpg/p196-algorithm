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


function reviewActualThirdIncoming(input) {
 const checks=[],ck=(name,pass,evidence=null)=>{checks.push({name,pass:!!pass,...(evidence===null?{}:{evidence})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,t)=>s.split(t).length-1;
 const A=JSON.parse(input.author_input_text),R=A.records,E=A.expected;
 ck("complete exact23-record author input",gitBlob(input.author_input_text)==="cd53d5caf83db08afab42c116fdbb8320e74b99d"&&Object.keys(R).length===23);
 for(const [name,r] of Object.entries(R)){
   ck("complete identity: "+name,gitBlob(r.content)===r.git_blob&&utf8(r.content).length===r.bytes&&sha256Text(r.content)===r.sha256,{git_blob:r.git_blob,bytes:r.bytes});
 }
 const source=R.source.content,parent=R.actualFifth.content,combined=R.combined.content,api=JSON.parse(R.api.content),types=JSON.parse(R.types.content),inv=JSON.parse(R.inverse.content);
 const declaration=(s,name)=>{const re=new RegExp("^(?:private )?theorem "+name+"\\b","m");const m=re.exec(s);if(!m)throw Error("missing declaration "+name);let end=s.length;const tail=s.slice(m.index+1),next=/^(?:private )?(?:theorem|def|structure|inductive|namespace|end|#print)\b/m.exec(tail);if(next)end=m.index+1+next.index;return s.slice(m.index,end).trimEnd()+"\n";};
 const newName="actual196_two_eleven_three_four_high_cut_three_incoming_profile",oldName="actual196_two_eleven_three_four_high_cut_fifth_profile";
 const decl=declaration(source,newName),parentDecl=declaration(parent,oldName);
 const header=decl.slice(0,decl.indexOf(":= by")),parentHeader=parentDecl.slice(0,parentDecl.indexOf(":= by")),proof=decl.slice(decl.indexOf(":= by"));
 const splitTop=(s,token)=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;if(depth===0&&s.startsWith(token,i)){out.push(s.slice(start,i).trim());start=i+token.length;i+=token.length-1;}}out.push(s.slice(start).trim());return out;};
 const caller=(h)=>{let d=0;for(let i=0;i<h.length;i++){if(h[i]==="(")d++;if(h[i]===")")d--;if(h[i]===":"&&d===0)return h.slice(0,i);}throw Error("caller colon");};
 const oldCaller=caller(parentHeader).replace(oldName,newName);
 ck("selected exact source/API/type/audit",R.source.git_blob==="3ec3c6bfdb83fbbf0fa7365d9e5eb399ed69a92a"&&R.api.git_blob==="f75eef37330bd44637d74adfd8d8c8f0b5cf8b52"&&R.types.git_blob==="92b6f2363f4bdbdd6a63fe4944bce3286cf66202"&&R.audit.git_blob==="70b58e75358597e38eec8bf86598d281d265d244");
 ck("full ten-argument caller is byte-exact after endpoint rename",caller(header)===oldCaller&&eq(api.explicit_arguments,["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"])&&api.explicit_argument_count===10&&types.argument_count===10);
 ck("no caller age or additional incoming-edge premise",!/\bhk\b|\b17\s*≤\s*k|\bhu\b/.test(caller(header))&&caller(header).includes("(hL : 4 ≤ L)")&&caller(header).includes("(hHigh : carry (columnSum d L) (L-4) = 1)"));
 ck("full source/API/type public header is literal",header===api.full_header&&header===types.full_public_header&&header===E.header&&count(source,header+":= by")===1);
 ck("trailing-space proof boundary is explicit and checked",header.endsWith(" ")&&!header.endsWith("  ")&&api.header_trailing_space===true&&api.proof_delimiter===":= by"&&count(source,header+" := by")===0);
 const renamedParent=parentHeader.replace(oldName,newName).trimEnd();
 ck("all prior result text is retained with only appended earlier existential",header===renamedParent+" ∧\n      "+api.appended_type+" "&&api.parent_full_header===parentHeader);
 const outerMarker="∃ (q v : Nat → Nat) (V a b c h : Nat),";
 const parentResult=parentHeader.slice(parentHeader.indexOf(outerMarker)+outerMarker.length),newResult=header.slice(header.indexOf(outerMarker)+outerMarker.length);
 const oldFacts=splitTop(parentResult,"∧"),newFacts=splitTop(newResult,"∧");
 ck("the same35 parent facts are a literal prefix of36 outer facts",oldFacts.length===35&&newFacts.length===36&&eq(oldFacts,newFacts.slice(0,35))&&newFacts[35]===api.appended_type);
 ck("seven prior witnesses and the original three row times remain",eq(api.retained_outer_witnesses,["q","v","V","a","b","c","h"])&&header.includes("Canonical (orbit 196 (k-1)) q L")&&header.includes("Canonical (orbit 196 (k-2)) v V")&&caller(header).includes("Canonical (orbit 196 k) d L"));
 const inputBinding=proof.match(/obtain ⟨([\s\S]*?)⟩ :=\s*actual196_two_eleven_three_four_high_cut_fifth_profile/)[1].split(",").map(x=>x.trim());
 const returnBindings=[...proof.matchAll(/exact ⟨([\s\S]*?)⟩/g)].at(-1)[1].split(",").map(x=>x.trim());
 ck("all42 retained bindings are returned in their original order",inputBinding.length===42&&eq(inputBinding,api.retained_binding_order)&&eq(returnBindings,[...inputBinding,"hEarlier"]));
 ck("unchanged parent is applied once to the same exact10 inputs",count(proof,"\n    "+oldName+"\n")===1&&proof.includes(oldName+"\n      k d L hd hL h0 h1 h2 h3 hHigh"));
 const helper=declaration(source,"canonical_step_pair_predecessor");
 ck("canonical transport helper is a literal private local copy",helper===declaration(R.canonicalDonor.content,"canonical_step_pair_predecessor")&&helper===declaration(R.actualBase.content,"canonical_step_pair_predecessor")&&helper.trimEnd()+"\n"===api.canonical_predecessor_helper.full_literal);
 ck("the copied donor is accepted actual257 source210ae and adds no donor import",R.canonicalDonor.git_blob==="210ae1c68db4f26908094d3a831105f7bab9fb85"&&!/^import .*ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion$/m.test(source)&&api.canonical_predecessor_helper.private_imported_call===false);
 ck("real predecessor positivity comes from the exact orbit, not a new premise",proof.includes("(DecimalDigits.orbit_positive 196 (by decide) (k-3)) hvStep")&&R.foundation.content.includes("theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) :\n    0 < Lychrel196.orbit n k"));
 ck("internal time arithmetic uses retained hk17 and the exact orbit-add law",inputBinding.includes("hk17")&&oldFacts.includes("17 ≤ k")&&proof.includes("have hi : k-3+1 = k-2 := by omega")&&proof.includes("(LychrelCertificates.orbit_add 196 (k-3) 1).symm")&&R.foundation.content.includes("orbit n (a + b) = orbit (orbit n a) b"));
 ck("one-step conversion is definitional and keeps same v/V",R.foundation.content.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)")&&proof.includes("have hs3 : step (orbit 196 (k-3)) = orbit 196 (k-2) := ht3")&&proof.includes("have hvStep : Canonical (step (orbit 196 (k-3))) v V := by\n    rw [hs3]\n    exact hvcan"));
 ck("the actual new u/U is constructed at k-3 using v's retained canonical representation",proof.includes("canonical_step_pair_predecessor (orbit 196 (k-3)) v V")&&proof.includes("obtain ⟨u, U, huCan, huAdm, hUV, hvu⟩"));
 ck("canonical helper retains admissibility and exact output width",helper.includes("NormalizationBridge.canonical_admissible n a V ha")&&helper.includes("nextWidth (columnSum a V) V = L")&&helper.includes("FoldedDecimal.representation_next")&&helper.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
 ck("canonical helper transports the complete finite paired row",helper.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he")&&helper.includes("exact (hsame i hi).trans (hrep i hi)")&&helper.includes("∀ i, i < L → columnSum d L i ="));
 ck("full new join is reversed only in equality orientation",proof.includes("have huv : ∀ i, i < V →\n      nextColumns (columnSum u U) U i = columnSum v V i := by\n    intro i hi\n    exact (hvu i hi).symm"));
 for(const [i,target] of [[0,"10"],[1,"4+9*a"],[2,"7+9*b"]]){
   ck("prefix projection keeps same hvHead index"+i,proof.includes("have hv"+i+" : columnSum v V "+i+" = "+target+" := by\n    exact congrArg (fun xs : List Nat => xs.getD "+i+" 0) hvHead"));
 }
 const exactCall="ten_four_seven_earlier_incoming_profiles\n      (columnSum u U) (columnSum v V) U V a b\n      huAdm hUV huv ha hb hv0 hv1 hv2 hv3 hv4";
 ck("combined supplier consumes exactly the same sixteen arguments",proof.includes(exactCall)&&count(proof,"ten_four_seven_earlier_incoming_profiles")===1&&api.combined_supplier.explicit_argument_count===16&&api.combined_supplier.source===R.combined.git_blob);
 ck("existing fourth/fifth v-column facts are used directly",inputBinding.includes("hv3")&&inputBinding.includes("hv4")&&oldFacts.includes("columnSum v V 3 = 4")&&oldFacts.includes("columnSum v V 4 = 9"));
 ck("new predecessor result preserves all seven inner conclusions",api.appended_inner_fact_count===7&&proof.includes("exact ⟨u, U, huCan, huAdm, hUV, huv, hCombined⟩")&&api.appended_type.includes("nextWidth (columnSum u U) U = V")&&api.appended_type.includes("5 ≤ U ∧ 5 ≤ V"));
 ck("both clock branches keep exact width and original a/b correlation",api.appended_type.includes("carry (columnSum u U) U = 0 ∧ U = V")&&api.appended_type.includes("NongrowingTenFourSevenProfile (columnSum u U) U a b")&&api.appended_type.includes("carry (columnSum u U) U = 1 ∧ U+1 = V")&&api.appended_type.includes("GrowingTenFourSevenFiveCellProfile (columnSum u U) U a b"));
 ck("no scalar solver or clock split is repeated in this wrapper",!proof.includes("folded_")&&!proof.includes("hNG")&&!proof.includes("hG :")&&count(proof,"omega")===1&&source.match(/^(?:private )?theorem\b/gm).length===2);
 for(const support of api.public_support_definitions){
   const r=Object.values(R).find(x=>x.git_blob===support.source);
   ck("full support definition remains literal: "+support.name,!!r&&count(r.content,support.full_definition)===1&&support.full_definition.length>50);
 }
 ck("nongrowing six correlated clauses and growing free terminal bit remain",count(api.public_support_definitions.find(x=>x.name.endsWith(".NongrowingTenFourSevenProfile")).full_definition,") ∨\n")===5&&api.public_support_definitions.find(x=>x.name.endsWith(".GrowingTenFourSevenFiveCellProfile")).full_definition.includes("[1, 1, r, s, e, z]"));
 const example=header.replace("theorem "+newName,"example");
 ck("one full imported example exactly matches the public10 type",count(R.audit.content,example+":= by")===1&&R.audit.content.match(/^example\b/gm).length===1);
 ck("audit applies the exact qualified endpoint to all ten supplied inputs",R.audit.content.includes("exact "+api.endpoint+"\n    k d L hd hL h0 h1 h2 h3 hHigh")&&R.audit.content.includes("#print axioms "+api.endpoint));
 ck("one exact source axiom print and no new axioms/admissions",source.match(/^#print axioms /gm).length===1&&source.includes("#print axioms "+newName)&&!/^\s*(?:axiom|unsafe|opaque|sorry|admit)\b/m.test(source));
 let totalStages=0;const inverseDetails=[];
 for(const f of inv.files){
   let x=f.before,ok=gitBlob(x)===f.before_git_blob;
   for(const st of f.stages){ok=ok&&x.slice(st.position,st.position+st.remove.length)===st.remove;x=x.slice(0,st.position)+st.insert+x.slice(st.position+st.remove.length);totalStages++;}
   ok=ok&&x===f.after&&gitBlob(x)===f.after_git_blob;
   for(const st of [...f.stages].reverse()){ok=ok&&x.slice(st.position,st.position+st.insert.length)===st.insert;x=x.slice(0,st.position)+st.remove+x.slice(st.position+st.insert.length);}
   ok=ok&&x===f.before&&Object.values(R).some(r=>r.git_blob===f.after_git_blob&&r.content===f.after);
   ck("complete whole-file inverse: "+f.path,ok);inverseDetails.push({path:f.path,git_blob:f.after_git_blob,stages:f.stages.length,pass:ok});
 }
 let h=inv.public_header.before,hok=h===parentHeader;
 for(const st of inv.public_header.stages){hok=hok&&h.slice(st.position,st.position+st.remove.length)===st.remove;h=h.slice(0,st.position)+st.insert+h.slice(st.position+st.remove.length);totalStages++;}
 hok=hok&&h===header&&h===inv.public_header.after;
 for(const st of [...inv.public_header.stages].reverse())h=h.slice(0,st.position)+st.remove+h.slice(st.position+st.insert.length);
 ck("two exact public-header stages preserve the complete parent declaration",hok&&h===parentHeader&&inv.header_stage_count===2);
 ck("four creations plus two header stages close the entire inverse",inv.files.length===4&&inv.file_stage_count===4&&totalStages===6&&inv.total_stage_count===6&&inv.total_position_count===6);
 const graph=api.source_import_closure,byModule=new Map(graph.map(x=>[x.module,x])),byPin=new Map(Object.values(R).map(r=>[r.git_blob,r]));
 for(const row of graph){
   const r=byPin.get(row.source);const imports=r?[...r.content.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]):[];
   ck("literal source import closure: "+row.module,!!r&&eq(imports,row.imports)&&row.imports.every(m=>m==="Std"||byModule.has(m)));
 }
 const visiting=new Set(),seen=new Set(),order=[];
 const visit=m=>{if(m==="Std")return;if(visiting.has(m))throw Error("dependency cycle");if(seen.has(m))return;const row=byModule.get(m);if(!row)throw Error("missing module");visiting.add(m);row.imports.forEach(visit);visiting.delete(m);seen.add(m);order.push(m);};
 visit(api.module);
 ck("complete12-node closure is acyclic, reachable and excludes copied donor import",graph.length===12&&seen.size===12&&!graph.some(r=>r.source===R.canonicalDonor.git_blob));
 ck("source uses exactly the two supplied public imports",eq([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),[JSON.parse(R.actualFifthAPI.content).module,JSON.parse(R.combinedAPI.content).module]));
 ck("parent104 and combined35 peers bind the selected unchanged suppliers",JSON.parse(R.parentPeer.content).source==="3753a046b6b026b2977f8872e71f89e8c2dc357c"&&JSON.parse(R.combinedPeer.content).source==="5517c6799bca8037f4b5fa1befd76761198a623a");
 ck("earlier G/NG71 peer binds both exact supplier sources",eq(JSON.parse(R.earlierPeer.content).sources,[R.growing.git_blob,R.nongrowing.git_blob])&&JSON.parse(R.earlierPeer.content).check_count===71);
 ck("native/runtime fields remain unbound and scope remains source-only",api.native===null&&api.run===null&&api.accepted_key===null&&api.operations.native===0&&api.operations.provider_acquisitions===0&&api.operations.frozen_native5_changes===0);
 const avOK=gitBlob(input.author_verifier_text)==="947553f6eb5efe02da8306837a5b70ac434bceb2"&&gitBlob(input.author_checks_text)==="fe43f8f6cd40ecc966ecc768796c46c7207cb0f7";
 ck("exact author verifier/check identities",avOK);if(!avOK)throw Error("unpinned author verifier");
 const authored=new Function(input.author_verifier_text+"\nreturn verifyActual21134ThreeIncoming;")()(A);
 ck("author108 reproduced byte-exactly",JSON.stringify(authored,null,2)+"\n"===input.author_checks_text&&authored.check_count===108);

 const finalPins={index:"bab142102747d25bedeb3b67fe0299abab0f4b00",contract:"929c879e4f5aefa1be9697370469c6fb9d24be42",notes:"505a73f997eb948f2cf768a0ce23fbb4196db355",review:"4f1e2b49323473ddac648277936ca9b574ed45fe"};
 for(const [n,pin] of Object.entries(finalPins))ck("final author identity: "+n,gitBlob(input["final_author_"+n+"_text"])===pin);
 const finalIndex=JSON.parse(input.final_author_index_text),contract=JSON.parse(input.final_author_contract_text),authorReview=JSON.parse(input.final_author_review_text);
 const bodyByPin=new Map(Object.values(R).map(r=>[r.git_blob,r.content]));
 bodyByPin.set(gitBlob(input.author_verifier_text),input.author_verifier_text);
 bodyByPin.set(gitBlob(input.author_checks_text),input.author_checks_text);
 bodyByPin.set(gitBlob(input.author_input_text),input.author_input_text);
 for(const n of Object.keys(finalPins))bodyByPin.set(finalPins[n],input["final_author_"+n+"_text"]);
 ck("all eleven final author artifact records bind complete exact bodies",finalIndex.files.length===11&&finalIndex.files.every(f=>{const b=bodyByPin.get(f.git_blob);return typeof b==="string"&&utf8(b).length===f.bytes&&sha256Text(b)===f.sha256&&f.exact_readback===true;}));
 ck("final contract binds complete full10 caller and unchanged selected source",contract.full_public_header===header&&contract.explicit_argument_count===10&&contract.source.git_blob===R.source.git_blob&&contract.api.git_blob===R.api.git_blob&&contract.full_imported_audit.git_blob===R.audit.git_blob);
 ck("final contract preserves same42 bindings and complete appended7-field result",eq(contract.same_existing_result.binding_order,inputBinding)&&contract.same_existing_result.facts===35&&contract.caller_preservation.new_premises===0&&contract.same_existing_result.tuple_replacement===false&&contract.appended_result.type===api.appended_type&&contract.appended_result.inner_fact_count===7);
 ck("final contract preserves exact12-node closure and full inverse",eq(contract.recursive_source_closure,graph)&&contract.source_closure_count===12&&contract.inverse.git_blob===R.inverse.git_blob&&contract.complete_creations===4&&contract.public_header_stages===2&&contract.total_stages===6);
 ck("final author108 record is source-only and matches exact reproduced checks",authorReview.source.git_blob===R.source.git_blob&&authorReview.author_check_count===108&&authorReview.reproduction_exact===true&&authorReview.native===null);
 ck("contract and author index retain native/base/run/accepted-key NULL",["native","base","source_commit","run","job","accepted_key"].every(k=>finalIndex[k]===null&&contract[k]===null));
 ck("final author index preserves no-circular-wait independent review boundary",finalIndex.independent_review===null&&contract.independent_review===null&&finalIndex.operations.frozen_native5_changes===0);
 return {schema:"p196-actual-third-incoming-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),
 source:R.source.git_blob,api:R.api.git_blob,full_type:R.types.git_blob,audit:R.audit.git_blob,
 full_arguments:10,parent_witnesses:7,parent_facts:35,retained_bindings:42,appended_witnesses:2,appended_inner_facts:7,outer_conjuncts:36,
 inverse:inverseDetails,complete_stages:totalStages,topological_order:order,
 proof_boundary:{header_has_one_trailing_space:true,delimiter:":= by",standard_trimmed_alternative:"header.trimEnd() + ' := by'"},
 operations:{lean:0,native:0,provider_acquisitions:0,artifact_acquisitions:0,ref_changes:0,new_scalar_queries:0,parent_or_supplier_source_changes:0},
 qualification:"Independent source/type/SAME-witness/clock-time/canonical-edge/inverse review; suppliers are reused as pinned source-reviewed dependencies. Native compilation and axiom acceptance remain pending."};
}
