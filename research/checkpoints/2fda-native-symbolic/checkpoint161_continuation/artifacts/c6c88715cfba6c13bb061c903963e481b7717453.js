import fs from "node:fs";
import path from "node:path";

const hash = (function(raw){const utf8=(function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}),sha1=(function(bytes){
 const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;
 let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));
 for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}),sha256=(function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,"0")).join("");});const b=utf8(raw),h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:sha1(all),sha256:sha256(b),bytes:b.length};});
const span = (function exactNamedSpan(raw,module,name,occurrence,H){
  const matches=[...raw.matchAll(new RegExp("^(?:private )?(?:theorem|def|inductive|structure|abbrev) "+name+"\\b","gm"))];
  if(!matches[occurrence])throw Error("missing span "+module+"."+name);
  const start=matches[occurrence].index;let tail=raw.slice(start),end=tail.indexOf("\n\n");if(end<0)end=tail.length;
  let body=tail.slice(0,end).trimEnd();let headerEnd=body.indexOf(":="),kind="assignment";
  const eq=body.indexOf("\n  |");if(eq>=0&&(headerEnd<0||eq<headerEnd)){headerEnd=eq;kind="equation-or-constructor";}
  if(headerEnd<0){headerEnd=body.length;kind="whole-header";}
  return{module,name,occurrence,source:H(raw),start_character:start,end_character:start+body.length,body_pin:H(body),complete_body:body,complete_header:body.slice(0,headerEnd).trimEnd(),header_boundary_kind:kind};
});
const namespaceAt = (function namespaceAt(raw,offset){
 const stack=[];const prefix=raw.slice(0,offset);
 for(const m of prefix.matchAll(/^(namespace|section|noncomputable section|mutual|end)(?:[ \t]+([A-Za-z0-9_.]+))?[ \t]*$/gm)){
   const kind=m[1],name=m[2]??null;
   if(kind==="end"){if(!stack.length)throw Error("empty namespace stack");const x=stack.pop();if(name&&x.name&&name!==x.name)throw Error("end "+name+" vs "+x.name);}
   else stack.push({kind,name});
 }
 return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
});
const generate = (function buildCarrySourcePacket(I,H,span,namespaceAt){
 const S=JSON.parse(I.spec),D=JSON.parse(I.defining_documents),R=JSON.parse(I.parent85),selection=JSON.parse(I.recovery_selection);
 const checks=[];const ck=(n,v,d=null)=>{checks.push({name:n,pass:!!v,detail:d});if(!v)throw Error(n);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),decls=[];
 ck("exact current candidate source",eq(H(I.current_source),S.source));
 ck("exact sole accepted import",I.current_source.startsWith("import "+R.root+"\n")&&[...I.current_source.matchAll(/^import (\S+)$/gm)].length===1);
 ck("two public declarations",[...I.current_source.matchAll(/^theorem (\S+)/gm)].length===2);
 ck("two exact axiom prints",eq([...I.current_source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),S.public_names));
 ck("original compiler guards",["autoImplicit false","Elab.async false","maxRecDepth 20000","maxHeartbeats 4000000"].every(x=>I.current_source.includes("set_option "+x)));
 ck("no proof escape",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\b/m.test(I.current_source));
 for(const n of S.public_names){const d=span(I.current_source,S.module,n,0,H);decls.push(d);ck("whole current declaration "+n,I.current_source.slice(d.start_character,d.end_character)===d.complete_body);}
 const original=span(I.original_growing_source,S.original_module,"one_five_six_family_growing_ports",0,H);
 const wrapper=span(I.pending_wrapper,S.original_module,"one_five_six_family_growing_ports",0,H);
 ck("exact original public port header",original.complete_header===wrapper.complete_header);
 ck("exact public port wrapper call",wrapper.complete_body===original.complete_header+" := by\n  exact five_family_growing_carry_frame q K p e a b c hpbit hebit hpe ha2 hb2 hc2\n    hone hzero ha hK ho hp hs");
 for(const n of ["actual_five_family_previous","actual_two_family_previous"]){
   const a=span(I.original_growing_source,S.original_module,n,0,H),b=span(I.pending_wrapper,S.original_module,n,0,H);
   ck("unchanged actual predecessor body "+n,a.complete_body===b.complete_body);
 }
 const oldBody=original.complete_body.slice(original.complete_body.indexOf(" := by\n")+7);
 const region=(a,b)=>oldBody.slice(oldBody.indexOf(a),b?oldBody.indexOf(b):undefined);
 const pair=oldBody.slice(0,oldBody.indexOf("  have h0")),vals=region("  have h0","  have he1"),emission=region("  have he1","  have hl1"),lower=region("  have hl1","  have hb1"),reverse=region("  have hb1",null);
 const dl=decls[0].complete_body,df=decls[1].complete_body;
 ck("lower exact original prefix extraction",dl.includes(pair+vals+lower));
 ck("lower exact retained four conclusions",dl.endsWith("  exact ⟨hl1,hl2,hl3,hl4⟩"));
 ck("reverse exact original source/emission regions",df.includes(pair+vals+emission));
 ck("reverse exact original carry proof",df.endsWith(reverse));
 const by=Object.fromEntries(R.rows.map(r=>[r.module,r])),sby=Object.fromEntries(selection.rows.map(r=>[r.module,r]));
 ck("85 complete accepted parents",R.rows.length===85&&R.topological_order.length===85&&Object.keys(by).length===85);
 for(const r of R.rows){const s=sby[r.module];ck("exact hosted pair "+r.module,!!s&&eq(r.source,s.source)&&eq(r.object,s.object)&&eq(r.imports,s.imports));}
 const rank=Object.fromEntries(R.topological_order.map((n,i)=>[n,i])),edges=[],standard=[];
 for(const r of R.rows)for(const n of r.imports){if(n.startsWith("P196.")){ck("accepted DAG "+r.module+" -> "+n,n in rank&&rank[n]<rank[r.module]);edges.push([r.module,n]);}else standard.push([r.module,n]);}
 const selected=[];
 for(const [module,doc]of Object.entries(D)){
   ck("whole defining document "+module,eq(H(doc.complete_source),doc.source));
   if(doc.role==="semantic_import")ck("semantic defining document pair "+module,!!by[module]&&eq(by[module].source,doc.source));
   for(const q of doc.selected){
     const s=span(doc.complete_source,module,q.name,q.occurrence??0,H);selected.push({...s,qualified_name:q.qualified_name});
     ck("exact defining namespace "+q.qualified_name,namespaceAt(doc.complete_source,s.start_character)+"."+q.name===q.qualified_name);
     ck("exact defining declaration "+q.qualified_name,doc.complete_source.slice(s.start_character,s.end_character)===s.complete_body);
   }
 }
 const port=selected.find(x=>x.qualified_name==="Actual196TwoFourteenOuterOneZero.NineSixteenContinuationPorts");
 ck("original carry predicate preserves nine clauses",(port.complete_body.match(/∧/g)||[]).length===8);
 ck("helper exports terminal same-row carry",decls[1].complete_header.includes("SevenColumn.carry (q 3) n = c"));
 ck("new helper does not import locally-only arithmetic object",!I.current_source.includes("import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyGrowingSource"));
 const closure={schema:"p196.construction.five-family.carry-frame.complete-source-closure.v1",module:S.module,status:"SOURCE_ONLY_PENDING_NATIVE_AND_PEER",parents:R.rows,topological_order:[...R.topological_order,S.module],rows:[...R.rows,{module:S.module,source:S.source,object:null,imports:[R.root],status:"PENDING"}],project_edges:[...edges,[S.module,R.root]],standard_edges:standard,counts:{nodes:86,accepted_parent_objects:85,pending_sources:1,project_edges:edges.length+1,standard_edges:standard.length,raw_parent_object_bytes:selection.counts.raw_object_bytes},public_recovery_selection:H(I.recovery_selection),no_parent_proof_rebuilds:true};
 const api={schema:"p196.construction.five-family.carry-frame.complete-source-api.v1",owner:"/root/construction",module:S.module,source:S.source,complete_source:I.current_source,declarations:decls,full_defining_documents:D,selected_defining_spans:selected,public_names:S.public_names,status:"SOURCE_ONLY_PENDING_NATIVE_AND_PEER",scope:S.scope,mathematical_dispositions:S.mathematical_dispositions,source_bytes:S.source.bytes,hosted_root_owner:"/root"};
 const delta={schema:"p196.construction.five-family.carry-frame.complete-reversible-source-extraction.v1",owner:"/root/construction",original_source:{pin:H(I.original_growing_source),complete_text:I.original_growing_source},new_helper:{module:S.module,pin:S.source,complete_text:I.current_source},pending_stable_wrapper:{module:S.original_module,pin:H(I.pending_wrapper),complete_text:I.pending_wrapper},public_header_preservation:["one_five_six_family_growing_ports","actual_five_family_previous","actual_two_family_previous"],unchanged_actual_bodies:["actual_five_family_previous","actual_two_family_previous"],exact_lower_proof_region:lower,exact_reverse_proof_region:reverse,record_definition:port,source_change_class:"DEPENDENCY_ORDERED_ARITHMETIC_EXTRACTION",mathematical_claim_change:false,prior_signal9_cause:"UNCLASSIFIED",native_gate_for_new_helper:"NOT_STARTED",author_metadata_history:H(I.metadata_history)};
 const audit={schema:"p196.construction.five-family.carry-frame.source-author-audit.v1",checks,total:checks.length,failed:0,native_invocations:0,object_codecs:0,counts:{current_public_declarations:2,full_defining_documents:Object.keys(D).length,selected_defining_spans:selected.length,accepted_parent_objects:85}};
 return{api:JSON.stringify(api,null,2)+"\n",closure:JSON.stringify(closure,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n",audit:JSON.stringify(audit,null,2)+"\n"};
});
const expectedInputs = {
  "spec": {
    "blob": "650dca285e077f46a6100390c3f53179373ca1d5",
    "sha256": "1b2a8a431d759e7f665e2d5babe24c7577239456fd1a296f2e6ecae6bfccaa05",
    "bytes": 1272
  },
  "current_source": {
    "blob": "38df7ff188c5e5e6f17dcf0514cff4d394b941f7",
    "sha256": "982e426fa043b1b43314237ed39d32ac6e0122ae5a91edf64880f992975f20b3",
    "bytes": 6304
  },
  "original_growing_source": {
    "blob": "37036f03c2ac365e2ec05da46e513a9c9e0464fb",
    "sha256": "b1f94f0d655573ac6169676b5daead6e38b360f6048c76a44e086645d77fdfb3",
    "bytes": 8201
  },
  "pending_wrapper": {
    "blob": "5fedf7022a0d8b21b2595dcd94a3d7082549b755",
    "sha256": "6f042d4b9c63d4c87d449ad9e4bfd2d434edafdb637716407f741adc93d3e4c7",
    "bytes": 5226
  },
  "defining_documents": {
    "blob": "9efd9702e3fe25d5de545f0596512a87f75c30bd",
    "sha256": "4d73a4af916af330b15628e0d1697f9c6dae822cd46020086a239b946ce946d7",
    "bytes": 299289
  },
  "parent85": {
    "blob": "d34abc95b5cc719abe6f3bd3d0cd4bb4ede8de59",
    "sha256": "b9021f7b9074493f0778b931cfc68fd9ca9caa4640b9df7d2fc6765e10e73eb4",
    "bytes": 59797
  },
  "recovery_selection": {
    "blob": "13e63a0d40d1b0d91aad1ddaa8d2700f3b61d220",
    "sha256": "5bd5fdfaaa5737c84b6545b1651381bdf4fa9fdd15bb37a134682fbe0691a01b",
    "bytes": 617777
  },
  "metadata_history": {
    "blob": "77640bc6889be99bfbc91261b3a8ec0e85b0d08d",
    "sha256": "7c296878a8f03a65afb716f9c8bc264627a548af6d62c3635dc06d6414432f63",
    "bytes": 558283
  }
};
const expectedOutputs = {
  "api": {
    "blob": "7db10fd8d1d4df4ecbc78059bf7a26c658fbf8cd",
    "sha256": "6a2f2a3af8f0ad4973df83d6dc9cb2f482cc63a49485ebfdcf1620cb107eaa88",
    "bytes": 328136
  },
  "closure": {
    "blob": "072fd077138f91dc2fe2638c55ae15fe31b60e84",
    "sha256": "42e85dad2b45ed8b9997017b58d275f1daca2b763d37727a61a8ab188ece5187",
    "bytes": 133729
  },
  "delta": {
    "blob": "58cfd922bde439c74d43b1131fcddb7d58464c77",
    "sha256": "6daf9a20eb209ed42c8a1cd3b60fbbe96f82cdf5b5ebdc24bcf52dee8ab20111",
    "bytes": 25612
  },
  "audit": {
    "blob": "0091dfc4129b2067ca74785d2995d0f187dc8cc7",
    "sha256": "f0fb6d497f4ffdc729aec31f7f61e76006d6cfc0050e1a1f174021c69181a0e1",
    "bytes": 43618
  }
};

function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
const [inputPath, outputPath, ...extra] = process.argv.slice(2);
if (!inputPath || !outputPath || extra.length) throw new Error("usage: node reproduce_carry_frame.mjs complete_inputs.json FRESH_OUTPUT_DIRECTORY");
const envelope = JSON.parse(fs.readFileSync(inputPath, "utf8"));
if (envelope.schema !== "p196.construction.five-family.carry-frame.complete-inputs.v1") throw new Error("input schema");
const inputs = envelope.inputs;
if (!same(Object.keys(inputs), Object.keys(expectedInputs))) throw new Error("input roles");
for (const [name,pin] of Object.entries(expectedInputs)) {
  if (typeof inputs[name] !== "string" || !same(hash(inputs[name]),pin)) throw new Error("input identity: "+name);
}
const outputs = generate(inputs, hash, span, namespaceAt);
if (!same(Object.keys(outputs), Object.keys(expectedOutputs))) throw new Error("output roles");
for (const [name,pin] of Object.entries(expectedOutputs)) {
  if (!same(hash(outputs[name]),pin)) throw new Error("output identity: "+name);
}
fs.mkdirSync(outputPath, {mode:0o700});
for (const [name,raw] of Object.entries(outputs)) {
  fs.writeFileSync(path.join(outputPath,name+".json"),raw,{encoding:"utf8",mode:0o444,flag:"wx"});
}
process.stdout.write(JSON.stringify({status:"PASS_METADATA_REPRODUCTION",inputs:expectedInputs,outputs:expectedOutputs,native_invocations:0,object_codecs:0},null,2)+"\n");
