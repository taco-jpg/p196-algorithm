
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}



/* DATA-only author verification. No Lean, models, native processes or providers. */
function verifyPacket(files) {
  const checks=[];
  function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function J(p){if(typeof files[p]!=="string")throw Error("Missing file: "+p);return JSON.parse(files[p]);}
  function id(p){return fingerprint(files[p]);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function once(s,a,b){if(s.split(a).length!==2)throw Error("Nonunique inverse span");return s.replace(a,b);}
  function header(s,name){const start=s.indexOf("theorem "+name);if(start<0)throw Error("Missing public theorem");const end=s.indexOf(" := by",start);if(end<0)throw Error("Missing proof boundary");return s.slice(start,end);}
  function outerBinders(s){const out=[];let depth=0,start=-1;for(let i=0;i<s.length;i++){if(s[i]==="("){if(depth===0)start=i;depth++;}else if(s[i]===")"){depth--;if(depth===0)out.push(s.slice(start+1,i));}}return out;}
  function rows(def){const out=[];const groups=def.split(/\n  \(w = /);for(let i=0;i<groups.length;i++){const g=i?"(w = "+groups[i]:groups[i];const m=g.match(/\(w = (\d+) ∧ q = (\d+) ∧/);if(!m)continue;for(const z of g.matchAll(/\(z = (\d+) ∧ s = (\d+)\)/g))out.push([+m[1],+m[2],+z[1],+z[2]]);}return out;}
  ck("sha256_empty",fingerprint("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  ck("sha256_abc",fingerprint("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  const srcPath="draft/OuterElevenTenEightSixteenEightyThreeSupport.lean.txt",auditPath="draft/FullTypeAudit.lean.txt",s=files[srcPath],a=files[auditPath];
  const types=J("PUBLIC_TYPES.json"),delta=J("TYPE_DELTA.json"),support=J("SUPPORT_DELTA.json"),composition=J("SOURCE_COMPOSITION.json"),api=J("API_BINDINGS.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),bindings=J("INPUT_BINDINGS.json"),manifest=J("authority/ACCEPTED_INPUTS43.json");
  ck("source_exact_size",id(srcPath).bytes===41744);
  ck("source_exact_hash",id(srcPath).sha256==="eb52df4d723111645ec973af39cc21b6fb97e0f912ec201161f4da5d6c65ecb6");
  ck("audit_exact_size",id(auditPath).bytes===19501);
  ck("audit_exact_hash",id(auditPath).sha256==="344047e61040d4ec94164ef4231a2a35145f968c27daf05f8d27a6fe99fe7404");
  ck("one_direct_import",same([...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport"]));
  ck("source_options_prior_exact",same(s.match(/^set_option .+$/gm),files["reference/eight84/Source.lean.txt"].match(/^set_option .+$/gm)));
  ck("no_forbidden_proof_escape",!/(?:\b(?:sorry|admit|axiom|native_decide|unsafe|partial|run_tac|implemented_by)\b)/.test(s));
  ck("public_theorem_count",([...s.matchAll(/^theorem /gm)]).length===1);
  ck("private_theorem_count",([...s.matchAll(/^private theorem /gm)]).length===41);
  ck("definition_count",([...s.matchAll(/^def /gm)]).length===1);
  ck("no_new_instance",!/^instance /m.test(s));
  const currentHeader=header(s,delta.new_endpoint),oldHeader=header(files["reference/eight84/Source.lean.txt"],delta.old_endpoint);
  ck("full_source_header_exact",currentHeader===types.full_source_header);
  let inverse=currentHeader;for(const d of [...delta.source_insertions].reverse())inverse=once(inverse,d.after,d.before);inverse=once(inverse,delta.new_endpoint,delta.old_endpoint);
  ck("all_old_conclusions_exact_inverse",inverse===oldHeader);
  let ai=a;for(const d of [...delta.audit_insertions].reverse())ai=once(ai,d.after,d.before);ai=ai.split(delta.new_endpoint).join(delta.old_endpoint).split(delta.new_module).join(delta.old_module);
  ck("full_literal_audit_exact_inverse",ai===files["reference/eight84/FullTypeAudit.lean.txt"]);
  const marker="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →";
  const telescope=currentHeader.slice(("theorem "+delta.new_endpoint).length,currentHeader.indexOf(marker));
  const oldTelescope=oldHeader.slice(("theorem "+delta.old_endpoint).length,oldHeader.indexOf(marker));
  ck("public_telescope_unchanged",telescope===oldTelescope);
  const binders=outerBinders(telescope);
  ck("original17_binders",binders.length===17,binders.map(x=>x.split(":")[0].trim()));
  ck("original14_premises",binders.filter(x=>/^h[A-Za-z0-9_]*\s*:/.test(x.trim())).length===14);
  ck("five_conditions_as_conclusion_implications",currentHeader.includes(marker+"\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →"));
  ck("full_audit_text_serialization",types.full_audit_text===a);
  ck("literal_audit_no_named_support",!(/\bSixteen[A-Za-z]+Support\b/.test(a)));
  ck("source_type_field",types.full_source_type===currentHeader.slice(("theorem "+delta.new_endpoint).length));
  ck("literal_type_occurs_exactly",a.includes(types.full_literal_audit_type));
  const r84=rows(support.old_definition),r83=rows(support.new_definition),key=x=>x.join(",");
  ck("prior84_literal_rows",r84.length===84);
  ck("current83_literal_rows",r83.length===83);
  ck("unique83_literal_rows",new Set(r83.map(key)).size===83);
  ck("only_removed_literal_row",same(r84.filter(x=>!r83.some(y=>key(x)===key(y))),[[17,16,18,9]]));
  ck("no_added_literal_row",r83.every(x=>r84.some(y=>key(x)===key(y))));
  ck("stored83_rows_exact",same(r83,types.support_rows)&&same(r83,support.new_rows));
  ck("stored84_rows_exact",same(r84,support.old_rows));
  ck("support_definition_whole_inverse",support.old_definition.replace(support.definition_rename.before,support.definition_rename.after).replace(support.one_group_inverse.before,support.one_group_inverse.after)===support.new_definition);
  const d83=api.predicate_definitions.find(x=>x.name==="SixteenEleventhEightyThreeSupport");
  let expanded=d83.exact_body;for(const [v,text]of [["w","(columnSum d L 10)"],["q","(Q (columnSum d L) L 9)"],["z","(columnSum d L 11)"],["s","(Q (columnSum d L) L 10)"]])expanded=expanded.replace(new RegExp("\\b"+v+"\\b","g"),text);
  ck("full83_literal_expansion_exact",a.includes(expanded));
  ck("all_copied19_declarations",composition.copied_private_declarations.length===19);
  for(const c of composition.copied_private_declarations){
    ck("copied_source:"+c.name,files[c.source_path].includes(c.exact_text));
    ck("copied_target:"+c.name,s.includes(c.exact_text));
    ck("copied_digest:"+c.name,fingerprint(c.exact_text).sha256===c.sha256&&fingerprint(c.exact_text).bytes===c.bytes);
  }
  for(const h of api.headers){
    const b=files[h.current_packet_source.path],at=b?.indexOf(h.exact_header);
    ck("api_source_digest:"+h.name,typeof b==="string"&&fingerprint(b).sha256===h.current_packet_source.sha256);
    ck("api_exact_header:"+h.name,at>=0);
    ck("api_byte_offset:"+h.name,at>=0&&utf8(b.slice(0,at)).length===h.start_utf8_byte);
    ck("api_header_digest:"+h.name,fingerprint(h.exact_header).sha256===h.header_pin.sha256);
  }
  for(const d of api.predicate_definitions){const b=files[d.current_packet_source.path];ck("predicate_header:"+d.name,b.includes(d.exact_header));ck("predicate_body:"+d.name,b.includes(d.exact_body));}
  ck("accepted_manifest_bytes",id("authority/ACCEPTED_INPUTS43.json").bytes===220905);
  ck("accepted_manifest_hash",id("authority/ACCEPTED_INPUTS43.json").sha256==="ae17b59b597f33fd3b6c8612dad93eceafd4cd0746c62a0aa5f39b0f8df00df1");
  ck("accepted43_count",manifest.imports.length===43);
  ck("input_authority_records_exact",same(bindings.inputs,manifest.imports));
  const priorBindings=J("reference/eight84/INPUT_BINDINGS.json");
  for(const field of ["inputs","providers","authority","accepted_roots"])ck("original_authority_field:"+field,same(bindings[field],priorBindings[field]));
  const ids=new Set(closure.nodes.map(x=>x.module));
  ck("closure48nodes",closure.nodes.length===48&&ids.size===48);
  ck("closure84project5std",closure.project_edges.length===84&&closure.standard_edges.length===5);
  ck("accepted43_pending4_target1",closure.accepted_inputs===43&&closure.pending_inputs===4&&closure.new_modules===1&&closure.pending_modules.length===4);
  const pe=[],se=[];
  for(const n of closure.nodes){
    const rec=closure.source_hash_checks.find(x=>x.module===n.module),body=files[rec.packet_path],f=fingerprint(body);
    ck("node_source_size:"+n.module,f.bytes===n.source.bytes);
    ck("node_source_hash:"+n.module,f.sha256===n.source.sha256);
    ck("node_source_git:"+n.module,f.git_blob_sha1===rec.git_blob_sha1);
    const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
    ck("node_actual_imports:"+n.module,same(imports,n.imports));
    for(const to of imports)(ids.has(to)?pe:se).push({from:n.module,to});
  }
  const ek=e=>e.from+"->"+e.to;
  ck("complete_project_edges",same(pe.map(ek).sort(),closure.project_edges.map(ek).sort()));
  ck("complete_std_edges",same(se.map(ek).sort(),closure.standard_edges.map(ek).sort()));
  for(const e of pe)ck("topological:"+ek(e),closure.topological_order.indexOf(e.to)<closure.topological_order.indexOf(e.from));
  for(const m of closure.pending_modules){const n=closure.nodes.find(x=>x.module===m);ck("pending_no_admission:"+m,n.native_acceptance===null);}
  const oldC=J("reference/eight84/EXACT_SOURCE_CLOSURE.json");
  for(let i=0;i<43;i++)ck("original_accepted_node:"+i,same(closure.nodes[i],oldC.nodes[i]));
  const p84=J("reference/eight84/INDEPENDENT_SOURCE_REVIEW.json");
  ck("prior84_genuine_status",p84.status==="PASS_UNCOMPILED");
  ck("prior84_source_bound",p84.source.sha256===id("reference/eight84/Source.lean.txt").sha256);
  ck("prior84_audit_bound",p84.audit.sha256===id("reference/eight84/FullTypeAudit.lean.txt").sha256);
  const rp=J("reference/current_pending_repair2/INDEPENDENT_SOURCE_REVIEW.json");
  ck("current_repair_genuine_status",rp.status==="PASS_UNCOMPILED");
  ck("current_repair_source_bound",rp.source.sha256===id("reference/current_pending_repair2/Source.lean.txt").sha256);
  ck("current_repair_audit_unchanged",files["reference/current_pending_repair2/FullTypeAudit.lean.txt"]===files["reference/pending16/FullTypeAudit.lean.txt"]);
  ck("current_repair_compatibility",rp.consumer_compatibility.full_public_type_exact&&rp.consumer_compatibility.full_literal_type_exact);
  ck("single_history_saved",s.includes("have hHistorySaved := hHistory")&&s.includes("hSeventeenBound,hEighteenExcluded,hCuts,hHistorySaved"));
  ck("single_prior_endpoint_call",s.split("OuterElevenTenEightSixteenEightyFourSupport."+delta.old_endpoint).length===2);
  ck("same_witness_incoming_call",s.includes("(columnSum a V) (columnSum p W) (columnSum d L) V W L\n      hV hWV hLW hAad hPad hUad hAg hPg hAP hPU hA9"));
  ck("same_future_hcan_hpal",s.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  ck("same_reflected_cut_contradiction",s.includes("hCutZero.symm.trans hCutOne"));
  ck("new_symbolic_bound",s.includes("have hSeventeenBound : columnSum d L 10 = 17 → columnSum d L 11 ≤ 17"));
  const wi=J("INDEX_AND_WITNESS_BINDINGS.json");
  for(const [row,is]of Object.entries(wi.incoming_active_indices)){const min=row==="A"?15:row==="P"?16:17;for(const i of is)ck("active_index_range:"+row+":"+i,i<min);}
  for(const [row,is]of Object.entries(wi.reflected_indices)){const min=row==="A"?15:row==="P"?16:["B","C"].includes(row)?18:17;for(const x of is){const j=Number(x.split("-")[1]);ck("reflected_index_range:"+row+":"+x,j<=min);}}
  ck("metadata_pending_dependencies",J("PENDING_ADMISSION.json").dependencies.every(x=>x.native_acceptance===null&&x.object===null));
  ck("no_author_native",Object.values(J("FINAL_STATUS.json").execution).every(x=>x===0));
  const failures=checks.filter(x=>!x.pass);
  return {schema:1,status:failures.length?"FAIL_AUTHOR_DATA_CHECKS":"PASS_AUTHOR_DATA_ONLY_SOURCE_UNCOMPILED",checker_kind:"Pure data/source-text verification; no Lean, AST, finite model, native process or provider execution",check_count:checks.length,failed:failures.length,checks,execution:{Lean:0,models:0,native:0,controller:0,provider:0,refs:0}};
}
