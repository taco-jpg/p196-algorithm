"use strict";
const fs=require("fs"),path=require("path");
const H=(function(raw){const utf8=(function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}),sha1=(function(bytes){
 const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;
 let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));
 for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}),sha256=(function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,"0")).join("");});const b=utf8(raw),h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:sha1(all),sha256:sha256(b),bytes:b.length};});
const span=(function exactNamedSpan(raw,module,name,occurrence,H){
  const matches=[...raw.matchAll(new RegExp("^(?:private )?(?:theorem|def|inductive|structure|abbrev) "+name+"\\b","gm"))];
  if(!matches[occurrence])throw Error("missing span "+module+"."+name);
  const start=matches[occurrence].index;let tail=raw.slice(start),end=tail.indexOf("\n\n");if(end<0)end=tail.length;
  let body=tail.slice(0,end).trimEnd();let headerEnd=body.indexOf(":="),kind="assignment";
  const eq=body.indexOf("\n  |");if(eq>=0&&(headerEnd<0||eq<headerEnd)){headerEnd=eq;kind="equation-or-constructor";}
  if(headerEnd<0){headerEnd=body.length;kind="whole-header";}
  return{module,name,occurrence,source:H(raw),start_character:start,end_character:start+body.length,body_pin:H(body),complete_body:body,complete_header:body.slice(0,headerEnd).trimEnd(),header_boundary_kind:kind};
});
function generateStableActual3(I,H,span) {
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=o=>JSON.stringify(o,null,2)+"\n";
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const prior=JSON.parse(I.previous_ports_closure), pg=JSON.parse(I.ports_gate),sg=JSON.parse(I.sources_gate),
   rg=JSON.parse(I.growing_recovery_gate),cg=JSON.parse(I.carry_native_success),cp=JSON.parse(I.carry_native_packet),small=JSON.parse(I.growing85);
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const root="P196.Actual196TwoFourteenOuterOneZeroFiveFamilyGrowing",prefix="Actual196TwoFourteenOuterOneZero";
 const parentMap=new Map(prior.rows.map(r=>[r.module,JSON.parse(JSON.stringify(r))]));
 ck("ports_gate_pass",pg.status==="PASSED"&&pg.audited_public_theorems===4&&pg.same_object_unchanged&&pg.input_objects_unchanged);
 ck("sources_gate_pass",sg.status==="PASSED"&&sg.audited_public_theorems===4&&sg.same_object_unchanged&&sg.input_objects_unchanged);
 ck("ports_exact_source",eq(H(I.ports_source),pg.source));ck("sources_exact_source",eq(H(I.sources_source),sg.source));
 ck("ports_frozen_source",eq(parentMap.get(pg.module).source,pg.source));ck("sources_frozen_pair",eq(parentMap.get(sg.module).source,sg.source)&&eq(parentMap.get(sg.module).object,sg.object));
 ck("ports_actual_imports",eq(parentMap.get(pg.module).imports,imports(I.ports_source)));
 ck("sources_actual_imports",eq(parentMap.get(sg.module).imports,imports(I.sources_source)));
 parentMap.get(pg.module).object=pg.object;
 parentMap.get(pg.module).current_native_qualification={native_gate:H(I.ports_gate),status:pg.status,public_theorems:4,original_null_root_object_retained_in: H(I.previous_ports_closure)};
 ck("root_cache_recovery_pass",rg.status==="PASSED"&&rg.same_object_unchanged&&rg.input_files_unchanged);
 ck("cache_same_original_raw",rg.matches_historical_raw===true&&eq(rg.object,rg.historical_raw_identity));
 ck("cache_zero_math",rg.new_mathematical_results===0&&rg.cache_recovery_only===true);
 ck("growing_source_exact",eq(H(I.growing_source),rg.source));
 parentMap.set(rg.module,{module:rg.module,source:rg.source,object:rg.object,imports:imports(I.growing_source),
   current_native_qualification:{native_gate:H(I.growing_recovery_gate),kind:"SEPARATE_EXACT_SOURCE_CACHE_RECOVERY",raw_matches_original:true,new_mathematical_credit:0,original_gate042_and_opaque_bytes:"MISSING_ORIGINAL_BYTES_REMAIN_MISSING"}});
 ck("carry_native_pass",cg.status==="PASSED"&&cg.same_object_unchanged&&cg.input_files_unchanged);
 ck("carry_source_exact",eq(H(I.carry_source),cg.source));
 ck("carry_packet_pair",eq(cp.source,cg.source)&&eq(cp.object,cg.object));
 parentMap.set(cg.module,{module:cg.module,source:cg.source,object:cg.object,imports:imports(I.carry_source),
   current_native_qualification:{successful_same_object_replay:H(I.carry_native_success),complete_original_packet:H(I.carry_native_packet),original_strict_reused:true}});
 for(const r of small.rows){const q=parentMap.get(r.module);ck("small85_join."+r.module,!!q&&eq(q.source,r.source)&&eq(q.object,r.object)&&eq(q.imports,r.imports));}
 const order=[],done=new Set(),active=new Set();
 function visit(m){if(done.has(m))return;if(active.has(m))throw Error("cycle:"+m);const r=parentMap.get(m);if(!r)throw Error("missing:"+m);active.add(m);for(const q of r.imports)if(q.startsWith("P196."))visit(q);active.delete(m);done.add(m);order.push(m);}
 for(const m of imports(I.current_source))visit(m);
 const rows=order.map(m=>parentMap.get(m)),edges=[],std=[];
 for(const r of rows) {
   for(const k of ["source","object"])ck("full_pin."+r.module+"."+k,/^[0-9a-f]{40}$/.test(r[k].blob)&&/^[0-9a-f]{64}$/.test(r[k].sha256)&&r[k].bytes>0);
   for(const q of r.imports){if(q.startsWith("P196."))edges.push([r.module,q]);else std.push([r.module,q]);}
 }
 ck("144_exact_parents",rows.length===144);ck("all_old_rows_reachable",prior.rows.every(r=>done.has(r.module)));
 ck("217_parent_project_edges",edges.length===217);ck("3_standard_edges",std.length===3);
 const names=["one_five_six_family_growing_ports","actual_five_family_previous","actual_two_family_previous"];
 const declarations=names.map(name=>span(I.current_source,root,name,0,H));
 const original=names.map(name=>span(I.previous_growing_source,root,name,0,H));
 for(let i=0;i<3;i++)ck("unchanged_public_header."+names[i],declarations[i].complete_header===original[i].complete_header);
 for(let i=1;i<3;i++)ck("unchanged_actual_proof."+names[i],declarations[i].complete_body===original[i].complete_body);
 ck("current3_prints",eq([...I.current_source.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),names));
 ck("carry_adapter_body",declarations[0].complete_body.endsWith("  exact five_family_growing_carry_frame q K p e a b c hpbit hebit hpe ha2 hb2 hc2\n    hone hzero ha hK ho hp hs"));
 const graph={schema:"p196.construction.cp161.stable-actual3.minimal-import-graph.v1",root,source:H(I.current_source),direct_imports:imports(I.current_source),
   status:"EXACT_LOGICAL_IMPORT_CLOSURE_NEW_TARGET_UNEXECUTED",definition_of_minimal:"Transitive closure of the unchanged target's literal imports. No accepted source import set was redesigned.",
   rows,topological_order:order,parent_project_edges:edges,target_project_edges:imports(I.current_source).map(m=>[root,m]),standard_edges:std,
   counts:{parents:144,parent_source_bytes:rows.reduce((n,r)=>n+r.source.bytes,0),parent_object_bytes:rows.reduce((n,r)=>n+r.object.bytes,0),parent_project_edges:217,target_project_edges:4,total_project_edges:221,standard_edges:3},
   original_frozen_closure:H(I.previous_ports_closure),historical_labels_retained:true,
   source_or_object_materialization:"Not performed by this preparation. Root must verify the full144 exact raw pairs in one library before the genuinely new target.",
   new_target_object:null,accepted_parent_rebuilds_by_this_preparation:0,accepted_parent_replays_by_this_preparation:0,raw_codecs_by_this_preparation:0};
 const previousApi=JSON.parse(I.carry_api),docs=JSON.parse(JSON.stringify(previousApi.full_defining_documents)),selected=JSON.parse(JSON.stringify(previousApi.selected_defining_spans));
 const added=[
   [rg.module,I.growing_source,["one_five_six_family_growing_source","one_five_six_family_forward_growing_source"]],
   [cg.module,I.carry_source,["five_family_growing_lower_carries","five_family_growing_carry_frame"]],
   [sg.module,I.sources_source,[]],
   [pg.module,I.ports_source,["five_family_nongrowing_source","two_family_nongrowing_source","five_family_nongrowing_ports","two_family_nongrowing_ports"]],
   ["P196.Actual196TwoFourteenOuterOneZeroFiveFamilyModes",I.modes_source,["five_family_growing_impossible","two_family_growing_impossible"]],
   ["P196.Actual196FourteenSourceEighteenZeroReturnStructure",I.zero_return_structure,["short_forward_nongrowing","actual_nongrowing_four_relation"]],
   ["P196.Actual196FourteenSourceNineReturnSlice01",I.slice01,["image_four"]]
 ];
 for(const [module,raw,ns] of added){
   const row=parentMap.get(module);ck("defining_source."+module,!!row&&eq(row.source,H(raw)));
   docs[module]={role:"COMPLETE_CURRENT_DEFINING_OR_IMPORT_SOURCE",source:H(raw),complete_source:raw,selected:ns};
   for(const name of ns)selected.push({...span(raw,module,name,0,H),qualified_name:(module.includes("ZeroReturnStructure")?"Actual196FourteenSourceEighteenZeroReturn":module.includes("NineReturnSlice01")?"Actual196FourteenSourceNineReturnSlice":prefix)+"."+name});
 }
 const foundational=docs["P196.Foundations.LychrelDigitSums"];
 for(const name of ["canonical_admissible","nextWidth","Canonical","orbit","columnSum"]){
   const existing=selected.some(s=>s.module==="P196.Foundations.LychrelDigitSums"&&s.name===name);
   if(!existing)selected.push(span(foundational.complete_source,"P196.Foundations.LychrelDigitSums",name,0,H));
 }
 for(const s of selected){const d=docs[s.module];ck("exact_full_span."+s.module+"."+s.name+"."+s.occurrence,d.complete_source.slice(s.start_character,s.end_character)===s.complete_body&&eq(H(s.complete_body),s.body_pin));}
 const api={schema:"p196.construction.cp161.stable-actual3.direct-api.v1",source:H(I.current_source),complete_source:I.current_source,declarations,
   retained_original_public_headers:original.map(s=>({name:s.name,header:s.complete_header,source:s.source})),
   complete_defining_documents:docs,selected_defining_spans:selected,defining_document_count:Object.keys(docs).length,selected_span_count:selected.length,
   qualification:"Complete selected defining documents plus exact required144 source/object import graph. Previously reviewed inherited mathematics is reused without reproof or a claimed new complete transitive API audit.",
   history:{prior_exact_source:H(I.previous_growing_source),three_public_headers_unchanged:true,two_actual_proof_bodies_unchanged:true,carry_body:"Single direct reuse of the separately native-closed CarryFrame2 theorem; public contract remains exact."}};
 const target={schema:"p196.construction.cp161.stable-actual3.new-target.v1",module:root,source:H(I.current_source),complete_source:I.current_source,imports:imports(I.current_source),
   endpoints:names.map(n=>prefix+"."+n),expected_endpoint_count:3,source_status:"GENUINELY_NEW_NATIVE_TARGET_NOT_YET_EXECUTED",
   parent_graph_pin:H(J(graph)),parent_count:144,current_parent_native_bindings:{ports:H(I.ports_gate),sources:H(I.sources_gate),growing_source_recovery:H(I.growing_recovery_gate),carry_frame:H(I.carry_native_success)},
   native_limits:{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1},
   policy:{same_object_strict_replay_imported_axioms:true,one_complete_LEAN_PATH_root:true,parent_builds:0,parent_replays:0,parent_encodings:0},
   actual_scope:"Same supplied canonical row, same genuine t-1 predecessor, full nextColumns pointwise map, exact width equality and original lower/reverse carry ports. This module adds no global actual196 exclusion.",
   inherited_creation_text:"The original comments and all prior failed/source-only stages remain unchanged; actual current native status must be attached separately."};
 const audit={schema:"p196.construction.cp161.stable-actual3.preparation-audit.v1",status:checks.every(c=>c.pass)?"PASS_METADATA_ONLY":"FAIL",checks,total:checks.length,failed:checks.filter(c=>!c.pass),parent_count:144,new_endpoints:3,full_source_directions_checked:0,native_invocations:0,parent_proof_replays:0,raw_object_codecs:0,Root_native_launch:"SEPARATE"};
 return {"target.lean":I.current_source,"minimal-graph.json":J(graph),"direct-api.json":J(api),"new-target.json":J(target),"preparation-audit.json":J(audit)};
}
const expectedInput={"blob":"62741f5105b3c69bb904082194087945b63b7dcf","sha256":"d0f56994482637f77c79094a8b4a251b822de568148d2760ab4606ced8c509c1","bytes":1023240};
const expectedOutputs={"target.lean":{"blob":"5fedf7022a0d8b21b2595dcd94a3d7082549b755","sha256":"6f042d4b9c63d4c87d449ad9e4bfd2d434edafdb637716407f741adc93d3e4c7","bytes":5226},"minimal-graph.json":{"blob":"7b91c0b5009c6906f1267d9706f986ae6437b68d","sha256":"bde6ee404c94942c000af6028f0db185bca83331651bcab77def126ccab50b0c","bytes":132928},"direct-api.json":{"blob":"8a0e7a0a01d445748d91eaa31d2c6661d64227b9","sha256":"ef8aa08ef60747ce103b18abafa1d8a87521a0977208949aaa6b577c11f635b0","bytes":445398},"new-target.json":{"blob":"ea4710b5a584978dfac5b42e3897299f13637a9e","sha256":"651b4431ff4f93b18844f3a02f7abdb991830b7ae42013b51a3d53b17a0ccea3","bytes":8012},"preparation-audit.json":{"blob":"9663ea90e4f768c440e835c79e21feb3b3be3e42","sha256":"471fdce6e43b0bee678215c1ef4984e445655ede8e3d487a97c20d5125ad5777","bytes":48229}};
function assert(v,m){if(!v)throw Error(m);}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function main(){
 const inputPath=path.resolve(process.argv[2]),out=path.resolve(process.argv[3]);
 const text=fs.readFileSync(inputPath,"utf8");assert(eq(H(text),expectedInput),"whole-input");
 const doc=JSON.parse(text),checks=[];
 for(const [role,raw] of Object.entries(doc.raw_inputs)){assert(eq(H(raw),doc.pins[role]),"input:"+role);checks.push({kind:"full-input",role,pin:doc.pins[role],pass:true});}
 const outputs=generateStableActual3(doc.raw_inputs,H,span);fs.mkdirSync(out,{recursive:true});
 for(const [name,pin] of Object.entries(expectedOutputs)){assert(eq(H(outputs[name]),pin),"output:"+name);const p=path.join(out,name);if(fs.existsSync(p))assert(fs.readFileSync(p,"utf8")===outputs[name],"existing:"+name);else fs.writeFileSync(p,outputs[name],{flag:"wx"});checks.push({kind:"whole-output",name,pin,pass:true});}
 const report={schema:"p196.construction.cp161.stable-actual3.standalone-reproduction.v1",status:"PASS",input:expectedInput,checks,total:checks.length,failed:[],native_invocations:0,parent_proof_replays:0,raw_object_codecs:0};
 const raw=JSON.stringify(report,null,2)+"\n",p=path.join(out,"reproduction.json");if(fs.existsSync(p))assert(fs.readFileSync(p,"utf8")===raw,"existing-repro");else fs.writeFileSync(p,raw,{flag:"wx"});
 process.stdout.write(JSON.stringify({status:"PASS",inputs:Object.keys(doc.raw_inputs).length,outputs:Object.keys(outputs).length,checks:checks.length,receipt:H(raw)})+"\n");
}
if(require.main===module)main();
module.exports={generateStableActual3,H,span};
