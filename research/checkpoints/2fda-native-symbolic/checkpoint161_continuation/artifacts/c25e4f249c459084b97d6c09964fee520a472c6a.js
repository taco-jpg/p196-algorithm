"use strict";
const fs = require("fs");
const path = require("path");
const H = (function(raw){const utf8=(function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}),sha1=(function(bytes){
 const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;
 let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));
 for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}),sha256=(function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,"0")).join("");});const b=utf8(raw),h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:sha1(all),sha256:sha256(b),bytes:b.length};});
function generateHostedCorrection(I,H) {
  const J=o=>JSON.stringify(o,null,2)+"\n", eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=p=>({blob:p.blob??p.git_blob_sha1_computed??p.git_blob_sha1,sha256:p.sha256,bytes:p.bytes});
  const valid=p=>p&&/^[0-9a-f]{40}$/.test(norm(p).blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isSafeInteger(p.bytes)&&p.bytes>0;
  const controls={},pairs=[],deltaChecks=[];
  const dc=(name,pass)=>deltaChecks.push({name,pass:!!pass});
  const spec=JSON.parse(I.edit_spec);
  for(const f of spec.files) {
    const stem=f.name.slice(0,-3), before={raw:I["before_"+stem],pin:H(I["before_"+stem])};
    dc(stem+".before_pin",eq(before.pin,f.before));
    let raw=before.raw;
    for(let k=0;k<f.ordered_edits.length;k++) {
      const e=f.ordered_edits[k];dc(stem+".forward."+k+".unique",raw.split(e.before).length===2);
      if(raw.split(e.before).length!==2)throw Error(stem+" forward "+k);
      raw=raw.replace(e.before,e.after);
    }
    controls[f.name]=raw;dc(stem+".after_pin",eq(H(raw),f.after));
    let back=raw;
    for(let k=f.ordered_edits.length-1;k>=0;k--) {
      const e=f.ordered_edits[k];dc(stem+".reverse."+k+".unique",back.split(e.after).length===2);
      if(back.split(e.after).length!==2)throw Error(stem+" reverse "+k);
      back=back.replace(e.after,e.before);
    }
    dc(stem+".reverse.full",back===before.raw);
    pairs.push({name:f.name,before,after:{raw,pin:H(raw)},ordered_edits:f.ordered_edits});
  }
  controls["bootstrap.py"]=I.before_bootstrap;
  dc("bootstrap_full_identity",eq(H(I.before_bootstrap),spec.bootstrap));
  const delta={schema:"p196.construction.cp161.hosted-controls.complete-source-delta.v2",
    status:"SOURCE_ONLY_CORRECTIONS_PENDING_ROOT_REVIEW",author:"/root/construction",original_author:"/root",
    initial_findings:H(I.initial_findings),single_library_authority:JSON.parse(I.single_library_authority),
    pairs,unchanged_bootstrap:{raw:I.before_bootstrap,pin:H(I.before_bootstrap)},
    checks:deltaChecks,total:deltaChecks.length,failed:deltaChecks.filter(x=>!x.pass),
    native_or_controller_executions:0,raw_object_codecs:0,ref_mutations:0};
  const B=JSON.parse(I.base85),S=JSON.parse(I.cap132),F=JSON.parse(I.cap_format);
  const T=[],tc=(name,pass)=>T.push({name,pass:!!pass}),seen=new Set(),base=new Map(B.rows.map(r=>[r.module,r]));
  const kinds={},fetch=new Map(),routes=[],edgeRows=[];
  let sourceBytes=0,objectBytes=0,project=0,std=0,baseCount=0,physicalOriginal=0,packetOriginal=0;
  function add(p,role) {
    tc("physical_full_pin."+role,valid(p));p=norm(p);
    tc("physical_bound."+role,p.bytes<=2097152);
    if(fetch.has(p.blob)){tc("physical_alias_pin."+role,eq(fetch.get(p.blob).pin,p));fetch.get(p.blob).roles.push(role);}
    else fetch.set(p.blob,{pin:p,roles:[role]});
  }
  tc("base_pin_in_cap",eq(H(I.base85),S.original_public_map));
  tc("base85_count",B.rows.length===85);tc("current132_count",S.rows.length===132);
  tc("current_literal_order",eq(S.rows.map(r=>r.module),S.literal_topological_order));
  tc("base_order_retained",eq(S.rows.filter(r=>base.has(r.module)).map(r=>r.module),B.rows.map(r=>r.module)));
  tc("two_new_kinds_contract",F.new_gzip.kind==="existing_gzip_base64_literal_parts"&&F.new_native_packet.kind==="existing_native_zlib_json_packet");
  for(const r of S.rows) {
    tc("unique_module."+r.module,/^P196(?:\.[A-Za-z0-9_]+)+$/.test(r.module)&&!seen.has(r.module));
    for(const dependency of r.imports) {
      if(dependency.startsWith("P196.")){project++;tc("topological_edge."+r.module+"."+dependency,seen.has(dependency));}
      else{std++;tc("standard_edge."+r.module+"."+dependency,dependency==="Std");}
      edgeRows.push({module:r.module,dependency});
    }
    if(base.has(r.module)){baseCount++;tc("full_base_row_preserved."+r.module,eq(r,base.get(r.module)));}
    sourceBytes+=r.source.bytes;objectBytes+=r.object.bytes;
    for(const member of ["source","object"]) {
      const E=r[member],L=r.locators[member],role=r.module+"."+member;
      tc("raw_full_pin."+role,valid(E));kinds[L.kind]=(kinds[L.kind]||0)+1;
      const route={module:r.module,member,raw:E,kind:L.kind,authority:"EXACT_SELECTION_DESCRIPTOR"};
      if(L.kind==="public_git_utf8_source_blob") {
        tc("literal_source_only."+role,member==="source");tc("literal_source_identity."+role,eq(norm(L.pin),norm(E)));add(L.pin,role);
        route.physical=[norm(L.pin)];
      } else if(L.kind==="existing_archive_descriptor") {
        tc("archive_member_preserved."+role,base.has(r.module)&&eq(L,base.get(r.module).locators[member]));
        const d=JSON.parse(L.complete_descriptor_text);
        tc("archive_descriptor_pin."+role,eq(H(L.complete_descriptor_text),norm(L.descriptor_pin)));
        tc("archive_codec."+role,d.compressed_transport.algorithm==="zlib");
        for(const p of d.compressed_transport.parts)add(p,role);
        route.physical=d.compressed_transport.parts.map(norm);
      } else if(L.kind==="existing_exporter04_record_segments") {
        tc("exporter_member_preserved."+role,base.has(r.module)&&eq(L,base.get(r.module).locators[member]));
        for(const s of L.complete_record_locator.segments)add(s.part,role);
        route.physical=L.complete_record_locator.segments.map(s=>norm(s.part));
        route.logical_record=norm(L.complete_record_locator.record_text);
      } else if(L.kind==="existing_original_encoded_record") {
        const b=L.complete_binding;
        tc("original_raw_binding."+role,eq(norm(b.raw),norm(E)));
        tc("original_codec."+role,L.codec==="zlib+base64"&&b.encoding==="zlib+base64");
        tc("original_destination."+role,b.destination.endsWith(r.module.replaceAll(".","/")+(member==="source"?".lean":".olean")));
        if(typeof L.packet==="object"&&L.packet!==null) {
          packetOriginal++;add(L.packet,role);route.physical=[norm(L.packet)];
          tc("nested_record_identity."+role,valid(b.record_text??b.compact_record));
          if(b.original_character_slice) {
            const s=b.original_character_slice;
            tc("nested_slice_bounds."+role,Number.isInteger(s.start)&&s.start>=0&&s.end_exclusive>s.start&&s.end_exclusive<=L.packet.bytes);
          }
          route.record_resolution="EXACT_NESTED_RECORD_FROM_FULL_PACKET";
          route.logical_record=norm(b.record_text??b.compact_record);
        } else {
          physicalOriginal++;tc("supplement_string_route."+role,typeof L.packet==="string"&&["core18","core20"].includes(L.packet));
          add(b.compact_record,role);route.physical=[norm(b.compact_record)];
          tc("physical_record_encoded_identity."+role,valid(b.encoded_data_identity)&&b.encoded_characters===b.encoded_data_identity.bytes);
          route.record_resolution="EXPLICIT_PHYSICAL_COMPACT_RECORD_ONLY";
        }
      } else if(L.kind==="existing_gzip_base64_literal_parts") {
        tc("gzip_object_only."+role,member==="object");tc("gzip_codec."+role,L.codec==="gzip+base64");
        tc("gzip_whole_pin."+role,valid(L.opaque));tc("gzip_nonempty."+role,Array.isArray(L.literal_parts)&&L.literal_parts.length>0);
        let offset=0;
        for(const p of L.literal_parts) {
          tc("gzip_contiguous."+role+"."+offset,p.start===offset&&p.end_exclusive-p.start===p.pin.bytes);
          offset=p.end_exclusive;add(p.pin,role);
        }
        tc("gzip_whole_length."+role,offset===L.opaque.bytes);
        tc("gzip_optional_compressed_pin."+role,L.compressed_identity===null||valid(L.compressed_identity));
        route.physical=L.literal_parts.map(p=>norm(p.pin));route.logical_opaque=norm(L.opaque);
        route.compressed_identity=L.compressed_identity;route.decode_policy="HASH_PARTS_AND_FULL_LITERAL_THEN_BOUNDED_SINGLE_GZIP_STREAM";
      } else if(L.kind==="existing_native_zlib_json_packet") {
        tc("native_object_only."+role,member==="object");
        tc("native_codec_fields."+role,L.codec==="zlib+base64"&&L.payload_field==="payload"&&L.compressed_identity_field==="compressed"&&L.encoded_identity_field==="encoded");
        const q=L.required_packet_fields;
        tc("native_required_keys."+role,eq(Object.keys(q).sort(),["module","source","raw","compression","encoding"].sort()));
        tc("native_module."+role,q.module===r.module);
        tc("native_source."+role,eq(norm(q.source),norm(r.source)));
        tc("native_raw."+role,eq(norm(q.raw),norm(E)));
        tc("native_compression_encoding."+role,q.compression==="zlib"&&q.encoding==="base64");
        tc("native_compressed_pin."+role,L.compressed_identity===null||valid(L.compressed_identity));tc("native_encoded_pin."+role,L.encoded_identity===null||valid(L.encoded_identity));
        add(L.packet,role);route.physical=[norm(L.packet)];
        route.encoded_identity=L.encoded_identity===null?null:norm(L.encoded_identity);route.compressed_identity=L.compressed_identity===null?null:norm(L.compressed_identity);
        route.inner_pin_authority="Complete immutable packet fields; optional external mirrors are additionally checked when nonnull.";
        route.decode_policy="HASH_FULL_PACKET_FIELDS_ASCII_PAYLOAD_COMPRESSED_BYTES_THEN_BOUNDED_ZLIB";
      } else {tc("supported_locator."+role,false);}
      routes.push(route);
    }
    seen.add(r.module);
  }
  const expectedKinds={existing_archive_descriptor:158,public_git_utf8_source_blob:43,existing_exporter04_record_segments:4,existing_original_encoded_record:20,existing_gzip_base64_literal_parts:24,existing_native_zlib_json_packet:15};
  for(const [k,n] of Object.entries(expectedKinds))tc("locator_count."+k,kinds[k]===n);
  tc("base85_whole_rows",baseCount===85);
  tc("project200",project===200);tc("std3",std===3);
  tc("source_bytes",sourceBytes===1659979&&sourceBytes===S.counts.raw_source_bytes);
  tc("object_bytes",objectBytes===117184808&&objectBytes===S.counts.raw_object_bytes);
  tc("original_physical8",physicalOriginal===8);tc("original_fullpacket12",packetOriginal===12);
  tc("format_gzip24",F.new_gzip.rows===kinds.existing_gzip_base64_literal_parts);
  tc("format_native15",F.new_native_packet.rows===kinds.existing_native_zlib_json_packet);
  tc("format_physical8",F.original_record_supplements.rows===physicalOriginal);
  const transport={schema:"p196.construction.cp161.current132-transport-audit.v1",author:"/root/construction",
    status:T.every(x=>x.pass)?"PASS_METADATA_ONLY":"FAIL",selection:H(I.cap132),base85:H(I.base85),format_contract:H(I.cap_format),
    reused_complete_original85_review:H(I.initial_transport_audit),reused_original_checks_not_reexecuted_or_recounted:1360,
    checks:T,total:T.length,failed:T.filter(x=>!x.pass),
    counts:{parents:S.rows.length,members:routes.length,base85_rows:baseCount,project_edges:project,standard_edges:std,
      source_bytes:sourceBytes,object_bytes:objectBytes,locator_kinds:kinds,physical_original_records:physicalOriginal,
      nested_original_records:packetOriginal,unique_public_texts:fetch.size,public_text_bytes:[...fetch.values()].reduce((n,x)=>n+x.pin.bytes,0),
      all_fresh_zlib_materializations:197,all_fresh_gzip_materializations:24,all_fresh_compressed_materializations:221,literal_sources:43},
    complete_member_routes:routes,complete_import_edges:edgeRows,complete_public_text_catalog:[...fetch.values()],
    source_or_object_payload_fetches_during_this_additive_audit:0,raw_object_decodes:0,object_encodings:0,controller_or_native_execution:0,
    qualification:"All catalog identities and decoding contracts are checked as metadata. No fresh payload validation or materialization is claimed. The original85 full descriptor review is reused separately."};
  const ast=JSON.parse(I.ast_report),A=[],ac=(name,pass)=>A.push({name,pass:!!pass}),documents=[];
  const lines=s=>s.match(/[^\n]*\n|[^\n]+$/g)||[];
  for(const file of ast.files) {
    const before=file.path.endsWith(".before.py"),name=file.path.replace(".before.py",".py");
    const raw=before?I["before_"+name.slice(0,-3)]:controls[name];
    ac("ast_exact_file."+file.path,typeof raw==="string"&&eq(H(raw),file.pin));
    ac("ast_parse."+file.path,file.parse==="PASS");
    const ls=lines(raw),functions=file.functions.map(f=>{
      const body=ls.slice(f.start_line-1,f.end_line).join("");
      ac("ast_full_function."+file.path+"."+f.name,eq(H(body),f.complete_body_pin));
      return {...f,complete_body:body};
    });
    documents.push({name:file.path,source:file.pin,complete_source:raw,functions});
  }
  for(const stem of ["common","restore","gate"]) {
    const old=documents.find(d=>d.name===stem+".before.py"),cur=documents.find(d=>d.name===stem+".py");
    for(const f of old.functions) {
      const g=cur.functions.find(x=>x.name===f.name);ac("original_header."+stem+"."+f.name,!!g&&g.header===f.header&&eq(g.args,f.args));
    }
  }
  const oldGate=documents.find(d=>d.name==="gate.before.py"),newGate=documents.find(d=>d.name==="gate.py");
  const body=(d,n)=>d.functions.find(f=>f.name===n).complete_body;
  ac("once_encoder_complete_body_unchanged",body(oldGate,"encode_new_object")===body(newGate,"encode_new_object"));
  ac("bootstrap_complete_unchanged",eq(H(controls["bootstrap.py"]),spec.bootstrap));
  const g=controls["gate.py"],c=controls["common.py"],r=controls["restore.py"];
  ac("H1_thread_env",g.includes('env["LEAN_NUM_THREADS"] = "1"'));
  ac("H1_secret_and_sysroot_removal",g.includes('for private_name in ("GH_TOKEN", "GITHUB_TOKEN", "LEAN_SYSROOT"):\n        env.pop(private_name, None)'));
  ac("H2_zero_axiom_format",g.includes("does not depend on any axioms")&&g.includes("parsed[name] = [] if names is None"));
  ac("H2_exact_endpoints_and_allowlist",g.includes("assert set(parsed) == set(endpoints)")&&g.includes("assert all(a in allowed"));
  ac("H2_duplicate_rejection",g.includes('"duplicate-axiom-output"'));
  ac("H3_exact_strict_flags",g.includes('[lean, "-j1", "-DwarningAsError=true", "-Dprofiler=true", "-Dprofiler.threshold=1000", "-o", str(object_path), str(source_path)]'));
  ac("H4_terminal_normal_and_exception",g.includes("custody = finalize_input_custody()")&&g.includes("custody = finalize_input_custody(original)"));
  ac("H4_original_exception_preserved",g.includes('"original_error": original')&&g.includes('"finalizer_error"'));
  ac("H4_partial_object_and_codec_evidence",g.includes('"unaccepted-terminal-"')&&g.includes('"terminal_existing_codec_files"'));
  ac("H4_all_parent_and_completed_pair_custody",g.includes('"accepted-parent:"')&&g.includes('"completed-new-object:"')&&g.includes('"current-source"'));
  ac("H5_single_path",g.includes('env["LEAN_PATH"] = str(library)\n')&&!g.includes('str(library) + os.pathsep'));
  ac("H5_exact_hardlinks",g.includes("os.link(original, unified)")&&g.includes("os.path.samefile(original, unified)")&&g.includes('"single-library-hardlink:"'));
  ac("H5_terminal_unified_custody",g.includes('"single-library-parent:"')&&g.includes('"single-library.json"'));
  ac("limits_unchanged",g.includes('{"cpu_seconds": 1200, "wall_seconds": 1210, "address_space_bytes": 8589934592, "threads": 1}'));
  ac("new_targets_only",g.includes('for index, target in enumerate(cfg["new_targets"]):')&&g.includes("assert module not in completed_modules")&&g.includes('cfg["prohibited_rebuild_sources"]'));
  ac("all3_stages_remain",g.includes('invoke("strict"')&&g.includes('invoke("official-replay"')&&g.includes('invoke("imported-axioms"'));
  ac("gzip_bound_and_no_tail",c.includes("zlib.decompressobj(16 + zlib.MAX_WBITS)")&&c.includes('expected["bytes"] + 1')&&c.includes("not stream.unconsumed_tail and not stream.unused_data"));
  ac("gzip_hash_before_decode",c.indexOf('checked(opaque, locator["opaque"]')<c.indexOf('compressed = base64.b64decode(compact'));
  ac("native_packet_layer_checks",c.includes('checked(encoded, packet["encoded"]')&&c.includes('checked(compressed, packet["compressed"]'));
  ac("native_optional_mirrors_preserve_inner_pins",c.includes('if locator.get(field + "_identity") is not None:')&&c.includes('inner_pin = normalize(packet[field])'));
  ac("original_route_split",c.includes('isinstance(locator.get("packet"), dict)')&&c.includes('get_text(binding["compact_record"])')&&c.includes('"unsupported-original-record-route"'));
  ac("precise_restore_counters",r.includes('"fresh_zlib_decodes": decodes - gzip_decodes')&&r.includes('"fresh_gzip_decodes": gzip_decodes')&&r.includes('"fresh_compressed_decodes": decodes'));
  const api={schema:"p196.construction.cp161.current-controller-full-api.v1",author:"/root/construction",documents,
    current_files:["common.py","gate.py","restore.py","bootstrap.py"].map(name=>({name,pin:H(controls[name])})),
    parser_authority:H(I.ast_report),parser_method:"Python ast.parse only; no controller import or execution.",
    original_headers_preserved:true,bootstrap_unchanged:true,original_new_object_encoder_body_unchanged:true,
    source_only_status:"PENDING_INDEPENDENT_ROOT_REVIEW_AND_ANY_FUTURE_EXECUTION"};
  const contract={schema:"p196.construction.cp161.corrected-controller-caller-contract.v1",
    package_author:"/root/construction",original_controller_author:"/root",independent_current_reviewer:"/root",
    status:"INERT_SOURCE_ONLY",repository:"taco-jpg/p196-algorithm",
    current_files:api.current_files,unchanged_bootstrap:spec.bootstrap,
    accepted_selection_options:[{pin:H(I.base85),pairs:85},{pin:H(I.cap132),pairs:132}],
    current_cap_format:H(I.cap_format),
    caller:{commands:["python3 restore.py <frozen-plan.json>","python3 bootstrap.py <frozen-plan.json>","python3 gate.py <frozen-plan.json>"],
      environment:{P196_NATIVE_ROOT:"Absolute fresh or exact-raw-cache worker root; no colon-separated library roots.",
        P196_PLAN_SHA256:"Exact SHA256 of complete frozen plan bytes.",
        GH_TOKEN:"Parent transport publisher only; never logged or passed to proof children.",
        GITHUB_OUTPUT:"Optional GitHub Actions output path."},
      required_plan_fields:["controller_pins","parent_selection","parent_count","toolchain","native_limits","new_targets","prohibited_rebuild_sources","allowed_axioms"],
      final_plan_boundary:"The original prep is preserved with empty new_targets. Root must freeze a nonempty exact new-target list, every current controller pin and explicit prohibited sources before any run.",
      plan_preparation_history:H(I.initial_prep)},
    source_layout:{accepted_sources:"<root>/parents/sources/<module>.lean",accepted_objects:"<root>/parents/lib/<module>.olean",
      new_sources:"<root>/new-sources/<module>.lean",single_import_library:"<root>/new-lib/<module>.olean",
      accepted_object_method:"Exact readonly hardlink from parents/lib into new-lib, with full byte identities and same-inode checks. No parent proof, replay, codec or source mutation.",
      new_object_method:"New strict object is written once into the same new-lib root. Its exact object is then reused for replay and imported axiom audit.",
      proof_LEAN_PATH:"Exactly the one absolute new-lib path, with no os.pathsep-separated second root."},
    limits:{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1},
    toolchain:{lean_version:"4.19.0",checker_revision:"e11f65c651edd58d68ba260015d2bfde5102cd7f",
      policy:"Unchanged original bootstrap; compiler SHA is exact and newly built checker binary SHA is recorded. Historical local checker SHA is a comparison field, not an asserted equality."},
    proof_environment:{LEAN_NUM_THREADS:"1",removed:["GH_TOKEN","GITHUB_TOKEN","LEAN_SYSROOT"],publisher_parent_retains_token:true},
    strict_argv:JSON.parse(I.prior_strict_argv),
    axioms:{forms:["depends on axioms: [...]","does not depend on any axioms"],zero_form_value:[],duplicates:"REJECT",
      endpoint_set:"EXACT_FROZEN_ENDPOINTS",allowed:["propext","Classical.choice","Quot.sound"]},
    transport_forms:expectedKinds,
    new_transport_contracts:{gzip:F.new_gzip,native_packet:F.new_native_packet,physical_original_records:F.original_record_supplements},
    materialization_receipt:{schema:"p196.cp161.hosted-parent-materialization.v1",new_fields:["fresh_gzip_decodes","fresh_compressed_decodes"],
      existing_field_qualification:"fresh_zlib_decodes counts only zlib; its original85 value is unchanged. All-fresh132 counts:197 zlib,24 gzip,221 compressed,43 literal sources.",
      counter_scope:"Per restore invocation; exact readonly raw-cache reuse performs no decode."},
    terminal_receipt:{schema:"p196.cp161.terminal-input-custody.v1",paths:["evidence/terminal-input-custody.json","evidence/native-result.json","evidence/target-NN/native.json"],
      subjects:["all original accepted source/object files","all unified-library accepted object links","all completed new pairs","current source","any current accepted or unaccepted object bytes","any already-written codec evidence"],
      failure_classification:"Source/runtime/codec/publication exceptions preserve the original exception plus any finalizer exception. Partial strict output is unaccepted. A publication error after an already complete native PASS is recorded separately.",
      abrupt_loss_boundary:"SIGKILL, lost executor or uncatchable process termination can leave no terminal record; such an outcome stays UNKNOWN and is not inferred from these source fixes."},
    once_encoding:{original_body_unchanged:true,accepted_parent_encodings:0,new_object_invocations:"At most one call for each newly strict-produced candidate in a non-resumed target directory; no retries by this controller."},
    boundary:{controller_execution:0,native_invocations:0,raw_object_decodes:0,object_encodings:0,ref_mutations:0,
      CarryFrame2:"Its unchanged source now has separate Root-reported native closure; it is not a new hosted target. Keep old creation labels and add actual authority separately.",
      GrowingSource2:"Prior native2 accepted object is lost/local-only with only opaque pins cached; do not rebuild, replay or encode it under this packet."}};
  const author={schema:"p196.construction.cp161.controller-fix-author-audit.v1",author:"/root/construction",
    status:A.every(x=>x.pass)&&T.every(x=>x.pass)&&deltaChecks.every(x=>x.pass)?"PASS_SOURCE_AND_METADATA_ONLY":"FAIL",
    checks:A,total:A.length,failed:A.filter(x=>!x.pass),delta_checks:deltaChecks.length,transport_checks:T.length,
    total_current_data_checks:A.length+deltaChecks.length+T.length,
    original85_independent_checks_reused_separately:1360,
    source_parse:JSON.parse(I.ast_report).status,
    initial_four_findings:H(I.initial_findings),one_root_requirement:JSON.parse(I.single_library_authority),
    reviewer_preparation_history:JSON.parse(I.reviewer_preparation_history),
    author_adapter_history:JSON.parse(I.author_adapter_history),
    packet_field_authority:H(I.native_packet_authority),
    resolutions:[
      {id:"H1",status:"IMPLEMENTED",scope:"Sanitized proof-child environment and one-thread marker."},
      {id:"H2",status:"IMPLEMENTED",scope:"Both Lean axiom forms, exact endpoint and allowlist checks."},
      {id:"H3",status:"IMPLEMENTED",scope:"Original strict profiler flags restored."},
      {id:"H4",status:"IMPLEMENTED",scope:"Normal and exception terminal custody; original failures and partial bytes preserved."},
      {id:"H5",status:"IMPLEMENTED",scope:"Root-observed one-root checker layout; exact readonly raw hardlinks only."},
      {id:"T1",status:"IMPLEMENTED",scope:"Cap24 gzip and15 native-packet locators; eight physical compact original-record members."},
      {id:"T2",status:"IMPLEMENTED",scope:"Restore receipt counts gzip separately while retaining original85 zlib semantics."},
      {id:"T3",status:"IMPLEMENTED",scope:"One Next6 locator has null external encoded/compressed mirrors; its exact full packet supplies the complete inner pins, as the published decoder specifies."}
    ],
    independent_review:"Pending Root; author checks are not an independent peer seal.",
    native_or_controller_executions:0,object_codecs:0,ref_mutations:0};
  return {...controls,"source-delta.json":J(delta),"full-api.json":J(api),
    "transport-audit.json":J(transport),"author-audit.json":J(author),"caller-contract.json":J(contract)};
}
const expectedInputIndex = {"blob":"0df049aa40a4c8cd09043b8dca4c7c734f1e51a4","sha256":"503ce5938775060214f3da5adf3385993f6d72d681118d8f53b9ae5129e164ea","bytes":7117};
function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
function assert(ok,label) { if (!ok) throw new Error(label); }
function readExact(file,p) { const raw=fs.readFileSync(file,"utf8"); assert(same(H(raw),p),"identity:"+file); return raw; }
function main() {
  const indexPath=path.resolve(process.argv[2]);
  const outDir=path.resolve(process.argv[3]);
  const indexRaw=readExact(indexPath,expectedInputIndex);
  const index=JSON.parse(indexRaw), I={}, checks=[];
  for(const b of index.bundles) {
    assert(path.basename(b.name)===b.name,"bounded-bundle-name");
    const raw=readExact(path.join(path.dirname(indexPath),b.name),b.pin);
    checks.push({kind:"full_input_bundle",name:b.name,pass:true,pin:b.pin});
    for(const r of JSON.parse(raw).rows) {
      assert(!(r.role in I),"duplicate-role");
      assert(same(H(r.raw),r.pin),"input-row:"+r.role);I[r.role]=r.raw;
    }
  }
  assert(Object.keys(I).length===index.roles.length,"exact-role-count");
  for(const r of index.roles) {
    assert(typeof I[r.role]==="string"&&same(H(I[r.role]),r.pin),"input-role:"+r.role);
    checks.push({kind:"full_input_role",name:r.role,pass:true,pin:r.pin});
  }
  const outputs=generateHostedCorrection(I,H);
  assert(Object.keys(outputs).length===index.expected_outputs.length,"exact-output-count");
  fs.mkdirSync(outDir,{recursive:true});
  for(const r of index.expected_outputs) {
    assert(path.basename(r.name)===r.name,"bounded-output-name");
    const raw=outputs[r.name];assert(typeof raw==="string"&&same(H(raw),r.pin),"full-output:"+r.name);
    const dest=path.join(outDir,r.name);
    if(fs.existsSync(dest))assert(fs.readFileSync(dest,"utf8")===raw,"existing-output:"+r.name);
    else fs.writeFileSync(dest,raw,{flag:"wx"});
    checks.push({kind:"full_output",name:r.name,pass:true,pin:r.pin});
  }
  const delta=JSON.parse(outputs["source-delta.json"]);
  for(const pair of delta.pairs) {
    let forward=pair.before.raw,reverse=pair.after.raw;
    for(const e of pair.ordered_edits){assert(forward.split(e.before).length===2,"forward-unique");forward=forward.replace(e.before,e.after);}
    for(const e of [...pair.ordered_edits].reverse()){assert(reverse.split(e.after).length===2,"reverse-unique");reverse=reverse.replace(e.after,e.before);}
    assert(forward===pair.after.raw&&reverse===pair.before.raw,"whole-direction");
    checks.push({kind:"whole_source_direction",name:pair.name+":forward",pass:true,pin:pair.after.pin});
    checks.push({kind:"whole_source_direction",name:pair.name+":reverse",pass:true,pin:pair.before.pin});
  }
  const receipt={schema:"p196.construction.cp161.standalone-metadata-reproduction.v1",status:"PASS",input_index:expectedInputIndex,checks,total:checks.length,failed:[],
    controller_execution:0,native_invocations:0,raw_object_decodes:0,object_encodings:0,ref_mutations:0};
  const raw=JSON.stringify(receipt,null,2)+"\n",dest=path.join(outDir,"reproduction.json");
  if(fs.existsSync(dest))assert(fs.readFileSync(dest,"utf8")===raw,"existing-reproduction");
  else fs.writeFileSync(dest,raw,{flag:"wx"});
  process.stdout.write(JSON.stringify({status:"PASS",inputs:index.roles.length,outputs:index.expected_outputs.length,directions:delta.pairs.length*2,checks:checks.length,receipt:H(raw)})+"\n");
}
if(require.main===module)main();
module.exports={generateHostedCorrection,H};
