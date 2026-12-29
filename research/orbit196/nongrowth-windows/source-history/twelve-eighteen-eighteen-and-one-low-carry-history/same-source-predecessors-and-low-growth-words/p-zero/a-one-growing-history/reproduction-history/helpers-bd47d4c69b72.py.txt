{
  "schema": "p196.cap.pzero-aone.complete-standalone-author-helpers.v1",
  "author": "/root/cap_analysis",
  "requested_independent_reviewer": "/root",
  "actual_independent_source_reviewer": null,
  "functions": {
    "HashFactory": "function(){return (function makeCore19IntegrityHash185(f){\n const utf=eval(\"(\"+f.DataUtf8Function+\")\"),sha1=eval(\"(\"+f.DataSha1BytesFunction+\")\"),sha256=eval(\"(\"+f.DataSha256BytesFastFunction+\")\"),memo=new Map();\n return text=>{if(memo.has(text))return memo.get(text);const body=utf(text),head=utf(\"blob \"+body.length+\"\\0\"),whole=new Uint8Array(head.length+body.length);whole.set(head);whole.set(body,head.length);const pin={blob:sha1(whole),sha256:sha256(body),bytes:body.length};memo.set(text,pin);return pin;};\n})({\"DataUtf8Function\":\"function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}\",\"DataSha1BytesFunction\":\"function(bytes){\\n const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;\\n let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));\\n for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}\\n return H.map(x=>x.toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\");\\n}\",\"DataSha256BytesFastFunction\":\"function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\");}\"});}",
    "Declarations": "function(raw,module,source,H){\n  if(typeof raw!==\"string\") throw new Error(\"Complete UTF8 source is required\");\n  const lines=raw.split(\"\\n\"), offsets=[]; let at=0;\n  for(const line of lines){offsets.push(at);at+=line.length+1;}\n  const starts=[];\n  let depth=0;\n  for(let i=0;i<lines.length;i++){\n    const line=lines[i];\n    if(depth===0){\n      const m=/^(private )?(theorem|def|abbrev|inductive|structure|lemma) ([A-Za-z0-9_'.]+)/.exec(line);\n      if(m)starts.push({line:i,start:offsets[i],visibility:m[1]?\"private\":\"public\",kind:m[2],name:m[3]});\n    }\n    let inString=false;\n    for(let j=0;j<line.length;j++){\n      const two=line.slice(j,j+2);\n      if(!depth&&two===\"--\"&&!inString)break;\n      if(!depth&&line[j]==='\"'&&(j===0||line[j-1]!==\"\\\\\")){inString=!inString;continue;}\n      if(!inString&&two===\"/-\"){depth++;j++;}\n      else if(!inString&&depth&&two===\"-/\"){depth--;j++;}\n    }\n  }\n  if(depth)throw new Error(\"Unclosed Lean comment in complete source\");\n  return starts.map((x,i)=>{\n    let limit=i+1<starts.length?starts[i+1].line:lines.length;\n    for(let k=x.line+1;k<limit;k++){\n      if(/^(\\/--|\\/-!|end(?:\\s|$)|namespace |#print)/.test(lines[k])){limit=k;break;}\n    }\n    const tail=raw.slice(x.start,limit<lines.length?offsets[limit]:raw.length);\n    const body=tail.trimEnd()+\"\\n\",end=x.start+body.length;\n    if(raw.slice(x.start,end)!==body)throw new Error(\"Nonexact complete span \"+module+\".\"+x.name);\n    const split=body.indexOf(\":=\");\n    return {module,name:x.name,kind:x.kind,visibility:x.visibility,source,start:x.start,end,\n      line_start:x.line+1,line_end:x.line+body.split(\"\\n\").length-1,\n      body,header:split<0?body:body.slice(0,split),proof:split<0?null:body.slice(split+2).trim(),\n      span_pin:H(body)};\n  });\n}",
    "BuildPZeroAOneAuthor": "function BuildPZeroAOneAuthor(R,C,H,D){\n  const J=x=>JSON.stringify(x,null,2)+\"\\n\",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n  const checks=[]; const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});};\n  const pinRole=k=>H(R[k]);\n  for(const [role,pin] of Object.entries(C.inputs)){\n    check(\"input.\"+role+\".whole_text\",typeof R[role]===\"string\");\n    const a=H(R[role]);for(const key of [\"blob\",\"sha256\",\"bytes\"])check(\"input.\"+role+\".\"+key,a[key]===pin[key]);\n  }\n  const modules=C.modules.map(m=>{\n    const raw=R[\"source:\"+m.key],pin=H(raw),decls=D(raw,m.module,pin,H);\n    const imports=Array.from(raw.matchAll(/^import\\s+(\\S+)\\s*$/gm),x=>x[1]);\n    const names=decls.filter(x=>x.visibility===\"public\"&&x.kind===\"theorem\").map(x=>x.name);\n    const prints=Array.from(raw.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm),x=>x[1]);\n    check(m.key+\".declarations\",decls.length===m.decls);\n    check(m.key+\".public_prints\",prints.length===m.prints&&same(names,prints));\n    check(m.key+\".imports\",same(imports,m.imports));\n    check(m.key+\".no_holes\",!/\\b(?:sorry|admit|native_decide)\\b|^\\s*(?:axiom|unsafe\\s+(?:def|theorem))\\b/m.test(raw));\n    check(m.key+\".strict_options\",raw.includes(\"set_option autoImplicit false\")&&raw.includes(\"set_option Elab.async false\")&&!raw.includes(\"warningAsError false\"));\n    for(const d of decls){\n      check(m.key+\".\"+d.name+\".complete_span\",raw.slice(d.start,d.end)===d.body);\n      check(m.key+\".\"+d.name+\".span_hash\",same(H(d.body),d.span_pin));\n      check(m.key+\".\"+d.name+\".disposition\",typeof C.mathematical_dispositions[d.name]===\"string\"&&C.mathematical_dispositions[d.name].length>30);\n    }\n    return{...m,source:pin,complete_source:raw,declarations:decls,public_endpoints:names.map(x=>m.namespace+\".\"+x),printed_public_endpoints:prints,imports};\n  });\n  const docs=C.documents.map(d=>{\n    const raw=R[\"doc:\"+d.role],pin=H(raw),all=D(raw,d.module,pin,H);\n    check(\"document.\"+d.role+\".identity\",same(pin,d.pin));\n    const selected=d.selectors.map(s=>{\n      const matches=all.filter(x=>x.name===s.name&&x.line_start===s.line_start);\n      check(\"interface.\"+d.role+\".\"+s.name+\".unique\",matches.length===1);\n      if(matches.length!==1)throw Error(\"Exact selected interface missing: \"+d.role+\".\"+s.name);\n      const row=matches[0];check(\"interface.\"+d.role+\".\"+s.name+\".visibility\",row.visibility===s.visibility);\n      check(\"interface.\"+d.role+\".\"+s.name+\".span\",raw.slice(row.start,row.end)===row.body&&same(H(row.body),row.span_pin));\n      return row;\n    });\n    return{role:d.role,module:d.module,path_at_authoring:d.path,source:pin,complete_source:raw,selected};\n  });\n  const copies=C.exact_copy_names.map(name=>{\n    const donor=docs.find(d=>d.role===\"zero_restriction\").selected.find(d=>d.name===name);\n    const target=modules[0].declarations.find(d=>d.name===name);\n    const body=modules[0].complete_source.slice(target.start,target.start+donor.body.length);\n    check(\"copy.\"+name+\".exact\",body===donor.body);\n    check(\"copy.\"+name+\".header\",target.header===donor.header);\n    return{name,qualification:\"Exact private utility code, with separate attribution comment.\",donor,target:{source:modules[0].source,start:target.start,end:target.start+donor.body.length,body,span_pin:H(body)}};\n  });\n  const accepted=JSON.parse(R.accepted89_inputs).rows;\n  check(\"accepted_base.count\",accepted.length===89);\n  for(const doc of docs){\n    const row=accepted.find(x=>x.module===doc.module);\n    if(row)check(\"accepted_base.\"+doc.module+\".source\",same(row.source,doc.source));\n  }\n  const rg=JSON.parse(R.closed_return12_gate),og=JSON.parse(R.closed_outer8_gate),zg=JSON.parse(R.closed_zero_restriction_gate),pg=JSON.parse(R.parent_native_gate);\n  for(const [role,g]of [[\"return12\",rg],[\"outer8\",og],[\"zero_restriction\",zg],[\"pzero_prehistory\",pg]])check(\"closed_parent.\"+role+\".pass\",g.status===\"PASSED\");\n  for(const role of [\"zero_return_structure\",\"slice01\",\"slice03\",\"slice05\"]){\n    const d=docs.find(x=>x.role===role),t=rg.targets.find(x=>x.module===d.module);\n    check(\"closed_parent.\"+role+\".source\",!!t&&same(t.source_pin,d.source));\n  }\n  const zd=docs.find(x=>x.role===\"zero_restriction\"),zt=zg.targets.find(x=>x.module===zd.module);\n  check(\"closed_parent.zero_restriction.source\",!!zt&&same(zt.source_pin,zd.source));\n  const od=docs.find(x=>x.role===\"outer_residuals\"),ot=og.targets.find(x=>x.module===od.module);\n  check(\"closed_parent.outer_residuals.source\",!!ot&&same(ot.source_pin,od.source));\n  check(\"closed_parent.pzero_prehistory.source\",same(pg.source_pin,docs.find(x=>x.role===\"pzero_prehistory\").source));\n  const directions=[];\n  const odelta=JSON.parse(R[\"delta:obstruction\"]);\n  let rebuilt=R[\"history:obstruction_initial\"];\n  odelta.edits.forEach((e,i)=>{\n    check(\"obstruction.edit.\"+i+\".one_site\",rebuilt.split(e.old).length===2);\n    rebuilt=rebuilt.replace(e.old,e.new);\n  });\n  check(\"obstruction.forward\",rebuilt===R[\"source:obstruction\"]);\n  let reversed=rebuilt;\n  [...odelta.edits].reverse().forEach((e,i)=>{\n    check(\"obstruction.reverse_edit.\"+i+\".one_site\",reversed.split(e.new).length===2);\n    reversed=reversed.replace(e.new,e.old);\n  });\n  check(\"obstruction.reverse\",reversed===R[\"history:obstruction_initial\"]);\n  directions.push({module:modules[0].module,old_source:H(reversed),new_source:H(rebuilt),forward_text:rebuilt,reverse_text:reversed,literal_edits:odelta.edits});\n  const oldOD=D(reversed,modules[0].module,H(reversed),H);\n  check(\"obstruction.all_headers_unchanged\",same(oldOD.map(x=>x.header),modules[0].declarations.map(x=>x.header)));\n  const gd=JSON.parse(R[\"delta:growing\"]),gOld=R[\"history:growing_endpoint_initial\"],gNew=R[\"source:growing\"];\n  check(\"growing.edit.one_site\",gOld.split(gd.edit.old).length===2&&gNew.split(gd.edit.new).length===2);\n  check(\"growing.forward\",gOld.replace(gd.edit.old,gd.edit.new)===gNew);\n  check(\"growing.reverse\",gNew.replace(gd.edit.new,gd.edit.old)===gOld);\n  const oldGD=D(gOld,modules[1].module,H(gOld),H);\n  check(\"growing.all_headers_unchanged\",same(oldGD.map(x=>x.header),modules[1].declarations.map(x=>x.header)));\n  const changedG=modules[1].declarations.filter((x,i)=>x.body!==oldGD[i].body).map(x=>x.name);\n  check(\"growing.only_width_proof_changed\",same(changedG,[\"six_eight_aone_width\"]));\n  directions.push({module:modules[1].module,old_source:H(gOld),new_source:H(gNew),forward_text:gOld.replace(gd.edit.old,gd.edit.new),reverse_text:gNew.replace(gd.edit.new,gd.edit.old),literal_edits:[gd.edit]});\n  const gate=JSON.parse(R.native_gate),manifest=JSON.parse(R.replay_input),plan=JSON.parse(R.gate_plan),preserve=JSON.parse(R.original_parent_preservation),binding=JSON.parse(R.original_parent_binding);\n  check(\"native.completed\",gate.status===\"PASSED\"&&gate.completed===2&&gate.targets.length===2);\n  check(\"native.all29\",gate.audited_public_theorems===29&&gate.selected_endpoint_count===29);\n  check(\"native.only_new_replays\",gate.strict_compilation_repeated===0&&gate.proof_invocations===4);\n  check(\"native.original_parents\",gate.base_input_objects===124&&gate.all_input_objects===126&&gate.input_objects_unchanged===true);\n  check(\"native.compiler\",same(gate.compiler,plan.compiler));check(\"native.checker\",same(gate.checker,plan.checker));\n  check(\"native.limits\",same(gate.limits,plan.strict_limits));check(\"native.manifest\",gate.manifest_pins.length===1&&same(gate.manifest_pins[0],H(R.replay_input)));\n  check(\"native.driver\",same(gate.driver,H(R.replay_driver)));\n  check(\"native.parents_after\",preserve.failed===0&&preserve.parent_count===124&&same(preserve.native_gate,H(R.native_gate)));\n  check(\"native.binding_count\",binding.count===124&&binding.parents.length===124);\n  for(const [i,row]of manifest.parent_objects.complete_readonly_dependency_objects.entries()){\n    const original=binding.parents.find(x=>x.module===row.module),after=preserve.checks.find(x=>x.module===row.module);\n    check(\"native.parent.\"+i+\".same_original\",!!original&&same(original.pin,row.identity));\n    check(\"native.parent.\"+i+\".same_after\",!!after&&same(after.pin,row.identity)&&after.original_after&&after.copy_after);\n    check(\"native.parent.\"+i+\".regular_readonly_single_link\",!!after&&after.copy_single_link&&after.copy_regular&&after.copy_readonly);\n  }\n  const native_targets=modules.map((m,i)=>{\n    const strict=JSON.parse(R[\"strict:\"+m.key]),t=gate.targets[i],mi=manifest.modules[i],log=R[\"strictlog:\"+m.key];\n    check(m.key+\".strict.pass\",strict.status===\"STRICT_PASS_ONLY\"&&strict.exit_code===0&&!strict.wall_timeout);\n    check(m.key+\".strict.source\",same(strict.source,m.source));\n    check(m.key+\".strict.log\",same(strict.log,H(log)));\n    check(m.key+\".strict.compiler\",same(strict.compiler,plan.compiler)&&same(strict.limits,plan.strict_limits)&&strict.command.includes(\"-DwarningAsError=true\"));\n    check(m.key+\".native.source_object\",t.module===m.module&&same(t.source_pin,m.source)&&same(t.object_pin,strict.object));\n    check(m.key+\".native.strict_receipt\",same(t.strict_result,H(R[\"strict:\"+m.key]))&&same(mi.strict_result,t.strict_result));\n    check(m.key+\".native.endpoints\",same(t.audited_public_theorems,m.public_endpoints)&&same(t.selected_endpoints,m.public_endpoints));\n    check(m.key+\".native.imported_axioms\",same(t.strict_axioms,t.imported_axioms)&&same(Object.keys(t.imported_axioms),m.public_endpoints));\n    for(const [ep,a]of Object.entries(t.imported_axioms))check(\"axioms.\"+ep,new Set(a).size===a.length&&a.every(x=>plan.allowed_axioms.includes(x)));\n    check(m.key+\".native.two_stages\",t.status===\"PASSED\"&&t.same_object_after_replay_and_audit===true&&t.stages.length===2);\n    for(const [j,stage]of t.stages.entries()){\n      check(m.key+\".native.stage\"+j+\".pass\",stage.status===\"passed\"&&stage.exit_code===0&&!stage.wall_timeout);\n      check(m.key+\".native.stage\"+j+\".limits\",same(stage.limits,plan.strict_limits)&&stage.LEAN_NUM_THREADS===\"1\");\n      check(m.key+\".native.stage\"+j+\".command\",j===0?same(stage.command,[plan.checker.path,m.module]):stage.command[0]===plan.compiler.path&&stage.command.includes(\"-DwarningAsError=true\"));\n      check(m.key+\".native.stage\"+j+\".log\",j===0?same(stage.log_pin,H(\"\")):same(stage.log_pin,H(log)));\n    }\n    return{module:m.module,source:m.source,object:strict.object,whole_strict_result:strict,whole_strict_log:log,whole_native_target:t};\n  });\n  const initial1=JSON.parse(R[\"failed:obstruction_result\"]),initial2=JSON.parse(R[\"failed:growing_result\"]);\n  check(\"history.failed_obstruction\",initial1.status===\"STRICT_FAILED\"&&same(initial1.source,H(R[\"history:obstruction_initial\"]))&&same(initial1.log,H(R[\"failed:obstruction_log\"])));\n  check(\"history.failed_growing\",initial2.status===\"STRICT_FAILED\"&&same(initial2.source,H(gOld))&&same(initial2.log,H(R[\"failed:growing_log\"])));\n  const forwardHelper=JSON.parse(R.forward_helper),forward=eval(\"(\"+forwardHelper.function_source+\")\")(),savedForward=JSON.parse(R.forward_output);\n  check(\"forward.full_output\",same(forward,savedForward));\n  check(\"forward.exact23\",forward.counts.supplied===23&&forward.counts.passed===23&&forward.counts.failed===0);\n  for(const [i,c]of forward.cases.entries())for(const [k,v]of Object.entries(c.checks))check(\"forward.\"+i+\".\"+k,v);\n  check(\"aggregate.declarations\",modules.reduce((n,m)=>n+m.declarations.length,0)===35);\n  check(\"aggregate.documents\",docs.length===14&&docs.reduce((n,d)=>n+d.selected.length,0)===54);\n  check(\"aggregate.copies\",copies.length===4);\n  const dispositionRows=modules.flatMap(m=>m.declarations.map(d=>({module:m.module,declaration:d.name,span:d.span_pin,disposition:C.mathematical_dispositions[d.name]})));\n  const sourceContract={\n    schema:\"p196.cap.pzero-aone.complete-compact-source-contract.v1\",\n    status:\"AUTHOR_COMPLETE_NATIVE_PASS29_INDEPENDENT_SOURCE_REVIEW_PENDING\",\n    author:C.author,requested_independent_reviewer:C.requested_independent_reviewer,actual_independent_source_reviewer:null,\n    modules,complete_defining_documents:docs,exact_private_copies:copies,mathematical_dispositions:dispositionRows,\n    scope:C.scope,\n    expected_input_interface:docs.find(x=>x.role===\"outer_residuals\").selected[0],\n    preserved_parent_interface:docs.find(x=>x.role===\"pzero_prehistory\").selected,\n    exact_current_endpoint:modules[1].declarations.find(x=>x.name===\"pzero_aone_smaller_width_endpoint\"),\n    compiled_native_authority:H(R.native_gate),\n    qualification:\"Compact whole-source and selected defining-interface package. Native input-object dictionary is complete; no new full inherited logical API or canonical admission is asserted.\"\n  };\n  const nativeContract={\n    schema:\"p196.cap.pzero-aone.complete-native-bindings.v1\",\n    status:\"TWO_NEW_OBJECTS_FULL_STRICT_REPLAY_IMPORTED29_PASS\",\n    original_parent_bindings:binding,complete_replay_input_manifest:manifest,complete_gate:gate,\n    complete_original_parent_preservation:preserve,targets:native_targets,\n    closed_parent_gates_reused:{return12:H(R.closed_return12_gate),outer8:H(R.closed_outer8_gate),zero_restriction:H(R.closed_zero_restriction_gate),pzero_prehistory:H(R.parent_native_gate)},\n    old_proof_invocations_repeated:0,raw_decoding:0,strict_repeats:0,\n    current_object_transport:\"PENDING_SEPARATE_ONCE_ONLY_AUTHOR_TRANSPORT\",independent_source_review:\"PENDING\"\n  };\n  const history={\n    schema:\"p196.cap.pzero-aone.complete-source-history.v1\",\n    initial_obstruction_complete_source:R[\"history:obstruction_initial\"],\n    initial_growing_complete_source:R[\"history:growing_initial\"],\n    initial_growing_endpoint_complete_source:gOld,\n    complete_obstruction_repair:odelta,complete_growing_repair:gd,\n    complete_initial_failures:[{receipt:initial1,log:R[\"failed:obstruction_log\"]},{receipt:initial2,log:R[\"failed:growing_log\"]}],\n    complete_source_directions:directions,\n    current_sources:modules.map(m=>({module:m.module,source:m.source})),\n    scope:C.scope,\n    old_closed_author_or_peer_reproductions_repeated:0\n  };\n  const failed=checks.filter(x=>!x.pass);\n  const audit={schema:\"p196.cap.pzero-aone.author-audit.v1\",status:failed.length?\"FAILED\":\"PASS\",\n    author:C.author,counts:{DATA:checks.length,passed:checks.length-failed.length,failed:failed.length,mathematical_dispositions:dispositionRows.length,scope:C.scope.length},\n    checks,failures:failed,mathematical_dispositions:dispositionRows,scope:C.scope};\n  return{\n    outputs:{source_contract:J(sourceContract),native_contract:J(nativeContract),complete_history:J(history),explicit_forward_packets:J(forward),author_audit:J(audit)},\n    source_contract:sourceContract,native_contract:nativeContract,audit,\n    complete_directions:directions\n  };\n}",
    "ReproducePZeroAOneAuthor": "function ReproducePZeroAOneAuthor(inputDictionaryText, C, expected, expectedDictionary, H, D, Build) {\n  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n  const checks=[];\n  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});\n  check(\"complete_input_dictionary_identity\",same(H(inputDictionaryText),expectedDictionary));\n  const R=JSON.parse(inputDictionaryText);\n  check(\"complete_input_role_order\",same(Object.keys(R),Object.keys(C.inputs)));\n  for(const [role,pin] of Object.entries(C.inputs)) check(\"input:\"+role,typeof R[role]===\"string\"&&same(H(R[role]),pin));\n  const built=Build(R,C,H,D);\n  check(\"complete_output_role_order\",same(Object.keys(built.outputs),Object.keys(expected)));\n  for(const [role,pin] of Object.entries(expected)) check(\"output:\"+role,same(H(built.outputs[role]),pin));\n  check(\"returned_complete_source_contract\",same(built.source_contract,JSON.parse(built.outputs.source_contract)));\n  check(\"returned_complete_native_contract\",same(built.native_contract,JSON.parse(built.outputs.native_contract)));\n  for(const d of built.complete_directions) {\n    check(d.module+\":forward\",same(H(d.forward_text),d.new_source));\n    check(d.module+\":reverse\",same(H(d.reverse_text),d.old_source));\n  }\n  check(\"complete_author_audit\",built.audit.counts.DATA===1166&&built.audit.counts.failed===0&&built.audit.counts.mathematical_dispositions===35&&built.audit.counts.scope===18);\n  check(\"complete_native_gate_status\",built.native_contract.status===\"TWO_NEW_OBJECTS_FULL_STRICT_REPLAY_IMPORTED29_PASS\");\n  const failures=checks.filter(x=>!x.pass);\n  const report={\n    schema:\"p196.cap.pzero-aone.author-standalone-reproduction.v1\",\n    status:failures.length?\"FAILED\":\"PASS\",\n    author:C.author,\n    physical_input_dictionary:expectedDictionary,\n    complete_input_roles:Object.keys(C.inputs).length,\n    complete_output_roles:Object.keys(expected).length,\n    complete_returned_contract_objects:2,\n    complete_source_directions:built.complete_directions.length*2,\n    counts:{total:checks.length,passed:checks.length-failures.length,failed:failures.length},\n    checks,failures,\n    generated_output_identities:Object.fromEntries(Object.entries(built.outputs).map(([k,v])=>[k,H(v)])),\n    author_audit_counts:built.audit.counts,\n    pure_data_only:true,\n    native_or_codec_invocations:0,\n    earlier_closed_reproductions_repeated:0,\n    qualifications:C.scope\n  };\n  return {report,outputs:built.outputs,source_contract:built.source_contract,native_contract:built.native_contract,complete_directions:built.complete_directions};\n}"
  },
  "configuration": {
    "schema": "p196.cap.pzero-aone.compact-author-config.v1",
    "author": "/root/cap_analysis",
    "requested_independent_reviewer": "/root",
    "actual_independent_source_reviewer": null,
    "inputs": {
      "doc:zero_return_structure": {
        "blob": "618e22904cdfe5b1c7b977622368ec87ecc10c6d",
        "sha256": "adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147",
        "bytes": 12831
      },
      "doc:slice01": {
        "blob": "32676df3481076f8e3f11f38a98de0791e71511c",
        "sha256": "4117970c7ab686cc0785e7e9ca46dbf5132c4192fdf6e01c8c6557648007ec0b",
        "bytes": 21587
      },
      "doc:slice03": {
        "blob": "bf6ea72174ebcf444e78c7c3650fa047d792c54d",
        "sha256": "40f7e4c5b646d504faed9e8802aace8a3e837cc5f3aaa5cb227d829e6421f91e",
        "bytes": 20323
      },
      "doc:slice05": {
        "blob": "8d8d557958d24134f4f81794039e78aa48672d59",
        "sha256": "da9f9e4b7dac0c818dae1bdaab0353ddf7b42fc6be00471a35be60f1de014afc",
        "bytes": 19698
      },
      "doc:zero_restriction": {
        "blob": "1d4729f3d6b267097a3ee757e03eaf9bd70bc546",
        "sha256": "d8863b4deb3931e8cf984e32629923d1832c600aa0de411cec51de03f9e00a79",
        "bytes": 34808
      },
      "doc:pzero_prehistory": {
        "blob": "ebd3cd17ad25335c626f8a84ab8c4aa2b4130ff1",
        "sha256": "1dbb691177d791e96ba7da1471cef6b1c91465d5baeb7b143c3147cb1c7cfe5b",
        "bytes": 4287
      },
      "doc:outer_residuals": {
        "blob": "d2441df1dc94bc39b7db8f43851075615dd51cba",
        "sha256": "e8bed7fb750070a8b525a16241f64775e8eac19d4a6e0f8250bf2977633f6134",
        "bytes": 2929
      },
      "doc:growing_restriction": {
        "blob": "b074a509c085e951b92e16d328cd078e86df54cb",
        "sha256": "b362aecd937e4e0a7ff0ef7f4515410608308f394e356c2b5672cdd7c2506167",
        "bytes": 10454
      },
      "doc:nongrowing_uniqueness": {
        "blob": "712f5034370d4aa45ecdaa613e20390ced9992e4",
        "sha256": "6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9",
        "bytes": 7614
      },
      "doc:foundations": {
        "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
        "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "bytes": 218799
      },
      "doc:previous_columns": {
        "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
        "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
        "bytes": 6941
      },
      "doc:actual_prefix": {
        "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
        "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
        "bytes": 12661
      },
      "doc:prefix_inverse": {
        "blob": "c9ba79545ec486297946c418014190f1e6f3a1f0",
        "sha256": "0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e",
        "bytes": 10333
      },
      "doc:nat_div": {
        "blob": "5b76ca844b9d02717cf6d522aa899e9238de81cf",
        "sha256": "944894bc7e2f1584dee70f47eb12250623af2f1a9e315f36575e696cc8b3985f",
        "bytes": 21294
      },
      "original_parent_binding": {
        "blob": "ea026e59fab2a03a6155edf3c6e403edf745da61",
        "sha256": "5eb2fdffeca4ef1f6f02948e8c08e25778d6e23eedca41c9975d4f26eb7ebbc3",
        "bytes": 66012
      },
      "original_parent_preservation": {
        "blob": "f58cce639dbe99f2e456e4f4954871541cb1cb8f",
        "sha256": "584c2aed9779e4f3bfa5c7a981789b2b1c91d408deceab0f2ffd5d378adb2755",
        "bytes": 51846
      },
      "parent_native_gate": {
        "blob": "720d2ca3c33cb4b85c5971d6e10ab4b8fda75cb7",
        "sha256": "854dfe667e573eecf8728acf0217c071a19d25f4dd7575c7705d4f37c886722f",
        "bytes": 6439
      },
      "parent_native_input": {
        "blob": "3e45eb118480304fb82e0505d6e9a37ada1ad22f",
        "sha256": "7f1c7c3757aa68132d13d29e9d031b6c930fb44251c3b3dce2d84dd391cd618b",
        "bytes": 34585
      },
      "gate_plan": {
        "blob": "3b016d18ebabc23d2d5d02c82784a5fb1d41b68c",
        "sha256": "6a6e6f426e771e0eacc21aececf69a45e51ae65c745a8d541d583f0abda2aa8c",
        "bytes": 2659
      },
      "accepted89_inputs": {
        "blob": "cf892bc37e074c2369022b2ef94596ec9e0e7b70",
        "sha256": "aeab106ce5b562e330f3ba3b413232abc4ad899c1a8968bf15f596372bfc33b9",
        "bytes": 52553
      },
      "ordered_axiom_helper": {
        "blob": "92385d8b4b406a356af119910979245f4f4354fd",
        "sha256": "23cc6d4666d1d0adb31a0de2e3c8f7ebfd78549eeffd9772c275e426b64fb2a6",
        "bytes": 5984
      },
      "native_gate_helper": {
        "blob": "019b50eda3d9f6599269ef8e64f1ef25b865fa0d",
        "sha256": "035a34fd41043a553ea3b187ce9fcd854b1735a63b9d695f3f80d3a72cf5d342",
        "bytes": 9039
      },
      "source:obstruction": {
        "blob": "e024e5ebadfdafbfa1486ea519e2a68a194e1871",
        "sha256": "4b9bbceb8da9ab3dbdb738a0efca26ae86a28ef951bc5b08a9cb1a3c9a2b102f",
        "bytes": 23437
      },
      "source:growing": {
        "blob": "37949cde1c59a5e1fce89c8885ec092294be9e4b",
        "sha256": "32a96f9f6962819a8b8a3fd89f8239194fd86d7b7b02c17eb9e5838ef795b111",
        "bytes": 14034
      },
      "history:obstruction_initial": {
        "blob": "126f6c54d2aa20e5ada57007a06eb0e78ca231c5",
        "sha256": "31a1355211f2863ee74de1370694edc6890e3bcc7ed4b79d0266c70e1e511ee8",
        "bytes": 19908
      },
      "history:growing_initial": {
        "blob": "ad05162280c471e32004fbf7db5af546939148da",
        "sha256": "7be61759f540e66f702712801ef48ad0c5d7754e1ea49517a04cdeb5e5d87b5b",
        "bytes": 12751
      },
      "history:growing_endpoint_initial": {
        "blob": "45959ef2f9d63dc38618ab8d04746aab11eba430",
        "sha256": "44bf53901b8326b43b2840db2567f4b79aafa6784e4218208b4d47489eae1651",
        "bytes": 13955
      },
      "delta:obstruction": {
        "blob": "d2887663e57103180fee099eccdfbe1d08666152",
        "sha256": "c9bd0582da4cf824274f644f491dc97963621015814a96912c4e618aa9828b85",
        "bytes": 53958
      },
      "delta:growing": {
        "blob": "51f407ded3fe7aca6566d4d0b75886acf48b780b",
        "sha256": "f29e6b3054fffed29453ff6e7de1879328360b9646604b6a4a37e859ef4381e2",
        "bytes": 29957
      },
      "failed:obstruction_result": {
        "blob": "8d2c8c8f15b4b974f76774ced43be1dec4cea523",
        "sha256": "e782ca65a92222f0123b1ccf4479e85b8a8c7a8bec1e886f1bce238178ebe79d",
        "bytes": 1543
      },
      "failed:obstruction_log": {
        "blob": "4e3c8c2b50c2ba1709ea7f4b03e37831663214b6",
        "sha256": "037e6ab9541074588d6f4920222dfb46c38d369e35f752bc84a2c5c8c8cc8f79",
        "bytes": 3690
      },
      "failed:growing_result": {
        "blob": "51ca2df29be98f7a0bf196bdc8e216a1376a4eec",
        "sha256": "77a948c34e167308cf8d06d0095000848eac2833ee542d3bc56894c2fc9eb8c2",
        "bytes": 1532
      },
      "failed:growing_log": {
        "blob": "78b3148990a7424fbc6be74853bc87ecc906cd37",
        "sha256": "aa78adfa9e8d40dfaef221dcd66c7caddcb48114c0fc4a0e3c12681f7b4b8309",
        "bytes": 1176
      },
      "strict:obstruction": {
        "blob": "93833db46540c769d9eae332ea28bbe8f5ba51a2",
        "sha256": "3285cd28769606d520262669a04e9f88c149526213621e177e20632a2b27e9ee",
        "bytes": 1724
      },
      "strictlog:obstruction": {
        "blob": "01985c296dfb7ca2f316cd1a7e8a4306ea03d387",
        "sha256": "473f5f61037eef6826e363369bd99aaf6f308f49d023282e1870dd3ee61c06ec",
        "bytes": 2439
      },
      "strict:growing": {
        "blob": "0308b6c346a02a61bf5211e603d11fd772cf434c",
        "sha256": "2e02528f6958312abcf5a8b968898fde0a61f6c160857114bd00e1393c1aecbe",
        "bytes": 1712
      },
      "strictlog:growing": {
        "blob": "1f9c1781170ed0201fb810cebc1f00431527798d",
        "sha256": "38ff641df79a4b2031b6ba73d92dbdce4dd68cd070c91552fa5694051308b14a",
        "bytes": 955
      },
      "native_gate": {
        "blob": "7a77a1141ad40b6b133b3262ebbac6ed8ba1ec0d",
        "sha256": "5118a9ce98359306c1874cdd4af6e6fefd825db4a88ac329a1edad52fb7c029c",
        "bytes": 21879
      },
      "replay_input": {
        "blob": "24b54bd3d5411af2a3765e7bf35abd7ba1145eb0",
        "sha256": "2e385519e4ceac1ab08ee9ba7e9bd7df8174b5253b717bfabe9aaf2671896d29",
        "bytes": 73616
      },
      "replay_driver": {
        "blob": "5c46aabef64301db33a675c847723763a755685d",
        "sha256": "c3a0becc86be134ae2ddec20e1c8ccd15ee7a9401fa578a925cc318b46af7286",
        "bytes": 6931
      },
      "strict_driver": {
        "blob": "2ce247ac7d2b3230e2708aeae6bcfe9a4118c795",
        "sha256": "149ccbbbf05a0b2a17a86459eb78d3d8ba8866695867afd45358f8f986a7c906",
        "bytes": 3379
      },
      "forward_helper": {
        "blob": "50c465a0a8cdf596d603985dbc17de24031538d3",
        "sha256": "6b47dff4e62f42fecc6d3f249b0ef62622e127286c356e518869012e8b08973d",
        "bytes": 10820
      },
      "forward_output": {
        "blob": "cca94737804606dfabf38b51cab0db54d6168e0e",
        "sha256": "cd6fd9d9cc3f0e405d5d689174d80e6863f00ed29edffc6159f03431dba03d66",
        "bytes": 51268
      },
      "closed_return12_gate": {
        "blob": "74912223e3c51d1b499a2bea7eabdccafa28be89",
        "sha256": "276d08cbd0f27af0b2f0ae68843b84cd908c6e9f5c7067dd1126c3c589c1c1b0",
        "bytes": 86306
      },
      "closed_outer8_gate": {
        "blob": "db18047a46fbf7e1926dba104a25db85c06f45cd",
        "sha256": "7620f3862e15b712d86d5c2f87197d24177d6e0dab9895597aa17a6c68a8c16b",
        "bytes": 54959
      },
      "closed_zero_restriction_gate": {
        "blob": "3675d1233e5635e2ccf0b65e9f42a7566035b6bf",
        "sha256": "441660650eea0f0e566a96291bc9b9ab764116c03114f2f67cffdf60f7e7715e",
        "bytes": 38208
      }
    },
    "modules": [
      {
        "key": "obstruction",
        "module": "P196.Actual196TwoFourteenPZeroAOneObstruction",
        "namespace": "Actual196TwoFourteenPZeroAOne",
        "decls": 25,
        "prints": 21,
        "imports": [
          "P196.Actual196TwoFourteenPZeroPrehistory"
        ]
      },
      {
        "key": "growing",
        "module": "P196.Actual196TwoFourteenPZeroAOneGrowing",
        "namespace": "Actual196TwoFourteenPZeroAOne",
        "decls": 10,
        "prints": 8,
        "imports": [
          "P196.Actual196TwoFourteenPZeroAOneObstruction"
        ]
      }
    ],
    "documents": [
      {
        "role": "zero_return_structure",
        "path": "cap-eighteen-return001/sources/P196/Actual196FourteenSourceEighteenZeroReturnStructure.lean",
        "module": "P196.Actual196FourteenSourceEighteenZeroReturnStructure",
        "pin": {
          "blob": "618e22904cdfe5b1c7b977622368ec87ecc10c6d",
          "sha256": "adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147",
          "bytes": 12831
        },
        "selectors": [
          {
            "name": "nongrowing_uncons",
            "line_start": 31,
            "visibility": "public"
          },
          {
            "name": "overflow_uncons",
            "line_start": 41,
            "visibility": "public"
          },
          {
            "name": "nongrowing_prefix",
            "line_start": 51,
            "visibility": "public"
          },
          {
            "name": "short_forward_nongrowing",
            "line_start": 64,
            "visibility": "public"
          },
          {
            "name": "prefix_two",
            "line_start": 102,
            "visibility": "public"
          },
          {
            "name": "prefix_three",
            "line_start": 114,
            "visibility": "public"
          },
          {
            "name": "prefix_four",
            "line_start": 127,
            "visibility": "public"
          },
          {
            "name": "image_three",
            "line_start": 119,
            "visibility": "public"
          },
          {
            "name": "image_four",
            "line_start": 132,
            "visibility": "public"
          },
          {
            "name": "forward_head_gt_ten_nongrowing",
            "line_start": 140,
            "visibility": "public"
          },
          {
            "name": "actual_width_four_positive",
            "line_start": 155,
            "visibility": "public"
          },
          {
            "name": "overflow_two_view",
            "line_start": 165,
            "visibility": "public"
          },
          {
            "name": "growing_four_frame",
            "line_start": 181,
            "visibility": "public"
          },
          {
            "name": "nongrowing_four_view",
            "line_start": 216,
            "visibility": "public"
          },
          {
            "name": "SameNongrowingFourStep",
            "line_start": 284,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "slice01",
        "path": "cap-eighteen-return001/sources/P196/Actual196FourteenSourceNineReturnSlice01.lean",
        "module": "P196.Actual196FourteenSourceNineReturnSlice01",
        "pin": {
          "blob": "32676df3481076f8e3f11f38a98de0791e71511c",
          "sha256": "4117970c7ab686cc0785e7e9ca46dbf5132c4192fdf6e01c8c6557648007ec0b",
          "bytes": 21587
        },
        "selectors": [
          {
            "name": "actual_one_large_impossible",
            "line_start": 429,
            "visibility": "public"
          },
          {
            "name": "first_three_of_four",
            "line_start": 279,
            "visibility": "public"
          },
          {
            "name": "FiveTwelveGrowingPorts",
            "line_start": 221,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "slice03",
        "path": "cap-eighteen-return001/sources/P196/Actual196FourteenSourceNineReturnSlice03.lean",
        "module": "P196.Actual196FourteenSourceNineReturnSlice03",
        "pin": {
          "blob": "bf6ea72174ebcf444e78c7c3650fa047d792c54d",
          "sha256": "40f7e4c5b646d504faed9e8802aace8a3e837cc5f3aaa5cb227d829e6421f91e",
          "bytes": 20323
        },
        "selectors": [
          {
            "name": "growing_actual_interior_balance",
            "line_start": 131,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "slice05",
        "path": "cap-eighteen-return001/sources/P196/Actual196FourteenSourceNineReturnSlice05.lean",
        "module": "P196.Actual196FourteenSourceNineReturnSlice05",
        "pin": {
          "blob": "8d8d557958d24134f4f81794039e78aa48672d59",
          "sha256": "da9f9e4b7dac0c818dae1bdaab0353ddf7b42fc6be00471a35be60f1de014afc",
          "bytes": 19698
        },
        "selectors": [
          {
            "name": "growing_prefix_frame",
            "line_start": 182,
            "visibility": "public"
          },
          {
            "name": "growing_actual_equal_balance",
            "line_start": 238,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "zero_restriction",
        "path": "native-eighteen/sources/P196/Actual196FourteenSourceEighteenZeroRestriction.lean",
        "module": "P196.Actual196FourteenSourceEighteenZeroRestriction",
        "pin": {
          "blob": "1d4729f3d6b267097a3ee757e03eaf9bd70bc546",
          "sha256": "d8863b4deb3931e8cf984e32629923d1832c600aa0de411cec51de03f9e00a79",
          "bytes": 34808
        },
        "selectors": [
          {
            "name": "nongrowing_three_view",
            "line_start": 201,
            "visibility": "private"
          },
          {
            "name": "actual_nongrowing_three",
            "line_start": 234,
            "visibility": "private"
          },
          {
            "name": "twelve_head_nongrowing",
            "line_start": 263,
            "visibility": "private"
          },
          {
            "name": "six_five_growing_lower",
            "line_start": 451,
            "visibility": "private"
          },
          {
            "name": "actual_three_two_small_impossible",
            "line_start": 345,
            "visibility": "public"
          },
          {
            "name": "actual_three_two_twelve_impossible",
            "line_start": 495,
            "visibility": "public"
          },
          {
            "name": "actual_one_ten_small_impossible",
            "line_start": 566,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "pzero_prehistory",
        "path": "native-pzero001/sources/P196/Actual196TwoFourteenPZeroPrehistory.lean",
        "module": "P196.Actual196TwoFourteenPZeroPrehistory",
        "pin": {
          "blob": "ebd3cd17ad25335c626f8a84ab8c4aa2b4130ff1",
          "sha256": "1dbb691177d791e96ba7da1471cef6b1c91465d5baeb7b143c3147cb1c7cfe5b",
          "bytes": 4287
        },
        "selectors": [
          {
            "name": "PZeroPrevious",
            "line_start": 55,
            "visibility": "public"
          },
          {
            "name": "pzero_actual_source_refined",
            "line_start": 80,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "outer_residuals",
        "path": "cap-fourteen-descent001/sources/P196/Actual196TwoFourteenOuterResiduals.lean",
        "module": "P196.Actual196TwoFourteenOuterResiduals",
        "pin": {
          "blob": "d2441df1dc94bc39b7db8f43851075615dd51cba",
          "sha256": "e8bed7fb750070a8b525a16241f64775e8eac19d4a6e0f8250bf2977633f6134",
          "bytes": 2929
        },
        "selectors": [
          {
            "name": "PZeroActualSource",
            "line_start": 17,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "growing_restriction",
        "path": "native-shared/accepted189/sources/P196/Actual196BSecondNongrowingRootOneGrowingRestriction.lean",
        "module": "P196.Actual196BSecondNongrowingRootOneGrowingRestriction",
        "pin": {
          "blob": "b074a509c085e951b92e16d328cd078e86df54cb",
          "sha256": "b362aecd937e4e0a7ff0ef7f4515410608308f394e356c2b5672cdd7c2506167",
          "bytes": 10454
        },
        "selectors": [
          {
            "name": "growing_source_balance",
            "line_start": 44,
            "visibility": "public"
          },
          {
            "name": "growing_output_bounds",
            "line_start": 35,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "nongrowing_uniqueness",
        "path": "native-shared/accepted189/sources/P196/Actual196BSecondNongrowingRootOneNongrowingUniqueness.lean",
        "module": "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",
        "pin": {
          "blob": "712f5034370d4aa45ecdaa613e20390ced9992e4",
          "sha256": "6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9",
          "bytes": 7614
        },
        "selectors": [
          {
            "name": "nongrowing_inverse_unique",
            "line_start": 34,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "foundations",
        "path": "native-shared/accepted189/sources/P196/Foundations/LychrelDigitSums.lean",
        "module": "P196.Foundations.LychrelDigitSums",
        "pin": {
          "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
          "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
          "bytes": 218799
        },
        "selectors": [
          {
            "name": "orbit",
            "line_start": 126,
            "visibility": "public"
          },
          {
            "name": "Canonical",
            "line_start": 907,
            "visibility": "public"
          },
          {
            "name": "columnSum",
            "line_start": 522,
            "visibility": "public"
          },
          {
            "name": "carry",
            "line_start": 526,
            "visibility": "public"
          },
          {
            "name": "carry_bounded",
            "line_start": 554,
            "visibility": "public"
          },
          {
            "name": "Admissible",
            "line_start": 1520,
            "visibility": "public"
          },
          {
            "name": "nextWidth",
            "line_start": 1515,
            "visibility": "public"
          },
          {
            "name": "nextColumns",
            "line_start": 1152,
            "visibility": "public"
          },
          {
            "name": "canonical_admissible",
            "line_start": 2543,
            "visibility": "public"
          },
          {
            "name": "folded_delay_update",
            "line_start": 1271,
            "visibility": "public"
          },
          {
            "name": "folded_emission_overflow",
            "line_start": 1262,
            "visibility": "public"
          },
          {
            "name": "folded_carry_transition",
            "line_start": 1241,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "previous_columns",
        "path": "native-shared/accepted189/sources/P196/Direct196Overflow/ZeroGapASecondActual.lean",
        "module": "P196.Direct196Overflow.ZeroGapASecondActual",
        "pin": {
          "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
          "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
          "bytes": 6941
        },
        "selectors": [
          {
            "name": "previous_columns",
            "line_start": 27,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "actual_prefix",
        "path": "native-shared/accepted189/sources/P196/Agent104P620Witness/ActualPrefix.lean",
        "module": "P196.Agent104P620Witness.ActualPrefix",
        "pin": {
          "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
          "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
          "bytes": 12661
        },
        "selectors": [
          {
            "name": "wordPrefix",
            "line_start": 19,
            "visibility": "public"
          },
          {
            "name": "segment",
            "line_start": 15,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "prefix_inverse",
        "path": "native-shared/accepted189/sources/P196/Agent104P620Witness/PrefixInverse.lean",
        "module": "P196.Agent104P620Witness.PrefixInverse",
        "pin": {
          "blob": "c9ba79545ec486297946c418014190f1e6f3a1f0",
          "sha256": "0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e",
          "bytes": 10333
        },
        "selectors": [
          {
            "name": "NoOverflow",
            "line_start": 15,
            "visibility": "public"
          },
          {
            "name": "OverflowTail",
            "line_start": 24,
            "visibility": "public"
          },
          {
            "name": "carry",
            "line_start": 10,
            "visibility": "public"
          },
          {
            "name": "lowDigit",
            "line_start": 12,
            "visibility": "public"
          }
        ]
      },
      {
        "role": "nat_div",
        "path": "/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/src/lean/Init/Data/Nat/Div/Basic.lean",
        "module": "Init.Data.Nat.Div.Basic",
        "pin": {
          "blob": "5b76ca844b9d02717cf6d522aa899e9238de81cf",
          "sha256": "944894bc7e2f1584dee70f47eb12250623af2f1a9e315f36575e696cc8b3985f",
          "bytes": 21294
        },
        "selectors": [
          {
            "name": "mod_add_div",
            "line_start": 359,
            "visibility": "public"
          }
        ]
      }
    ],
    "exact_copy_names": [
      "nongrowing_three_view",
      "actual_nongrowing_three",
      "twelve_head_nongrowing",
      "six_five_growing_lower"
    ],
    "mathematical_dispositions": {
      "nongrowing_three_view": "Exact attributed private utility copy from the compiled ZeroRestriction source. No new inverse lemma is claimed.",
      "actual_nongrowing_three": "Exact attributed same-canonical-predecessor utility. It retains width, full column equality, the selected NG mode and the supplied source shape.",
      "twelve_head_nongrowing": "Exact attributed head-above-ten mode utility from compiled ZeroRestriction.",
      "six_five_growing_lower": "Exact attributed scalar lower bound for the growing [6,5,v] family. No old proof is re-created as a new result.",
      "small_second_three_mode": "A growing head u has first source u+9. Its delayed contribution to the next output is at least u−1, contradicting v+1<u.",
      "three_even_nongrowing_source": "Sequential use of the accepted inverse API gives [1,10+v/2] for v=2 or v=4. Both exact values remain in the hypothesis.",
      "actual_three_even_growing_predecessor": "The SAME NG predecessor would have actual prefix [1,11] or [1,12]. The existing one-large obstruction applies with its time bound derived from the inherited width; therefore the SAME canonical predecessor grows.",
      "six_four_ten_source": "The complete NG relation yields [3,2,5]. The first two columns are reduced sequentially before the final scalar equality.",
      "twelve_nine_zero_source": "The NG source is [6,4,10]. The emitted-nine column is handled directly; the inverse lemma excluding nine is not misapplied.",
      "actual_six_four_ten_impossible": "The second coefficient forces NG, giving actual [3,2,5], excluded by the already compiled small-third obstruction.",
      "actual_twelve_nine_zero_impossible": "Head twelve forces NG to the SAME actual [6,4,10] row, invoking the preceding new obstruction without changing width.",
      "three_two_ten_growing_source": "The growing source-tail equations force [9,0], including the terminal reverse-carry constraint.",
      "actual_three_two_ten_impossible": "The SAME growing predecessor has [12,9,0], excluded above. Width five ensures the predecessor meets width four.",
      "six_five_low_source": "For the stated four low third coefficients, the NG source is [3,2,10+2*(v/4)], with the port-one transition retained through the complete NoOverflow premise.",
      "actual_six_five_low_impossible": "Growth requires third coefficient at least nine. NG instead produces [3,2,10] or [3,2,12], each excluded at the stated width.",
      "twelve_ten_low_source": "The NG source is [6,5,v/2]. The original four-value disjunction is explicitly used; the public statement is unchanged from the initial draft.",
      "actual_twelve_ten_low_impossible": "Head twelve gives the SAME NG row; each resulting third value belongs to the preceding six-five low obstruction.",
      "twelve_one_low_source": "The NG source is [6,0,10+v/2] for v=0,2,11; the source-ten port is preserved by the complete relation.",
      "six_zero_middle_source": "For 10≤v≤15, NG gives [3,0,v/2]. No claim is made for a missing emitted-nine boundary.",
      "three_zero_middle_source": "For 5≤v≤7, NG gives [1,10,(v−1)/2], accounting for the incoming lower carry after source ten.",
      "actual_three_zero_middle_impossible": "The second coefficient rules out growth. The SAME NG row is [1,10,x] with x<8, covered by the existing compiled obstruction.",
      "actual_six_zero_middle_impossible": "Forced NG gives the previous three-zero obstruction; widths are unchanged.",
      "actual_twelve_one_low_impossible": "Forced NG gives [6,0,x] with 10≤x≤15, closing all three explicitly supplied third values.",
      "three_four_one_three_growing_source": "Accepted growing balance fixes the second source coefficient to 1 or 10. Exact case splitting on existing bits, with mod_add_div identities, retains every allowed third-source value, including source nine.",
      "actual_three_four_one_three_impossible": "The SAME predecessor grows. Its two source families are covered by the twelve-one and twelve-ten obstructions. Width six supplies width five for that predecessor.",
      "six_eight_aone_width": "Width five would force the second and fourth coefficients equal by reflection. Middle parity forces z=0; the retained bits then contradict fourth coefficient eight. Hence width is at least six.",
      "six_eight_small_nongrowing_source": "The complete four-column NG relation gives source prefix [3,4,1+2*b,w], retaining the arbitrary fourth coefficient.",
      "actual_six_eight_small_growing_predecessor": "The SAME NG alternative contradicts the new [3,4,1+2*b] obstruction. The actual canonical predecessor therefore grows, with K+1=L.",
      "actual_growing_output_bound": "A structural wrapper around the existing growing_output_bounds lemma, using the actual lower and reverse carries. Its upper bound remains A+10, not A+9.",
      "AOneGrowingPorts": "This predicate binds all four new bits to actual reverse-carry positions, retains the lower carries, exact source prefix, b=1→c=0 and the equal-boundary j≤p condition.",
      "six_eight_aone_growing_ports": "Two interior-balance applications and the equal-boundary alternative determine the first three source coefficients. The fourth output bound forces b=1→c=0; its positive difference lies from one to eight, permitting the final interior step.",
      "AOneGrowingPrevious": "The genuine predecessor record retains canonicality, K+1=L, K≥5, nextWidth, the full column map and all actual ports.",
      "actual_six_eight_aone_growing_history": "Reflection-derived width six and the forced-growing result are applied to the SAME predecessor witness; no new original time condition is introduced.",
      "pzero_aone_two_predecessors": "The original PZeroActualSource is retained verbatim. Its exact NG source at the previous time is passed to the new growing theorem, preserving both full maps and the original bits.",
      "pzero_aone_smaller_width_endpoint": "The same two witnesses give a canonical row at t−9 with Q+4=L, Q≥5, strict earlier time and strict smaller width. Both predecessor maps and all original ports remain available; the surviving growing family is not excluded."
    },
    "expected": {
      "new_modules": 2,
      "new_declarations": 35,
      "new_public_theorems": 29,
      "new_definitions": 2,
      "private_exact_copies": 4,
      "defining_documents": 14,
      "selected_spans": 54,
      "base_native_objects": 124,
      "total_native_objects": 126,
      "forward_packets": 23,
      "old_strict_repeats": 0,
      "old_replay_repeats": 0,
      "decodes": 0
    },
    "scope": [
      "The new work is only the disjoint original p=0,a=1 family.",
      "Root's a=0 family and Construction's p=1,z=0,r=1 family are not re-authored.",
      "The exact original PZeroActualSource is retained, including the original terminal port n7.",
      "Both new canonical predecessor witnesses retain their complete column equalities.",
      "The time t−9 and width Q+4=L follow from the same histories; Q≥5 is derived.",
      "No extra original age hypothesis is introduced.",
      "The source-nine/equal-boundary alternative retains j≤p when z=b=0.",
      "The terminal output bound used here is A+10.",
      "The only new original-bit restriction is b=1→c=0.",
      "The growing source family remains open; this is not an unconditional branch exclusion.",
      "No global first-hit-to-Fourteen implication or decimal196 theorem is claimed.",
      "All 29 newly declared public theorems passed strict compilation, one same-object replay per new object, and one imported axiom audit per new object.",
      "The 124 old native objects, existing parent gates and earlier author/peer reproductions are reused without proof repetition.",
      "Every replay-library file is a readonly single-link regular independent copy. No hard link or symlink was used in that library.",
      "The two failed initial attempts, their complete logs, and every exact repair operand are retained.",
      "Finite packets are explicit supplied forward arithmetic only, not inverse enumeration or actual orbit membership evidence.",
      "Independent source/math review and canonical admission are separate from the completed native gate.",
      "Unchanged inherited pending or UNKNOWN provenance is not upgraded by this packet."
    ]
  },
  "configuration_pin": {
    "blob": "367d1225be9d65cfb4dfdfc75bd4f5ea836b8e13",
    "sha256": "044c249873580257c6ff4646c161a9b951e46ae06c3c971fcf48d2921dde8255",
    "bytes": 30935
  },
  "physical_input_transport": {
    "kind": "complete_json_text_dictionary",
    "physical_blob": {
      "blob": "507991e177d6ea6e4a5f9b2041a5c5a2e25c2dfa",
      "sha256": "9d900b87a49bcd4965247ece633cb6e8866bd8f2e3fed2c6571d52020ce84ce8",
      "bytes": 1222945
    },
    "complete_roles": 46,
    "logical_role_locators": [
      {
        "role": "doc:zero_return_structure",
        "json_key": "doc:zero_return_structure",
        "whole_identity": {
          "blob": "618e22904cdfe5b1c7b977622368ec87ecc10c6d",
          "sha256": "adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147",
          "bytes": 12831
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:slice01",
        "json_key": "doc:slice01",
        "whole_identity": {
          "blob": "32676df3481076f8e3f11f38a98de0791e71511c",
          "sha256": "4117970c7ab686cc0785e7e9ca46dbf5132c4192fdf6e01c8c6557648007ec0b",
          "bytes": 21587
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:slice03",
        "json_key": "doc:slice03",
        "whole_identity": {
          "blob": "bf6ea72174ebcf444e78c7c3650fa047d792c54d",
          "sha256": "40f7e4c5b646d504faed9e8802aace8a3e837cc5f3aaa5cb227d829e6421f91e",
          "bytes": 20323
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:slice05",
        "json_key": "doc:slice05",
        "whole_identity": {
          "blob": "8d8d557958d24134f4f81794039e78aa48672d59",
          "sha256": "da9f9e4b7dac0c818dae1bdaab0353ddf7b42fc6be00471a35be60f1de014afc",
          "bytes": 19698
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:zero_restriction",
        "json_key": "doc:zero_restriction",
        "whole_identity": {
          "blob": "1d4729f3d6b267097a3ee757e03eaf9bd70bc546",
          "sha256": "d8863b4deb3931e8cf984e32629923d1832c600aa0de411cec51de03f9e00a79",
          "bytes": 34808
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:pzero_prehistory",
        "json_key": "doc:pzero_prehistory",
        "whole_identity": {
          "blob": "ebd3cd17ad25335c626f8a84ab8c4aa2b4130ff1",
          "sha256": "1dbb691177d791e96ba7da1471cef6b1c91465d5baeb7b143c3147cb1c7cfe5b",
          "bytes": 4287
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:outer_residuals",
        "json_key": "doc:outer_residuals",
        "whole_identity": {
          "blob": "d2441df1dc94bc39b7db8f43851075615dd51cba",
          "sha256": "e8bed7fb750070a8b525a16241f64775e8eac19d4a6e0f8250bf2977633f6134",
          "bytes": 2929
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:growing_restriction",
        "json_key": "doc:growing_restriction",
        "whole_identity": {
          "blob": "b074a509c085e951b92e16d328cd078e86df54cb",
          "sha256": "b362aecd937e4e0a7ff0ef7f4515410608308f394e356c2b5672cdd7c2506167",
          "bytes": 10454
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:nongrowing_uniqueness",
        "json_key": "doc:nongrowing_uniqueness",
        "whole_identity": {
          "blob": "712f5034370d4aa45ecdaa613e20390ced9992e4",
          "sha256": "6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9",
          "bytes": 7614
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:foundations",
        "json_key": "doc:foundations",
        "whole_identity": {
          "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
          "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
          "bytes": 218799
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:previous_columns",
        "json_key": "doc:previous_columns",
        "whole_identity": {
          "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
          "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
          "bytes": 6941
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:actual_prefix",
        "json_key": "doc:actual_prefix",
        "whole_identity": {
          "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
          "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
          "bytes": 12661
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:prefix_inverse",
        "json_key": "doc:prefix_inverse",
        "whole_identity": {
          "blob": "c9ba79545ec486297946c418014190f1e6f3a1f0",
          "sha256": "0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e",
          "bytes": 10333
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "doc:nat_div",
        "json_key": "doc:nat_div",
        "whole_identity": {
          "blob": "5b76ca844b9d02717cf6d522aa899e9238de81cf",
          "sha256": "944894bc7e2f1584dee70f47eb12250623af2f1a9e315f36575e696cc8b3985f",
          "bytes": 21294
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "original_parent_binding",
        "json_key": "original_parent_binding",
        "whole_identity": {
          "blob": "ea026e59fab2a03a6155edf3c6e403edf745da61",
          "sha256": "5eb2fdffeca4ef1f6f02948e8c08e25778d6e23eedca41c9975d4f26eb7ebbc3",
          "bytes": 66012
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "original_parent_preservation",
        "json_key": "original_parent_preservation",
        "whole_identity": {
          "blob": "f58cce639dbe99f2e456e4f4954871541cb1cb8f",
          "sha256": "584c2aed9779e4f3bfa5c7a981789b2b1c91d408deceab0f2ffd5d378adb2755",
          "bytes": 51846
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "parent_native_gate",
        "json_key": "parent_native_gate",
        "whole_identity": {
          "blob": "720d2ca3c33cb4b85c5971d6e10ab4b8fda75cb7",
          "sha256": "854dfe667e573eecf8728acf0217c071a19d25f4dd7575c7705d4f37c886722f",
          "bytes": 6439
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "parent_native_input",
        "json_key": "parent_native_input",
        "whole_identity": {
          "blob": "3e45eb118480304fb82e0505d6e9a37ada1ad22f",
          "sha256": "7f1c7c3757aa68132d13d29e9d031b6c930fb44251c3b3dce2d84dd391cd618b",
          "bytes": 34585
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "gate_plan",
        "json_key": "gate_plan",
        "whole_identity": {
          "blob": "3b016d18ebabc23d2d5d02c82784a5fb1d41b68c",
          "sha256": "6a6e6f426e771e0eacc21aececf69a45e51ae65c745a8d541d583f0abda2aa8c",
          "bytes": 2659
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "accepted89_inputs",
        "json_key": "accepted89_inputs",
        "whole_identity": {
          "blob": "cf892bc37e074c2369022b2ef94596ec9e0e7b70",
          "sha256": "aeab106ce5b562e330f3ba3b413232abc4ad899c1a8968bf15f596372bfc33b9",
          "bytes": 52553
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "ordered_axiom_helper",
        "json_key": "ordered_axiom_helper",
        "whole_identity": {
          "blob": "92385d8b4b406a356af119910979245f4f4354fd",
          "sha256": "23cc6d4666d1d0adb31a0de2e3c8f7ebfd78549eeffd9772c275e426b64fb2a6",
          "bytes": 5984
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "native_gate_helper",
        "json_key": "native_gate_helper",
        "whole_identity": {
          "blob": "019b50eda3d9f6599269ef8e64f1ef25b865fa0d",
          "sha256": "035a34fd41043a553ea3b187ce9fcd854b1735a63b9d695f3f80d3a72cf5d342",
          "bytes": 9039
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "source:obstruction",
        "json_key": "source:obstruction",
        "whole_identity": {
          "blob": "e024e5ebadfdafbfa1486ea519e2a68a194e1871",
          "sha256": "4b9bbceb8da9ab3dbdb738a0efca26ae86a28ef951bc5b08a9cb1a3c9a2b102f",
          "bytes": 23437
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "source:growing",
        "json_key": "source:growing",
        "whole_identity": {
          "blob": "37949cde1c59a5e1fce89c8885ec092294be9e4b",
          "sha256": "32a96f9f6962819a8b8a3fd89f8239194fd86d7b7b02c17eb9e5838ef795b111",
          "bytes": 14034
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "history:obstruction_initial",
        "json_key": "history:obstruction_initial",
        "whole_identity": {
          "blob": "126f6c54d2aa20e5ada57007a06eb0e78ca231c5",
          "sha256": "31a1355211f2863ee74de1370694edc6890e3bcc7ed4b79d0266c70e1e511ee8",
          "bytes": 19908
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "history:growing_initial",
        "json_key": "history:growing_initial",
        "whole_identity": {
          "blob": "ad05162280c471e32004fbf7db5af546939148da",
          "sha256": "7be61759f540e66f702712801ef48ad0c5d7754e1ea49517a04cdeb5e5d87b5b",
          "bytes": 12751
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "history:growing_endpoint_initial",
        "json_key": "history:growing_endpoint_initial",
        "whole_identity": {
          "blob": "45959ef2f9d63dc38618ab8d04746aab11eba430",
          "sha256": "44bf53901b8326b43b2840db2567f4b79aafa6784e4218208b4d47489eae1651",
          "bytes": 13955
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "delta:obstruction",
        "json_key": "delta:obstruction",
        "whole_identity": {
          "blob": "d2887663e57103180fee099eccdfbe1d08666152",
          "sha256": "c9bd0582da4cf824274f644f491dc97963621015814a96912c4e618aa9828b85",
          "bytes": 53958
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "delta:growing",
        "json_key": "delta:growing",
        "whole_identity": {
          "blob": "51f407ded3fe7aca6566d4d0b75886acf48b780b",
          "sha256": "f29e6b3054fffed29453ff6e7de1879328360b9646604b6a4a37e859ef4381e2",
          "bytes": 29957
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "failed:obstruction_result",
        "json_key": "failed:obstruction_result",
        "whole_identity": {
          "blob": "8d2c8c8f15b4b974f76774ced43be1dec4cea523",
          "sha256": "e782ca65a92222f0123b1ccf4479e85b8a8c7a8bec1e886f1bce238178ebe79d",
          "bytes": 1543
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "failed:obstruction_log",
        "json_key": "failed:obstruction_log",
        "whole_identity": {
          "blob": "4e3c8c2b50c2ba1709ea7f4b03e37831663214b6",
          "sha256": "037e6ab9541074588d6f4920222dfb46c38d369e35f752bc84a2c5c8c8cc8f79",
          "bytes": 3690
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "failed:growing_result",
        "json_key": "failed:growing_result",
        "whole_identity": {
          "blob": "51ca2df29be98f7a0bf196bdc8e216a1376a4eec",
          "sha256": "77a948c34e167308cf8d06d0095000848eac2833ee542d3bc56894c2fc9eb8c2",
          "bytes": 1532
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "failed:growing_log",
        "json_key": "failed:growing_log",
        "whole_identity": {
          "blob": "78b3148990a7424fbc6be74853bc87ecc906cd37",
          "sha256": "aa78adfa9e8d40dfaef221dcd66c7caddcb48114c0fc4a0e3c12681f7b4b8309",
          "bytes": 1176
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "strict:obstruction",
        "json_key": "strict:obstruction",
        "whole_identity": {
          "blob": "93833db46540c769d9eae332ea28bbe8f5ba51a2",
          "sha256": "3285cd28769606d520262669a04e9f88c149526213621e177e20632a2b27e9ee",
          "bytes": 1724
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "strictlog:obstruction",
        "json_key": "strictlog:obstruction",
        "whole_identity": {
          "blob": "01985c296dfb7ca2f316cd1a7e8a4306ea03d387",
          "sha256": "473f5f61037eef6826e363369bd99aaf6f308f49d023282e1870dd3ee61c06ec",
          "bytes": 2439
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "strict:growing",
        "json_key": "strict:growing",
        "whole_identity": {
          "blob": "0308b6c346a02a61bf5211e603d11fd772cf434c",
          "sha256": "2e02528f6958312abcf5a8b968898fde0a61f6c160857114bd00e1393c1aecbe",
          "bytes": 1712
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "strictlog:growing",
        "json_key": "strictlog:growing",
        "whole_identity": {
          "blob": "1f9c1781170ed0201fb810cebc1f00431527798d",
          "sha256": "38ff641df79a4b2031b6ba73d92dbdce4dd68cd070c91552fa5694051308b14a",
          "bytes": 955
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "native_gate",
        "json_key": "native_gate",
        "whole_identity": {
          "blob": "7a77a1141ad40b6b133b3262ebbac6ed8ba1ec0d",
          "sha256": "5118a9ce98359306c1874cdd4af6e6fefd825db4a88ac329a1edad52fb7c029c",
          "bytes": 21879
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "replay_input",
        "json_key": "replay_input",
        "whole_identity": {
          "blob": "24b54bd3d5411af2a3765e7bf35abd7ba1145eb0",
          "sha256": "2e385519e4ceac1ab08ee9ba7e9bd7df8174b5253b717bfabe9aaf2671896d29",
          "bytes": 73616
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "replay_driver",
        "json_key": "replay_driver",
        "whole_identity": {
          "blob": "5c46aabef64301db33a675c847723763a755685d",
          "sha256": "c3a0becc86be134ae2ddec20e1c8ccd15ee7a9401fa578a925cc318b46af7286",
          "bytes": 6931
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "strict_driver",
        "json_key": "strict_driver",
        "whole_identity": {
          "blob": "2ce247ac7d2b3230e2708aeae6bcfe9a4118c795",
          "sha256": "149ccbbbf05a0b2a17a86459eb78d3d8ba8866695867afd45358f8f986a7c906",
          "bytes": 3379
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "forward_helper",
        "json_key": "forward_helper",
        "whole_identity": {
          "blob": "50c465a0a8cdf596d603985dbc17de24031538d3",
          "sha256": "6b47dff4e62f42fecc6d3f249b0ef62622e127286c356e518869012e8b08973d",
          "bytes": 10820
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "forward_output",
        "json_key": "forward_output",
        "whole_identity": {
          "blob": "cca94737804606dfabf38b51cab0db54d6168e0e",
          "sha256": "cd6fd9d9cc3f0e405d5d689174d80e6863f00ed29edffc6159f03431dba03d66",
          "bytes": 51268
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "closed_return12_gate",
        "json_key": "closed_return12_gate",
        "whole_identity": {
          "blob": "74912223e3c51d1b499a2bea7eabdccafa28be89",
          "sha256": "276d08cbd0f27af0b2f0ae68843b84cd908c6e9f5c7067dd1126c3c589c1c1b0",
          "bytes": 86306
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "closed_outer8_gate",
        "json_key": "closed_outer8_gate",
        "whole_identity": {
          "blob": "db18047a46fbf7e1926dba104a25db85c06f45cd",
          "sha256": "7620f3862e15b712d86d5c2f87197d24177d6e0dab9895597aa17a6c68a8c16b",
          "bytes": 54959
        },
        "standalone_blob_fetch_required": false
      },
      {
        "role": "closed_zero_restriction_gate",
        "json_key": "closed_zero_restriction_gate",
        "whole_identity": {
          "blob": "3675d1233e5635e2ccf0b65e9f42a7566035b6bf",
          "sha256": "441660650eea0f0e566a96291bc9b9ab764116c03114f2f67cffdf60f7e7715e",
          "bytes": 38208
        },
        "standalone_blob_fetch_required": false
      }
    ]
  },
  "expected_complete_outputs": {
    "source_contract": {
      "blob": "749b73d70cb68d7c742737b84c8171160de69555",
      "sha256": "9e5088b5137f6234df286fc066392f232934cca51cfc229d8d10e3d0593fe54a",
      "bytes": 707783
    },
    "native_contract": {
      "blob": "a1a26a03e436d5f1def49faa57ea90007f72a35c",
      "sha256": "c24ee7d183bd8637271caea31f0713c9ecf0e701d222fdd1a3027656d14d45df",
      "bytes": 254321
    },
    "complete_history": {
      "blob": "6087638e8451cd58928a107945ff5f810b5dc86f",
      "sha256": "d67743b9fe30f240b5299526a1a8fbdc26f15e2b3a489759a941511bf716beaa",
      "bytes": 226017
    },
    "explicit_forward_packets": {
      "blob": "cca94737804606dfabf38b51cab0db54d6168e0e",
      "sha256": "cd6fd9d9cc3f0e405d5d689174d80e6863f00ed29edffc6159f03431dba03d66",
      "bytes": 51268
    },
    "author_audit": {
      "blob": "e0746b6c54a1ed33bd8763e1baa119c817808ea6",
      "sha256": "1d0b4531751a4e64e15fcc7bd50a98e675d021e1d64b5e85a207ea1cab679c37",
      "bytes": 116594
    }
  },
  "invocation": {
    "hash": "const H = eval('(' + helper.functions.HashFactory + ')')();",
    "declarations": "const D = eval('(' + helper.functions.Declarations + ')');",
    "builder": "const Build = eval('(' + helper.functions.BuildPZeroAOneAuthor + ')');",
    "reproduction": "const Reproduce = eval('(' + helper.functions.ReproducePZeroAOneAuthor + ')'); Reproduce(completeInputDictionaryText, helper.configuration, helper.expected_complete_outputs, helper.physical_input_transport.physical_blob, H, D, Build);",
    "returns": "All five whole output texts, both complete contracts, all four full source directions, and the complete reproduction report."
  },
  "qualification": "This new pure-data author reproduction does not invoke Lean, replay old objects, decode payloads, or repeat prior closed author/peer reproductions. Independent source review and canonical admission remain separate."
}
