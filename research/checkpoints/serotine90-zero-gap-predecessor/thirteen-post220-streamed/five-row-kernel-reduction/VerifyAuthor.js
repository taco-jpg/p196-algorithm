
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}

function pyConstants(src){
  const out={},matches=[...src.matchAll(/^(APPLICATION_[A-Z_]+) = /gm)];
  for(let i=0;i<matches.length;i++){const m=matches[i],end=i+1<matches.length?matches[i+1].index:src.length;out[m[1]]=JSON.parse(src.slice(m.index+m[0].length,end).trim());}
  return out;
}
function coreExports(core,constants){
  const names=new Set(Object.keys(constants));
  for(const m of core.matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Za-z_]\w*) =)/gm))names.add(m[1]||m[2]);
  for(const m of core.matchAll(/for _name in \(([\s\S]*?)\):\n[ ]+globals\(\)\[_name\]/g))
    for(const n of m[1].matchAll(/"([^"]+)"/g))names.add(n[1]);
  return names;
}

function verifyOriginal233KernelMitigation(fixture, inverseParts) {
  const checks = [];
  function check(name, condition, evidence) {
    if (!condition) throw new Error(name);
    checks.push({name, pass:true, evidence:evidence===undefined?null:evidence});
  }
  function equal(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  const required = {
    log:"ccc1de6b1db7b57d34e051d4bbefb4621ed7d06b",
    host:"2e12b311cae20c3b59285dea11a2de85b9c92204",
    manifest:"027c145066c9b2e42a46ec8897dcc3473a7cebe7",
    audit:"95a38870d99ab7111ad6e7916c0df86fbb3ce60c",
    api:"a16265f1b168298fbeccc5f2f9cf7506218c84e2",
    diagnosis:"e0590a895b15f19cb07c9630889c2873c4f0b276",
    inverse_manifest:"4276e25a9d41f9a9d6240503d9d51224bd5ce621",
    shape:"49c8ca4f2e3d45c66970a97ff77f97f35f98f257",
    init_tactics:"9e6cd0481e279cbe64487714c4302317c99cc463",
    elaborator:"a599dfc05b00e42c63ecd7398eb9a39140a891c0",
    parser:"e5be91155c1263d12742047dee17bfc1a831b411"
  };
  const d={};
  check("exact document set",equal(Object.keys(fixture.documents).sort(),Object.keys(required).sort()));
  for(const [name,pin] of Object.entries(required)){
    const doc=fixture.documents[name];
    check("input identity "+name,doc.git_blob===pin && gitBlob(doc.raw)===pin && utf8(doc.raw).length===doc.bytes,{pin,bytes:doc.bytes});
    d[name]=doc.raw;
  }
  const im=JSON.parse(d.inverse_manifest);
  check("eight raw inverse parts",inverseParts.length===8 && im.parts.length===8);
  let offset=0,charOffset=0;
  for(let i=0;i<inverseParts.length;i++){
    const part=im.parts[i],raw=inverseParts[i],bytes=utf8(raw).length;
    check("lossless inverse part "+i,part.ordinal===i && part.raw_offset===offset && part.character_offset===charOffset && part.bytes===bytes && gitBlob(raw)===part.git_blob,{bytes,pin:part.git_blob});
    offset+=bytes;charOffset+=raw.length;
  }
  const inverseText=inverseParts.join("");
  check("full original serialized inverse",offset===11932025 && im.bytes===offset && gitBlob(inverseText)===im.full_git_blob && im.full_git_blob==="c8588e20e5166f38adc5b96f976763ecd13e01c5");
  const inv=JSON.parse(inverseText),old=inv.before,newer=inv.after;
  check("source identities",gitBlob(old)===inv.before_git_blob && inv.before_git_blob==="a1e3f417cfde612cce04f7634c3698af9a5e6f7c" && gitBlob(newer)===inv.after_git_blob && inv.after_git_blob==="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b");
  check("exact two-stage scope",inv.stages.length===2 && inv.stages[0].before==="<;> decide" && inv.stages[0].after==="<;> decide +kernel" && inv.stages[0].occurrences===11824 && inv.stages[1].before===":= by decide\n" && inv.stages[1].after===":= by decide +kernel\n" && inv.stages[1].occurrences===2);
  function positions(s,n){const p=[];let q=0;while((q=s.indexOf(n,q))>=0){p.push(q);q+=n.length;}return p;}
  function applyAt(s,needle,replacement,ps){
    let cursor=0;const out=[];
    for(const p of ps){if(p<cursor||s.slice(p,p+needle.length)!==needle)throw Error("Invalid replacement position");out.push(s.slice(cursor,p),replacement);cursor=p+needle.length;}
    out.push(s.slice(cursor));return out.join("");
  }
  let s=old;
  for(const stage of inv.stages){
    check("stage "+stage.stage+" full positions",stage.position_unit==="JavaScript UTF-16 code units" && equal(positions(s,stage.before),stage.positions) && stage.positions.length===stage.occurrences);
    const next=applyAt(s,stage.before,stage.after,stage.positions);
    check("stage "+stage.stage+" forward identity",gitBlob(s)===stage.before_git_blob && gitBlob(next)===stage.after_git_blob);
    const ps=stage.positions.map((p,i)=>p+i*(stage.after.length-stage.before.length));
    check("stage "+stage.stage+" complete reverse",applyAt(next,stage.after,stage.before,ps)===s);
    s=next;
  }
  check("whole forward composition",s===newer);
  check("whole reverse composition",newer.replaceAll("decide +kernel","decide")===old);
  check("exact tactic and byte delta",(newer.match(/decide \+kernel/g)||[]).length===11826 && utf8(old).length===5762498 && utf8(newer).length===5857106 && newer.length-old.length===94608);
  function declarations(src){
    const re=/^(?:(?:private|protected)\s+)?(inductive|structure|def|abbrev|theorem)\s+([A-Za-z0-9_']+)/gm;
    const hits=[...src.matchAll(re)];
    return hits.map((m,i)=>({kind:m[1],name:m[2],start:m.index,body:src.slice(m.index,hits[i+1]?.index??src.length)}));
  }
  const od=declarations(old),nd=declarations(newer);
  check("all declaration identities",od.length===6959 && equal(od.map(x=>[x.kind,x.name]),nd.map(x=>[x.kind,x.name])));
  const ordinary=od.filter(x=>x.kind!=="theorem"),theorems=od.filter(x=>x.kind==="theorem"),byNew=new Map(nd.map(x=>[x.name,x]));
  check("all data and checker declaration bytes",ordinary.length===2971 && ordinary.every(x=>byNew.get(x.name).body===x.body),{declarations:ordinary.length});
  check("all theorem headers",theorems.length===3988 && theorems.every(x=>x.body.includes(":=")&&x.body.slice(0,x.body.indexOf(":="))===byNew.get(x.name).body.slice(0,byNew.get(x.name).body.indexOf(":="))),{theorems:theorems.length});
  check("all theorem proof changes confined",theorems.every(x=>byNew.get(x.name).body.replaceAll("decide +kernel","decide")===x.body));
  const termOld=ordinary.flatMap(x=>x.body.match(/\bdecide\b/g)||[]);
  check("four term-level decide filters untouched",termOld.length===4);
  const options=src=>src.split("\n").filter(x=>/^set_option\b/.test(x));
  check("all source options exact",equal(options(old),options(newer)) && equal(options(old),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 64000000"]));
  check("all imports namespace and command tails exact",old.slice(0,od[0].start)===newer.slice(0,nd[0].start) && equal(old.match(/^#(?:check|print).*/gm),newer.match(/^#(?:check|print).*/gm)));
  const api=JSON.parse(d.api),endpoint=api.selected_endpoint;
  const oldEndpoint=topDecl(old,"five_row_residual_finite_certificate");
  check("complete selected certificate proof exact",oldEndpoint===topDecl(newer,"five_row_residual_finite_certificate"));
  check("complete public zero-argument twelve-clause type",endpoint.explicit_argument_count===0 && endpoint.complete_result_conjuncts===12 && endpoint.full_public_type.split("∧").length===12 && oldEndpoint.startsWith(endpoint.full_public_type+" := by") && endpoint.result_type===endpoint.full_public_type.split(":\n")[1].trim());
  const example=d.audit.slice(d.audit.indexOf("example :")+"example :".length,d.audit.indexOf(" := by")).trim();
  check("complete imported example and axiom audit",example===endpoint.result_type && d.audit.includes("exact five_row_residual_finite_certificate") && d.audit.includes("#print axioms "+endpoint.name));
  check("source remains no-hole no-native-axiom",!/\b(sorry|admit|native_decide|axiom)\b/.test(newer) && !newer.includes("+native") && !newer.includes("Lean.ofReduceBool"));
  check("canonical lexical guard remains intact",d.parser.includes("sorry|admit|native_decide") && d.parser.includes("elab_rules|elab|#eval") && !d.parser.includes("+kernel") && !/\b(run_cmd|run_elab|run_meta|addDecl|addAndCompile|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab)\b|#eval/.test(newer));
  check("official config supports kernel switch",d.init_tactics.includes("kernel : Bool := false") && d.init_tactics.includes("native : Bool := false") && d.init_tactics.includes("the default mode reduces twice"));
  check("official kernel branch separate from native",d.elaborator.includes("if cfg.kernel && cfg.native then") && d.elaborator.includes("if cfg.native then\n      elabNativeDecideCore tacticName expectedType\n    else if cfg.kernel then\n      doKernel expectedType\n    else\n      doElab expectedType"));
  const kernel=d.elaborator.slice(d.elaborator.indexOf("  doKernel (expectedType"),d.elaborator.indexOf("  diagnose {α"));
  check("official kernel proof is checked and cached",kernel.includes("mkDecideProof expectedType") && kernel.includes("mkAuxLemma lemmaLevels expectedType pf") && kernel.includes("return mkConst lemmaName") && !kernel.includes("elabNativeDecideCore"));
  check("official default reduction distinguished",d.elaborator.includes("withAtLeastTransparency .default <| whnf s") && d.elaborator.includes("we let the kernel recompute it during type checking"));
  const records=[];
  for(const [i,line] of d.log.split("\n").entries()){const k=line.indexOf("{");if(k<0)continue;try{records.push({line:i+1,data:JSON.parse(line.slice(k))});}catch{}}
  const stages=records.filter(x=>x.data.schema==="p196-owned-streamed-stage-v1").map(x=>x.data.step);
  check("only rules and first provisional build",stages.length===2 && stages[0].command.includes("--rules-only") && stages[0].returncode===0 && stages[0].status==="PASSED" && equal(stages[1].command,["lake","build",api.module]));
  const failed=stages[1],tail=failed.diagnostic_tail_utf8_replacement_view;
  check("exact failure codes and message",failed.status==="FAILED" && failed.returncode===1 && tail.includes("Stack overflow detected. Aborting.\nerror: Lean exited with code 134") && d.log.includes("Process completed with exit code 1."));
  const elapsed=(Date.parse(failed.finished_utc)-Date.parse(failed.started_utc))/1000;
  check("measured elapsed not outer timeout",elapsed===1087 && elapsed<1790 && failed.returncode!==124 && !tail.includes("exited with code 124"),{seconds:elapsed});
  check("raw log identity distinct from tail view",failed.raw_log_identity.bytes===27592 && failed.raw_log_identity.computed_git_blob==="5da43f542e85a1924446f48883cf3dff209c01e5" && failed.raw_log_identity.sha256==="4c0f8abe8a95a64cbf70a87fdf42bf6240712d8f59ab59dba3f609ca9b4f9270" && tail.length===7980);
  const receipt=records.find(x=>x.data.schema==="p196-owned-streamed-failure-v1").data.receipt;
  check("actual receipt claims no acceptance",receipt.status==="FAILED_OR_INTERRUPTED_NO_ACCEPTANCE" && receipt.mathematical_acceptance_claim===false && receipt.pending_keys_created_by_wrapper===0 && receipt.steps.length===2);
  check("original exact source/run log bound",receipt.source_commit==="3b6508a2213406f5669c73d72f2217643e8fc541" && d.log.includes("51928242777"));
  const host=JSON.parse(d.host),manifest=JSON.parse(d.manifest);
  const target=host.source_targets.find(x=>x.module===api.module);
  check("actual failed source and imported audit pins",target.source_git_blob===inv.before_git_blob && target.audit.git_blob===required.audit && equal(target.audit.explicit_arguments,[0]) && target.provisional_build===true);
  check("unchanged native inventory",host.source_targets.length===13 && host.scope.reused_modules===5 && host.scope.reused_products===35 && host.scope.remaining_builds===8 && host.scope.first_replays===13 && host.scope.full_endpoints===20 && host.scope.explicit_arguments===373 && host.scope.final_products===357);
  check("unchanged resource limits",manifest.resource_limits.restore_wall_seconds===300 && manifest.resource_limits.native_wall_seconds===1800 && manifest.resource_limits.native_cpu_seconds===1800 && manifest.resource_limits.virtual_memory_kib===8388608 && manifest.resource_limits.imported_audit_wall_seconds===900 && manifest.resource_limits.audit_file_wall_seconds===60 && manifest.resource_limits.lean_num_threads===1);
  const collector=records.find(x=>x.data.copied_files===19995).data;
  const pins=records.find(x=>x.data.pins&&x.data.source_commit===receipt.source_commit).data.pins;
  check("actual collector zero custody errors",collector.copied_files===19995 && collector.missing.length===61 && collector.custody_errors.length===0);
  function products(module){
    const p=module.replaceAll(".","/");
    return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(s=>"lean/.lake/build/lib/lean/"+p+s).concat(["lean/.lake/build/ir/"+p+".c","lean/.lake/build/ir/"+p+".c.hash"]);
  }
  const missing=new Set(collector.missing),inventory=host.source_targets.map(t=>({module:t.module,reused:t.reused_pending_product_set,missing:products(t.module).filter(p=>missing.has(p))}));
  check("five retained seven-product inventories",inventory.filter(x=>x.reused).length===5 && inventory.filter(x=>x.reused).every(x=>x.missing.length===0));
  check("eight pending sets entirely missing",inventory.filter(x=>!x.reused).length===8 && inventory.filter(x=>!x.reused).every(x=>x.missing.length===7));
  const productsMissing=inventory.flatMap(x=>x.missing),other=collector.missing.filter(x=>!productsMissing.includes(x));
  check("exact 56 product plus five receipt partition",productsMissing.length===56 && other.length===5 && other.some(x=>x.endsWith("-acceptance.json")) && other.some(x=>x.endsWith("-full-imported-audits.json")) && other.some(x=>x.endsWith("-compiled-prefix-after.json")) && other.some(x=>x.endsWith("-verification.json")) && other.some(x=>x.endsWith("-verification.log")));
  const ledger=pins["lean/.lake/kernel-replay-ok.json"];
  check("genuine saved ledger identity only",ledger.bytes===6535 && ledger.computed_git_blob==="4e6549d572829c80184a6505df0ac37a6a87938a" && ledger.sha256==="42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972");
  const diagnosis=JSON.parse(d.diagnosis);
  check("diagnosis distinguishes unknown failure subphase",diagnosis.actual_failure.source_line_or_tactic_location===null && diagnosis.actual_failure.overflow_subphase===null && diagnosis.actual_failure.timeout===false && diagnosis.actual_failure.tail_view===tail);
  check("no claimed final binary/stat verification",diagnosis.retention.raw_bytes_or_final_stat_comparison.includes("not a new binary validation"));
  const shape=JSON.parse(d.shape);
  check("independent bounded shape evidence pinned",shape.inputs.five.git_blob===inv.before_git_blob && shape.inputs.double.git_blob==="dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338" && shape.status==="SOURCE_STRUCTURE_ONLY_NO_HOTSPOT_IDENTIFIED");
  check("independent equal-depth qualification",shape.results.five.maximum_tree_alias_levels===11 && shape.results.double.maximum_tree_alias_levels===11 && shape.results.five.maximum_literal_tree_nodes===8 && shape.results.double.maximum_literal_tree_nodes===8 && shape.results.five.maximum_tree_parenthesis_depth===4 && shape.results.double.maximum_tree_parenthesis_depth===4 && shape.limits.unobserved_hotspot_claim===false);
  check("larger source workload is not a runtime location",shape.results.five.tactic_semicolon_decide===11824 && shape.results.double.by_decide===1510 && shape.limits.finite_transition_enumerations===0 && shape.limits.native_invocations===0);
  check("candidate remains explicitly uncompiled",api.status==="UNCOMPILED_MITIGATION_NOT_NATIVE_ACCEPTANCE" && api.historical_failure.source_location_reported===false && api.historical_failure.elaborator_or_kernel_or_compiler_subphase_reported===false && api.modification.new_census===0 && api.modification.new_axiom_requested===false);
  check("no delegated forbidden actions",Object.values(fixture.actions).every(x=>x===0) && Object.values(diagnosis.actions).every(x=>x===0));
  return {
    schema:"p196-original233-kernel-mitigation-author-result-v1",
    status:"SOURCE_ONLY_PASS_UNCOMPILED_MITIGATION",
    passed:checks.length,failed:0,checks,
    selected_source:inv.after_git_blob,original_source:inv.before_git_blob,
    source_stages:2,tactic_positions:11826,
    preserved_declarations:6959,preserved_theorem_headers:3988,
    preserved_data_and_checker_declarations:2971,
    observed_failure:{lean_exit:134,lake_exit:1,wrapper_exit:1,elapsed_seconds:elapsed,timeout:false,subphase:null},
    pending:{compilation:true,kernel_replays:true,full_imported_audits:true,mitigation_effect:true},
    actions:{native:0,provider:0,archive:0,ref:0,census:0}
  };
}
