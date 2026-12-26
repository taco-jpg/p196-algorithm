function verifyCorridor22Recovery285Source(I) {
  const U = Function(I.utility.source + "\nreturn P196RawDataBytes;")();
  const checks = [], cache = new Map();
  const ident = s => {if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
  const stable = x => x === null || typeof x !== "object" ? JSON.stringify(x) : Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" : "{" + Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",") + "}";
  const same=(a,b)=>stable(a)===stable(b);
  const count=(s,x)=>s.split(x).length-1;
  function check(name,ok,detail){if(!ok)throw Error("FAILED: "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  function getFns(s) {
    const ms=[...s.matchAll(/^def (\w+)\(/gm)];
    return Object.fromEntries(ms.map((m,i)=>{
      let end=ms[i+1]?.index??s.indexOf("\nif __name__",m.index);
      if(end<0)end=s.length;
      let body=s.slice(m.index,end).trimEnd()+"\n";
      if(m[1]==="_load_local"){const at=body.indexOf("\n\n\na = _load_local");if(at>=0)body=body.slice(0,at).trimEnd()+"\n";}
      if(m[1]==="load_pinned"){const at=body.indexOf("\n\n\nc = load_pinned");if(at>=0)body=body.slice(0,at).trimEnd()+"\n";}
      return [m[1],body];
    }));
  }
  function directPaths(source,root,value,label){
    const re=new RegExp("\\b"+root+"((?:\\[\\\"[^\\\"]+\\\"\\])+)","g"),seen=new Set();
    for(const m of source.matchAll(re)){
      const keys=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]),id=keys.join(".");
      if(seen.has(id))continue;seen.add(id);
      let v=value;
      for(const k of keys){check(label+"."+id,v!==null&&typeof v==="object"&&Object.prototype.hasOwnProperty.call(v,k));v=v[k];}
    }
    return seen.size;
  }
  function outerKeys(source,startText){
    const at=source.indexOf(startText);if(at<0)throw Error("Constructor absent "+startText);
    let i=source.indexOf("{",at),depth=0,quote=null,triple=false,keys=[];
    while(i<source.length){const ch=source[i];
      if(quote){if(ch==="\\"){i+=2;continue;}const q=triple?quote.repeat(3):quote;if(source.slice(i,i+q.length)===q){i+=q.length;quote=null;continue;}i++;continue;}
      if(ch==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}
      if(ch==='"'||ch==="'"){
        if(depth===1){const m=source.slice(i).match(/^"([^"]+)"\s*:/);if(m)keys.push(m[1]);}
        quote=ch;triple=source.slice(i,i+3)===ch.repeat(3);i+=triple?3:1;continue;
      }
      if("{[(".includes(ch))depth++;
      if("}])".includes(ch)){depth--;if(depth===0)return keys;}
      i++;
    }throw Error("Unclosed constructor");
  }

function lexical(s) {
    const stack=[]; let i=0; const pairs={")":"(","]":"[","}":"{"};
    while(i<s.length) {
      const ch=s[i];
      if(ch==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}
      if(ch==='"'||ch==="'"){
        const triple=s.slice(i,i+3)===ch.repeat(3),q=triple?ch.repeat(3):ch;i+=q.length;let closed=false;
        while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s.slice(i,i+q.length)===q){i+=q.length;closed=true;break;}if(!triple&&s[i]==="\n")throw Error("Newline in Python short string");i++;}
        if(!closed)throw Error("Unclosed Python string");continue;
      }
      if("([{".includes(ch))stack.push(ch);
      if(")]}".includes(ch)&&stack.pop()!==pairs[ch])throw Error("Unbalanced Python delimiter");
      i++;
    }
    return stack.length===0;
  }
function pyData(source, env) {
    const tokens=[];let i=0;
    while(i<source.length){
      if(/\s/.test(source[i])){i++;continue;}
      const rest=source.slice(i);let m;
      if(source[i]==='"'){m=rest.match(/^"(?:\\.|[^"\\])*"/);if(!m)throw Error("Data string token");tokens.push({type:"literal",value:JSON.parse(m[0])});i+=m[0].length;continue;}
      if((m=rest.match(/^\d+/))){tokens.push({type:"literal",value:Number(m[0])});i+=m[0].length;continue;}
      if((m=rest.match(/^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*/))){tokens.push({type:"name",value:m[0]});i+=m[0].length;continue;}
      if("{}[]():,+".includes(source[i])){tokens.push({type:source[i],value:source[i]});i++;continue;}
      throw Error("Unsupported static data token: "+rest.slice(0,35));
    }
    let at=0;const peek=()=>tokens[at]?.type, take=t=>{const v=tokens[at++];if(v?.type!==t)throw Error("Expected data "+t);return v.value;};
    function value() {
      let out;
      if(peek()==="{"){take("{");out={};while(peek()!=="}"){const k=take("literal");take(":");if(Object.prototype.hasOwnProperty.call(out,k))throw Error("Duplicate static key");out[k]=expr();if(peek()!==",")break;take(",");}take("}");}
      else if(peek()==="["){take("[");out=[];while(peek()!=="]"){out.push(expr());if(peek()!==",")break;take(",");}take("]");}
      else if(peek()==="literal")out=take("literal");
      else if(peek()==="name"){
        const name=take("name");
        if(name==="None")out=null;else if(name==="True")out=true;else if(name==="False")out=false;
        else if(peek()==="("){take("(");const arg=expr();take(")");if(name==="copy.deepcopy")out=JSON.parse(JSON.stringify(arg));else if(name==="list")out=Array.isArray(arg)?arg.slice():Object.keys(arg);else throw Error("Unsupported static call "+name);}
        else {if(!Object.prototype.hasOwnProperty.call(env,name))throw Error("Unknown static data name "+name);out=env[name];}
      } else throw Error("Expected static value");
      while(peek()==="["){take("[");const k=expr();take("]");out=out[k];}
      return out;
    }
    function expr(){let out=value();while(peek()==="+"){take("+");out=out+value();}return out;}
    const result=expr();if(at!==tokens.length)throw Error("Trailing static data tokens");return result;
  }
function leanBinders(header) {
    let depth=0,end=-1;
    for(let i=0;i<header.length;i++){if("({[".includes(header[i]))depth++;else if(")}]".includes(header[i]))depth--;else if(header[i]===":"&&depth===0){end=i;break;}}
    if(end<0)throw Error("No Lean result delimiter");
    return [...header.slice(0,end).matchAll(/\(([A-Za-z0-9_ \t\n]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  }



  check("immutable byte utility",ident(I.utility.source).computed_git_blob===I.utility.pin&&I.utility.pin==="61094a018a439ca09337395e61977ffd1612c009");
  check("source-only operations",Object.values(I.operations).every(x=>x===0)&&!I.static_parse.python_executed&&!I.static_parse.ast_executed);
  check("future authority unbound",Object.values(I.current_runtime).every(x=>x===null||x===false));
  check("unacquired binary qualification",!I.baseline_authority.original285_binding_body_read&&!I.baseline_authority.compiled_cache_product_bytes_read&&!I.baseline_authority.genuine_ledger_body_read);
  const inv=I.inverse,F={},B={},identities={},selected=Object.keys(I.inventory.files);
  check("complete18 pairs and16 selected files",inv.file_count===18&&inv.selected_runtime_file_count===16&&inv.files.length===18&&selected.length===16&&new Set(inv.files.map(x=>x.name)).size===18);
  for(const [pin,row] of Object.entries(inv.source_pool))check("literal byte pool "+pin,same(ident(row.text),row.record)&&pin===row.record.computed_git_blob);
  function replay(pair,label){
    let text=inv.source_pool[pair.before_file].text;
    for(const st of pair.stages){
      const a=inv.source_pool[st.before_ref].text,b=inv.source_pool[st.after_ref].text;
      if(ident(text).computed_git_blob!==st.before_file||text.slice(st.offset_utf16,st.offset_utf16+a.length)!==a)throw Error("Forward "+label);
      text=text.slice(0,st.offset_utf16)+b+text.slice(st.offset_utf16+a.length);
      if(ident(text).computed_git_blob!==st.after_file)throw Error("Forward identity "+label);
    }
    check("complete forward "+label,text===inv.source_pool[pair.after_file].text);
    const result=text;
    for(const st of [...pair.stages].reverse()){
      const a=inv.source_pool[st.before_ref].text,b=inv.source_pool[st.after_ref].text;
      if(text.slice(st.offset_utf16,st.offset_utf16+b.length)!==b)throw Error("Inverse "+label);
      text=text.slice(0,st.offset_utf16)+a+text.slice(st.offset_utf16+b.length);
    }
    check("complete inverse "+label,text===inv.source_pool[pair.before_file].text);
    return result;
  }
  let stages=0;
  for(const pair of inv.files){
    F[pair.name]=replay(pair,pair.name);B[pair.name]=inv.source_pool[pair.before_file].text;
    identities[pair.name]=ident(F[pair.name]);stages+=pair.stages.length;
    check("selected versus historical "+pair.name,pair.selected===selected.includes(pair.name));
    if(pair.selected){const pin=I.inventory.files[pair.name];check("published current identity "+pair.name,pin.git_blob===identities[pair.name].computed_git_blob&&pin.bytes===identities[pair.name].bytes&&pin.sha256===identities[pair.name].sha256&&pin.readback===true);}
    if(pair.name.endsWith(".py"))check("source lexical boundary "+pair.name,lexical(F[pair.name]));
  }
  check("complete33 main stages",stages===33&&inv.stage_count===33&&inv.position_count===33);
  for(const d of inv.component_derivations)replay(d,d.label);
  check("complete78 component positions",inv.component_derivations.length===3&&inv.component_derivation_stage_count===78&&inv.component_derivations.reduce((n,x)=>n+x.stages.length,0)===78);
  check("historical fetch provider excluded from runtime",!selected.includes("fetch_original279.py")&&!selected.includes("original279-provider.json")&&F["fetch_original279.py"]===B["fetch_original279.py"]&&F["original279-provider.json"]===B["original279-provider.json"]);
  check("NULL baseline correctly qualified",inv.files.find(x=>x.name==="candidate-inputs.json").origin==="preserved-inactive285/candidate-inputs.json");
  const C=JSON.parse(F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const BC=JSON.parse(B["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const S=JSON.parse(F["original285-spec.json"]),PS=JSON.parse(F["original279-spec.json"]),M=JSON.parse(F["candidate-inputs.json"]),R=JSON.parse(F["Registry.json"]);
  const core=F["restore_inputs.py"],A=F["original285_authority.py"],P=F["original279_authority.py"],fetch=F["fetch_original285.py"],collector=F["collect_evidence.py"],preflight=F["preflight.py"],runner=F["run_imported_audits.py"],workflow=F["workflow.yml"],inputs=F["corridor_inputs.py"];
  const CF=getFns(core),AF=getFns(A),PF=getFns(P),FF=getFns(fetch),CO=getFns(collector),IF=getFns(inputs),oldCF=getFns(B["restore_inputs.py"]),oldPF=getFns(B["original279_authority.py"]);
  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/)[1]);
  const env={...C,SPEC:S,"a.p.SPEC":PS,HELPER_BLOBS:helpers,restorer_blob:identities["restore_inputs.py"].computed_git_blob,base_commit:null};
  const derived=pyData(CF.expected_manifest.slice(CF.expected_manifest.indexOf("    return ")+11).trim(),env);
  check("all78 manifest fields source-derived",Object.keys(M).length===78&&same(derived,M));
  check("exact13 helper map",Object.keys(helpers).length===13&&same(helpers,M.helper_blobs)&&!Object.hasOwn(helpers,"fetch_original279.py")&&!Object.hasOwn(helpers,"original279-provider.json"));
  for(const [name,pin]of Object.entries(helpers))check("current helper identity "+name,selected.includes(name)&&identities[name].computed_git_blob===pin);
  check("scope22/one build/22FIRST/full24/382/252to259",same([M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_compiled_cache_modules,M.expected_compiled_cache_products,M.expected_protected_modules,M.expected_protected_products,M.expected_installed_files_including_genuine_ledger,M.expected_fresh_products,M.expected_new_build_products,M.expected_final_products],[22,1,22,24,382,15,105,21,147,36,252,253,154,7,259]));
  check("current NULLs and compiler bounds",M.base_commit===null&&Object.values(M.current_runtime_authority).every(v=>v===null||v===false)&&Object.values(S.future_runtime).every(v=>v===null||v===false)&&M.compiler_observation_contract.timeout_seconds===30);
  check("no accepted historical semantic reexecution",M.historical_semantic_controller_calls===0&&M.original_proof_reexecution_allowed===false&&S.admission_boundary!==undefined);
  check("accepted279 full specification unchanged",F["original279-spec.json"]===B["original279-spec.json"]);
  check("all18 accepted279 functions literal",Object.keys(PF).length===18&&same(Object.keys(PF),Object.keys(oldPF))&&Object.keys(PF).every(n=>PF[n]===oldPF[n]));
  check("accepted279 only primitive pin replacement",B["original279_authority.py"].replace('INPUTS_BLOB = "7ab97c3d41382256ec86432a29b9b3505957b267"','INPUTS_BLOB = "'+identities["corridor_inputs.py"].computed_git_blob+'"')===P);
  for(const n of ["_load_local","regular_bytes","require_bound_parent_spec","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","runtime_paths","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","measured_compiler","compiler_observation_record","validate_full_imported"])
    check("inherited CORE function exact "+n,CF[n]===oldCF[n]);
  check("CORE25 and outer13 full functions",Object.keys(CF).length===25&&Object.keys(AF).length===13);
  for(const n of ["Registry.json","run_imported_audits.py","check.py"])check("unchanged ordinary current file "+n,F[n]===B[n]);
  check("explicit current bootstrap pins",inputs.includes('CONSTANTS_BLOB = "'+identities["target_constants.py"].computed_git_blob+'"')&&core.includes('INPUTS_BLOB = "'+identities["corridor_inputs.py"].computed_git_blob+'"'));
  check("outer accepted reader and spec pins",A.includes('PARENT_BLOB = "'+identities["original279_authority.py"].computed_git_blob+'"')&&A.includes('SPEC_BLOB = "'+identities["original285-spec.json"].computed_git_blob+'"'));
  check("fetch and collector explicit outer pin",[fetch,collector].every(x=>x.includes('AUTHORITY_BLOB = "'+identities["original285_authority.py"].computed_git_blob+'"')));
  check("only three prior constants change",same(Object.keys(BC).filter(k=>!same(BC[k],C[k])),["APPLICATION_BLOBS","APPLICATION_SOURCE_INPUTS","APPLICATION_SOURCE_GRAPH"]));
  check("sole source repair exact",I.source_cohort.original_failed_source.replace("NormalizationBridge.outer_large_overflow","OverflowNormalizationNine.outer_large_overflow")===I.source_cohort.sources.find(r=>r.module===C.APPLICATION_NEW_BUILD_MODULES[0]).raw);


  const modules=C.APPLICATION_MODULES,endpoints=C.APPLICATION_AUDITS,cacheModules=C.APPLICATION_COMPILE_CACHE_MODULES,failed=C.APPLICATION_NEW_BUILD_MODULES[0];
  const sourceMap=Object.fromEntries(I.source_cohort.sources.map(x=>[x.module,x])),auditMap=Object.fromEntries(I.source_cohort.audits.map(x=>[x.module,x]));
  check("historical cohort and effective repair explicit",I.source_cohort.historical_index==="f24198ad9565e148c9fbc547089f721815c69455"&&I.source_cohort.independent_index==="2c77ae12397cd69a39efc6b57b2e2142f2d0507f"&&I.source_cohort.selected_repair_peer==="175d907e4d3f6806f2343069c99dc06e1dae8f65");
  check("source-only mathematics unchanged",I.source_cohort.new_mathematical_proofs===0&&I.source_cohort.registry_unchanged===true&&Object.keys(sourceMap).length===35&&Object.keys(auditMap).length===22);
  check("22 source and24 endpoint uniqueness",modules.length===22&&new Set(modules).size===22&&endpoints.length===24&&new Set(endpoints).size===24);
  check("all24 exact arities total382",same(endpoints.map(e=>C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[24,9,22,9,10,30,13,22,20,9,20,19,9,21,9,13,11,13,20,9,24,13,20,13])&&endpoints.reduce((n,e)=>n+C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e],0)===382);
  for(const name of ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_AUDIT_DELIMITERS","APPLICATION_SOURCE_DELIMITERS"])
    check("all24 complete endpoint keys "+name,same(Object.keys(C[name]).sort(),[...endpoints].sort())&&same(C[name],BC[name]));
  const rank=new Map(C.APPLICATION_COMPILE_CLOSURE.map((m,i)=>[m,i]));let edges=0;const imported=new Set();
  for(const row of I.source_cohort.sources){
    check("whole selected source "+row.module,same(ident(row.raw),row.record));
    const imports=[...row.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    check("literal import list "+row.module,same(imports,row.imports));
    for(const dep of imports)if(dep.startsWith("P196.")){
      check("project dependency "+row.module+" -> "+dep,rank.has(dep)&&rank.get(dep)<rank.get(row.module));edges++;
      if(!modules.includes(dep))imported.add(dep);
    }
  }
  check("complete35/51 mathematical graph",rank.size===35&&edges===51&&imported.size===13&&same([...imported].sort(),[...C.APPLICATION_IMPORTED_MODULES].sort()));
  check("two additional accepted custody sources remain",C.APPLICATION_ACCEPTED_MODULES.length===15&&C.APPLICATION_ACCEPTED_MODULES.filter(m=>!rank.has(m)).length===2&&C.APPLICATION_SOURCE_GRAPH.length===37);
  const registry=R[C.APPLICATION_PROJECT];
  check("unchanged registry full22 order and24 endpoint map",same(Object.keys(R),[C.APPLICATION_PROJECT])&&same(registry.roots,modules)&&same(registry.modules,modules)&&same(registry.endpoints,endpoints)&&same(registry.endpoint_modules,Object.fromEntries(modules.flatMap(m=>C.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
  for(const row of C.APPLICATION_SOURCE_GRAPH){
    check("canonical graph source path "+row.module,row.path==="lean/"+row.module.replaceAll(".","/")+".lean");
    if(sourceMap[row.module])check("graph selected byte identity "+row.module,row.git_blob===sourceMap[row.module].record.computed_git_blob&&row.bytes===sourceMap[row.module].record.bytes&&same(row.imports,sourceMap[row.module].imports));
  }
  for(const [i,module]of modules.entries()){
    const src=sourceMap[module],row=C.APPLICATION_SOURCE_INPUTS[i],ar=C.APPLICATION_IMPORTED_AUDIT_INPUTS[i],audit=auditMap[module];
    check("target path and bytes "+module,row.module===module&&row.git_blob===src.record.computed_git_blob&&row.bytes===src.record.bytes&&row.canonical_path==="lean/"+module.replaceAll(".","/")+".lean"&&(module===failed?row.path==="research/checkpoints/serotine90-zero-gap-predecessor/source35-next-growing-output/native285-helper-repair/ZeroGapActualSource35NextGrowingOutput.lean.txt":row.path===BC.APPLICATION_SOURCE_INPUTS[i].path));
    check("full imported audit identity "+module,same(ident(audit.raw),audit.record)&&ar.module===module&&ar.git_blob===audit.record.computed_git_blob&&ar.bytes===audit.record.bytes&&ar.path===audit.path);
    check("full imported example scope "+module,[...audit.raw.matchAll(/^example\b/gm)].length===ar.endpoints.length&&ar.full_example_headers.length===ar.endpoints.length&&ar.explicit_arguments.length===ar.endpoints.length&&ar.proof_delimiters.length===ar.endpoints.length);
    for(const [j,e]of C.APPLICATION_ENDPOINTS[module].entries()){
      const header=C.APPLICATION_PUBLIC_TYPES[e],delimiter=C.APPLICATION_SOURCE_DELIMITERS[e],ah=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("full public header "+e,header===BC.APPLICATION_PUBLIC_TYPES[e]&&delimiter===":= by"&&count(src.raw,header+delimiter)===1);
      check("full result and arity "+e,C.APPLICATION_RESULT_TYPES[e]===BC.APPLICATION_RESULT_TYPES[e]&&leanBinders(header).length===C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]);
      check("full imported literal boundary "+e,ar.endpoints[j]===e&&ar.full_example_headers[j]===ah&&ar.proof_delimiters[j]===C.APPLICATION_AUDIT_DELIMITERS[e]&&ar.explicit_arguments[j]===C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]&&count(audit.raw,ah+ar.proof_delimiters[j])===1);
    }
  }
  for(const support of C.APPLICATION_SUPPORT_LITERALS)check("support literal "+support.name,support.full_literal.length>20&&support.matching_source_modules.length>0&&support.matching_source_modules.every(m=>sourceMap[m].raw.includes(support.full_literal)));
  const paths=m=>{const p=m.replaceAll(".","/"),base="lean/.lake/build/lib/lean/"+p,ir="lean/.lake/build/ir/"+p;return[base+".olean",base+".olean.hash",base+".ilean",base+".ilean.hash",ir+".c",ir+".c.hash",base+".trace"];};
  const setSame=(a,b)=>same([...a].sort(),[...b].sort());
  check("21 cache plus repaired leaf partition",C.APPLICATION_NEW_BUILD_MODULES.length===1&&failed==="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput"&&same(cacheModules,modules.filter(m=>m!==failed)));
  check("147 exact cache product paths",C.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS.length===147&&setSame(C.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS,cacheModules.flatMap(paths)));
  check("7 exact repaired absent paths",C.APPLICATION_NEW_BUILD_PRODUCT_PATHS.length===7&&setSame(C.APPLICATION_NEW_BUILD_PRODUCT_PATHS,paths(failed)));
  check("252 exact protected input paths",C.APPLICATION_PROTECTED_MODULES.length===36&&C.APPLICATION_PROTECTED_PRODUCT_PATHS.length===252&&setSame(C.APPLICATION_PROTECTED_MODULES,[...C.APPLICATION_ACCEPTED_MODULES,...cacheModules])&&setSame(C.APPLICATION_PROTECTED_PRODUCT_PATHS,[...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS]));
  check("259 exact final product union",C.APPLICATION_RETAINED_PRODUCT_PATHS.length===105&&C.APPLICATION_FRESH_PRODUCT_PATHS.length===154&&new Set([...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_FRESH_PRODUCT_PATHS]).size===259&&new Set([...C.APPLICATION_PROTECTED_PRODUCT_PATHS,...C.APPLICATION_NEW_BUILD_PRODUCT_PATHS]).size===259);
  for(const m of cacheModules)check("cache has no dependency on failed leaf "+m,sourceMap[m].imports.every(dep=>dep==="Std"||C.APPLICATION_ACCEPTED_MODULES.includes(dep)||cacheModules.includes(dep)));
  check("cache status stays pending before actual FIRST",M.compiled_cache_authority==="WHOLE285_BOUND_BYTES_AND_SAME_SOURCE_GRAPH;NO_PRIOR_ACCEPTANCE"&&C.CACHE_REUSE_SCOPE.failed_products_admitted===0&&same(C.CACHE_REUSE_SCOPE,S.current_scope));


  for(const [name,row]of Object.entries(I.raw_evidence))check("complete raw evidence identity "+name,same(ident(row.raw),row.record));
  const report=JSON.parse(I.raw_evidence.canonical.raw),intake=JSON.parse(I.raw_evidence.intake.raw),summary=JSON.parse(I.raw_evidence.collector.raw),oldManifest=JSON.parse(I.raw_evidence.actual_manifest.raw);
  const losslessIntake=U.parseLosslessJSON(I.raw_evidence.intake.raw).value;
  check("exact285 raw report pin",I.raw_evidence.canonical.record.computed_git_blob==="e0f4c7b44be2f2d25fcbdc1d4a33be8117fa5fe2"&&same(I.raw_evidence.canonical.record,S.historical.canonical_report));
  check("exact285 raw intake pin",I.raw_evidence.intake.record.computed_git_blob==="6ad94503ca2a8a4c0fd22c7217415bb571b00d50"&&same(I.raw_evidence.intake.record,S.historical.intake));
  check("exact original collector summary pin",I.raw_evidence.collector.record.computed_git_blob==="55f83dcb28682faf99ff562a20a3845c7333b59c");
  check("bound285 manifest differs from inert only at base",same(oldManifest,{...JSON.parse(B["candidate-inputs.json"]),base_commit:S.parent.base_commit})&&same(ident(I.raw_evidence.actual_manifest.raw),S.historical.manifest_record));
  check("actual failed source and run bindings",S.parent.source_commit==="b36eb89c0e307a72a113fda418a4e5722a0d23ed"&&S.parent.source_tree==="d41d4990286ef0cf898d26245ccda6cfa5585f5f"&&S.parent.base_commit==="19efdc558725ef265f5e2a63e03f96a36b866a4c"&&S.parent.run_id===51995312297&&S.parent.job_id===160762692899&&S.parent.run_attempt===1&&S.parent.terminal_conclusion==="failure");
  check("sole285 exact artifact tuple",S.parent.artifact.id===17930293016&&S.parent.artifact.bytes===2432071468&&S.parent.artifact.sha256==="d3e8b62cb02ce8c6cecf1626da5f1c1b2dedef1a9aada7427dfe825f2bd3e352"&&S.repository==="taco-jpg/p196-algorithm");
  const provider=JSON.parse(F["original285-provider.json"]).artifacts;
  check("saved provider only one artifact",provider.length===1&&provider[0].id===S.parent.artifact.id&&provider[0].size_in_bytes===S.parent.artifact.bytes&&provider[0].name===S.parent.artifact.name&&provider[0].digest==="sha256:"+S.parent.artifact.sha256);
  check("reported401 payloads and12 missing are historical",summary.copied_files===S.parent.payload_files&&S.parent.payload_files===401&&S.parent.zip_files===402&&same(summary.binding,S.parent.binding)&&same(summary.missing,S.parent.missing)&&summary.missing.length===12&&same(summary.custody_errors,[])&&summary.original279_complete_zip_retained&&summary.current_parent_acquisitions===1&&summary.current_parent_acquisition_count_known&&same(summary.unverified_diagnostic_files,{}));
  check("whole279 selected only inside285",S.retained_inner.member==="original/original279.zip"&&same(S.retained_inner.artifact,PS.parent.artifact)&&S.retained_inner.record.bytes===2357792789&&S.retained_inner.record.sha256==="1ddb4e7c31b9b2bf93f059c052b8a9ecf2d904658b52f6793182e7d1b99a9e04"&&S.retained_inner.separate_provider_acquisitions===0&&S.retained_inner.kept_inside_whole285===true);
  check("rules pass and build fail only",report.status==="failed"&&same(report.errors,["lake build failed"])&&same(Object.keys(report.phases).sort(),["build","rules"])&&same(report.phases.rules,{status:"passed",errors:[]})&&report.phases.build.status==="failed"&&report.phases.build.returncode===1);
  check("exact observed unknown-identifier diagnostic",report.phases.build.diagnostic_tail.includes("ZeroGapActualSource35NextGrowingOutput.lean:247:4: unknown identifier 'NormalizationBridge.outer_large_overflow'")&&!Object.hasOwn(report.phases,"kernel_replay")&&!Object.hasOwn(report.phases,"axioms"));
  check("reported sorted scope preserved separately from registry order",same(report.requested_build_modules,[...modules].sort())&&same(intake.target_modules,modules)&&!same(report.requested_build_modules,intake.target_modules)&&same(report.requested_audit_projects,[C.APPLICATION_PROJECT]));
  check("raw original compiler/source controls",report.source_commit===S.parent.source_commit&&report.base===S.parent.base_commit&&report.compiler_version===C.COMPILER_VERSION&&report.toolchain===C.TOOLCHAIN&&report.mode==="changed"&&report.kernel_replay_batch_size===1&&same(report.allowed_axioms,[...C.AXIOMS].sort()));
  for(const m of modules){const raw=m===failed?I.source_cohort.original_failed_source:sourceMap[m].raw;check("actual285 historical source SHA "+m,report.source_modules_sha256[m]===ident(raw).sha256);}
  check("historical source graph preserved literally",same(S.historical.source_graph,BC.APPLICATION_SOURCE_GRAPH)&&same(S.historical.source_inputs,BC.APPLICATION_SOURCE_INPUTS)&&same(S.historical.audit_inputs,C.APPLICATION_IMPORTED_AUDIT_INPUTS.map(({module,path,git_blob,bytes})=>({module,path,git_blob,bytes}))));
  check("historical full24 maps remain literal",same(intake.requested_full_audits,endpoints)&&same(intake.explicit_argument_counts,C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&same(intake.full_public_types,C.APPLICATION_PUBLIC_TYPES)&&same(intake.full_result_types,C.APPLICATION_RESULT_TYPES));
  check("historical105 epoch and106 installations remain distinct",Object.keys(intake.installed_dependency_fingerprints).length===105&&Object.keys(intake.destinations).length===106&&intake.retained_modules===15&&intake.retained_products===105&&intake.installed_files_including_ledger===106&&same(intake.fresh_products_absent,C.APPLICATION_FRESH_PRODUCT_PATHS));
  check("all original105 byte records literal",same(intake.installed_original_product_records,C.ORIGINAL279_PRODUCTS)&&same(intake.accepted_module_keys,C.APPLICATION_ACCEPTED_KEYS));
  for(const [path,pin]of Object.entries(C.ORIGINAL279_PRODUCTS)){
    const fp=losslessIntake.installed_dependency_fingerprints[path];
    check("lossless old fingerprint "+path,same(Object.keys(fp).sort(),["bytes","ctime_ns","device","inode","mtime_ns","sha256","size"].sort())&&fp.bytes===pin.bytes&&fp.size===pin.bytes&&fp.sha256===pin.sha256&&fp.mtime_ns!==undefined&&fp.ctime_ns!==undefined);
  }
  check("genuine11937 baseline and absent Foundation preserved",same(intake.genuine_original279_ledger,C.ORIGINAL279_LEDGER)&&C.ORIGINAL279_LEDGER.bytes===11937&&C.ORIGINAL279_LEDGER.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43"&&intake.foundation_key_present_in_genuine_ledger===false&&same(intake.retained_native2_keys,C.NATIVE2_RETAINED_KEYS));
  check("historical protected sources bind current raw schema",same(S.historical.protected_sources,intake.protected_sources)&&Object.keys(intake.protected_sources.files).length===132);
  check("historical compiler receipt shape is exact",same(intake.compiler_observation_record,S.historical.compiler_observations["before-installation"])&&same(intake.acquisition.compiler_before_acquisition,S.historical.compiler_observations["before-acquisition"])&&same(Object.keys(intake.compiler_observation_record).sort(),["receipt","returncode","stderr","stdout","timeout_seconds"].sort()));
  check("historical failure does not manufacture acceptance",["accepted_input_compilations","accepted_input_replays","ledger_entries_synthesized","source_overwrites","historical_controller_calls"].every(k=>intake[k]===0)&&S.historical.original_kernel_replays===0&&S.historical.original_fresh_acceptance_claimed===false&&S.historical.original_ledger_entries_added===0);
  check("six failed products plus six later receipts absent",paths(failed).filter(p=>summary.missing.includes(p)).length===6&&summary.missing.filter(p=>!p.startsWith("lean/")).length===6&&S.historical.failed_partial_product.endsWith(".ilean")&&!summary.missing.includes(S.historical.failed_partial_product));
  check("no cache path belongs to failed leaf",!C.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS.some(p=>paths(failed).includes(p)||summary.missing.includes(p))&&same(S.historical.cache_modules,cacheModules)&&S.historical.cache_status==="COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT");
  const expectedBindingFields=[...AF.validate_binding.match(/expected_fields = \{([\s\S]*?)\n    \}/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
  check("exact285 binding constructor fields",setSame(expectedBindingFields,outerKeys(B["collect_evidence.py"],"    binding = {")));
  for(const [name,source]of Object.entries({outer:A,fetch,core,collector,workflow})){
    const masked=source.replaceAll("a.p.SPEC","OLD_SPEC").replaceAll("p.SPEC","OLD_SPEC");
    directPaths(masked,"SPEC",S,name+" current285 spec");
    directPaths(masked,"OLD_SPEC",PS,name+" retained279 spec");
  }
  directPaths(AF.validate_original285,"h",S.historical,"original285 historical contract");
  directPaths(AF.validate_original285,"parent",S.parent,"original285 parent contract");
  directPaths(AF.validate_original285,"report",report,"saved285 raw report");
  directPaths(AF.validate_original285,"intake",intake,"saved285 raw intake");
  directPaths(core,"manifest",M,"current complete manifest");
  directPaths(preflight,"manifest",M,"preflight complete manifest");
  directPaths(workflow,"manifest",M,"workflow complete manifest");
  directPaths(workflow,"parent",S.parent,"workflow carrier");
  check("old authority raw spec selected without current-carrier alias confusion",CF.expected_manifest.includes('a.p.SPEC["historical"]["root_acceptance"]')&&CF.expected_manifest.includes('a.p.SPEC["historical"]["independent_acceptance"]')&&CF.validate_current_canonical.includes('a.p.complete_report(report'));


  function attributes(source,alias){return [...new Set([...source.matchAll(new RegExp("\\b"+alias+"\\.([A-Za-z_]\\w*)","g"))].map(x=>x[1]))];}
  const exported=new Set([...Object.keys(AF),"p","c","t","require","regular_bytes","record","git_blob","parse_json","source_path","build_paths","owned_file_write","write_receipt","f","SPEC","SPEC_RAW"]);
  for(const [name,s]of Object.entries({core,fetch,collector}))for(const att of attributes(s,"a"))check(name+" actual outer alias "+att,exported.has(att));
  for(const att of attributes(core.replaceAll("a.p.","retained."),"retained"))check("CORE retained279 alias "+att,att==="SPEC"||Object.hasOwn(PF,att));
  const Cattrs=new Set([...Object.keys(C),...Object.keys(IF),"t","_relative","_stable","require"]);
  for(const [name,s]of Object.entries({core,outer:A,fetch,collector}))for(const att of attributes(s,"c"))check(name+" actual primitive alias "+att,Cattrs.has(att));
  const lookupKeys=(source,variable)=>[...new Set([...source.matchAll(new RegExp("\\b"+variable+'\\["([^"]+)"\\]',"g"))].map(x=>x[1]))];
  function keyContract(source,variable,keys,label){for(const key of lookupKeys(source,variable))check(label+"."+key,keys.includes(key));}
  const intakeKeys=outerKeys(CF.prepare_restore_admit,"        intake = {");
  keyContract(CF.validate_intake,"intake",intakeKeys,"current intake constructor");
  keyContract(CF.finish_after_and_check,"intake",intakeKeys,"current after intake");
  const authorityKeys=outerKeys(AF.authenticate_inputs,'    return {"_token"');
  for(const n of ["validate_acquisition","prepare_restore_admit","validate_intake","finish_after_and_check"])keyContract(CF[n],"authority",authorityKeys,n+" live authority");
  const cacheKeys=outerKeys(AF.validate_original285,'    return {"products"');
  keyContract(AF.authenticate_inputs,"cache",cacheKeys,"actual compiled-cache return");
  const selectionKeys=outerKeys(FF.main,"        selection = {");
  check("current selection exact constructor schema",setSame(selectionKeys,outerKeys(CF.validate_acquisition,"    expected_selection = {")));
  const receiptKeys=new Set(outerKeys(FF.main,"    receipt = {"));
  for(const m of FF.main.matchAll(/receipt\["([^"]+)"\]\s*=/g))receiptKeys.add(m[1]);
  for(const m of FF.main.matchAll(/receipt\.update\(\{/g))for(const k of outerKeys(FF.main.slice(m.index),"receipt.update({"))receiptKeys.add(k);
  keyContract(CF.validate_acquisition,"download",[...receiptKeys],"current download actual constructor");
  check("one current carrier and no old acquisition",M.original285_acquisitions===1&&M.original279_acquisitions===0&&M.current_parent_acquisitions===1&&M.old_original_provider_acquisitions===0&&M.separate_capsule_acquisitions===0);
  check("exact compiler phases and raw captures unchanged",CF.measured_compiler===oldCF.measured_compiler&&CF.compiler_observation_record===oldCF.compiler_observation_record&&same(S.compiler_observation,PS.compiler_observation)&&S.compiler_observation.phases.join(",")==="before-acquisition,before-installation,after-native");
  check("compiler before sole intake retained",workflow.indexOf("restore_inputs.py check_compiler")<workflow.indexOf("fetch_original285.py\n")&&FF.require_preacquisition_compiler===getFns(B["fetch_original279.py"]).require_preacquisition_compiler);
  check("outer member inventory and bytes complete",AF.inspect_carrier.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')&&AF.inspect_carrier.includes('read_small_member(z, members[name], binding["files"][name], remaining)')&&AF.inspect_carrier.includes("actual == wanted and len(actual) == 401")&&AF.inspect_carrier.includes("archive_identity(archive, remaining)"));
  check("complete local279 extraction remains original bytes",AF.stream_inner_member.includes("got == expected")&&AF.stream_inner_member.includes('target = p.runtime_paths()["zip_name"]')&&AF.stream_inner_member.includes("partial.replace(target)")&&AF.stream_inner_member.includes("O_EXCL")&&AF.stream_inner_member.includes("O_NOFOLLOW"));
  check("all285 raw source and compiler evidence required",AF.validate_original285.includes('for name, pin in h["protected_sources"]["files"].items()')&&AF.validate_original285.includes('current == row')&&AF.validate_original285.includes('historical_compiler_records(view)')&&AF.validate_original285.includes('ledger_raw == accepted["ledger_raw"]'));
  check("cache147 strictly complete and failed products rejected",AF.validate_binding.includes('set(t.APPLICATION_NEW_BUILD_PRODUCT_PATHS) & set(files)')&&AF.validate_original285.includes('len(names) == 7')&&AF.validate_original285.includes('len(cache_products) == 147')&&AF.validate_original285.includes('module not in accepted["ledger"]'));
  check("actual trace bytes and source closure bound",AF.validate_original285.includes('trace = parse_json(cache_products[trace_name]')&&AF.validate_original285.includes('item.get("level") not in ("error", "fatal")')&&AF.validate_original285.includes('"sorryAx" not in item')&&AF.validate_original285.includes('p.module_key_from_products(cache_products, module)')&&AF.validate_original285.includes('set(t.APPLICATION_ACCEPTED_MODULES) | set(h["cache_modules"])'));
  check("live token follows complete accepted and cache authentication",AF.authenticate_inputs.indexOf("p.authenticate_inputs")<AF.authenticate_inputs.indexOf("validate_original285")&&AF.authenticate_inputs.indexOf("validate_original285")<AF.authenticate_inputs.indexOf('"_token"')&&AF.require_live_authority.includes("_LIVE_AUTHORITY")&&AF.require_live_authority.includes('p.require_live_authority'));
  check("same live invocation permits only252 plusledger",CF.prepare_restore_admit.indexOf("a.authenticate_inputs")<CF.prepare_restore_admit.indexOf("install_exact(")&&CF.install_exact.includes("a.require_live_authority(authority)")&&CF.install_exact.includes("APPLICATION_PROTECTED_PRODUCT_PATHS")&&CF.prepare_restore_admit.includes("len(install) == 253"));
  check("initial154 and subsequent7 absence separately observed",CF.prepare_restore_admit.includes("initial_target_products_absent = c.require_fresh_products_absent(root)")&&CF.prepare_restore_admit.includes("c.require_new_build_products_absent(root)")&&CF.validate_intake.includes('intake["initial_target_products_absent"] == APPLICATION_FRESH_PRODUCT_PATHS')&&CF.validate_intake.includes('intake["fresh_products_absent"] == APPLICATION_NEW_BUILD_PRODUCT_PATHS'));
  check("new252 byte/stat epoch not historical105",CF.prepare_restore_admit.includes("fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)")&&CF.validate_intake.includes("fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)")&&CF.finish_after_and_check.includes('old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 252'));
  check("fresh parent authentication again after native",CF.finish_after_and_check.includes("authority = a.authenticate_inputs(root, remaining)")&&CF.finish_after_and_check.indexOf("a.authenticate_inputs")<CF.finish_after_and_check.indexOf("validate_intake"));
  check("all22 exact objects become FIRST only now",CF.validate_current_canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 22')&&CF.validate_current_canonical.includes('replay["accepted_module_keys"] == keys')&&CF.validate_current_canonical.includes('keys[m] for m in APPLICATION_COMPILE_CACHE_MODULES')&&CF.validate_current_canonical.includes('parent["cache_keys"]'));
  check("genuine old ledger plus only22 measured keys",CF.validate_current_canonical.includes('ledger == {**parent["ledger"], **keys}')&&CF.validate_current_canonical.includes("FOUNDATION not in parent")&&CF.validate_current_canonical.includes("FOUNDATION not in ledger"));
  check("24 full statements and final259 unchanged",CF.validate_full_imported===oldCF.validate_full_imported&&runner===B["run_imported_audits.py"]&&CF.validate_full_imported.includes('before == after == canonical["final_fingerprints"] and len(after) == 259'));
  check("one repaired build is stat-qualified",CF.validate_current_canonical.includes("ONLY7_REPAIRED_PRODUCTS_ABSENT_BEFORE_BUILD;252_ACCEPTED_AND_CACHE_PRODUCTS_PRESERVED")&&CF.finish_after_and_check.includes('"new_builds": 1')&&!CF.finish_after_and_check.includes('"new_builds": 22'));
  check("collector preserves current owner sources",CO.preserve_current.includes('entry["modules"]')&&CO.preserve_current.includes('manifest["helper_blobs"]'));
  check("failure-safe original ZIP link before expensive hash",CO.preserve_archive.indexOf("os.link(")>=0&&CO.preserve_archive.indexOf("os.link(")<CO.preserve_archive.indexOf("sha = hashlib.sha256()")&&CO.preserve_archive.includes("UNVERIFIED"));
  check("counter measured before bounded archive work",CO.main.indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<CO.main.indexOf('("whole_original_archive", preserve_archive)')&&collector.includes("CURRENT_ACQUISITIONS = None")&&CO.preserve_acquisition_accounting.includes('"current_parent_acquisitions"'));
  check("whole285 custody no inner ZIP duplication",CO.preserve_archive.includes("original/original285.zip")&&CO.main.includes('"loose_duplicate_inner_archives_preserved": False')&&CO.main.includes('"selected_raw_views_separately_preserved": []')&&CO.main.includes('"native_acceptance_claimed_by_collector": False'));
  check("collector original279 provider count never synthesized",CO.main.includes('"original285_acquisitions": CURRENT_ACQUISITIONS, "original279_acquisitions": 0')&&CO.main.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None'));


  const workflowPins=JSON.parse(workflow.match(/          pins = (\{[\s\S]*?\n          \})/)[1]);
  check("complete workflow current hash map",same(workflowPins,{...helpers,"restore_inputs.py":identities["restore_inputs.py"].computed_git_blob}));
  const pythonBlock=workflow.slice(workflow.indexOf("          import ast,"),workflow.indexOf("\n          PY")).split("\n").map(l=>l.startsWith("          ")?l.slice(10):l).join("\n");
  check("embedded source gate lexical boundaries",lexical(pythonBlock));
  check("source parsing gate precedes compiler and intake",workflow.indexOf('ast.parse(raw.decode("utf-8")')<workflow.indexOf("restore_inputs.py check_compiler")&&workflow.indexOf("preflight.py\n")<workflow.indexOf("restore_inputs.py check_compiler"));
  check("only exact285 downloader invoked",count(workflow,"/fetch_original285.py")===1&&!workflow.includes("/fetch_original279.py")&&workflow.includes("group: p196-serotine90-corridor22-original285")&&workflow.includes("cancel-in-progress: false"));
  check("no current native scope expansion",workflow.includes("tools/verify.py --changed")&&workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("timeout 900 python3 -B")&&M.resource_limits.native_cpu_seconds===1800&&M.resource_limits.audit_file_wall_seconds===60);
  check("full imported runner does not build or replay",!/\blake\s+build\b|lean4checker|tools\/verify\.py/.test(runner)&&runner.includes("900")&&runner.includes("60")&&runner.includes("all259_product_fingerprints_before")&&runner.includes("all259_product_fingerprints_after"));
  check("canonical engine pins unchanged",same(C.CANONICAL_VERIFIER,BC.CANONICAL_VERIFIER)&&same(C.SOURCE_VALIDATOR,BC.SOURCE_VALIDATOR)&&same(C.CONTROL_PINS,BC.CONTROL_PINS)&&same(C.CONTROLS,BC.CONTROLS));
  const activation=[...C.APPLICATION_SOURCE_INPUTS.map(x=>x.canonical_path),"lean/registry.d/"+C.APPLICATION_PROJECT+".json",C.APPLICATION_PACKET+"/candidate-inputs.json",C.APPLICATION_WORKFLOW];
  check("exact25 activation paths",activation.length===25&&new Set(activation).size===25&&same(activation,I.inventory.activation_paths)&&preflight.includes("assert changed == exact_paths")&&preflight.includes("assert len(exact_paths) == 25"));
  check("all22 canonical and owner absent in clean base",preflight.includes('for path in fresh_paths | {manifest["workflow_path"]}:')&&preflight.includes('"git", "cat-file", "-e", base + ":" + path')&&I.inventory.clean_base_requirements.absent.length===24);
  check("all immutable helper and staged sources preexist at base",preflight.includes('base + ":" + manifest["packet"] + "/" + name')&&preflight.includes('base + ":" + row["path"]')&&preflight.includes('base + ":" + pin["path"]'));
  const sparse=workflow.split("\n").filter(l=>l.startsWith("            /")||l.trim()==="**/AGENTS.md").map(l=>l.trim());
  const covered=path=>sparse.some(p=>p==="**/AGENTS.md"?path==="AGENTS.md"||path.endsWith("/AGENTS.md"):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));
  const required=new Set([...activation,...Object.values(I.inventory.files).map(x=>x.path),...C.APPLICATION_SOURCE_INPUTS.map(x=>x.path),...C.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.path),...C.APPLICATION_SOURCE_GRAPH.map(x=>x.path),...C.APPLICATION_OWNER_PINS.map(x=>x.path),...Object.keys(C.CONTROL_PINS),...C.CONTROLS]);
  check("all source paths covered by explicit sparse routes",[...required].every(covered),{paths:required.size,patterns:sparse.length});
  check("sole new sparse repair directory exact",sparse.includes("/research/checkpoints/serotine90-zero-gap-predecessor/source35-next-growing-output/native285-helper-repair/")&&sparse.includes("/lean/")&&sparse.includes("/tools/"));
  check("complete old owner canonical visibility preserved",CF.validate_checkout_sources.includes('for module in entry["modules"]')&&preflight.includes('for module in entry["modules"]')&&CO.preserve_current.includes('for module in entry["modules"]'));
  function targetContract(c){
    const e=c.APPLICATION_AUDITS,m=c.APPLICATION_MODULES,k=c.APPLICATION_COMPILE_CACHE_MODULES,n=c.APPLICATION_NEW_BUILD_MODULES;
    return e.length===24&&new Set(e).size===24&&m.length===22&&new Set(m).size===22&&["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_AUDIT_DELIMITERS","APPLICATION_SOURCE_DELIMITERS"].every(key=>same(Object.keys(c[key]).sort(),[...e].sort())&&Object.values(c[key]).every(x=>typeof x==="number"?x>0:typeof x==="string"&&x.length>0))&&e.every(x=>c.APPLICATION_AUDIT_DELIMITERS[x]===":= by"&&c.APPLICATION_SOURCE_DELIMITERS[x]===":= by")&&k.length===21&&new Set(k).size===21&&n.length===1&&n[0]===failed&&same(k,m.filter(x=>x!==failed))&&c.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS.length===147&&setSame(c.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS,k.flatMap(paths))&&c.APPLICATION_NEW_BUILD_PRODUCT_PATHS.length===7&&setSame(c.APPLICATION_NEW_BUILD_PRODUCT_PATHS,n.flatMap(paths))&&c.APPLICATION_PROTECTED_PRODUCT_PATHS.length===252&&setSame(c.APPLICATION_PROTECTED_PRODUCT_PATHS,[...c.APPLICATION_RETAINED_PRODUCT_PATHS,...c.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS])&&new Set([...c.APPLICATION_PROTECTED_PRODUCT_PATHS,...c.APPLICATION_NEW_BUILD_PRODUCT_PATHS]).size===259;
  }
  check("selected target/cache contract succeeds",targetContract(C));
  const negatives=[
    c=>delete c.APPLICATION_RESULT_TYPES[endpoints[0]],
    c=>c.APPLICATION_RESULT_TYPES[endpoints[0]]="",
    c=>c.APPLICATION_PUBLIC_TYPES[endpoints[0]+".extra"]="invalid",
    c=>c.APPLICATION_AUDITS.push(endpoints[0]),
    c=>c.APPLICATION_AUDIT_DELIMITERS[endpoints[0]]=" := by",
    c=>c.APPLICATION_SOURCE_DELIMITERS[endpoints[0]]=" := by",
    c=>c.APPLICATION_COMPILE_CACHE_MODULES.pop(),
    c=>c.APPLICATION_COMPILE_CACHE_MODULES[0]=failed,
    c=>c.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS[0]=S.historical.failed_partial_product,
    c=>c.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS.pop(),
    c=>c.APPLICATION_NEW_BUILD_MODULES[0]=cacheModules[0],
    c=>c.APPLICATION_NEW_BUILD_PRODUCT_PATHS[0]=C.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS[0],
    c=>c.APPLICATION_PROTECTED_PRODUCT_PATHS.pop(),
    c=>c.APPLICATION_PROTECTED_PRODUCT_PATHS[0]=C.APPLICATION_NEW_BUILD_PRODUCT_PATHS[0]
  ];
  for(const [i,mutate]of negatives.entries()){const v=JSON.parse(JSON.stringify(C));mutate(v);check("negative missing/type/cache/scope mutation "+i,!targetContract(v));}
  check("no observed cache acceptance is invented",I.inventory.ready===false&&I.inventory.current_receipt===null&&I.inventory.original285_archive_acquisitions===0&&I.inventory.original279_archive_reacquisitions===0&&M.current_runtime_authority.keys===null);
  return {schema:"P196.Root179.Corridor22Recovery285.AuthorChecks.v1",status:"PASS_SOURCE_ONLY",checks:checks.length,failed_checks:0,
    scope:{file_pairs:18,selected_runtime_files:16,main_stages:33,component_positions:78,targets:22,new_builds:1,first_replays:22,full_endpoints:24,explicit_arguments:382,accepted_products:105,compiled_only_products:147,protected_products:252,final_products:259,activation_paths:25},
    qualification:"Pure-JS saved-source, literal data, byte identity, full inverse, historical schema and lossless-stat checks. No Python/AST, Lean, controller, provider, original archive/log or ref operation. The147 binary caches remain unaccepted and unobserved locally until authenticated intake and22 actual FIRST replays.",
    results:checks};
}
