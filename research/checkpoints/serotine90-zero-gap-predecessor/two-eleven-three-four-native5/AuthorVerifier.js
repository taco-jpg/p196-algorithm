function verifyNative5Source(I) {
  const U = Function(I.utility.source + "\nreturn P196RawDataBytes;")();
  const checks = [];
  function check(name, condition, detail) {
    if (!condition) throw Error("FAILED: " + name + (detail === undefined ? "" : " " + JSON.stringify(detail)));
    checks.push({name, status:"PASS", ...(detail===undefined?{}:{detail})});
  }
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const stable = x => x===null || typeof x!=="object" ? JSON.stringify(x) : Array.isArray(x) ? "["+x.map(stable).join(",")+"]" : "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const same = (a,b) => stable(a)===stable(b);
  const ident = s => U.rawIdentity(U.utf8Encode(s));
  const count = (s,x) => s.split(x).length-1;
  const getFns = s => {const found=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(found.map((m,i)=>[m[1],s.slice(m.index,found[i+1]?.index??s.length)]));};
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
  check("byte utility immutable",ident(I.utility.source).computed_git_blob===I.utility.pin&&I.utility.pin==="61094a018a439ca09337395e61977ffd1612c009");
  check("source-only operation boundary",Object.values(I.operations).every(v=>v===0)&&I.original257.full_raw_receipts_are_locally_materialized===false);
  const inv=I.inverse,F={},identities={};
  check("complete36-file journal",inv.files.length===36&&new Set(inv.files.map(x=>x.name)).size===36);
  let stageCount=0;
  for(const pair of inv.files){
    check("before identity "+pair.name,same(ident(pair.before),pair.before_identity));
    let s=pair.before;
    for(const stage of pair.stages){
      if(!same(ident(s),stage.before_file)||s.slice(stage.offset,stage.offset+stage.before.length)!==stage.before)throw Error("Forward journal "+pair.name);
      s=s.slice(0,stage.offset)+stage.after+s.slice(stage.offset+stage.before.length);
      if(!same(ident(s),stage.after_file))throw Error("Forward identity "+pair.name);
      stageCount++;
    }
    check("complete forward "+pair.name,s===pair.after&&same(ident(s),pair.after_identity),{stages:pair.stages.length});
    for(const stage of [...pair.stages].reverse()){if(s.slice(stage.offset,stage.offset+stage.after.length)!==stage.after)throw Error("Inverse journal "+pair.name);s=s.slice(0,stage.offset)+stage.before+s.slice(stage.offset+stage.after.length);}
    check("complete inverse "+pair.name,s===pair.before);
    F[pair.name]=pair.after;identities[pair.name]=pair.after_identity;
    const row=I.inventory.files[pair.name];check("publication identity "+pair.name,row.git_blob===pair.after_identity.computed_git_blob&&row.bytes===pair.after_identity.bytes&&row.sha256===pair.after_identity.sha256);
    if(pair.name.endsWith(".py"))check("balanced source lexical delimiters "+pair.name,lexical(pair.after));
  }
  check("full130 stages",stageCount===130&&inv.stage_count===130&&inv.position_count===130);
  check("all publication files represented",same(Object.keys(F).sort(),Object.keys(I.inventory.files).sort())&&I.inventory.file_count===36);
  const C=JSON.parse(F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const SPEC=JSON.parse(F["original257-spec.json"]),M=JSON.parse(F["candidate-inputs.json"]);
  const core=F["restore_inputs.py"],CF=getFns(core),A=F["original257_authority.py"],AF=getFns(A),fetch=F["fetch_original257.py"],FF=getFns(fetch),collector=F["collect_evidence.py"],CO=getFns(collector);
  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/)[1]);
  const expectedSource=CF.expected_manifest.slice(CF.expected_manifest.indexOf("    return ")+11).trim();
  const derived=pyData(expectedSource,{...C,SPEC,HELPER_BLOBS:helpers,restorer_blob:identities["restore_inputs.py"].computed_git_blob,base_commit:null});
  check("all59 actual expected_manifest fields",Object.keys(M).length===59&&same(derived,M),{fields:Object.keys(M)});
  check("manifest exact helper closure",Object.keys(helpers).length===23&&same(helpers,M.helper_blobs));
  for(const [file,pin] of Object.entries(helpers))check("CORE helper pin "+file,F[file]!==undefined&&identities[file].computed_git_blob===pin);
  check("current execution unbound",M.base_commit===null&&Object.values(M.current_runtime_authority).every(x=>x===null||x===false)&&SPEC.current_native5.ready===false);
  check("complete current schemas",M.schema==="p196-two-eleven-three-four-native5-application-v1"&&C.APPLICATION_RUNTIME==="serotine90-two-eleven-three-four-native5");
  check("scope5/5/59 and28/63",same([M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_installed_files_including_genuine_ledger,M.expected_fresh_products,M.expected_final_products,M.expected_imported_modules],[5,5,5,5,59,4,28,29,35,63,2]));
  const endpoints=C.APPLICATION_AUDITS,mods=C.APPLICATION_MODULES;
  function targetValid(c){
    const e=c.APPLICATION_AUDITS,m=c.APPLICATION_MODULES;
    return m.length===5&&new Set(m).size===5&&e.length===5&&new Set(e).size===5
      &&same(Object.keys(c.APPLICATION_PUBLIC_TYPES).sort(),e.slice().sort())
      &&same(Object.keys(c.APPLICATION_RESULT_TYPES).sort(),e.slice().sort())
      &&same(Object.keys(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).sort(),e.slice().sort())
      &&e.every(x=>typeof c.APPLICATION_RESULT_TYPES[x]==="string"&&c.APPLICATION_RESULT_TYPES[x].length>0&&c.APPLICATION_PUBLIC_TYPES[x]===c.APPLICATION_PUBLIC_TYPES[x].trimEnd())
      &&same(e.map(x=>c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[x]),[13,9,10,17,10])
      &&same(c.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),e)
      &&same(c.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),[13,9,10,17,10])
      &&same(c.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.module),m)
      &&same(c.APPLICATION_SOURCE_INPUTS.map(x=>x.module),m);
  }
  check("complete target data predicates",targetValid(C));
  const mutations=[
    c=>{delete c.APPLICATION_RESULT_TYPES[endpoints[2]];},
    c=>{c.APPLICATION_RESULT_TYPES[endpoints[0]]="";},
    c=>{c.APPLICATION_PUBLIC_TYPES[endpoints[2]]+=" ";},
    c=>{c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoints[3]]=16;},
    c=>{c.APPLICATION_IMPORTED_AUDIT_INPUTS[4].explicit_arguments=[9];},
    c=>{c.APPLICATION_MODULES[4]=c.APPLICATION_MODULES[0];},
    c=>{c.APPLICATION_SOURCE_INPUTS.reverse();},
    c=>{c.APPLICATION_IMPORTED_AUDIT_INPUTS[0].endpoints=[];}
  ];
  for(let i=0;i<mutations.length;i++){const c=JSON.parse(JSON.stringify(C));mutations[i](c);check("negative complete target data "+i,!targetValid(c));}
  check("exact59 arguments",endpoints.reduce((n,e)=>n+C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e],0)===59);
  const graph=Object.fromEntries(C.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r]));
  check("nine-source custody versus seven-node compilation",Object.keys(graph).length===9&&same(C.APPLICATION_COMPILE_CLOSURE,[C.FOUNDATION,C.CLOCK,...mods])&&same(C.APPLICATION_IMPORTED_MODULES,[C.FOUNDATION,C.CLOCK]));
  for(let n=0;n<5;n++){
    const row=C.APPLICATION_SOURCE_INPUTS[n],audit=C.APPLICATION_IMPORTED_AUDIT_INPUTS[n],r=I.mathematics[n],source=F[row.path.slice(C.APPLICATION_PACKET.length+1)],body=F[audit.path.slice(C.APPLICATION_PACKET.length+1)],ep=endpoints[n];
    check("fresh source identity "+n,ident(source).computed_git_blob===row.git_blob&&ident(source).bytes===row.bytes&&row.git_blob===r.source_identity.computed_git_blob);
    check("fresh audit identity "+n,ident(body).computed_git_blob===audit.git_blob&&ident(body).bytes===audit.bytes&&audit.git_blob===r.audit_identity.computed_git_blob);
    check("full literal public and imported boundary "+n,count(source,C.APPLICATION_PUBLIC_TYPES[ep]+" := by")===1&&count(body,audit.full_example_headers[0]+" := by")===1&&[...body.matchAll(/^example\b/gm)].length===1);
    check("header trimming preserves source bytes "+n,C.APPLICATION_PUBLIC_TYPES[ep]===r.header_raw.trimEnd()&&C.APPLICATION_PUBLIC_TYPES[ep]===r.header);
    check("exact binder and result meaning "+n,same(leanBinders(C.APPLICATION_PUBLIC_TYPES[ep]),r.args)&&r.args.length===C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]&&C.APPLICATION_PUBLIC_TYPES[ep].endsWith(C.APPLICATION_RESULT_TYPES[ep])&&C.APPLICATION_RESULT_TYPES[ep]===r.result);
    check("full imported example substitution "+n,audit.full_example_headers[0]===C.APPLICATION_PUBLIC_TYPES[ep].replace(/^theorem\s+[A-Za-z0-9_]+/,"example")&&audit.endpoints[0]===ep);
    const imports=[...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    check("exact imports and topology "+n,same(imports,C.APPLICATION_IMPORTS[row.module])&&same(imports,r.imports)&&imports.every(m=>C.APPLICATION_COMPILE_CLOSURE.includes(m)&&(!mods.includes(m)||mods.indexOf(m)<n)));
    const printed=[...source.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith("P196.")?x[1]:row.module+"."+x[1]);
    check("one complete source axiom endpoint "+n,same(printed,C.APPLICATION_SOURCE_AUDITS[row.module])&&same(printed,[ep]));
  }
  const registry=JSON.parse(F["Registry.json"]),entry=registry[C.APPLICATION_PROJECT];
  check("exact five-source registry",same(Object.keys(registry),[C.APPLICATION_PROJECT])&&same(entry.roots,mods)&&same(entry.modules,mods)&&same(entry.endpoints,endpoints)&&same(entry.endpoint_modules,Object.fromEntries(mods.flatMap(m=>C.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
  check("registry pin is consumed",identities["Registry.json"].computed_git_blob===C.REGISTRY_BLOB&&F["native5_inputs.py"].includes(C.REGISTRY_BLOB)&&F["preflight.py"].includes(C.REGISTRY_BLOB));

  const builds = module => {
    const stem=module.replace(/\./g,"/");
    return ["lean/.lake/build/lib/lean/"+stem+".olean","lean/.lake/build/lib/lean/"+stem+".olean.hash","lean/.lake/build/lib/lean/"+stem+".ilean","lean/.lake/build/lib/lean/"+stem+".ilean.hash","lean/.lake/build/lib/lean/"+stem+".trace","lean/.lake/build/ir/"+stem+".c","lean/.lake/build/ir/"+stem+".c.hash"];
  };
  check("four exact retained modules",same(C.APPLICATION_ACCEPTED_MODULES,[C.FOUNDATION,...C.NATIVE2_RETAINED_MODULES,C.CLOCK])&&C.APPLICATION_ACCEPTED_MODULES.length===4);
  check("28/35 complete product paths",same(C.APPLICATION_RETAINED_PRODUCT_PATHS,C.APPLICATION_ACCEPTED_MODULES.flatMap(builds))&&same(C.APPLICATION_FRESH_PRODUCT_PATHS,mods.flatMap(builds))&&new Set([...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_FRESH_PRODUCT_PATHS]).size===63);
  for(const module of C.APPLICATION_ACCEPTED_MODULES){
    const source=I.accepted_source_bodies[module],pin=C.APPLICATION_ACCEPTED_SOURCES[module],raw=ident(source);
    check("retained complete source "+module,raw.computed_git_blob===pin.git_blob&&raw.bytes===pin.bytes&&raw.sha256===pin.sha256);
    check("retained exact imports "+module,same([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),graph[module].imports));
  }
  check("two retained native2 modules not imported",C.NATIVE2_RETAINED_MODULES.every(m=>!C.APPLICATION_COMPILE_CLOSURE.includes(m))&&C.NATIVE2_RETAINED_MODULES.length===2);
  for(const row of C.APPLICATION_SUPPORT_LITERALS)check("nonempty exact support "+row.name,row.full_literal.length>0&&row.matching_source_modules.some(m=>I.accepted_source_bodies[m]?.includes(row.full_literal)));
  check("exact five source peer bindings",same(C.SOURCE_PEER_INDEXES,I.mathematics.map(r=>r.peer))&&C.SOURCE_PEER_INDEXES.length===5);
  const legacy=Object.entries(F).filter(([n])=>n.startsWith("legacy_native2/"));
  check("eleven literal historical inputs",legacy.length===11);
  for(const [name,s] of legacy)check("historical body unchanged "+name,s===I.baselines.native2_files[name.slice("legacy_native2/".length)]&&same(ident(s),SPEC.legacy_sources[name]));
  check("historical helper parent paths unchanged",SPEC.runtime.retained255_zip_name===JSON.parse(F["legacy_native2/original255-carrier-spec.json"]).runtime.zip_name&&SPEC.runtime.retained251_zip_name===JSON.parse(F["legacy_native2/foundation-parent-spec.json"]).runtime.zip_name);
  const oldConsts=JSON.parse(F["legacy_native2/target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const historicalManifest=JSON.parse(I.baselines.native2_files["candidate-inputs.json"]);historicalManifest.base_commit=SPEC.parent.base_commit;
  check("full original257 bound manifest reconstructed",same(SPEC.original257.expected_manifest,historicalManifest));
  const oldFiles={};
  for(const [name,body] of Object.entries(I.baselines.native2_files))oldFiles[oldConsts.APPLICATION_PACKET+"/"+name]=body;
  oldFiles[oldConsts.APPLICATION_WORKFLOW]=I.baselines.native2_files["workflow.yml"];
  oldFiles["lean/registry.d/"+oldConsts.APPLICATION_PROJECT+".json"]=I.baselines.native2_files["Registry.json"];
  for(const module of [C.FOUNDATION,...C.NATIVE2_RETAINED_MODULES])oldFiles[C.APPLICATION_ACCEPTED_SOURCES[module].path]=I.accepted_source_bodies[module];
  check("original257 exact27 fixed paths",Object.keys(SPEC.original257.fixed_source_files).length===27);
  for(const [name,pin] of Object.entries(SPEC.original257.fixed_source_files))check("original257 fixed body "+name,oldFiles[name]!==undefined&&ident(oldFiles[name]).computed_git_blob===(pin.git_blob||pin.computed_git_blob||pin));
  const constructor=inv.historical_constructor_correspondence;
  check("original constructors literal donor",constructor.original_core==="c15cbae3b1dbc95309466fcd696602a4510fb7ef"&&["after","result"].map(name=>I.baselines.native2_files["restore_inputs.py"].match(new RegExp("        "+name+" = \\{\\n[\\s\\S]*?\\n        \\}"))[0].split("\n").map(line=>line.slice(8)).join("\n")).join("\n")===constructor.before);
  check("original constructors only exact source substitution",count(constructor.before,constructor.exact_replacement.before)===2&&constructor.before.split(constructor.exact_replacement.before).join(constructor.exact_replacement.after)===constructor.after&&A.includes(constructor.function));
  check("both complete original constructors compared",AF.authenticate_original257.includes('== expected_after')&&AF.authenticate_original257.includes('== expected_acceptance')&&AF.authenticate_original257.includes("reconstruct_original_receipts("));
  const obs=[];
  for(const line of I.original257.log.body.split("\n")){const start=line.indexOf("{");if(start<0)continue;try{const x=JSON.parse(line.slice(start));if(x&&typeof x==="object")obs.push(x);}catch{}}
  check("saved original257 console raw identity",same(ident(I.original257.log.body),{bytes:I.original257.log.bytes,computed_git_blob:I.original257.log.git_blob,sha256:I.original257.log.sha256}));
  check("eight original257 raw JSON observations",obs.length===8&&same(obs,I.original257.observations));
  const compact=obs.find(x=>x.schema==="COMPACT_NATIVE2_ACCEPTANCE_V1"),compiler=obs.find(x=>x.schema==="COMPACT_NATIVE2_COMPILER_OBSERVATION_V1"),download=obs.find(x=>x.status==="COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED"),summary=obs.find(x=>x.copied_files===97);
  check("original257 acceptance source and keys",compact.status==="TWO_FIRST_AND_SIX_FULL_STATEMENTS_ACCEPTED"&&compact.source_commit===SPEC.parent.source_commit&&compact.base_commit===SPEC.parent.base_commit&&same(compact.accepted_module_keys,C.NATIVE2_RETAINED_KEYS));
  const runtime=oldConsts.APPLICATION_RUNTIME;
  const rawPins={
    [runtime+"-acceptance.json"]:compact.acceptance,[runtime+"-after.json"]:compact.after,
    [runtime+"-intake.json"]:compact.intake,[runtime+"-verification.json"]:compact.canonical_report,
    [runtime+"-full-imported-audits.json"]:compact.full_imported_audits,[C.LEDGER]:compact.current_ledger,
    [runtime+"-compiler-before-acquisition.json"]:compiler.observation,
    [runtime+"-original255-download.json"]:download.receipt,[runtime+"-selected-inputs.json"]:download.selection
  };
  check("all nine artifact-only original257 raw identities",same(rawPins,SPEC.original257.known_raw_receipts)&&Object.keys(rawPins).length===9);
  check("current257 complete summary",summary.missing.length===0&&summary.custody_errors.length===0&&summary.original255_complete_zip_retained===true&&summary.current_parent_acquisitions===1&&summary.current_parent_acquisition_count_known===true&&same(summary.binding,SPEC.parent.binding));
  check("current257 original object custody",same(SPEC.archive_chain[0].exact_record,compact.archive)&&same(SPEC.archive_chain[0].exact_record,download.archive));
  check("genuine10474 ledger and two actual keys",C.ORIGINAL257_LEDGER.bytes===10474&&same(C.ORIGINAL257_LEDGER,compact.current_ledger)&&compact.foundation_key_present===false&&compact.genuine_original239_ledger_plus_two_actual_first_keys===true);
  check("no invented historical raw ledger",I.historical239.raw_ledger===null&&I.original257.full_raw_receipts_are_locally_materialized===false);
  const provider=JSON.parse(F["original257-provider.json"]),sum=JSON.parse(F["original257-collector-summary.json"]);
  check("saved direct provider shape",provider.id===SPEC.parent.artifact.id&&provider.workflow_run.head_sha===SPEC.parent.source_commit&&provider.workflow_run.id===SPEC.parent.run_id&&provider.size_in_bytes===1910172905&&provider.digest==="sha256:"+SPEC.parent.artifact.sha256);
  check("saved collector raw summary",same(sum,summary)&&identities["original257-provider.json"].computed_git_blob===SPEC.parent.provider_metadata_git_blob&&identities["original257-collector-summary.json"].computed_git_blob===SPEC.parent.collector_summary_git_blob);
  const oldCanonical=JSON.parse(I.historical239.canonical_raw),oldImported=JSON.parse(I.historical239.full_imported_raw),clockAuth=SPEC.clock.acceptance_authority;
  check("held239 canonical raw tuple",same(ident(I.historical239.canonical_raw),clockAuth.canonical_identity));
  check("held239 imported raw tuple",same(ident(I.historical239.full_imported_raw),clockAuth.full_imported_identity));
  check("accepted Clock source and key",oldCanonical.source_modules_sha256[C.CLOCK]===C.CLOCK_SOURCE.sha256&&oldCanonical.phases.kernel_replay.accepted_module_keys[C.CLOCK]===C.CLOCK_KEY&&oldCanonical.phases.kernel_replay.status==="passed"&&oldCanonical.phases.kernel_replay.requested_replay_count===18);
  check("historical Clock exact imported input",same(oldImported.inputs.filter(r=>r.module===C.CLOCK),[clockAuth.full_imported_input]));
  check("historical Clock exact imported result",same(oldImported.results.filter(r=>r.module===C.CLOCK),[clockAuth.full_imported_result])&&same(Object.keys(clockAuth.full_imported_result.source).sort(),["bytes","sha256"])&&same(Object.keys(clockAuth.full_imported_result.log).sort(),["bytes","sha256"])&&!Object.prototype.hasOwnProperty.call(clockAuth.full_imported_result,"timeout"));
  const losslessImported=U.parseLosslessJSON(I.historical239.full_imported_raw).value;
  check("seven selected Clock products total",C.CLOCK_PRODUCTS.length===7&&C.CLOCK_PRODUCTS.reduce((n,p)=>n+p.bytes,0)===994860);
  for(const p of C.CLOCK_PRODUCTS){
    const b=losslessImported.all441_product_fingerprints_before[p.path],a=losslessImported.all441_product_fingerprints_after[p.path];
    check("exact historical Clock stat epoch "+p.path,U.equalLosslessValues(b,a)&&b.bytes===p.bytes&&b.size===p.bytes&&b.sha256===p.sha256);
  }
  check("no historical statistics installed",AF.authenticate_inputs.includes('"historical_stats_are_not_current_installation_stats"')===false&&CF.prepare_restore_admit.includes("before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)")&&!CF.prepare_restore_admit.includes("historical_seven_fingerprints"));
  check("seven Foundation products total",C.FOUNDATION_PRODUCTS.length===7&&C.FOUNDATION_PRODUCTS.reduce((n,p)=>n+p.bytes,0)===14676363&&C.FOUNDATION_KEY==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("three owner identities",C.APPLICATION_OWNER_PINS.length===3&&C.APPLICATION_OWNER_PINS[0].git_blob===ident(I.historical239.central_owner.source).computed_git_blob&&C.APPLICATION_OWNER_PINS[1].git_blob===ident(I.baselines.native2_files["Registry.json"]).computed_git_blob&&C.APPLICATION_OWNER_PINS[2].git_blob===ident(I.historical239.clock_owner.source).computed_git_blob);
  const presence=JSON.parse(I.clock_owner_presence.body),clockOwner=JSON.parse(I.historical239.clock_owner.source)[C.APPLICATION_OWNER_PINS[2].project];
  check("full18 Clock owner source presence",ident(I.clock_owner_presence.body).computed_git_blob===I.clock_owner_presence.git_blob&&presence.rows.length===18&&same(presence.rows.map(x=>x.module),clockOwner.modules)&&presence.rows.every(x=>x.path==="lean/"+x.module.replace(/\./g,"/")+".lean"));

  const oldCore=getFns(I.baselines.native2_files["restore_inputs.py"]);
  check("exact25 CORE and20 authority functions",Object.keys(CF).length===25&&Object.keys(AF).length===20);
  for(const name of ["regular_bytes","validate_packet_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules"])check("literal inherited CORE "+name,CF[name]===oldCore[name]);
  for(const name of ["measured_compiler","compiler_observation_record"])check("literal compiler capture apart from schema "+name,CF[name]===oldCore[name].split("p196-native2-compiler-observation-v1").join("p196-native5-compiler-observation-v1"));
  const prim=getFns(F["native5_inputs.py"]),oldPrim=getFns(F["legacy_native2/native2_inputs.py"]),oldFoundation=getFns(F["legacy_native2/foundation_authority.py"]),oldSelect=getFns(F["legacy_native2/fetch_foundation_parent.py"]),oldOuter=getFns(F["legacy_native2/fetch_original255.py"]);
  const aliases={c:new Set(Object.keys(prim)),a:new Set(Object.keys(AF)),g:new Set(Object.keys(FF)),f:new Set(Object.keys(oldSelect)),old_a:new Set(Object.keys(oldFoundation)),old_f:new Set(Object.keys(oldSelect)),old_c:new Set(Object.keys(oldPrim)),legacy:new Set(Object.keys(oldOuter))};
  function requireAPIs(label,source,map){const calls=[...source.matchAll(/\b([A-Za-z_]\w*)\.([A-Za-z_]\w*)\(/g)].filter(x=>map[x[1]]);const wanted=[...new Set(calls.map(x=>x[1]+"."+x[2]))].sort();for(const call of wanted){const [a,b]=call.split(".");check(label+" concrete API "+call,map[a].has(b));}return wanted;}
  const authorityAPIs=requireAPIs("authority",A,{c:aliases.c,old_a:aliases.old_a,old_f:aliases.old_f,old_c:aliases.old_c,legacy:aliases.legacy});
  const coreAPIs=requireAPIs("CORE",core,{a:aliases.a,g:aliases.g,c:aliases.c,f:aliases.f});
  const coreExports=new Set([...Object.keys(CF),"git_blob","record","parse_json","source_path","build_paths"]);
  const frontendAPIs=requireAPIs("frontends",F["preflight.py"]+"\n"+F["run_imported_audits.py"]+"\n"+F["workflow.yml"],{t:coreExports});
  const collectorAPIs=requireAPIs("collector",collector,{c:aliases.c,a:aliases.a});
  const fetchAPIs=requireAPIs("fetch",fetch,{c:aliases.c,a:aliases.a});
  check("legacy current-root selector stays original",F["legacy_native2/foundation_authority.py"]===I.baselines.native2_files["foundation_authority.py"]&&F["legacy_native2/fetch_original255.py"]===I.baselines.native2_files["fetch_original255.py"]);
  const checksSource=[
    ["all98 outer file names and sizes",AF.inspect_original257,['zip_members(z, 98, remaining)','set(members) == set(binding["files"]) | {"artifact-bindings.json"}','len(small) == 96','read_small_member(z, members, name, binding["files"][name], remaining)']],
    ["whole257 hash before selection",AF.inspect_original257,['identity = archive_identity(archive, remaining)','before = archive.lstat()']],
    ["bounded owned ZIP paths",AF.zip_members,['info.orig_filename == info.filename','not info.flag_bits & 1','name not in seen','ZIP file/ancestor collision']],
    ["all historical source/control identities",AF.original257_intake,['old["fixed_source_files"]','protected["files"]','before7','compiler["before-installation"]']],
    ["historical complete canonical and imports",AF.original257_canonical,['old_a._complete_report','replay["accepted_module_keys"] == keys','before21 == final21','full["results"] == old["imported_results"]','ledger == {**foundation["ledger"], **keys}']],
    ["genuine25710474 ledger boundary",AF.authenticate_inputs,['len(parent["ledger_raw"]) == 10474','t.FOUNDATION not in parent["ledger"]','t.NATIVE2_RETAINED_KEYS.items()','parent["ledger"].get(t.CLOCK) == t.CLOCK_KEY']],
    ["live authority minted only at complete return",AF.authenticate_inputs,['parent = authenticate_original257','"products": products','"_live_authority": _LIVE_AUTHORITY']],
    ["live token identity guard",AF.require_live_authority,['authority.get("_live_authority") is _LIVE_AUTHORITY','authority["keys"] == t.APPLICATION_ACCEPTED_KEYS']],
    ["installation tied to same raw live input",CF.install_exact,['a.require_live_authority(authority)','authority["ledger_raw"] if name == LEDGER else authority["products"].get(name)','raw == expected']],
    ["source protections include all owner modules",CF.validate_checkout_sources,['for owner_pin in APPLICATION_OWNER_PINS:','for module in entry["modules"]:','pins[source] = record(regular_bytes(root, source))']],
    ["whole current preparation reconstructed",CF.validate_intake,['expected_preparation = {','== expected_preparation','fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)']],
    ["exact five actual FIRSTs",CF.validate_current_canonical,['replay["module_count"] == replay["requested_replay_count"] == 5','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == keys']],
    ["phase-correct ledger preserves native2 and Clock",CF.validate_current_canonical,['ledger == {**parent["ledger"], **keys}','NATIVE2_RETAINED_KEYS.items()','ledger.get(CLOCK) == CLOCK_KEY','FOUNDATION not in ledger']],
    ["old source rebuild detection",CF.validate_current_canonical,['APPLICATION_ACCEPTED_MODULES','require(unexpected == []','[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check']],
    ["fresh28 and final63 snapshots",CF.finish_after_and_check,['old_after == intake["installed_dependency_fingerprints"]','len(old_after) == 28','"all63_product_fingerprints_after": canonical["final_fingerprints"]']],
    ["complete5 imported result guards",CF.validate_full_imported,['"ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"','len(rows) == 5','"all63_product_fingerprints_before"','before == after == canonical["final_fingerprints"]','receipt["ledger_before"] == receipt["ledger_after"]']],
    ["full imported cleanup and raw source",CF.validate_full_imported,['row["source_git_blob"] == expected["git_blob"]','row["timeout"] is False','cleanup["group_absent"] is True','cleanup["pgid"] == cleanup["pid"]']],
    ["receipt cannot restore products",CF.validate_acquisition,['a.require_live_authority(authority)','selection == expected_selection','download["archive"] == authority["outer257"]["archive"]']],
    ["precompiler before intake",CF.check_compiler_before_acquisition,['c.require_fresh_products_absent(root)','for path in a.runtime_paths().values():','measured_compiler(root, "before-acquisition")']],
    ["strict version stdout only",CF.measured_compiler,['stdout=subprocess.PIPE, stderr=subprocess.PIPE','timeout=30, check=False','stdout_raw.decode("utf-8", errors="strict").strip()','text == COMPILER_VERSION']],
    ["raw streams saved before version decision",CF.measured_compiler,['f._owned_file_write(tmp, stdout_name, stdout_raw)','f._owned_file_write(tmp, stderr_name, stderr_raw)','"status": "RAW_STREAMS_RETAINED"']],
    ["single exact provider and no accepted operations",FF.main,['parent = a.require_spec()','archive_endpoint_request_count','current_parent_acquisitions','"accepted_input_compilations": 0','"accepted_input_replays": 0','"ledger_entries_synthesized": 0']],
    ["partial archive custody on failure",FF.main,['partial.replace(archive)','"complete_outer_archive_present"','"partial_outer_archive_present"','write_receipt(receipt_path, receipt)']],
    ["collector counter first and unknown unread",CO.main,['("acquisition_accounting", preserve_acquisition_accounting)','"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None']],
    ["collector early diagnostic link",CO.preserve_archive,['os.link(source, target, follow_symlinks=False)','UNVERIFIED[diagnostic_name]','identity = a.archive_identity(target, remaining)','"original/original257.zip"']],
    ["collector all protected owner source bytes",CO.preserve_current,['for pin in t.APPLICATION_OWNER_PINS:','c.git_blob(raw) == pin["git_blob"]','names.update(c.source_path(module) for module in entry["modules"])']],
    ["collector three exact raw views",CO.preserve_selected,['"selected-foundation/"','"selected-clock/"','"original257-raw/"','len(binding["files"]) == 97 and len(wanted) == 97']],
    ["full receipt preserved and bounded stdout",CF.finish_after_and_check,['acceptance_pin = write_receipt(acceptance_path, result)','"schema": "COMPACT_NATIVE5_ACCEPTANCE_V1"','len(text.encode("utf-8")) < 200000','"complete_source_public_types"']],
    ["no pretend acceptance from collection",CO.main,['"native_acceptance_claimed_by_collector": False','"raw_json_reserialized": False','"final_products_if_native_succeeds": 63']]
  ];
  for(const [name,source,parts] of checksSource)check(name,parts.every(p=>source.includes(p)),{required_fragments:parts.length});
  check("live authentication precedes each installation",CF.prepare_restore_admit.indexOf("authority = a.authenticate_inputs(root, remaining)")<CF.prepare_restore_admit.indexOf("install_exact(root, name, raw, authority)")&&CF.prepare_restore_admit.indexOf("validate_acquisition")<CF.prepare_restore_admit.indexOf("install_exact"));
  check("after freshly authenticates before receipt use",CF.finish_after_and_check.indexOf("authority = a.authenticate_inputs(root, remaining)")<CF.finish_after_and_check.indexOf("validate_intake(")&&CF.finish_after_and_check.indexOf("validate_current_canonical(")<CF.finish_after_and_check.indexOf("write_receipt(after_path, after)"));
  check("after does not require baseline ledger bytes",!CF.validate_intake.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]')&&CF.validate_current_canonical.includes('ledger == {**parent["ledger"], **keys}'));
  check("compiler raw streams precede strict result",CF.measured_compiler.indexOf('f._owned_file_write(tmp, stderr_name')<CF.measured_compiler.indexOf('observation["returncode"] == 0'));
  check("counter captured before archive hashing",CO.main.indexOf('"acquisition_accounting"')<CO.main.indexOf('"whole_original_archive"')&&collector.includes("CURRENT_ACQUISITIONS = None")&&CO.preserve_acquisition_accounting.includes("CURRENT_ACQUISITIONS = count"));
  check("hardlink precedes bounded archive hash",CO.preserve_archive.indexOf("target = link_before_hash(archive, name)")<CO.preserve_archive.indexOf("identity = a.archive_identity(target, remaining)"));
  check("no nested ZIP duplicate collection",count(CO.preserve_archive,'"original/original257.zip"')>=2&&!CO.preserve_archive.includes('"original/original255.zip"')&&!CO.preserve_archive.includes('"original/original251.zip"'));
  check("original reader does not invoke historical main",!/\b(?:legacy|old_f|old_a)\.main\s*\(/.test(A)&&!/\b(?:legacy|old_f)\._archive_response\s*\(/.test(A)&&!/\bsubprocess\./.test(A));
  check("two extra actual keys retained in copied baseline",CF.prepare_restore_admit.includes('"retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS)')&&CF.prepare_restore_admit.includes("regular_bytes(root, LEDGER) == authority[\"ledger_raw\"]")&&CF.finish_after_and_check.includes('"genuine_original257_ledger": record(authority["ledger_raw"])'));
  const W=F["workflow.yml"],pre=F["preflight.py"],run=F["run_imported_audits.py"];
  const workflowPins=JSON.parse(W.match(/          pins = (\{\n[\s\S]*?\n          \})/)[1]);
  check("all24 literal workflow pins",Object.keys(workflowPins).length===24&&same(workflowPins,{"restore_inputs.py":identities["restore_inputs.py"].computed_git_blob,...helpers}));
  check("eight exact activation paths",I.inventory.activation.length===8&&new Set(I.inventory.activation.map(x=>x.path)).size===8&&I.inventory.activation.filter(x=>x.path.endsWith(".lean")).length===5&&pre.includes("len(exact_paths) == 8")&&pre.includes("changed == exact_paths"));
  check("fresh canonical absence and owner base equality",pre.includes('base + ":" + path')&&pre.includes('for module in entry["modules"]:')&&pre.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)')&&pre.includes('old_manifest["base_commit"] is None'));
  check("workflow exact full lean/tools visibility",W.includes("            /lean/\n")&&W.includes("            /tools/\n")&&W.includes("            /"+C.APPLICATION_PACKET+"/\n")&&W.includes("            /"+C.APPLICATION_WORKFLOW+"\n"));
  check("distinct noncancelling concurrency",W.includes("group: p196-serotine90-native5-retained-original257-exact")&&W.includes("cancel-in-progress: false"));
  check("strict source and compiler precede sole intake",W.indexOf("Check every pinned native5")<W.indexOf("Record the exact compiler version")&&W.indexOf("Record the exact compiler version")<W.indexOf("Acquire original257 once")&&W.indexOf("Acquire original257 once")<W.indexOf("prepare_restore_admit"));
  check("one257 workflow acquisition entry",count(W,"/fetch_original257.py\n")===1&&!W.includes("/fetch_original255.py\n")&&!W.includes("/fetch_foundation_parent.py\n"));
  check("unchanged canonical invocation",count(W,'python3 -B tools/verify.py --changed "$BASE_COMMIT" --report-json')===1&&W.includes("ulimit -t 1800")&&W.includes("timeout 1800 python3"));
  check("unchanged native and audit resource bounds",same(M.resource_limits,I.baselines.native2_files["target_constants.py"]?oldConsts.RESOURCE_LIMITS:null)&&W.includes("ulimit -v 8388608")&&W.includes('LEAN_NUM_THREADS: "1"')&&W.includes('KERNEL_REPLAY_JOBS: "1"')&&W.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&W.includes("timeout 900 python3")&&W.includes("timeout 300 python3"));
  check("allfive full audit source boundaries",run.includes("arguments = [13, 9, 10, 17, 10]")&&run.includes('source.count(header + " := by") == 1')&&run.includes('"full_example_count"] == 5')&&run.includes("range(5)")&&run.includes("all63_product_fingerprints"));
  check("imported runner remains read-only to objects",run.includes('command = ["lake", "env", "lean", str(local)]')&&!run.includes('"--run"')&&!run.includes('"--o"')&&run.includes('"kernel_replay_invocations": 0')&&run.includes('"accepted_input_compilations": 0'));
  check("owned audit cleanup and snapshot failures retained",run.includes("start_new_session=True")&&run.includes("except BaseException:")&&run.includes("output, cleanup = stop_group(process)")&&run.includes('"failure_snapshot_error"')&&run.includes('"ledger_after"'));
  check("always collect and upload complete parent",count(W,"if: always()")===2&&W.includes("compression-level: 0")&&W.includes("include-hidden-files: true")&&W.includes("/collect_evidence.py"));
  check("no active native authority claimed",Object.values(I.operations).every(x=>x===0)&&M.current_runtime_authority.ready===false&&SPEC.current_native5.ready===false);
  return {
    schema:"p196-native5-complete-author-source-verification-v1",status:"PASS_SOURCE_ONLY",
    checks,summary:{passed:checks.length,failed:0,files:36,stages:130,targets:5,first_replays_pending:5,full_endpoints:5,explicit_arguments:59,retained_modules:4,retained_products:28,final_products:63,activation_paths:8,
    original257_whole_receipts_locally_read:false,python_executions:0,lean_executions:0,provider_acquisitions:0,archive_acquisitions:0,ref_changes:0},
    concrete_interfaces:{authority:authorityAPIs,core:coreAPIs,frontends:frontendAPIs,collector:collectorAPIs,fetch:fetchAPIs},
    selected_files:Object.fromEntries(Object.entries(identities).map(([name,pin])=>[name,pin.computed_git_blob])),
    qualification:"Pure saved-source, literal-interface, raw historical239-data and exact inverse verification. No Python/controller/Lean execution or new artifact intake. Original257 receipt semantics are source-validated and must be checked against its complete actual raw members during the single future authenticated intake."
  };
}
