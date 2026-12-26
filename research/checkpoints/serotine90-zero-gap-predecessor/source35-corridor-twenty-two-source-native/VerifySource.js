function verifyCorridor22NativeSource(I) {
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
  check("source-only operations",Object.values(I.operations).every(x=>x===0)&&I.static_parse.python_executed===false);
  check("future execution unbound",Object.values(I.current_runtime).every(x=>x===null||x===false));
  check("original raw custody qualification",I.original279.archive_acquisitions===0&&!I.original279.raw_binding_locally_read&&!I.original279.raw_ledger_locally_read&&!I.original279.products_locally_read);
  const inv=I.inverse,F={},before={},identities={};
  check("complete14-file byte journal",inv.file_count===14&&inv.files.length===14&&new Set(inv.files.map(x=>x.name)).size===14);
  for(const [pin,row] of Object.entries(inv.source_pool))check("source pool "+pin,same(ident(row.text),row.record)&&pin===row.record.computed_git_blob);
  let stages=0;
  for(const pair of inv.files){
    let text=inv.source_pool[pair.before_file].text;before[pair.name]=text;
    for(const stage of pair.stages){
      const a=stage.before_ref?inv.source_pool[stage.before_ref].text:stage.before;
      const b=stage.after_ref?inv.source_pool[stage.after_ref].text:stage.after;
      if(ident(text).computed_git_blob!==stage.before_file||text.slice(stage.offset_utf16,stage.offset_utf16+a.length)!==a)throw Error("Forward span "+pair.name);
      text=text.slice(0,stage.offset_utf16)+b+text.slice(stage.offset_utf16+a.length);
      if(ident(text).computed_git_blob!==stage.after_file)throw Error("Forward identity "+pair.name);
      stages++;
    }
    check("complete forward "+pair.name,text===inv.source_pool[pair.after_file].text);
    F[pair.name]=text;identities[pair.name]=ident(text);
    for(const stage of [...pair.stages].reverse()){
      const a=stage.before_ref?inv.source_pool[stage.before_ref].text:stage.before;
      const b=stage.after_ref?inv.source_pool[stage.after_ref].text:stage.after;
      if(text.slice(stage.offset_utf16,stage.offset_utf16+b.length)!==b)throw Error("Inverse span "+pair.name);
      text=text.slice(0,stage.offset_utf16)+a+text.slice(stage.offset_utf16+b.length);
    }
    check("complete inverse "+pair.name,text===before[pair.name]);
    const pin=I.inventory.files[pair.name];
    check("published selected identity "+pair.name,pin.git_blob===identities[pair.name].computed_git_blob&&pin.bytes===identities[pair.name].bytes&&pin.sha256===identities[pair.name].sha256&&pin.readback===true);
    if(pair.name.endsWith(".py"))check("lexical quote/delimiter boundary "+pair.name,lexical(F[pair.name]));
  }
  check("all16 positioned stages",stages===16&&inv.stage_count===16&&inv.position_count===16);
  check("exact14 selected files",same(Object.keys(F).sort(),Object.keys(I.inventory.files).sort()));
  check("NULL predecessor manifest is explicitly qualified",inv.files.find(x=>x.name==="candidate-inputs.json").origin==="preserved-inactive279/candidate-inputs.json");
  const C=JSON.parse(F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const S=JSON.parse(F["original279-spec.json"]),M=JSON.parse(F["candidate-inputs.json"]),R=JSON.parse(F["Registry.json"]);
  const core=F["restore_inputs.py"],A=F["original279_authority.py"],fetch=F["fetch_original279.py"],collector=F["collect_evidence.py"],preflight=F["preflight.py"],runner=F["run_imported_audits.py"],workflow=F["workflow.yml"],inputs=F["corridor_inputs.py"];
  const CF=getFns(core),AF=getFns(A),FF=getFns(fetch),CO=getFns(collector),IF=getFns(inputs);
  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/)[1]);
  const derived=pyData(CF.expected_manifest.slice(CF.expected_manifest.indexOf("    return ")+11).trim(),{...C,SPEC:S,HELPER_BLOBS:helpers,restorer_blob:identities["restore_inputs.py"].computed_git_blob,base_commit:null});
  check("complete66-field manifest derived from source",Object.keys(M).length===66&&same(derived,M));
  check("exact11 helper bindings",Object.keys(helpers).length===11&&same(helpers,M.helper_blobs));
  for(const [name,pin]of Object.entries(helpers))check("immutable current helper "+name,identities[name]?.computed_git_blob===pin);
  check("complete current source-only base",M.base_commit===null&&Object.values(M.current_runtime_authority).every(v=>v===null||v===false)&&Object.values(S.future_runtime).every(v=>v===null||v===false));
  check("scope22/24/382 and105/259",same([M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_installed_files_including_genuine_ledger,M.expected_fresh_products,M.expected_final_products,M.expected_imported_modules,M.expected_mathematical_source_closure,M.expected_custody_source_graph],[22,22,22,24,382,15,105,106,154,259,13,35,37]));
  check("no current historical interpreter layer",!/\ba\.a\b|\bCARRIER\b|historical_helper_blobs|_load_local\("original(?:267|273)/.test(core)&&M.historical_semantic_controller_calls===0);
  const oldCF=getFns(before["restore_inputs.py"]);
  for(const name of ["_load_local","regular_bytes","validate_checkout_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","install_exact"])check("ordinary CORE function unchanged "+name,CF[name]===oldCF[name]);
  check("CORE25 complete functions",Object.keys(CF).length===25);
  check("reader18 complete functions",Object.keys(AF).length===18);
  check("primitive bootstrap pins",inputs.includes('CONSTANTS_BLOB = "'+identities["target_constants.py"].computed_git_blob+'"')&&core.includes('INPUTS_BLOB = "'+identities["corridor_inputs.py"].computed_git_blob+'"'));
  check("reader current spec/primitive pins",A.includes('INPUTS_BLOB = "'+identities["corridor_inputs.py"].computed_git_blob+'"')&&A.includes('SPEC_BLOB = "'+identities["original279-spec.json"].computed_git_blob+'"'));
  check("fetch and collector reader pins",[fetch,collector].every(x=>x.includes('AUTHORITY_BLOB = "'+identities["original279_authority.py"].computed_git_blob+'"')));
  const provider=JSON.parse(F["original279-provider.json"]).artifacts;
  check("saved one279 provider tuple",provider.length===1&&provider[0].id===S.parent.artifact.id&&provider[0].size_in_bytes===S.parent.artifact.bytes&&provider[0].digest==="sha256:"+S.parent.artifact.sha256&&provider[0].workflow_run.id===S.parent.run_id&&provider[0].workflow_run.head_sha===S.parent.source_commit);
  check("actual parent279 exact scalar identity",S.parent.artifact.id===17928192626&&S.parent.artifact.bytes===2357792789&&S.parent.payload_files===255&&S.parent.zip_files===256&&S.parent.run_id===51988282296&&S.parent.job_id===160740341947&&S.parent.source_commit==="69a40c3935e0ca556c1e7d6407e83fa19c9e0f45"&&S.parent.base_commit==="8363215c1c713783884b378517fa77323b162d59");
  check("both accepted279 evidence indexes",S.historical.root_acceptance===I.original279.root_index&&S.historical.independent_acceptance===I.original279.independent_index&&M.original279_independent_acceptance==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c");
  check("whole inner273 retained without separate authority",S.retained_inner.member==="original/original273.zip"&&S.retained_inner.record.bytes===2323165684&&S.retained_inner.kept_inside_whole279===true&&!S.retained_inner.separate_provider_intake&&!S.retained_inner.historical_semantic_controller_reexecution);
  check("new105 baseline ledger is11937",C.ORIGINAL279_LEDGER.bytes===11937&&C.ORIGINAL279_LEDGER.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43"&&same(M.genuine_current279_baseline_ledger,C.ORIGINAL279_LEDGER));


  const sourceMap=Object.fromEntries(I.source_cohort.sources.map(x=>[x.module,x]));
  const auditMap=Object.fromEntries(I.source_cohort.audits.map(x=>[x.module,x]));
  const modules=C.APPLICATION_MODULES,endpoints=C.APPLICATION_AUDITS;
  check("frozen cohort unchanged",I.source_cohort.index==="f24198ad9565e148c9fbc547089f721815c69455"&&I.source_cohort.peer==="2c77ae12397cd69a39efc6b57b2e2142f2d0507f"&&I.source_cohort.proof_edits===0&&I.source_cohort.new_research===0);
  check("all35 source bodies and22 complete audits",Object.keys(sourceMap).length===35&&Object.keys(auditMap).length===22);
  check("22 source and24 endpoint uniqueness",modules.length===22&&new Set(modules).size===22&&endpoints.length===24&&new Set(endpoints).size===24);
  const actualArgs=endpoints.map(e=>C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]);
  check("exact24 arities total382",same(actualArgs,[24,9,22,9,10,30,13,22,20,9,20,19,9,21,9,13,11,13,20,9,24,13,20,13])&&actualArgs.reduce((a,b)=>a+b,0)===382);
  for(const name of ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_AUDIT_DELIMITERS","APPLICATION_SOURCE_DELIMITERS"])
    check("complete endpoint map "+name,same(Object.keys(C[name]).sort(),[...endpoints].sort()));
  for(const row of I.source_cohort.sources){
    check("literal selected source "+row.module,same(ident(row.raw),row.record));
    const imports=[...row.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    check("complete source import list "+row.module,same(imports,row.imports));
  }
  check("35-node51-edge mathematical DAG",I.source_cohort.graph.project_modules===35&&I.source_cohort.graph.project_edges===51&&same(I.source_cohort.graph.topological_order,C.APPLICATION_COMPILE_CLOSURE));
  const rank=new Map(C.APPLICATION_COMPILE_CLOSURE.map((m,i)=>[m,i]));
  let edges=0;const importsNeeded=new Set();
  for(const row of I.source_cohort.sources)for(const im of row.imports)if(im.startsWith("P196.")){
    check("DAG edge "+row.module+" -> "+im,rank.has(im)&&rank.get(im)<rank.get(row.module));edges++;
    if(!modules.includes(im))importsNeeded.add(im);
  }
  check("all51 project edges retained",edges===51);
  check("13 accepted mathematical inputs",same([...importsNeeded].sort(),[...C.APPLICATION_IMPORTED_MODULES].sort())&&importsNeeded.size===13);
  check("two unrelated accepted modules retained separately",C.APPLICATION_ACCEPTED_MODULES.length===15&&new Set(C.APPLICATION_ACCEPTED_MODULES).size===15&&C.APPLICATION_ACCEPTED_MODULES.filter(m=>!rank.has(m)).length===2&&C.APPLICATION_SOURCE_GRAPH.length===37);
  check("fresh source order is frozen topology",same(modules,I.source_cohort.graph.fresh_topological_order));
  const registry=R[C.APPLICATION_PROJECT];
  check("exact registry project/root/module map",same(Object.keys(R),[C.APPLICATION_PROJECT])&&same(registry.roots,modules)&&same(registry.modules,modules)&&same(registry.endpoints,endpoints)&&same(registry.endpoint_modules,Object.fromEntries(modules.flatMap(m=>C.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
  for(const row of C.APPLICATION_SOURCE_GRAPH){
    check("canonical graph path "+row.module,row.path==="lean/"+row.module.replaceAll(".","/")+".lean");
    if(sourceMap[row.module])check("runtime graph exact source "+row.module,row.git_blob===sourceMap[row.module].record.computed_git_blob&&row.bytes===sourceMap[row.module].record.bytes&&same(row.imports,sourceMap[row.module].imports));
  }
  for(const [i,module]of modules.entries()){
    const source=sourceMap[module],raw=source.raw,row=C.APPLICATION_SOURCE_INPUTS[i],ar=C.APPLICATION_IMPORTED_AUDIT_INPUTS[i],audit=auditMap[module];
    check("source input mapping "+module,row.module===module&&row.git_blob===source.record.computed_git_blob&&row.bytes===source.record.bytes&&row.canonical_path==="lean/"+module.replaceAll(".","/")+".lean"&&row.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/"));
    check("complete audit identity "+module,same(ident(audit.raw),audit.record)&&ar.module===module&&ar.git_blob===audit.record.computed_git_blob&&ar.bytes===audit.record.bytes&&ar.path===audit.path);
    check("audit examples remain complete "+module,[...audit.raw.matchAll(/^example\b/gm)].length===ar.endpoints.length&&ar.full_example_headers.length===ar.endpoints.length&&ar.explicit_arguments.length===ar.endpoints.length&&ar.proof_delimiters.length===ar.endpoints.length);
    for(const [j,e]of C.APPLICATION_ENDPOINTS[module].entries()){
      const header=C.APPLICATION_PUBLIC_TYPES[e],d=C.APPLICATION_SOURCE_DELIMITERS[e],aheader=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      const prior=I.source_cohort.full_api.endpoints.find(x=>x.endpoint===e);
      check("full selected source header "+e,header===prior.full_header&&d===":= by"&&count(raw,header+d)===1);
      check("full result and explicit arguments "+e,C.APPLICATION_RESULT_TYPES[e]===prior.full_result&&leanBinders(header).length===prior.arity&&prior.arity===C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]);
      check("full imported literal boundary "+e,ar.endpoints[j]===e&&ar.full_example_headers[j]===aheader&&ar.proof_delimiters[j]===C.APPLICATION_AUDIT_DELIMITERS[e]&&ar.proof_delimiters[j]===":= by"&&ar.explicit_arguments[j]===prior.arity&&count(audit.raw,aheader+ar.proof_delimiters[j])===1);
    }
  }
  for(const support of C.APPLICATION_SUPPORT_LITERALS)check("nonempty support literal "+support.name,support.full_literal.length>20&&support.matching_source_modules.length>0&&support.matching_source_modules.every(m=>sourceMap[m].raw.includes(support.full_literal)));
  check("selected corrected Std suppliers",C.APPLICATION_BLOBS["P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"]==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769"&&C.APPLICATION_SOURCE_GRAPH.some(x=>x.git_blob==="c76a1c50ce7429a4db18aac48aa4a74e439d9063")&&!C.APPLICATION_SOURCE_GRAPH.some(x=>["00b8a5a9717558a1328628f48ded922fe4ca86e8","67cd42b4b5ba947fed7fded149635c7bfdbd8b61"].includes(x.git_blob)));
  check("selected e197 full generic audit",C.APPLICATION_IMPORTED_AUDIT_INPUTS[0].git_blob==="e197e44ec02683a17002f60510ad311ee27cd937");
  check("all259 product paths unique",C.APPLICATION_FRESH_PRODUCT_PATHS.length===154&&new Set(C.APPLICATION_FRESH_PRODUCT_PATHS).size===154&&C.APPLICATION_RETAINED_PRODUCT_PATHS.length===105&&new Set([...C.APPLICATION_FRESH_PRODUCT_PATHS,...C.APPLICATION_RETAINED_PRODUCT_PATHS]).size===259);
  check("exact current target guards",inputs.includes('len(modules) == len(set(modules)) == 22')&&inputs.includes('len(endpoints) == len(set(endpoints)) == 24')&&inputs.includes('sum(counts) == 382'));


  const raw=I.original279.raw,P={},LP={};
  for(const [name,row]of Object.entries(raw)){
    check("recovered original279 raw "+name,same(ident(row.raw),row.record));
    P[name]=JSON.parse(row.raw);LP[name]=U.parseLosslessJSON(row.raw);
  }
  const h=S.historical,report=P.canonical,intake=P.intake,acceptance=P.acceptance,full=P.audits;
  const historicalManifest=JSON.parse(I.original279.actual279_bound_manifest_raw);
  check("actual bound279 manifest exact bytes",same(ident(I.original279.actual279_bound_manifest_raw),h.manifest_record)&&same(historicalManifest,h.manifest_data));
  const nullOld=JSON.parse(before["candidate-inputs.json"]),nullBound={...historicalManifest,base_commit:null};
  check("preserved NULL manifest differs only at actual base",same(nullOld,nullBound)&&historicalManifest.base_commit===S.parent.base_commit);
  check("all four fixed raw member pins",["canonical","acceptance","audits","intake"].every((k)=>{const ext={canonical:"-verification.json",acceptance:"-acceptance.json",audits:"-full-imported-audits.json",intake:"-intake.json"}[k];return same(raw[k].record,h.fixed_raw_records[h.runtime+ext]);}));
  check("actual279 raw canonical identity and success",report.source_commit===S.parent.source_commit&&report.base===S.parent.base_commit&&report.status==="passed"&&report.errors.length===0&&report.phases.build.selected_module_count===5&&report.phases.build.returncode===0);
  check("actual279 five FIRST keys",report.phases.kernel_replay.requested_replay_count===5&&report.phases.kernel_replay.module_count===5&&report.phases.kernel_replay.accepted_unchanged_count===0&&same(report.phases.kernel_replay.accepted_module_keys,h.new_keys)&&same(acceptance.accepted_module_keys,h.new_keys));
  check("actual279 retained10 plus five yields15 keys",Object.keys(h.retained_keys).length===10&&Object.keys(h.new_keys).length===5&&same({...h.retained_keys,...h.new_keys},C.APPLICATION_ACCEPTED_KEYS)&&same(h.accepted_keys,C.APPLICATION_ACCEPTED_KEYS));
  check("actual279 complete5 endpoints and53 args",acceptance.full_source_audits===5&&acceptance.full_imported_examples===5&&acceptance.explicit_arguments===53&&same(acceptance.explicit_endpoint_argument_counts,h.argument_counts)&&same(acceptance.complete_source_public_types,h.public_types)&&same(acceptance.public_result_types,h.result_types)&&same(full.inputs,h.audit_inputs));
  check("original279 current11937 ledger identity",same(acceptance.current_ledger,C.ORIGINAL279_LEDGER)&&same(full.ledger_before,C.ORIGINAL279_LEDGER)&&same(full.ledger_after,C.ORIGINAL279_LEDGER)&&acceptance.foundation_key_present_in_current_ledger===false);
  check("historical intake remains70/71/11217",intake.retained_products===70&&intake.installed_files_including_ledger===71&&intake.genuine_original267_ledger.bytes===11217&&same(intake.genuine_original267_ledger,h.previous_genuine267_ledger));
  const productMap={...intake.installed_original_product_records,...acceptance.fresh_product_records};
  check("all105 exact output product records",Object.keys(productMap).length===105&&Object.keys(intake.installed_original_product_records).length===70&&Object.keys(acceptance.fresh_product_records).length===35&&same(productMap,C.ORIGINAL279_PRODUCTS));
  check("protected historical109 source/control pins",Object.keys(h.protected_sources.files).length===109&&same(intake.protected_sources,h.protected_sources));
  check("historical raw compiler identities",same(acceptance.compiler_observations,h.compiler_observations)&&same(intake.compiler_observation_record,h.compiler_observations["before-installation"]));
  check("retained native2 keys kept",same(acceptance.retained_native2_keys,C.NATIVE2_RETAINED_KEYS)&&Object.keys(C.NATIVE2_RETAINED_KEYS).length===2);
  const oldEpoch=LP.intake.value.installed_dependency_fingerprints,finalEpoch=LP.acceptance.value.all105_product_fingerprints;
  check("raw historical large stat integers preserved",LP.intake.statistics.tagged_numbers>0&&LP.acceptance.statistics.tagged_numbers>0);
  check("historical70/105 exact raw integer correspondence",Object.keys(oldEpoch).length===70&&Object.keys(finalEpoch).length===105&&Object.keys(oldEpoch).every(k=>U.equalLosslessValues(oldEpoch[k],finalEpoch[k])));
  check("original imported105 epochs exact",U.equalLosslessValues(LP.audits.value.all105_product_fingerprints_before,finalEpoch)&&U.equalLosslessValues(LP.audits.value.all105_product_fingerprints_after,finalEpoch));
  check("no rounded stat tables embedded in static spec",!("before70" in h)&&!("after105" in h)&&!("historical_before70" in h)&&!("historical_final105" in h)&&S.historical.stat_epoch_policy!==undefined);
  for(const [name,record]of Object.entries(productMap))check("product identity fields "+name,same(Object.keys(record).sort(),["bytes","computed_git_blob","sha256"].sort())&&Number.isSafeInteger(record.bytes)&&/^[0-9a-f]{40}$/.test(record.computed_git_blob)&&/^[0-9a-f]{64}$/.test(record.sha256));
  check("raw4 receipt correspondence",same(acceptance.canonical_report,raw.canonical.record)&&same(acceptance.intake,raw.intake.record)&&same(acceptance.full_imported_audits,raw.audits.record));
  for(const row of h.source_graph)check("historical selected canonical source binding "+row.module,report.source_modules_sha256[row.module]!==undefined&&h.protected_sources.files[row.path].computed_git_blob===row.git_blob);
  check("historical complete imported commands",same(h.audit_commands,full.results.map(x=>x.command))&&full.results.every(x=>x.returncode===0&&!x.timeout&&x.cleanup.parent_reaped&&x.cleanup.group_absent&&x.cleanup.output_pipe_complete));
  const oldBindingKeys=outerKeys(before["collect_evidence.py"],"    binding = {");
  const selectedBindingKeys=JSON.parse(AF.validate_binding.match(/require\(set\(b\) == set\((\[[^\n]+\])\)/)[1]);
  check("binding field set from actual279 collector",same([...selectedBindingKeys].sort(),[...oldBindingKeys].sort())&&selectedBindingKeys.includes("copied_files"));
  const oldAfterKeys=outerKeys(oldCF.finish_after_and_check,"        after = {");
  const afterKeys=[...new Set([...AF.validate_original279.matchAll(/\bafter\["([^"]+)"\]/g)].map(m=>m[1]))];
  check("all after-reader accesses have actual279 constructor fields",afterKeys.every(k=>oldAfterKeys.includes(k)),afterKeys);
  const oldPreparationKeys=new Set([...outerKeys(oldCF.prepare_restore_admit,"    state = {"),...outerKeys(oldCF.prepare_restore_admit,"        state.update({"),"intake","elapsed_seconds"]);
  const expectedPrepKeys=outerKeys(AF.validate_original279,"    expected_preparation = {");
  check("preparation constructor exact field set",same([...oldPreparationKeys].sort(),expectedPrepKeys.sort()));
  directPaths(A,"SPEC",S,"reader SPEC");
  directPaths(A,"h",h,"reader historical alias");
  directPaths(A,"p",S.parent,"reader parent alias");
  directPaths(A,"artifact",S.parent.artifact,"reader artifact alias");
  directPaths(A,"intake",intake,"reader original intake");
  directPaths(A,"acceptance",acceptance,"reader original acceptance");
  directPaths(A,"full",full,"reader original imported");
  directPaths(A,"report",report,"reader original canonical");
  directPaths(A,"replay",report.phases.kernel_replay,"reader original FIRST");
  directPaths(fetch,"SPEC",S,"fetch SPEC");
  directPaths(fetch,"parent",S.parent,"fetch parent");
  directPaths(core,"SPEC",S,"CORE SPEC");
  directPaths(collector,"SPEC",S,"collector SPEC");
  directPaths(preflight,"manifest",M,"preflight current manifest");
  directPaths(runner,"manifest",M,"runner current manifest");
  directPaths(workflow,"manifest",M,"workflow current manifest");


  function attributes(source,prefix,names,label){
    const all=[...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(x=>x[1]))];
    check(label+" complete exported attributes",all.every(x=>names.has(x)),all);
  }
  const inputExports=new Set([...Object.keys(IF),"t"]),authorityExports=new Set([...Object.keys(AF),"c","t","SPEC","SPEC_RAW","f","require"]);
  const coreExports=new Set([...Object.keys(CF),...Object.keys(C),"a","c","SPEC","HELPER_BLOBS","git_blob","record","parse_json","source_path","build_paths","require","INTAKE_SCHEMA","AFTER_SCHEMA","ACCEPTANCE_SCHEMA","APPLICATION_SUCCESS"]);
  for(const [label,src]of [["reader",A],["fetch",fetch],["CORE",core],["collector",collector]])attributes(src,"c",inputExports,label);
  for(const [label,src]of [["fetch",fetch],["CORE",core],["collector",collector]])attributes(src,"a",authorityExports,label);
  for(const [label,src]of [["preflight",preflight],["runner",runner],["checker",F["check.py"]]])attributes(src,"t",coreExports,label);
  attributes(core,"g",new Set([...Object.keys(FF),"a"]),"CORE fetch interface");
  check("reader does not execute old proof/controllers",!/\bsubprocess\b|exec\(|eval\(|\bimport requests\b/.test(A)&&count(A,"spec_from_file_location(")===1);
  check("token minted after all raw accepted evidence",AF.authenticate_inputs.indexOf("validate_original279(")<AF.authenticate_inputs.indexOf('"_token": _LIVE_AUTHORITY')&&AF.require_live_authority.includes('authority.get("_token") is _LIVE_AUTHORITY'));
  check("complete member name and length guard",AF.inspect_carrier.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')&&AF.zip_members.includes('name.casefold() not in folded')&&AF.zip_members.includes('not info.flag_bits & 1')&&AF.zip_members.includes("stat.S_IFREG"));
  check("all small raw files and large inner bytes measured",AF.inspect_carrier.includes('set(binding["files"]) - {inner_name}')&&AF.inspect_carrier.includes("stream_inner_member(")&&AF.inspect_carrier.includes("len(actual) == 255")&&AF.stream_inner_member.includes("got == expected"));
  check("archive immutable stream guards",AF.archive_identity.includes("os.O_NOFOLLOW")&&AF.archive_identity.includes('size == pin["bytes"]')&&AF.archive_identity.includes('sha.hexdigest() == pin["sha256"]')&&AF.archive_identity.includes("c._stable(path.lstat())"));
  check("raw105 products and15 same-object keys precede live token",AF.validate_original279.includes("len(products) == 105")&&AF.validate_original279.includes("keys == t.APPLICATION_ACCEPTED_KEYS")&&AF.validate_original279.includes('t.FOUNDATION not in ledger')&&AF.validate_original279.includes('not set(ledger) & set(t.APPLICATION_MODULES)'));
  check("Python historical integer epoch comparisons are separate",AF.validate_original279.includes('validate_fingerprints(intake["installed_dependency_fingerprints"]')&&AF.validate_original279.includes('validate_fingerprints(acceptance["all105_product_fingerprints"]')&&AF.validate_original279.includes('{name: final105[name] for name in before70} == before70'));
  check("original log truncation remains qualified",AF.validate_original279.includes('after["displayed_build_log_may_be_truncated"] is True')&&CF.validate_current_canonical.includes('"displayed_build_log_may_be_truncated": True'));
  check("single fixed279 acquisition endpoint",count(fetch,'["archive_download_url"]')===3&&FF._archive_response.includes('SPEC["parent"]["artifact"]["archive_download_url"]')&&!/retry|api\.github\.com/.test(FF.main));
  check("before-intake compiler required",FF.main.indexOf("require_preacquisition_compiler(root, tmp)")<FF.main.indexOf("_archive_response(token)")&&CF.check_compiler_before_acquisition.includes("current_manifest(root)")&&CF.check_compiler_before_acquisition.includes("c.require_fresh_products_absent(root)"));
  check("acquisition counter saved before endpoint",FF.main.indexOf('receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1')<FF.main.indexOf("_archive_response(token)")&&FF.main.indexOf('receipt["original279_acquisitions"] = 1')<FF.main.indexOf("_archive_response(token)"));
  check("no credential on storage request",FF._archive_response.includes('headers={"Authorization": "Bearer " + token')&&FF._archive_response.includes('urllib.request.Request(location, headers={"User-Agent"')&&!FF._archive_response.slice(FF._archive_response.indexOf("urllib.request.Request(location")).includes("Authorization"));
  check("current restoration has one live authentication",count(CF.prepare_restore_admit,"a.authenticate_inputs(")===1&&CF.prepare_restore_admit.indexOf("a.authenticate_inputs(")<CF.prepare_restore_admit.indexOf("install_exact(")&&CF.prepare_restore_admit.includes("len(install) == 106")&&CF.prepare_restore_admit.includes('len(authority["products"]) == 105'));
  check("fresh after authentication grants no installation",count(CF.finish_after_and_check,"a.authenticate_inputs(")===1&&!CF.finish_after_and_check.includes("install_exact(")&&CF.validate_acquisition.includes("a.require_live_authority(authority)"));
  check("actual105 installation epoch measured after installation",CF.prepare_restore_admit.indexOf("fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)")>CF.prepare_restore_admit.indexOf("install_exact(")&&CF.validate_intake.includes("fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)")&&CF.finish_after_and_check.includes("len(old_after) == 105"));
  check("only22 measured current FIRST keys added",CF.validate_current_canonical.includes('ledger == {**parent["ledger"], **keys}')&&CF.validate_current_canonical.includes("FOUNDATION not in parent")&&CF.validate_current_canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 22')&&CF.validate_current_canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0'));
  check("259 product epochs and unchanged ledger across full examples",CF.validate_full_imported.includes('receipt["all259_product_fingerprints_before"]')&&CF.validate_full_imported.includes('receipt["all259_product_fingerprints_after"]')&&CF.validate_full_imported.includes("before == after == canonical")&&CF.validate_full_imported.includes('receipt["ledger_before"] == receipt["ledger_after"]'));
  check("22 files24 examples382 arguments source runner",runner.includes("len(inputs) == 22")&&runner.includes("len(t.APPLICATION_AUDITS) == 24 and sum(arguments) == 382")&&runner.includes('receipt["full_example_count"] == 24')&&runner.includes("range(22)"));
  check("strict compiler raw streams precede decisions",CF.measured_compiler.indexOf('f._owned_file_write(tmp, stdout_name, stdout_raw)')<CF.measured_compiler.indexOf('require(observation["returncode"] == 0')&&CF.measured_compiler.indexOf('f._owned_file_write(tmp, stderr_name, stderr_raw)')<CF.measured_compiler.indexOf('require(observation["returncode"] == 0')&&CF.measured_compiler.includes("timeout=30, check=False"));
  check("single declared compiler command",count(CF.measured_compiler,'command = ["lake", "env", "lean", "--version"]')===1&&CF.compiler_observation_record.includes('stdout_raw.decode("utf-8", errors="strict").strip() == COMPILER_VERSION'));
  check("full audit no product output or replays",runner.includes('command = ["lake", "env", "lean", str(local)]')&&!/["'](?:-o|--output|--run|--recheck)["']/.test(runner)&&runner.includes('"kernel_replay_invocations": 0')&&runner.includes('"accepted_input_compilations": 0'));
  check("imported process cleanup retained",runner.includes("start_new_session=True")&&runner.includes("os.killpg(pid, 0)")&&runner.includes("signal.SIGKILL")&&runner.includes('assert not cleanup.get("unexpected_residual_group", False)')&&runner.includes('receipt["failure_snapshot_error"]'));
  check("collector acquisition unknown until read",collector.includes("CURRENT_ACQUISITIONS = None")&&CO.preserve_acquisition_accounting.includes('count = receipt["current_parent_acquisitions"]')&&CO.main.indexOf("preserve_acquisition_accounting")<CO.main.indexOf("preserve_archive"));
  check("archive custody before expensive hash",CO.preserve_archive.indexOf("os.link(source, target, follow_symlinks=False)")<CO.preserve_archive.indexOf("identity = a.archive_identity(archive, remaining)")&&CO.preserve_archive.includes("UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY")&&CO.preserve_archive.includes('UNVERIFIED.pop(diagnostic_name)'));
  check("whole279 only no duplicated inner archive",CO.preserve_archive.includes('"original/original279.zip"')&&!CO.preserve_archive.includes("original273")&&CO.main.includes('"loose_duplicate_inner_archives_preserved": False'));
  check("owner-required current source closure retained",CO.preserve_current.includes('names.update(c.source_path(module) for module in entry["modules"])')&&CF.validate_checkout_sources.includes('for module in entry["modules"]'));
  check("all raw current receipts retained",["-selected-inputs.json","-preparation.json","-intake.json","-verification.json","-verification.log","-full-imported-audits.json","-after.json","-acceptance.json"].every(x=>CO.preserve_current.includes(x))&&CO.preserve_compiler_observations.includes('(".stdout", ".stderr", ".json")'));


  const wfPins=pyData(workflow.match(/          pins = (\{[\s\S]*?\n          \})\n          for name/)[1],{});
  check("workflow exact12 current body pins",Object.keys(wfPins).length===12&&same(wfPins,{...helpers,"restore_inputs.py":identities["restore_inputs.py"].computed_git_blob}));
  const sparse=workflow.match(/sparse-checkout: \|\n([\s\S]*?)      - name:/)[1].trim().split("\n").map(x=>x.trim());
  check("exact8 sparse routes",sparse.length===8&&sparse.includes("/lean/")&&sparse.includes("/tools/")&&sparse.includes("/"+C.APPLICATION_PACKET+"/")&&sparse.includes("/research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/"));
  function covered(path){return sparse.some(x=>x==="**/AGENTS.md"&&path.endsWith("AGENTS.md")||x.startsWith("/")&&(x.endsWith("/")?path.startsWith(x.slice(1)):path===x.slice(1)));}
  const staticPaths=new Set([...Object.keys(F).map(n=>C.APPLICATION_PACKET+"/"+n),...C.APPLICATION_SOURCE_GRAPH.map(x=>x.path),...C.APPLICATION_SOURCE_INPUTS.map(x=>x.path),...C.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.path),...C.APPLICATION_OWNER_PINS.map(x=>x.path),...C.CONTROLS,...Object.keys(C.CONTROL_PINS),C.APPLICATION_WORKFLOW,"lean/registry.d/"+C.APPLICATION_PROJECT+".json","AGENTS.md",".github/workflows/verify.yml"]);
  check("all concrete current paths covered",Array.from(staticPaths).every(covered),{concrete_paths:staticPaths.size});
  check("all owner-dependent canonical sources covered by full lean route",sparse.includes("/lean/")&&preflight.includes('for module in entry["modules"]')&&preflight.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)'));
  const activation=[...C.APPLICATION_SOURCE_INPUTS.map(x=>x.canonical_path),"lean/registry.d/"+C.APPLICATION_PROJECT+".json",C.APPLICATION_PACKET+"/candidate-inputs.json",C.APPLICATION_WORKFLOW];
  check("exact25 activation paths",activation.length===25&&new Set(activation).size===25&&same(activation,I.inventory.activation_paths)&&preflight.includes("len(exact_paths) == 25")&&preflight.includes("changed == exact_paths"));
  check("all fresh canonical sources absent at immediate base",preflight.includes('for path in fresh_paths | {manifest["workflow_path"]}')&&preflight.includes('["git", "cat-file", "-e", base + ":" + path]')&&preflight.includes('== "A", path'));
  check("all staged helpers/source/audits anchored at base",preflight.includes('git("rev-parse", base + ":" + manifest["packet"] + "/" + name) == blob')&&count(preflight,'git("rev-parse", base + ":" + row["path"]) == row["git_blob"]')===2);
  check("only NULL base becomes bound",preflight.includes('comparison["base_commit"] = None')&&preflight.includes('old_manifest == comparison and old_manifest["base_commit"] is None'));
  check("hosted AST and imports precede acquisition",workflow.indexOf("ast.parse(")<workflow.indexOf("fetch_original279.py\n")&&workflow.indexOf("/preflight.py")<workflow.indexOf("/fetch_original279.py")&&preflight.includes('ast.parse(core_raw.decode("utf-8")'));
  check("strict compiler precedes only original279 request",workflow.indexOf("restore_inputs.py check_compiler")<workflow.indexOf("fetch_original279.py\n")&&count(workflow,"/fetch_original279.py\n")===1);
  check("unchanged canonical verifier one changed-scope execution",count(workflow,'tools/verify.py --changed "$BASE_COMMIT"')===1&&!/--recheck|--audit-only|--replay-all/.test(workflow));
  check("one-thread and same resource limits",same(M.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1})&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')&&workflow.includes("timeout 1800")&&workflow.includes("timeout 900")&&workflow.includes("ulimit -v 8388608"));
  check("full imported900/60 retained",runner.includes("audit_deadline = time.monotonic() + 900")&&runner.includes("timeout=min(60, remaining)")&&runner.includes("time.monotonic() <= audit_deadline"));
  check("always retain and upload after failure",count(workflow,'if: always()')===2&&workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0")&&workflow.includes("cancel-in-progress: false"));
  function keyContract(c){
    const es=c.APPLICATION_AUDITS,ms=c.APPLICATION_MODULES;
    return ms.length===22&&new Set(ms).size===22&&es.length===24&&new Set(es).size===24&&
      ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_AUDIT_DELIMITERS","APPLICATION_SOURCE_DELIMITERS"].every(k=>same(Object.keys(c[k]).sort(),[...es].sort()))&&
      es.every(e=>typeof c.APPLICATION_RESULT_TYPES[e]==="string"&&c.APPLICATION_RESULT_TYPES[e]!==""&&c.APPLICATION_AUDIT_DELIMITERS[e]===":= by"&&c.APPLICATION_SOURCE_DELIMITERS[e]===":= by")&&
      c.APPLICATION_RETAINED_PRODUCT_PATHS.length===105&&c.APPLICATION_FRESH_PRODUCT_PATHS.length===154&&
      new Set([...c.APPLICATION_RETAINED_PRODUCT_PATHS,...c.APPLICATION_FRESH_PRODUCT_PATHS]).size===259;
  }
  check("current target data passes complete predicate",keyContract(C));
  const mutations=[
    c=>delete c.APPLICATION_RESULT_TYPES[endpoints[0]],
    c=>c.APPLICATION_RESULT_TYPES[endpoints[0]]="",
    c=>c.APPLICATION_PUBLIC_TYPES[endpoints[0]+".extra"]="bad",
    c=>c.APPLICATION_AUDITS.push(endpoints[0]),
    c=>c.APPLICATION_AUDIT_DELIMITERS[endpoints[0]]=" := by",
    c=>c.APPLICATION_SOURCE_DELIMITERS[endpoints[0]]=" := by",
    c=>c.APPLICATION_RETAINED_PRODUCT_PATHS.pop(),
    c=>c.APPLICATION_FRESH_PRODUCT_PATHS[0]=c.APPLICATION_RETAINED_PRODUCT_PATHS[0]
  ];
  for(const [n,mutate]of mutations.entries()){const c=JSON.parse(JSON.stringify(C));mutate(c);check("negative target/schema mutation "+n,!keyContract(c));}
  check("manifest unavailable future receipts remain NULL",M.base_commit===null&&M.current_runtime_authority.ready===false&&M.current_runtime_authority.receipt===null&&M.current_runtime_authority.keys===null);
  return {schema:"P196.Root179.Corridor22Native.AuthorResult.v1",status:"PASS_SOURCE_ONLY",checks:checks.length,failed_checks:0,
    scope:{files:14,inverse_stages:16,source_modules:22,full_endpoints:24,explicit_arguments:382,accepted_modules:15,accepted_products:105,final_products:259,activation_paths:25},
    qualification:"Only saved source, literal data, raw-byte and lossless historical-stat correspondence checks. No Python/AST, controller, archive, Lean, provider or ref execution.",
    results:checks};
}
