"use strict";
/* Source-only original-copy decoder/validator. No provider, filesystem or native action.
 * Entry verifyHistorical239CopyActual(input, U), with pinned P196RawDataBytes.
 * Caller supplies the complete authentic log, terminal job JSON and bound activation.
 * No incomplete input or status-only observation can admit copied historical bytes.
 */
function verifyHistorical239CopyActual(input,U) {
  const out={schema:"p196-historical239-actual-copy-checks-v1",
    status:"REJECTED_NO_COPY_ADMISSION",copy_admission:false,new_native_acceptance:false,
    new_mathematical_credit:0,cross_context_acceptance:false,checks:[],diagnostics:[],
    originals:[],incomplete_streams:[],expected_execution:null,
    actions:{provider:0,original_endpoint:0,native:0,compile:0,replay:0,proof_audit:0,refs:0}};
  const active=new Map(),completed=new Map();
  const need=(ok,label)=>{if(!ok)throw Error(label);};
  const check=(ok,label)=>{need(ok,label);out.checks.push(label);};
  const own=(o,k)=>o!==null&&typeof o==="object"&&Object.prototype.hasOwnProperty.call(o,k);
  const obj=o=>o!==null&&typeof o==="object"&&!Array.isArray(o);
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const keys=(o,want,label)=>need(obj(o)&&same(Object.keys(o).sort(),want.slice().sort()),label);
  const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  const hex64=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
  const integer=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
  const parse=raw=>U.parseLosslessJSON(raw).value;
  const bytes=raw=>U.utf8Encode(raw,U.LIMITS.logical_record_bytes);
  const identity=raw=>U.rawIdentity(raw);
  const normalized=(r,full=true)=>{
    need(obj(r)&&integer(r.bytes)&&hex64(r.sha256),"Invalid byte/SHA record");
    const git=own(r,"git_blob")?r.git_blob:r.computed_git_blob;
    if(own(r,"git_blob")&&own(r,"computed_git_blob"))need(r.git_blob===r.computed_git_blob,"Conflicting Git fields");
    need(!full||hex40(git),"Missing exact Git record");
    need(git===undefined||hex40(git),"Invalid optional Git record");
    return git===undefined?{bytes:r.bytes,sha256:r.sha256}:{bytes:r.bytes,sha256:r.sha256,git_blob:git};
  };
  const matches=(observed,expected,full=true)=>{
    const a=normalized(observed,full),b=normalized(expected,full);
    return Object.keys(b).every(k=>a[k]===b[k]);
  };
  const exactRaw=(raw,record,label)=>{
    need(typeof raw==="string",label+" raw text is missing");
    const r=identity(bytes(raw));need(matches(r,record),label+" identity differs");return r;
  };
  const pinOf=(raw)=>normalized(identity(bytes(raw)));
  const safe=(path,directory=false)=>{
    need(typeof path==="string"&&path.length>0&&path.length<=2048&&!path.startsWith("/")
      &&!path.includes("\\")&&!path.includes("\0")&&!path.includes("\r")&&!path.includes("\n"),"Unsafe relative member");
    const p=directory&&path.endsWith("/")?path.slice(0,-1):path;
    need(p.length>0&&p.split("/").every(x=>x!==""&&x!=="."&&x!==".."&&!x.includes(":")),"Unsafe relative component");
    if(directory)need(path.endsWith("/"),"Directory must end in slash");
    return path;
  };
  const rootPath=root=>{need(typeof root==="string","Missing logical root");if(root!=="")safe(root,true);return root;};
  const pyJSON=value=>{
    function ordered(x){
      if(x===null||typeof x!=="object")return x;
      need(!own(x,"$p196_json_number"),"Do not reserialize original decimal/large-integer JSON");
      if(Array.isArray(x))return x.map(ordered);
      const y={};for(const k of Object.keys(x).sort())y[k]=ordered(x[k]);return y;
    }
    return JSON.stringify(ordered(value),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
  };
  const fixed={
    utility:{bytes:20373,git_blob:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",sha256:"c2c6b6131c542f09d33e4a0fa45ad6e6cbb05f2bc8ca60b2e0b937b5eb366425"},
    controller:{bytes:41362,git_blob:"9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a",sha256:"498ca2766b406a373103376e93d74f83f75b00e6c498d014557fcff729a5b45d"},
    spec:{bytes:35668,git_blob:"eb2e8831a9ed8cdb8f0c3f05f1f6c59bbaf5c501",sha256:"9e96d22a16f61348cacf27859aabc87ad6f577b68702fcc7c92401b50f79cf73"},
    final_exporter:{bytes:1940,git_blob:"35a42e6feb4783fe16ff245365669bf7c540da2b",sha256:"bc06fc79afe9e91a8c5d79e1016180d1e31429eb3c79db6a4f19124438f3f1c5"}
  };
  try {
    check(obj(input)&&input.schema==="p196-historical239-actual-copy-input-v1","Input schema");
    need(U&&typeof U.parseLosslessJSON==="function"&&typeof U.rawIdentity==="function","Pinned byte utility required");
    const ur=exactRaw(input.utility.raw,input.utility.record,"Utility");
    check(matches(ur,fixed.utility),"Canonical utility identity");
    for(const name of ["controller","spec","final_exporter"]){
      const row=input.frozen[name];
      exactRaw(row.raw,row.record,"Frozen "+name);
      check(matches(row.record,fixed[name]),"Exact frozen "+name);
    }
    const spec=parse(input.frozen.spec.raw),target=spec.target,E=input.expected,O=input.originals;
    need(obj(E)&&obj(O)&&obj(E.execution),"Root expected inputs are unbound");
    const ex=E.execution;out.expected_execution=ex;
    check(ex.repository===spec.repository&&ex.branch===spec.branch&&hex40(ex.source_commit)&&hex40(ex.base_commit)
      &&integer(ex.run_id,1)&&integer(ex.job_id,1)&&ex.attempt===1
      &&ex.workflow_name===spec.workflow.name&&ex.job_name===spec.workflow.job_name,
      "Explicit Root source/base/run/job/attempt and workflow expectation");
    for(const name of ["original_log","terminal_job","bound_activation","active_workflow","final_binding"])
      normalized(E.records[name]);
    check(typeof O.log_raw==="string"&&bytes(O.log_raw).length<=33554432,"Complete original log within32MiB");
    out.original_log_record=exactRaw(O.log_raw,E.records.original_log,"Whole original LOG");
    out.original_terminal_job_record=exactRaw(O.terminal_job_raw,E.records.terminal_job,"Original terminal job");
    out.bound_activation_record=exactRaw(O.bound_activation_raw,E.records.bound_activation,"Actual bound activation");
    const terminal=parse(O.terminal_job_raw);
    let job;
    if(O.terminal_job_format==="github_job")job=terminal;
    else {
      need(O.terminal_job_format==="github_jobs_response","Terminal job format must be explicit");
      need(terminal.total_count===1&&Array.isArray(terminal.jobs)&&terminal.jobs.length===1,"Exactly one original terminal job");
      job=terminal.jobs[0];
    }
    check(job.id===ex.job_id&&job.run_id===ex.run_id&&job.run_attempt===1&&job.head_sha===ex.source_commit
      &&job.name===ex.job_name,"Original job is the exact current execution");
    out.terminal_observation={status:job.status,conclusion:job.conclusion};
    if(own(job,"workflow_name"))check(job.workflow_name===ex.workflow_name,"Terminal workflow name");
    const activation=parse(O.bound_activation_raw);
    check(activation.schema==="p196-historical239-copy-activation-v1"&&activation.active===true
      &&activation.base_commit===ex.base_commit&&matches(activation.controller,fixed.controller)
      &&matches(activation.spec,fixed.spec)&&matches(activation.workflow,E.records.active_workflow)
      &&hex40(activation.source_peer_git_blob),"Actual activation binds exact controller/spec/workflow/base");
    check(["future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>activation[k]===null),
      "Activation did not fabricate current runtime fields");
    const clearance=activation.primary_clearance,search=activation.held_body_search;
    check(obj(clearance)&&obj(search)&&clearance.state==="RESERVED_FIRST_PRIMARY_INTAKE"
      &&clearance.artifact_id===17951910982&&clearance.prior_endpoint_requests===0
      &&clearance.task===spec.task.name&&clearance.fence===1&&hex40(clearance.receipt_git_blob)
      &&activation.delivery_mode==="FIRST_PRIMARY_INTAKE"&&activation.held_primary_path===null
      &&search.result==="NO_HELD_TARGET_OR_PRIMARY"&&hex40(search.evidence_git_blob)
      &&search.target_source===target.source.git_blob
      &&search.target_olean_sha256===target.products[Object.keys(target.products).find(k=>k.endsWith(".olean"))].sha256,
      "Bound sole primary320 intake and exact held-body disposition");
    check(integer(clearance.checked_at_unix)&&integer(clearance.expires_at_unix)
      &&integer(search.checked_at_unix)&&clearance.checked_at_unix<=search.checked_at_unix
      &&search.checked_at_unix<=clearance.expires_at_unix
      &&clearance.expires_at_unix-clearance.checked_at_unix<=7200,
      "Bound clearance timestamps are exact finite integers");
    const selected={...target.products};
    selected[target.source.member]=target.source;
    selected[target.canonical_report.member]=target.canonical_report;
    selected[target.historical_ledger.member]=target.historical_ledger;
    check(Object.keys(target.products).length===7&&Object.keys(selected).length===10,"Exact seven products plus source/report/ledger");
    const historicalMembers=new Set([...Object.keys(selected),"historical239-products.json"]);
    const lines=O.log_raw.split("\n");let copyStatus=0,historicalConsoleBytes=0,finalMarkers=0;
    const markerNames=new Set(["HISTORICAL239_RAW_BEGIN","HISTORICAL239_RAW_CHUNK","HISTORICAL239_RAW_COMPLETE",
      "PRIMARY320_FINAL_RAW_BEGIN","PRIMARY320_FINAL_RAW_CHUNK","PRIMARY320_FINAL_RAW_COMPLETE","PRIMARY320_FINAL_MISSING"]);
    const stamped=/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]/;
    for(let lineIndex=0;lineIndex<lines.length;lineIndex++){
      const originalLine=lines[lineIndex],line=(originalLine.endsWith("\r")?originalLine.slice(0,-1):originalLine).replace(stamped,"");
      if(line==="HISTORICAL239_COPY_STATUS EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE"){copyStatus++;continue;}
      if(!/^(?:HISTORICAL239_RAW_|PRIMARY320_FINAL_)/.test(line))continue;
      const space=line.indexOf(" ");need(space>0,"Malformed original raw marker");
      const tag=line.slice(0,space);need(markerNames.has(tag),"Unknown original raw marker");
      need(tag!=="PRIMARY320_FINAL_MISSING","Final binding was missing");
      const p=parse(line.slice(space+1)),family=tag.startsWith("HISTORICAL239_")?"historical":"final";
      if(family==="historical"){historicalConsoleBytes+=bytes(line+"\n").length;need(historicalConsoleBytes<=8388608,"Historical console exceeds8MiB");}
      else finalMarkers++;
      need(obj(p)&&typeof p.member==="string","Raw marker member missing");safe(p.member);
      need(family==="historical"?historicalMembers.has(p.member):p.member==="artifact-bindings.json","Unexpected raw member");
      const key=family+":"+p.member,chunkBytes=family==="historical"?49152:16384;
      if(tag.endsWith("_BEGIN")){
        need(!active.has(key)&&!completed.has(key)&&active.size===0,"Duplicate/interleaved BEGIN");
        if(family==="historical"){keys(p,["member","record","chunks","qualification"],"Historical BEGIN fields");
          need(p.qualification==="COPY_ONLY_NO_NEW_ACCEPTANCE","Historical qualification differs");}
        else {keys(p,["member","record","chunks","chunk_bytes","native_acceptance"],"Final BEGIN fields");
          need(p.chunk_bytes===16384&&p.native_acceptance===false,"Final export contract differs");}
        const record=normalized(p.record);
        need(record.bytes>0&&record.bytes<=(family==="historical"?8388608:524288),"Raw whole-file bound");
        need(integer(p.chunks)&&p.chunks===Math.ceil(record.bytes/chunkBytes),"Declared chunk count");
        if(family==="historical"&&own(selected,p.member))need(matches(record,selected[p.member],false),"Pinned selected raw identity differs");
        if(family==="final")need(matches(record,E.records.final_binding),"Root final-binding expectation differs");
        active.set(key,{family,member:p.member,header:p,record,chunkBytes,chunks:[],raw:new Uint8Array(record.bytes),
          offset:0,begin_line:lineIndex+1});
      } else if(tag.endsWith("_CHUNK")){
        keys(p,["member","index","offset","bytes","base64"],"CHUNK fields");
        const state=active.get(key);need(state,"CHUNK without its BEGIN");
        need(integer(p.index)&&p.index===state.chunks.length&&p.index<state.header.chunks
          &&integer(p.offset)&&p.offset===state.offset&&integer(p.bytes,1)
          &&p.bytes===Math.min(chunkBytes,state.record.bytes-state.offset),"Noncontiguous or wrong-size CHUNK");
        const raw=U.decodeCanonicalBase64(p.base64);need(raw.length===p.bytes,"Decoded CHUNK byte count");
        state.raw.set(raw,state.offset);state.offset+=raw.length;
        state.chunks.push({index:p.index,offset:p.offset,bytes:p.bytes,line:lineIndex+1,record:identity(raw)});
      } else {
        const state=active.get(key);need(state,"COMPLETE without its BEGIN");
        if(family==="historical")keys(p,["member","record","chunks"],"Historical COMPLETE fields");
        else keys(p,["member","record","chunks","chunk_bytes","native_acceptance"],"Final COMPLETE fields");
        need(p.chunks===state.header.chunks&&same(p.record,state.header.record),"BEGIN/COMPLETE mismatch");
        if(family==="final")need(same(p,state.header),"Final BEGIN/COMPLETE fields differ");
        need(state.offset===state.record.bytes&&state.chunks.length===state.header.chunks,"Incomplete raw file");
        const record=identity(state.raw);need(matches(record,state.record),"Raw whole byte identity mismatch");
        const saved={family,member:state.member,record,base64:U.encodeCanonicalBase64(state.raw),
          begin_line:state.begin_line,complete_line:lineIndex+1,chunks:state.chunks};
        out.originals.push(saved);completed.set(key,{saved,raw:state.raw});
        active.delete(key);
      }
    }
    check(active.size===0&&completed.size===12&&historicalMembers.size===11
      &&[...historicalMembers].every(k=>completed.has("historical:"+k))
      &&completed.has("final:artifact-bindings.json"),"Complete11 historical plus1 final original files");
    check(job.status==="completed"&&job.conclusion==="success","Original terminal job completed successfully");
    check(copyStatus===1&&finalMarkers>=3,"Exactly one original copy-success status and complete final export");
    out.stream_totals={files:12,historical_files:11,final_files:1,historical_console_bytes:historicalConsoleBytes,
      chunks:out.originals.reduce((n,r)=>n+r.chunks.length,0)};
    const get=(member,family="historical")=>{const r=completed.get(family+":"+member);need(r,"Missing decoded member "+member);return r;};
    const data=(member,family="historical")=>parse(U.utf8Decode(get(member,family).raw));
    const binding=data("artifact-bindings.json","final"),capsule=data("historical239-products.json");
    keys(binding,["schema","status","actual","request_counts","files","retired_authenticated_archives","error",
      "new_native_acceptance","new_mathematical_credit","historical_endpoints","partial_bytes_preserved"],"Final binding fields");
    check(binding.schema==="p196-historical239-copy-complete-custody-v1"
      &&binding.status==="EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE"&&binding.error===null
      &&binding.new_native_acceptance===false&&binding.new_mathematical_credit===0
      &&binding.historical_endpoints===0&&binding.partial_bytes_preserved===true,"Final successful copy-only custody");
    keys(binding.actual,["source_commit","base_commit","run_id","job_id","attempt","metadata"],"Actual execution fields");
    check(["source_commit","base_commit","run_id","job_id","attempt"].every(k=>binding.actual[k]===ex[k]),
      "Final actual execution matches Root expected fields and terminal job");
    normalized(binding.actual.metadata);
    const counts={current_attempt_job_metadata:1,current_primary_metadata:1,current_primary_archive_endpoint:1,
      current_primary_storage_transfer:1,historical_metadata:0,historical_archive_endpoints:0};
    check(same(binding.request_counts,counts),"Exact one-primary request accounting with zero historical endpoints");
    need(obj(binding.files),"Missing final file map");
    const filePin=(path)=>{safe(path);need(own(binding.files,path),"Missing final-bound file "+path);
      const r=binding.files[path];need(r.status==="EXACT_SMALL_FILE","Unverified final file "+path);normalized(r);return r;};
    for(const path of Object.keys(binding.files)){safe(path);filePin(path);}
    const rawBound=(path,raw)=>need(matches(filePin(path),identity(raw)),"Final-bound bytes differ "+path);
    rawBound("current-input/spec.json",bytes(input.frozen.spec.raw));
    rawBound("current-input/copy_delivery.py",bytes(input.frozen.controller.raw));
    rawBound("current-input/activation.json",bytes(O.bound_activation_raw));
    check(matches(filePin("receipts/current-jobs.json"),binding.actual.metadata),"Actual job-metadata receipt pin");
    rawBound("receipts/current-execution.json",bytes(pyJSON(binding.actual)));
    filePin("receipts/current-primary-metadata.json");
    rawBound("receipts/held-body-search-and-clearance.json",bytes(pyJSON({
      held_body_search:search,primary_clearance:clearance,mode:activation.delivery_mode})));
    keys(capsule,["schema","status","module","source","accepted_key","toolchain","original239","current_copy_execution",
      "original_primary","route","files","ledger_statement","new_mathematical_credit","compile","replay","proof_audit","new_ledger_entries"],"Capsule fields");
    check(capsule.schema==="p196-historical239-original-products-copy-capsule-v1"
      &&capsule.status==="EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE"
      &&capsule.module===target.module&&same(capsule.source,target.source)
      &&capsule.accepted_key===target.accepted_key&&capsule.toolchain===target.toolchain
      &&same(capsule.original239,target.original239)&&same(capsule.current_copy_execution,binding.actual)
      &&same(capsule.original_primary,spec.current_primary)&&capsule.ledger_statement===target.ledger_claim
      &&["new_mathematical_credit","compile","replay","proof_audit","new_ledger_entries"].every(k=>capsule[k]===0),
      "Capsule source/original/current execution and zero-native qualification");
    check(Array.isArray(capsule.route)&&capsule.route.length===18&&spec.route.nodes.length===16&&spec.route.edges.length===15,
      "Exact16 archives and expanded247/239 route");
    const allFileNames=["current-input/spec.json","current-input/activation.json","current-input/copy_delivery.py",
      "receipts/current-jobs.json","receipts/current-execution.json","receipts/held-body-search-and-clearance.json",
      "receipts/current-primary-metadata.json","receipts/delivery-manifest.json",spec.paths.capsule];
    for(let i=1;i<=36;i++)allFileNames.push("receipts/event-"+String(i).padStart(3,"0")+".json");
    for(let i=0;i<16;i++){
      const r=capsule.route[i],n=spec.route.nodes[i];
      keys(r,["kind","node","archive_identity","binding","logical_root","inventory","unselected_members_individually_hashed"],"Archive route fields");
      check(r.kind==="ARCHIVE_ROOT"&&r.node===n.name&&matches(r.archive_identity,n.artifact,false)
        &&matches(r.binding,n.binding)&&r.unselected_members_individually_hashed===false,"Whole archive and pinned binding "+n.name);
      rootPath(r.logical_root);
      if(n.known_logical_root!==null)need(r.logical_root===n.known_logical_root,"Known logical root differs");
      keys(r.inventory,["archive","entries","total_uncompressed_bytes","central_offset"],"Route inventory fields");
      need(r.inventory.archive===n.name&&integer(r.inventory.entries,1)&&r.inventory.entries<=100000
        &&integer(r.inventory.total_uncompressed_bytes)&&r.inventory.total_uncompressed_bytes<=12884901888
        &&integer(r.inventory.central_offset)&&r.inventory.central_offset<r.archive_identity.bytes,"Route inventory bounds");
      const receipt="receipts/route-"+String(i).padStart(2,"0")+".json",bindPath="route-bindings/"+n.name+".json";
      rawBound(receipt,bytes(pyJSON(r)));need(matches(filePin(bindPath),n.binding),"Saved route binding pin");
      allFileNames.push(receipt,bindPath);
      if(i<15){const e=spec.route.edges[i];need(e.from===n.name&&e.to===spec.route.nodes[i+1].name
        &&matches(capsule.route[i+1].archive_identity,e.child_record,false),"Exact next archive edge");safe(e.member_relative_to_authenticated_logical_root);}
    }
    let logical=capsule.route[15].logical_root;
    for(let i=0;i<2;i++){
      const level=spec.expanded_leaf.levels[i],r=capsule.route[16+i];
      keys(r,["kind","logical_root","binding_member","record"],"Expanded binding fields");
      need(r.kind==="EXPANDED_BINDING"&&r.binding_member===logical+level.member
        &&r.logical_root===logical+level.logical_root&&matches(r.record,level.record),"Expanded247/239 exact join");
      logical=r.logical_root;rootPath(logical);
      const path="route-bindings/expanded-"+i+".json";need(matches(filePin(path),level.record),"Saved expanded binding pin");allFileNames.push(path);
    }
    check(Array.isArray(binding.retired_authenticated_archives)&&binding.retired_authenticated_archives.length===16
      &&binding.retired_authenticated_archives.every((r,i)=>matches(r,capsule.route[i].archive_identity)),
      "All16 fully authenticated archives retired in order");
    keys(capsule.files,Object.keys(selected),"Capsule exact ten-member delivery");
    const fileRecords={};
    for(const member of Object.keys(selected)){
      const x=capsule.files[member],r=get(member),want=selected[member];
      keys(x,["record","original_member","base64"],"Capsule delivered file fields");
      need(x.original_member===logical+member&&matches(x.record,want,false)
        &&matches(r.saved.record,x.record),"Exact original leaf member and record");
      const raw=U.decodeCanonicalBase64(x.base64);need(U.equalBytes(raw,r.raw),"Capsule/raw original bytes differ");
      const dest="delivery/raw/"+member;rawBound(dest,raw);allFileNames.push(dest);fileRecords[member]=x.record;
    }
    const capsuleRaw=get("historical239-products.json").raw;
    rawBound(spec.paths.capsule,capsuleRaw);
    const manifest={status:capsule.status,capsule:normalized(identity(capsuleRaw)),
      files:fileRecords,accepted_key_recomputed:target.accepted_key,new_native_acceptance:false,new_mathematical_credit:0};
    rawBound("receipts/delivery-manifest.json",bytes(pyJSON(manifest)));
    check(allFileNames.length===89&&new Set(allFileNames).size===89
      &&same(Object.keys(binding.files).sort(),allFileNames.sort()),"Complete89 final payload records without residual archives");
    const report=data(target.canonical_report.member),kernel=report.phases&&report.phases.kernel_replay;
    check(report.status==="passed"&&report.source_commit===target.original239.source_commit
      &&report.base===target.original239.base&&report.toolchain===target.toolchain
      &&obj(kernel)&&kernel.status==="passed"&&kernel.module_count===18&&kernel.requested_replay_count===18
      &&same(kernel.errors,[])&&kernel.accepted_module_keys[target.module]===target.accepted_key
      &&report.source_modules_sha256[target.module]===target.source.sha256,
      "Pinned original239 canonical source and kernel acceptance");
    const ledger=data(target.historical_ledger.member);
    check(obj(ledger)&&ledger[target.module]===target.accepted_key,"Genuine unchanged historical ledger module-to-key membership");
    const olean=Object.keys(target.products).find(k=>k.endsWith(".olean"));
    const trace=Object.keys(target.products).find(k=>k.endsWith(".trace"));
    const parts=[bytes(target.toolchain),get(olean).raw,get(trace).raw];
    const joined=new Uint8Array(parts.reduce((n,r)=>n+r.length,0));let at=0;
    for(const p of parts){joined.set(p,at);at+=p.length;}
    const computedKey=U.sha256Bytes(joined);
    check(computedKey===target.accepted_key,"Actual copied olean+trace historical replay key");
    out.status="PASS_HISTORICAL239_COPY_AUTHENTICATED_NO_NEW_NATIVE_ACCEPTANCE";
    out.copy_admission=true;
    out.module=target.module;out.original239=target.original239;
    out.accepted_historical_key=computedKey;
    out.copied_file_records=fileRecords;
    out.final_binding_record=get("artifact-bindings.json","final").saved.record;
    out.capsule_record=get("historical239-products.json").saved.record;
    out.request_counts=binding.request_counts;
    out.route={whole_archives_authenticated_by_copy_controller:16,nested_edges:15,expanded_bindings:2,
      all_route_bindings_retained:true,unselected_members_individually_hashed:false,
      large_archive_bytes_independently_held_by_this_checker:false};
    out.final_payload_files=89;out.final_binding_in_payload_map=false;
    out.actual=binding.actual;
    out.qualification="Original copied bytes and historical accepted identity only. No new kernel/proof execution, ledger entry, mathematical credit or cross-context compatibility admission.";
  } catch(error) {
    out.status="REJECTED_NO_COPY_ADMISSION";out.copy_admission=false;
    out.diagnostics.push({error:String(error&&error.message||error),completed_checks:out.checks.length});
    for(const state of active.values())out.incomplete_streams.push({family:state.family,member:state.member,
      declared_record:state.record,received_bytes:state.offset,begin_line:state.begin_line,
      complete_chunks:state.chunks,partial_base64:U.encodeCanonicalBase64(state.raw.subarray(0,state.offset)),
      qualification:"PARTIAL_BYTES_ONLY_NO_WHOLE_FILE_OR_ACCEPTANCE_CLAIM"});
  }
  out.check_count=out.checks.length;
  return out;
}
