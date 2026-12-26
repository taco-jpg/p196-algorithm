function verifyNative5Original263Successor(I) {
 const U=Function(I.utility.source+"\nreturn P196RawDataBytes;")(),checks=[];
 function check(name,ok,detail){if(!ok)throw Error("FAILED: "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const same=(a,b)=>canon(a)===canon(b),ident=s=>U.rawIdentity(U.utf8Encode(s)),count=(s,x)=>s.split(x).length-1;
 const data=s=>JSON.parse(s.match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 const names=s=>[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>m[1]);
 function fn(s,name){const start=s.indexOf("def "+name+"(");if(start<0)throw Error("Missing "+name);const lines=s.slice(start).split("\n");let n=1;while(n<lines.length&&(!lines[n].trim()||/^\s/.test(lines[n])||lines[n].startsWith("#")))n++;return lines.slice(0,n).join("\n").trimEnd();}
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
 check("source-only boundary",Object.values(I.operations).every(x=>x===0)&&!I.original263.raw_archive_acquired&&!I.original263.raw_binding_locally_materialized);
 const J=I.inverse,F={},B={},pins={};let stages=0,positions=0;
 check("39 unique complete file pairs",J.files.length===39&&new Set(J.files.map(f=>f.name)).size===39);
 for(const f of J.files){
  check("before identity "+f.name,same(ident(f.before_source),f.before_identity));
  let raw=f.before_source;
  for(const s of f.stages){
   if(!same(ident(raw),s.before_identity))throw Error("Stage before "+f.name);
   for(const p of [...s.positions].reverse()){if(raw.slice(p,p+s.before.length)!==s.before)throw Error("Forward "+f.name);raw=raw.slice(0,p)+s.after+raw.slice(p+s.before.length);}
   if(!same(ident(raw),s.after_identity)||!same(s.reverse_positions,s.positions.map((p,i)=>p+i*(s.after.length-s.before.length))))throw Error("Stage after "+f.name);
   stages++;positions+=s.positions.length;
  }
  check("full forward "+f.name,raw===f.after_source&&same(ident(raw),f.after_identity),{stages:f.stages.length});
  for(const s of [...f.stages].reverse())for(const p of [...s.reverse_positions].reverse()){if(raw.slice(p,p+s.after.length)!==s.after)throw Error("Inverse "+f.name);raw=raw.slice(0,p)+s.before+raw.slice(p+s.after.length);}
  check("full inverse "+f.name,raw===f.before_source);
  F[f.name]=f.after_source;B[f.name]=f.before_source;pins[f.name]=f.after_identity;
  const r=I.inventory.files[f.name];check("publication "+f.name,r.git_blob===f.after_identity.computed_git_blob&&r.bytes===f.after_identity.bytes&&r.sha256===f.after_identity.sha256);
  if(f.name.endsWith(".py"))check("Python lexical balance "+f.name,lexical(f.after_source));
 }
 check("74 stages79 positions",stages===74&&positions===79&&J.stage_count===74&&J.position_count===79);
 check("13 changed26 literal",J.files.filter(f=>f.changed).length===13&&J.files.filter(f=>!f.changed).length===26&&J.changed_files===13);
 check("39 publication routes",same(Object.keys(F).sort(),Object.keys(I.inventory.files).sort())&&I.inventory.file_count===39);
 const C=data(F["target_constants.py"]),oldC=data(B["target_constants.py"]),M=JSON.parse(F["candidate-inputs.json"]),oldM=JSON.parse(B["candidate-inputs.json"]),S=JSON.parse(F["original257-spec.json"]),P=JSON.parse(F["original263-carrier-spec.json"]);
 const core=F["restore_inputs.py"],a=F["original257_authority.py"],fetch=F["fetch_original257.py"],col=F["collect_evidence.py"],wf=F["workflow.yml"],pre=F["preflight.py"],imp=F["run_imported_audits.py"];
 const H=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\})\nINPUTS_BLOB/)[1]);
 check("26 exact helper pins",Object.keys(H).length===26&&same(H,M.helper_blobs));
 for(const[n,p]of Object.entries(H))check("helper closure "+n,pins[n].computed_git_blob===p);
 check("primitive bootstrap closure",[core,a,col].every(s=>s.includes('INPUTS_BLOB = "'+pins["native5_inputs.py"].computed_git_blob+'"')));
 check("constants bootstrap closure",F["native5_inputs.py"].includes('CONSTANTS_BLOB = "'+pins["target_constants.py"].computed_git_blob+'"')&&pre.includes(pins["target_constants.py"].computed_git_blob));
 check("reader bootstrap closure",[fetch,col].every(s=>s.includes('AUTHORITY_BLOB = "'+pins["original257_authority.py"].computed_git_blob+'"')));
 check("old257 and physical263 specs independently pinned",a.includes('SPEC_BLOB = "'+pins["original257-spec.json"].computed_git_blob+'"')&&a.includes('CARRIER263_BLOB = "'+pins["original263-carrier-spec.json"].computed_git_blob+'"')&&F["original257-spec.json"]===B["original257-spec.json"]);
 check("only five constant maps change",same(Object.keys(C).filter(k=>!same(C[k],oldC[k])).sort(),["APPLICATION_BLOBS","APPLICATION_SOURCE_GRAPH","APPLICATION_SOURCE_INPUTS","SOURCE_ASSEMBLY_INDEXES","SOURCE_PEER_INDEXES"].sort()));
 const reduced=JSON.parse(JSON.stringify(C));reduced.APPLICATION_BLOBS[C.APPLICATION_MODULES[0]]=oldC.APPLICATION_BLOBS[C.APPLICATION_MODULES[0]];reduced.APPLICATION_SOURCE_INPUTS[0]=oldC.APPLICATION_SOURCE_INPUTS[0];reduced.APPLICATION_SOURCE_GRAPH=reduced.APPLICATION_SOURCE_GRAPH.map(r=>r.module===C.APPLICATION_MODULES[0]?oldC.APPLICATION_SOURCE_GRAPH.find(x=>x.module===r.module):r);reduced.SOURCE_ASSEMBLY_INDEXES.pop();reduced.SOURCE_PEER_INDEXES.pop();
 check("complete constants inverse",same(reduced,oldC));
 check("exact observed repair provenance appended",C.SOURCE_ASSEMBLY_INDEXES.at(-1)==="2676a68b7612f2d809663696c537ec0948c56238"&&C.SOURCE_PEER_INDEXES.at(-1)==="274a68bedcd2f6105b0ab9d0f149552bda55cd3b"&&C.SOURCE_PEER_INDEXES.length===6&&F["native5_inputs.py"].includes("len(t.SOURCE_PEER_INDEXES) == 6"));
 const first=C.APPLICATION_SOURCE_INPUTS[0],firstName=first.path.slice(C.APPLICATION_PACKET.length+1);
 check("exact selected679 source",first.git_blob==="679145c7099c9b240474804fc64104377522ada9"&&first.bytes===7186&&F[firstName]===I.repair.source.raw&&ident(F[firstName]).computed_git_blob===first.git_blob);
 const lines=F[firstName].split("\n").filter((s,i)=>s!==B[firstName].split("\n")[i]);
 check("one local-alias simplification line",lines.length===1&&lines[0].includes(", a]"));
 for(const k of ["APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_IMPORTED_AUDIT_INPUTS","APPLICATION_IMPORTS","APPLICATION_SOURCE_AUDITS","APPLICATION_SUPPORT_LITERALS"])check("unchanged mathematical contract "+k,same(C[k],oldC[k]));
 const arities=[];
 for(let i=0;i<5;i++){
  const r=C.APPLICATION_SOURCE_INPUTS[i],ar=C.APPLICATION_IMPORTED_AUDIT_INPUTS[i],m=r.module,n=r.path.slice(C.APPLICATION_PACKET.length+1),an=ar.path.slice(C.APPLICATION_PACKET.length+1),src=F[n],audit=F[an],e=ar.endpoints[0],h=C.APPLICATION_PUBLIC_TYPES[e],eh=h.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
  check("complete source "+m,ident(src).computed_git_blob===r.git_blob&&ident(src).bytes===r.bytes&&r.git_blob===C.APPLICATION_BLOBS[m]);
  check("literal audit "+m,audit===B[an]&&ident(audit).computed_git_blob===ar.git_blob&&ident(audit).bytes===ar.bytes);
  if(i>0)check("other mathematical body unchanged "+m,src===B[n]);
  check("exact imports "+m,same([...src.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),C.APPLICATION_IMPORTS[m]));
  check("full header and example delimiter "+e,h===h.trimEnd()&&count(src,h+" := by")===1&&ar.full_example_headers[0]===eh&&count(audit,eh+" := by")===1);
  check("literal result "+e,h.endsWith(C.APPLICATION_RESULT_TYPES[e]));
  const nargs=leanBinders(h).length;arities.push(nargs);check("explicit arguments "+e,nargs===C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]&&nargs===ar.explicit_arguments[0]);
  check("one full example "+m,ar.endpoints.length===1&&[...audit.matchAll(/^example\b/gm)].length===1);
  const prints=[...src.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith("P196.")?x[1]:m+"."+x[1]);check("source audit order "+m,same(prints,C.APPLICATION_SOURCE_AUDITS[m]));
 }
 check("same5 full59",same(arities,[13,9,10,17,10])&&arities.reduce((a,b)=>a+b,0)===59);
 check("retained4 imported2",C.APPLICATION_ACCEPTED_MODULES.length===4&&C.APPLICATION_IMPORTED_MODULES.length===2&&same(C.APPLICATION_COMPILE_CLOSURE,[C.FOUNDATION,C.CLOCK,...C.APPLICATION_MODULES]));
 check("28 retained35 fresh63 final",C.APPLICATION_RETAINED_PRODUCT_PATHS.length===28&&C.APPLICATION_FRESH_PRODUCT_PATHS.length===35&&new Set([...C.APPLICATION_RETAINED_PRODUCT_PATHS,...C.APPLICATION_FRESH_PRODUCT_PATHS]).size===63);
 for(const k of ["APPLICATION_ACCEPTED_KEYS","APPLICATION_ACCEPTED_SOURCES","APPLICATION_OWNER_PINS","FOUNDATION_PRODUCTS","CLOCK_PRODUCTS","ORIGINAL257_LEDGER","ORIGINAL239_LEDGER","NATIVE2_RETAINED_KEYS"])check("unchanged retained authority "+k,same(C[k],oldC[k]));
 check("genuine257 ledger preserved without old239 replacement",C.ORIGINAL257_LEDGER.bytes===10474&&C.ORIGINAL257_LEDGER.computed_git_blob==="cc449b5bd54d248bc7df4c6f8381be1e27768321"&&C.ORIGINAL239_LEDGER.bytes===10148&&C.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true);
 for(const[m,s]of Object.entries(I.accepted_source_bodies))check("accepted source "+m,ident(s).computed_git_blob===C.APPLICATION_ACCEPTED_SOURCES[m].git_blob);
 check("literal registry",F["Registry.json"]===B["Registry.json"]&&pins["Registry.json"].computed_git_blob===C.REGISTRY_BLOB);

 for(const n of Object.keys(F).filter(n=>n.startsWith("legacy_native2/")))check("literal historical helper "+n,F[n]===B[n]);
 check("literal old257 metadata",F["original257-provider.json"]===B["original257-provider.json"]&&F["original257-collector-summary.json"]===B["original257-collector-summary.json"]);
 const oldFns=names(B["original257_authority.py"]);
 check("twenty old plus seven appended reader functions",oldFns.length===20&&names(a).length===27&&same(oldFns,I.exact_authority_function_names));
 for(const n of oldFns)check("unchanged old reader body "+n,fn(a,n)===fn(B["original257_authority.py"],n));
 for(const n of ["require_preacquisition_compiler","saved_provider_records"])check("unchanged old fetch body "+n,fn(fetch,n)===fn(B["fetch_original257.py"],n));
 const changedCore=["require_bound_parent_spec","expected_manifest","validate_acquisition","prepare_restore_admit","finish_after_and_check"];
 for(const n of names(B["restore_inputs.py"]).filter(n=>!changedCore.includes(n)))check("unchanged CORE function "+n,fn(core,n)===fn(B["restore_inputs.py"],n));
 check("all25 CORE functions retained",names(core).length===25&&same(names(core),names(B["restore_inputs.py"])));
 for(const k of ["RESOURCE_LIMITS","CANONICAL_VERIFIER","SOURCE_VALIDATOR"])check("unchanged resource or engine "+k,same(C[k],oldC[k]));
 check("literal final checker and imported runner",F["check.py"]===B["check.py"]&&imp===B["run_imported_audits.py"]);
 for(const n of ["provider","collector","intake","restore","compiler"])check("saved actual263 raw observation "+n,ident(I.original263[n].raw).computed_git_blob===I.original263[n].pin);
 const provider=JSON.parse(I.original263.provider.raw),summary=JSON.parse(I.original263.collector.raw),intake=JSON.parse(I.original263.intake.raw),item=provider.artifacts.artifacts[0];
 check("current provider and collector copied verbatim",F["original263-provider.json"]===I.original263.provider.raw&&F["original263-collector-summary.json"]===I.original263.collector.raw);
 check("actual263 source/run/job/failure",P.parent.source_commit===provider.run.head_sha&&P.parent.source_commit==="8dfdeaf96b54bbb6af66b111e756378774b11cba"&&P.parent.run_id===51968590676&&P.parent.job_id===160678017165&&P.parent.run_attempt===1&&P.parent.terminal_conclusion==="failure"&&provider.job.id===P.parent.job_id&&provider.job.run_id===P.parent.run_id&&provider.artifacts.total_count===1);
 check("exact sole263 artifact",P.parent.artifact.id===17920396111&&P.parent.artifact.bytes===2044551331&&P.parent.artifact.sha256==="49a6371fe4b864dcec8b6e6526792b93f234397464492d63a940f7f971d9007d"&&item.id===P.parent.artifact.id&&item.size_in_bytes===P.parent.artifact.bytes&&item.digest==="sha256:"+P.parent.artifact.sha256);
 check("binding artifact identity remains qualified",same(P.parent.binding,summary.binding)&&P.parent.binding.computed_git_blob==="b182af84ef0b458f5cf9ff86a652de08e42f0e79"&&P.parent.binding.bytes===76583&&!I.original263.raw_binding_locally_materialized);
 check("exact239 payloads240 files40 missing",summary.copied_files===239&&P.parent.expected_payloads===239&&P.parent.expected_total_files===240&&same(P.parent.expected_missing,summary.missing)&&summary.missing.length===40&&new Set(summary.missing).size===40&&summary.custody_errors.length===0);
 const failed=P.historical_failed_fresh_scope;
 check("zero reusable263 fresh sets",failed.complete_fresh_sets===0&&failed.reusable_fresh_products.length===0&&failed.rejected_partial_products.length===1&&failed.rejected_partial_products[0].endsWith("ZeroGapTwoElevenThreeFourIncomingProfile.ilean"));
 check("34 failed products plus six later receipts absent",failed.missing_fresh_products.length===34&&failed.missing_later_receipts.length===6&&same([...failed.missing_fresh_products,...failed.missing_later_receipts].sort(),summary.missing)&&same([...failed.missing_fresh_products,...failed.rejected_partial_products].sort(),C.APPLICATION_FRESH_PRODUCT_PATHS.slice().sort()));
 check("exact retained whole257 identity",same(P.retained257.parent,S.parent)&&same(P.retained257.exact_record,intake.archive)&&P.retained257.member==="original/original257.zip"&&P.retained257.exact_record.bytes===1910172905&&P.retained257.historical_authority_spec_git_blob===pins["original257-spec.json"].computed_git_blob);
 check("old263 manifest preserves original source",same(P.historical_null_manifest,oldM)&&P.historical_null_manifest.targets[0].git_blob==="15e214da28e9a557f919cde2f104b6cb99f9d033");
 for(const[path,pin]of Object.entries(P.historical_fixed_file_records)){
  const local=path.startsWith(C.APPLICATION_PACKET+"/")?path.slice(C.APPLICATION_PACKET.length+1):null;
  if(local&&B[local])check("historical263 checkpoint "+local,same(pin,ident(B[local])));
  else if(path===C.APPLICATION_WORKFLOW)check("historical263 active workflow",same(pin,ident(B["workflow.yml"])));
  else if(path==="lean/registry.d/"+C.APPLICATION_PROJECT+".json")check("historical263 canonical registry",same(pin,ident(B["Registry.json"])));
  else if(oldC.APPLICATION_SOURCE_INPUTS.some(r=>r.canonical_path===path)){const r=oldC.APPLICATION_SOURCE_INPUTS.find(r=>r.canonical_path===path);check("historical263 canonical "+r.module,same(pin,ident(B[r.path.slice(C.APPLICATION_PACKET.length+1)])));}
 }
 check("current carrier scope and caps unchanged",same(P.scope,S.scope)&&same(P.limits,S.limits)&&P.current_native5.ready===false&&Object.entries(P.current_native5).filter(([k])=>k!=="ready").every(([,v])=>v===null));
 check("retained ledger and five-key rule unchanged",same(P.custody.current_baseline_ledger,C.ORIGINAL257_LEDGER)&&P.custody.only_new_five_actual_first_keys_allowed&&P.custody.failed263_products_never_admitted);
 const rpaths=[...Object.values(P.runtime),...Object.values(S.runtime)];
 check("thirteen distinct current and retained owned paths",rpaths.length===13&&new Set(rpaths).size===13&&Object.values(P.runtime).every(p=>p.startsWith(C.APPLICATION_RUNTIME+"-original263")));
 const boundaries=[
 ["full263 hash before ZIP read",fn(a,"inspect_current_carrier").indexOf("current_archive_identity(archive, remaining)")<fn(a,"inspect_current_carrier").indexOf("zipfile.ZipFile")],
 ["all240 strict members",a.includes("members = zip_members(z, 240, remaining)")&&a.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')],
 ["all238 small members read",a.includes("len(small) == 238")&&a.includes('data[name] = read_small_member(z, members, name, binding["files"][name], remaining)')],
 ["failed fresh intersection explicit",a.includes('set(t.APPLICATION_FRESH_PRODUCT_PATHS) & set(files) ==')&&a.includes('set(CARRIER263["historical_failed_fresh_scope"]["rejected_partial_products"])')],
 ["only exact257 enters old authority",fn(a,"inspect_current_carrier").includes('old_paths["zip_name"], nested_pin, remaining)')&&fn(a,"inspect_current_carrier").includes('nested = archive_identity(old_paths["zip_name"], remaining)')],
 ["old manifest and source controls checked",a.includes('manifest == CARRIER263["historical_null_manifest"]')&&a.includes('CARRIER263["historical_control_sha256"].items()')],
 ["failed products never selected",!fn(a,"authenticate_current_inputs").includes('["products"] =')&&fn(a,"authenticate_current_inputs").includes("authority = authenticate_inputs(root, remaining)")],
 ["outer authentication precedes old live authority",fn(a,"authenticate_current_inputs").indexOf("inspect_current_carrier(")<fn(a,"authenticate_current_inputs").indexOf("authenticate_inputs(root, remaining)")],
 ["old live token required",fn(a,"authenticate_current_inputs").includes("require_live_authority(authority)")&&fn(core,"validate_acquisition").includes("a.require_live_authority(authority)")],
 ["prepare and after each authenticate263",count(core,"authority = a.authenticate_current_inputs(root, remaining)")===2&&count(core,"authority = a.authenticate_inputs(root, remaining)")===0],
 ["receipt is downstream of live authority",fn(core,"prepare_restore_admit").indexOf("a.authenticate_current_inputs")<fn(core,"prepare_restore_admit").indexOf("validate_acquisition")&&fn(core,"prepare_restore_admit").indexOf("validate_acquisition")<fn(core,"prepare_restore_admit").indexOf("install_exact")],
 ["physical263 and logical257 receipt coupling",fn(core,"validate_acquisition").includes('"physical_parent": CARRIER["parent"], "outer263": authority["outer263"]')&&fn(core,"validate_acquisition").includes('download["archive"] == authority["outer263"]["archive"]')],
 ["sole263 URL selected",fn(fetch,"_archive_response").includes('CARRIER["parent"]["artifact"]["archive_download_url"]')&&!fn(fetch,"_archive_response").includes('SPEC["parent"]')],
 ["one endpoint call",count(fn(fetch,"main"),"_archive_response(token)")===1],
 ["strict compiler precedes sole intake",fn(fetch,"main").indexOf("require_preacquisition_compiler(root, tmp)")<fn(fetch,"main").indexOf("_archive_response(token)")],
 ["acquisition count persisted before endpoint",fn(fetch,"main").indexOf('receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1')<fn(fetch,"main").indexOf("_archive_response(token)")],
 ["collector reads counter first",fn(col,"main").indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<fn(col,"main").indexOf('("whole_original_archive", preserve_archive)')],
 ["unread counter stays unknown",col.includes("CURRENT_ACQUISITIONS = None")&&!col.includes("CURRENT_ACQUISITIONS = 0")],
 ["collector links before expensive hash",fn(col,"preserve_archive").indexOf("os.link(source, target, follow_symlinks=False)")<fn(col,"preserve_archive").indexOf("a.current_archive_identity(target, remaining)")],
 ["no duplicated whole257 archive in new output",fn(col,"preserve_archive").includes('"original/original263.zip"')&&!fn(col,"preserve_archive").includes('"original/original257.zip"')],
 ["old failure-safe archive body exact under four substitutions",fn(col,"preserve_archive")===fn(B["collect_evidence.py"],"preserve_archive").replaceAll('"original/original257.zip"','"original/original263.zip"').replaceAll('"diagnostics/original257-retained-unverified.zip"','"diagnostics/original263-retained-unverified.zip"').replaceAll('"diagnostics/original257-incomplete.zip.partial"','"diagnostics/original263-incomplete.zip.partial"').replaceAll("a.archive_identity(target, remaining)","a.current_archive_identity(target, remaining)")],
 ["all239 failed-parent raw diagnostics preserved",fn(col,"preserve_current_carrier_view").includes("len(wanted) == 239")&&fn(col,"preserve_current_carrier_view").includes('"original263-raw/"')],
 ["all protected owner source files still copied",fn(col,"preserve_current")===fn(B["collect_evidence.py"],"preserve_current")&&col.includes('names.update(c.source_path(module) for module in entry["modules"])')],
 ["full28 and63 product guards literal",fn(core,"validate_full_imported")===fn(B["restore_inputs.py"],"validate_full_imported")&&fn(core,"validate_current_canonical")===fn(B["restore_inputs.py"],"validate_current_canonical")],
 ["strict three compiler observations literal",fn(core,"measured_compiler")===fn(B["restore_inputs.py"],"measured_compiler")&&fn(core,"compiler_observation_record")===fn(B["restore_inputs.py"],"compiler_observation_record")],
 ["resource and wall limits unchanged",same(C.RESOURCE_LIMITS,oldC.RESOURCE_LIMITS)&&wf.includes("ulimit -v 8388608")&&wf.includes("timeout 1800 python3 -B tools/verify.py")&&wf.includes("timeout 900 python3 -B")&&wf.includes("timeout 300 python3 -B")],
 ["exact eight-path activation",pre.includes("assert len(exact_paths) == 8")&&pre.includes("assert changed == exact_paths")&&pre.includes('git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]')],
 ["all owner source visibility kept",pre.includes('for module in entry["modules"]:')&&pre.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)')],
 ["distinct noncancelling concurrency",wf.includes("group: p196-serotine90-native5-current263-retained257-exact")&&wf.includes("cancel-in-progress: false")],
 ["one observed proof correction only",P.selected_repair.observed_correction_count===1&&P.selected_repair.public_types_unchanged&&P.selected_repair.full_audits_unchanged]
 ];
 for(const[n,ok]of boundaries)check(n,ok);

 const mf=fn(core,"expected_manifest"),expr=mf.slice(mf.indexOf("    return {")+11).trim();
 const expected=pyData(expr,{...C,SPEC:S,CARRIER:P,HELPER_BLOBS:H,restorer_blob:pins["restore_inputs.py"].computed_git_blob,base_commit:null});
 check("all59 manifest fields derived from source",Object.keys(M).length===59&&same(M,expected));
 for(const k of Object.keys(M))check("manifest source field "+k,same(M[k],expected[k]));
 check("only seven manifest fields changed",same(Object.keys(M).filter(k=>!same(M[k],oldM[k])).sort(),["restorer_source_git_blob","targets","source_graph","current_acquisition_carrier","helper_blobs","source_assembly_indexes","source_peer_indexes"].sort()));
 const wp=JSON.parse(wf.match(/pins = (\{[\s\S]*?\n          \})/)[1]);
 check("27 workflow pins close",same(wp,{"restore_inputs.py":pins["restore_inputs.py"].computed_git_blob,...H}));
 for(const[n,p]of Object.entries(wp))check("workflow source "+n,pins[n].computed_git_blob===p);
 check("workflow exact actual263 identity",wf.includes('assert parent["artifact"]["id"] == 17920396111')&&wf.includes('assert parent["artifact"]["bytes"] == 2044551331')&&wf.includes(P.parent.artifact.sha256)&&wf.includes(P.parent.source_commit)&&wf.includes("51968590676")&&wf.includes("160678017165"));
 check("strict compiler before carrier before native",wf.indexOf("restore_inputs.py check_compiler")<wf.indexOf("fetch_original257.py\n")&&wf.indexOf("fetch_original257.py\n")<wf.indexOf("prepare_restore_admit\n")&&wf.indexOf("prepare_restore_admit\n")<wf.indexOf("timeout 1800 python3 -B tools/verify.py"));
 check("full imported audits precede final checks",wf.indexOf("timeout 1800 python3 -B tools/verify.py")<wf.indexOf("timeout 900 python3 -B")&&wf.indexOf("timeout 900 python3 -B")<wf.indexOf("/check.py\n"));
 check("full sparse owner/control visibility",wf.includes("            /lean/\n            /tools/\n")&&wf.includes("            **/AGENTS.md\n"));
 check("exact eight activation rows",I.inventory.activation_count===8&&I.inventory.activation.length===8&&new Set(I.inventory.activation.map(r=>r.path)).size===8&&I.inventory.activation.slice(0,5).every((r,i)=>r.path===C.APPLICATION_SOURCE_INPUTS[i].canonical_path&&r.git_blob===C.APPLICATION_SOURCE_INPUTS[i].git_blob));
 check("base and current authority stay NULL",M.base_commit===null&&M.current_runtime_authority.ready===false&&Object.entries(M.current_runtime_authority).filter(([k])=>k!=="ready").every(([,v])=>v===null)&&I.inventory.clean_base_requirements.base_commit===null);
 check("publication final manifest and workflow",I.inventory.activation[6].template_git_blob===pins["candidate-inputs.json"].computed_git_blob&&I.inventory.activation[6].git_blob===null&&I.inventory.activation[7].git_blob===pins["workflow.yml"].computed_git_blob);
 check("source-only quote correction exact",I.source_only_quote_correction.superseded_core==="eb40075e2e86cc7bccf5f7f7b893c9066380d807"&&I.source_only_quote_correction.selected_core===pins["restore_inputs.py"].computed_git_blob&&core.includes('"No failed263 product is admitted. Every original257 raw receipt is authenticated "\n'));
 check("no original/native action",I.operations.archive_acquisitions===0&&I.operations.provider_acquisitions===0&&I.operations.lean===0);
 return {schema:"p196-native5-original263-successor-author-result-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,
 scope:{files:39,changed_files:13,stages:74,positions:79,targets:5,full_endpoints:5,explicit_arguments:59,retained_modules:4,retained_products:28,final_products:63,manifest_fields:59,helper_pins:26,workflow_pins:27,activation_paths:8},
 selected:{core:pins["restore_inputs.py"].computed_git_blob,authority:pins["original257_authority.py"].computed_git_blob,collector:pins["collect_evidence.py"].computed_git_blob,manifest:pins["candidate-inputs.json"].computed_git_blob,workflow:pins["workflow.yml"].computed_git_blob},
 operations:I.operations,checks,qualification:I.qualification};
}
