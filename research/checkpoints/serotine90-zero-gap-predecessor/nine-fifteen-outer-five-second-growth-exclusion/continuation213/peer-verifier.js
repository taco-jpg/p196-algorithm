"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyOriginal213ContinuationPeer(x){
 const checks=[],ck=(name,pass,evidence)=>{if(!pass)throw Error(name);checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(s,arr)=>arr.every(v=>s.includes(v));
 const func=s=>{const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));};
 const file=x.files,txt=k=>file[k].text,cf=func(txt("carrier")),af=func(txt("admission")),rf=func(txt("runner")),wf=func(txt("wrapper"));
 for(const [k,v]of Object.entries(file))if(git(v.text)!==v.git_blob)throw Error("file identity "+k);
 ck("All14 selected full source identities",Object.keys(file).length===14,Object.fromEntries(Object.entries(file).map(([k,v])=>[k,{git_blob:v.git_blob,bytes:utf8(v.text).length}])));
 const inv=x.inverse,names={"target_constants.py":"targets","restore_inputs.py":"wrapper","admit_compiled194.py":"admission","fetch_original213.py":"fetch","resume_compiled213.py":"runner","check.py":"checker","preflight.py":"preflight","collect_evidence.py":"collector","workflow.yml":"workflow","candidate-inputs.json":"manifest","validate_carrier213.py":"carrier","original213-carrier-spec.json":"carrierSpec"};
 let stages=0,positions=0;const inverseRows=[];
 for(const row of inv.files){
  let s=row.before;if(git(s)!==row.baseline_git_blob)throw Error("baseline "+row.filename);
  for(const h of row.stages){
   if(git(s)!==h.before_git_blob)throw Error("stage input "+h.name);
   for(const sp of [...h.spans].sort((a,b)=>b.offset-a.offset)){if(s.slice(sp.offset,sp.offset+sp.before.length)!==sp.before)throw Error("forward context "+h.name);s=s.slice(0,sp.offset)+sp.after+s.slice(sp.offset+sp.before.length);}
   if(git(s)!==h.after_git_blob)throw Error("stage output "+h.name);stages++;positions+=h.spans.length;
  }
  if(s!==row.after||git(s)!==row.selected_git_blob||s!==txt(names[row.filename]))throw Error("selected "+row.filename);
  for(const h of [...row.stages].reverse()){
   if(git(s)!==h.after_git_blob)throw Error("inverse input "+h.name);let shift=0;
   const ps=[...h.spans].sort((a,b)=>a.offset-b.offset).map(sp=>{const z={...sp,newOffset:sp.offset+shift};shift+=sp.after.length-sp.before.length;return z;});
   for(const sp of ps.reverse()){if(s.slice(sp.newOffset,sp.newOffset+sp.after.length)!==sp.after)throw Error("inverse context "+h.name);s=s.slice(0,sp.newOffset)+sp.before+s.slice(sp.newOffset+sp.after.length);}
   if(git(s)!==h.before_git_blob)throw Error("inverse output "+h.name);
  }
  if(s!==row.before)throw Error("whole inverse "+row.filename);
  inverseRows.push({file:row.filename,before:row.baseline_git_blob,after:row.selected_git_blob,stages:row.stages.length,positions:row.stages.reduce((n,h)=>n+h.spans.length,0),full_forward:true,full_inverse:true});
 }
 ck("All12 complete forward/inverse pairs and intermediate identities",inverseRows.length===12&&stages===72&&positions===118,{files:12,stages,positions});
 const base=n=>inv.files.find(f=>f.filename===n).before;
 ck("All15 wrapper and14 admission functions byte-exact",eq(wf,func(base("restore_inputs.py")))&&eq(af,func(base("admit_compiled194.py")))&&Object.keys(wf).length===15&&Object.keys(af).length===14,{wrapper:15,admission:14});
 const constants=s=>Object.fromEntries([...s.matchAll(/^([A-Z_][A-Z_0-9]*)\s*=/gm)].map(m=>[m[1],literalAssignment(s,m[1])]));
 const t=constants(txt("targets")),old=constants(base("target_constants.py"));
 ck("Only three selected mathematical source pins change",Object.keys(t).length===19&&eq(Object.keys(t).filter(k=>!eq(t[k],old[k])),["APPLICATION_BLOBS"])&&eq(Object.keys(t.APPLICATION_BLOBS).filter(k=>t.APPLICATION_BLOBS[k]!==old.APPLICATION_BLOBS[k]),x.repair_modules),x.repair_modules);
 const m=JSON.parse(txt("manifest")),bm=JSON.parse(base("candidate-inputs.json")),expected=JSON.parse(JSON.stringify(bm));
 expected.restorer_source_git_blob=file.wrapper.git_blob;for(const r of expected.targets)r.source_git_blob=t.APPLICATION_BLOBS[r.module];expected.authority_helper_blobs[t.APPLICATION_PACKET+"/target_constants.py"]=file.targets.git_blob;
 ck("All37 full manifest fields and ordered lists preserved",Object.keys(m).length===37&&eq(m,expected)&&m.base_commit===null&&eq(m.resource_limits,bm.resource_limits),{changed:["targets","authority_helper_blobs","restorer_source_git_blob"],base:null});
 const cs=JSON.parse(txt("carrierSpec")),embedded=txt("carrier").match(/SPEC213 = json\.loads\(r'''([\s\S]*?)'''\)/),a=JSON.parse(txt("admission").match(/SPEC = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 ck("Standalone carrier spec equals exact embedded data",!!embedded&&embedded[1]===txt("carrierSpec").trimEnd()&&eq(cs,JSON.parse(embedded[1])),{carrier_spec:file.carrierSpec.git_blob});
 const oa=JSON.parse(base("admit_compiled194.py").match(/SPEC = json\.loads\(r'''([\s\S]*?)'''\)/)[1]),changed=Object.keys(a).filter(k=>!eq(a[k],oa[k]));
 ck("Historical194 authority and admission receipt stay exact",eq(changed,["current_core_git_blob","current_targets_git_blob","current_source_blobs"])&&eq(a.source_repairs,oa.source_repairs)&&a.current_core_git_blob===file.wrapper.git_blob&&a.current_targets_git_blob===file.targets.git_blob&&eq(a.current_source_blobs,t.APPLICATION_BLOBS),{changed,historical_source_repairs_preserved:true});
 const l=x.locator,p=cs.artifact;
 ck("Actual213 source/tree/base/job/artifact matches original locator",["source_commit","source_tree","base_commit","run_id","job_id","run_attempt"].every(k=>cs[k]===l[k])&&p.id===l.artifact.id&&p.name===l.artifact.name&&p.bytes===l.artifact.size_in_bytes&&"sha256:"+p.sha256===l.artifact.digest,{run:cs.run_id,job:cs.job_id,attempt:cs.run_attempt,artifact:p.id});
 ck("Original213 complete18887 inventory and64 absences exact",cs.expected_bound_payloads===l.collector.copied_files&&cs.expected_bound_payloads===18887&&eq(cs.exact_missing,l.collector.missing)&&cs.exact_missing.length===64&&l.collector.custody_errors.length===0,{payloads:18887,missing:64});
 ck("All seven original raw receipt pins match locator",eq(cs.raw_receipt_pins,l.raw_receipt_identities.pins)&&Object.keys(cs.raw_receipt_pins).length===7,cs.raw_receipt_pins);
 const ps=mod=>{const n=mod.replace(/\./g,"/");return[".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(e=>"lean/.lake/build/lib/lean/"+n+e).concat([".c",".c.hash"].map(e=>"lean/.lake/build/ir/"+n+e));};
 const all=t.APPLICATION_MODULES.flatMap(ps),selected=a.selected_modules.flatMap(ps),missing=all.filter(n=>cs.exact_missing.includes(n)),rejected=all.filter(n=>!selected.includes(n)&&!missing.includes(n));
 ck("Exact28 selected61 missing2 rejected product partition",selected.length===28&&eq(selected,a.selected_product_paths)&&missing.length===61&&eq([...rejected].sort(),[...a.rejected_partial_product_paths].sort())&&new Set([...selected,...missing,...rejected]).size===91,{selected_modules:a.selected_modules,missing_products:61,rejected});
 ck("Four original compiles are unchanged and dependency closed",a.selected_modules.length===4&&a.selected_modules.every(z=>t.APPLICATION_BLOBS[z]===a.source_blobs[z]&&t.APPLICATION_IMPORTS[z].every(d=>!t.APPLICATION_MODULES.includes(d)||a.selected_modules.includes(d))),{admitted_products:28,remaining_builds:9});
 const seen=new Set(),closure=new Set(),todo=[...t.APPLICATION_MODULES];
 while(todo.length){const z=todo.pop();if(seen.has(z))continue;seen.add(z);const im=t.APPLICATION_IMPORTS[z]||x.old_imports[z];if(!im)throw Error("unknown dependency "+z);for(const d of im){if(["Std","Lean"].includes(d))continue;if(x.old_imports[d])closure.add(d);todo.push(d);}}
 ck("Actual recursive import29 versus retained38",closure.size===29&&Object.keys(x.old_imports).length===38&&eq([...closure].sort(),[...t.APPLICATION_IMPORTED_MODULES].sort())&&Object.keys(m.accepted_dependencies).length===38&&Object.keys(m.ownership_file_blobs).length===23,{actual_imports:29,retained_modules:38,retained_unimported:9,owners:23});
 ck("Full13 FIRST20 endpoints373 arguments unchanged",t.APPLICATION_MODULES.length===13&&t.APPLICATION_AUDITS.length===20&&eq(Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12])&&Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===373&&eq(t.APPLICATION_PUBLIC_TYPES,old.APPLICATION_PUBLIC_TYPES)&&eq(t.APPLICATION_RESULT_TYPES,old.APPLICATION_RESULT_TYPES)&&eq(t.APPLICATION_IMPORTED_AUDIT_INPUTS,old.APPLICATION_IMPORTED_AUDIT_INPUTS),{selected_endpoints:20,explicit_arguments:373});

 const C=txt("carrier"),A=txt("admission"),R=txt("runner"),K=txt("checker"),P=txt("preflight"),E=txt("collector"),W=txt("workflow"),F=txt("fetch"),I=txt("imported");
 ck("Complete213 members are streamed with stable-file checks",has(cf.stream_bound213,["before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns","after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns","count == before.st_size == identity[\"bytes\"]","digest.hexdigest() == identity[\"sha256\"]"])&&has(cf.validate_carrier213,['disk == set(files) | {"artifact-bindings.json"}','stream_bound213(directory, name, identity, t)','not path.is_symlink()']),null);
 ck("Both archived helper namespaces remain immutable",has(cf.validate_carrier213,['load_original213_module(directory, "restore_inputs.py"','load_original213_module(directory, "admit_compiled194.py"','historical_admission.require_current194_core(original, t)','selected_overlay_fields = {"current_core_git_blob", "current_targets_git_blob", "current_source_blobs"}'])&&has(cf.load_original213_module,['t.git_blob(raw) == SPEC213["fixed_files"][relative]','module.__name__ != "__main__"']),null);
 ck("Original213 full manifest and source map authenticated",has(cf.validate_carrier213,['manifest == original.expected_manifest(','SPEC213["original_core_git_blob"], SPEC213["base_commit"]','original.APPLICATION_BLOBS == SPEC213["source_blobs"]','current_core.APPLICATION_BLOBS == SPEC213["selected_current_source_blobs"]'])&&has(cf.validate_original213_intake,['raw_source == read(target["source_checkpoint_path"])','== original.APPLICATION_IMPORTS[module]','original.require_application_audit_contract(manifest, module, raw_source)']),null);
 ck("Complete nested194 archive required once",has(cf.validate_carrier213,['{name for name in files if name.startswith(prefix)}','== {prefix + name for name in validated["payload"]}','t.check_record(raw, files[prefix + name]','read(name) == raw']),{prefix:cs.nested194_prefix});
 ck("Original213 admission partition and genuine6535 ledger exact",has(cf.validate_carrier213,['set(files) & all_targets == selected | rejected','len(selected) == 28 and len(rejected) == 2','SPEC213["original213_after_path"] not in files','ledger_raw == validated["ledger_raw"] and len(ledger_raw) == 6535','all(m not in validated["ledger"] for m in admission.SPEC["modules"])']),null);
 ck("Original213 restoration compares every inherited immutable field",has(cf.validate_original213_intake,['set(intake) == set(prior)','all(intake[name] == prior[name] for name in set(prior) - variable)','intake["authority_helpers"] == expected_helpers','len(fingerprints) == 266','read(name) == validated["selected_old"][module][name]']),null);
 ck("HistoricalAGENTS omission authenticated twice without reconstruction",has(cf.validate_protected213,['omitted <= {"AGENTS.md"}','historical["allowed_omitted_protected_paths"] == ["AGENTS.md"]','t.git_blob(raw) == historical["computed_git_blob"]','len(raw) == historical["bytes"] and t.sha(raw) == historical["sha256"]','t.check_record(raw, identity, "Original213 authenticated intake instruction")','"archive_member_present": False']),null);
 ck("Original actual294 before receipt remains authentic historical data",has(cf.validate_original213_before,['receipt["source_commit"] == SPEC213["source_commit"]','receipt["admission"] == validated["receipt"]','snapshot["current_source_commit"] == SPEC213["source_commit"]','snapshot["accepted_product_fingerprints"] == intake["installed_dependency_fingerprints"]','len(snapshot["installed_pending_fingerprints"]) == 28','admission.check_original194_fingerprint(t, raw_product, fingerprint, name)']),null);
 ck("Historical original213 after snapshot is neither assumed nor invented",has(cf.validate_carrier213,['SPEC213["original213_after_path"] not in files','"original213_after_snapshot_present": False','"historical_after294_invented": False'])&&cs.original_after294_claimed===false&&cs.accepted_result===false,{before:cs.original213_before_path,after_absent:cs.original213_after_path});
 ck("Historical194 original download receipt verified without new194 acquisition",has(cf.validate_original213_download,['download["archive_acquisitions"] == 1','download["bound_payloads"] == 18305 and download["total_files"] == 18306','download["original_binding"] == old["raw_receipt_pins"]["artifact-bindings.json"]','metadata["digest"] == "sha256:" + artifact["sha256"]','metadata["workflow_run"]["head_sha"] == old["source_commit"]']),null);
 ck("Original failed report has noFIRST and no source audit acceptance",has(cf.validate_original213_failure,['set(phases) == {"rules", "build"}','build["status"] == "failed" and build["returncode"] == 1','"lake build failed" in report["errors"] and not report.get("endpoint_audits")','t.git_blob(tail.encode("utf-8")) == expected["diagnostic_tail_git_blob"]','"official_first_replays": 0, "full_endpoint_audits": 0','"stack_location": None']),{saved_diagnostic_bytes:8044});
 ck("Runtime installs exactly28 original products without ledger writes",has(rf.main,['len(plan["files"]) == 28','set(plan["files"]) == set(a.SPEC["selected_product_paths"])','assert name != old.LEDGER','old.install_exact(root, name, raw)','plan["ledger_write_permitted"] is plan["source_write_permitted"] is False']),null);
 ck("Actual partial-copy progress preserved after each successful copy",has(rf.main,['"status": "COPYING_ORIGINAL28_NOT_ACCEPTED"','old.install_exact(root, name, raw)','progress["copied_paths"].append(name)','c.write_receipt(progress_path, progress)','progress["status"] = "EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"'])&&rf.main.indexOf('before = a.validate_compiled194_preservation')<rf.main.indexOf('progress["status"] = "EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"'),null);
 ck("Current294 snapshot measures all266plus28 and63 remaining absence",has(af.snapshot_compiled194_preservation,['t.installed_file_fingerprint(root, name)','len(fingerprints) == 294','len(remaining) == 63','not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink()','"historical_original194_after294_claimed": False']),null);
 ck("All294 current bytes and full stat identities must remain",has(af.validate_compiled194_preservation,['len(accepted) == 266','len(pending) == 28','for name, fingerprint in {**accepted, **pending}.items():','t.installed_file_fingerprint(root, name) == fingerprint','t.check_record(t.regular_bytes(root, name), identity']),null);
 ck("Before phase requires exact raw6535 ledger and absence",has(af.validate_compiled194_preservation,['if not after:','raw == validated["ledger_raw"] and final == baseline','all(m not in baseline for m in SPEC["modules"])','"An unbuilt or failed target appeared before Lean"']),null);
 ck("After phase requires baselineplus13 actual keys and357 actual products",has(af.validate_compiled194_preservation,['len(final_products) == 357','t.replay_key(t.regular_bytes(root, t.object_stem(module) + ".olean")','new_keys[module] == key','set(final) == set(baseline) | set(new_keys)','not (set(baseline) & set(new_keys))','all(final[module] == key for module, key in baseline.items())']),null);
 ck("After entry avoids the pre-native exact-ledger restore predicate",!rf.load_context.includes("check_original194_current_restore")&&!rf.completion_result.includes("check_original194_current_restore")&&has(af.validate_compiled194_canonical_completion,['validate_compiled194_preservation(','after=True)'])&&has(rf.validate_resume,['if not after:','expected = completion_result(context, receipt, raw)']),null);
 ck("All13 FIRST exact canonical keys and20 source audits required",has(af.validate_compiled194_canonical_completion,['replay["module_count"] == replay["requested_replay_count"] == 13','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == after["final_new_module_keys"]','endpoint_entries_checked"] == 20']),null);
 ck("Exact-token guard protects all accepted and reused compiles",has(K,['t.APPLICATION_ACCEPTED_MODULES + continuation["original194"]["selected_modules"]','r"(?<![A-Za-z0-9_.])"','r"(?![A-Za-z0-9_.])"','assert not unexpected, unexpected'])&&has(af.validate_compiled194_canonical_completion,['"A reused original194 successful source was compiled again"']),null);
 ck("Runtime receipt binds current source helpers progress and both original epochs",has(rf.validate_restore_receipt,['receipt["immutable_helpers"] == PINS','receipt["original213_carrier"] == context["carrier_receipt"]','progress["copied_paths"] == list(v["selected_products"])','receipt["copy_progress"] == c.record(progress_raw)','snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]'])&&has(rf.validate_resume,['final == expected','"original194": v["receipt"]','"original213": context["carrier_receipt"]']),null);
 ck("Old genuine centralone6535 and archivedactual1359 ledger remain separate",has(K,['len(original_raw) == 6535','len(archived_extra_raw) == 6517','extra["receipt"]["archived_ledger"]["installed"] is False','extra["receipt"]["archived_ledger"]["merged"] is False','ledger == {**original_ledger, **new_keys}','t.FOUNDATION not in original_ledger']),null);
 ck("Preflight requires direct-parent and exactly14 canonical additions",has(P,['git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base','active == expected','for name in expected:','"cat-file", "-e", base + ":" + name','== "A", name']),{targets:13,registry:1});
 ck("Complete imported types use exact header plus proof delimiter",has(P,['text.count(header + " := by") == 1'])&&has(K,['text.count(header + " := by") == 1'])&&has(I,['source.count(header + " := by") == 1']),null);
 ck("Imported runner and registry are the original immutable interfaces",file.imported.git_blob==="6251cff0482fb2ea8a38b91f05da0d0f80dae1c4"&&file.registry.git_blob==="f2be64e5a8374d42ce9c5471db4205a0fd569f74",null);
 ck("Twenty imported examples preserve all357 products and ledger",has(I,['assert len(before) == 357','command = ["lake", "env", "lean", str(local)]','assert after == before','t.regular_bytes(root,t.LEDGER) == ledger_before'])&&has(K,['full_audits["full_example_count"] == 20 and len(full_audits["results"]) == 13','fingerprints == full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]']),{no_object_output_argument:true});
 ck("Final acceptance separately binds native report full audits and original keys",has(K,['resume.validate_resume(root, tmp, after=True, current_core=t)','assert new_keys == continuation["after"]["preservation"]["final_new_module_keys"]','replay["accepted_module_keys"][module] == key == ledger[module]','outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]','set(axioms) <= t.AXIOMS']),null);
 ck("Complete acceptance file retained behind bounded stdout",has(K,['.write_text(json.dumps(result, indent=2) + "\\n")','"evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"','len(compact_stdout.encode("utf-8")) < 200000','"original213_after_snapshot_invented": False']),null);

 ck("Single exact213 artifact fetch verifies metadata ZIP and complete binding",has(F,['archive_acquisitions": 0','state["archive_acquisitions"] = 1','byte_count == artifact["bytes"] and digest.hexdigest() == artifact["sha256"]','record(binding_raw) == BINDING_PIN','set(entries) == set(files) | {"artifact-bindings.json"}','actual == set(entries)','EXPECTED_PAYLOADS = 18887']),null);
 ck("ZIP extraction enforces canonical paths duplicates and regular members",has(F,['"Duplicate JSON object key"','"Duplicate ZIP member path: "','info.filename == info.orig_filename','kind in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG)','not (info.flag_bits & 1)','"File/directory ZIP path collision"','destination.open("xb")','count == identity["bytes"] and digest.hexdigest() == identity["sha256"]']),null);
 ck("ZIP bytes and original names cannot be rewritten or synthesized",has(F,['"member_bytes_rewritten": 0','"case_aliases_synthesized": 0','"ledger_entries_synthesized": 0','"instruction_files_synthesized": 0','exact_case_sensitive_inventory": True']),null);
 ck("Exact carrier download fields correspond across host layers",has(W,['fetch_original213.py','compiled213-donor/original/compiled194/original/centralone/original/uniform','compiled213-donor/original/compiled194/original/actual1359'])&&has(rf.load_context,['download["archive_acquisitions"] == 1','download["bound_payloads"] == carrier.SPEC213["expected_bound_payloads"] == 18887','download["original"] == expected_original','download["archive"] == {"path": RUNTIME + "-original213.zip"']),null);
 ck("Failure preserves exact authenticated ZIP without admitting its contents",has(E,['if not complete_extraction:','count == before_zip.st_size == raw_zip_custody["expected_bytes"]','digest.hexdigest() == raw_zip_custody["expected_sha256"]','zip_name = "original/compiled213.zip"','os.link(zip_source, destination)','"EXACT_ORIGINAL213_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION"']),null);
 ck("Partial extraction remains diagnostic while complete archive is retained once",has(E,['prefix = "original/compiled213/"','if complete_extraction:','for name in sorted(set(original_files) | {"artifact-bindings.json"}):','copy(t.safe_path(directory, name), prefix + name, link_original=True)','diagnostic_name = "diagnostics/original213-partial/" + name','actual = copied.get(view_prefixes[tag] + name)']),null);
 ck("Copy progress failure and before/after receipts are preserved",has(E,['"compiled-prefix-intake.json", "compiled-prefix-after.json", "compiled-prefix-progress.json"','failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"','copy(tmp / failure_name, failure_name)','t.APPLICATION_RUNTIME + "-compiled-prefix-progress.json"']),null);
 ck("All preserved logical views are nested under the single carrier",has(E,['"compiled194": "original/compiled213/original/compiled194/"','"centralone": "original/compiled213/original/compiled194/original/centralone/"','"actual1359": "original/compiled213/original/compiled194/original/actual1359/"']),null);
 ck("One carrier acquisition and one unchanged canonical invocation", (W.match(/\/fetch_original213\.py\n/g)||[]).length===1&&(W.match(/python3 -B tools\/verify\.py/g)||[]).length===1&&!W.includes("download-artifact@")&&!W.includes("fetch_original194.py\n"),null);
 ck("Original resource limits and serial operation unchanged",eq(m.resource_limits,bm.resource_limits)&&has(W,['timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','ulimit -v 8388608','timeout 1800 python3 -B tools/verify.py','timeout 900 python3 -B'])&&has(I,['audit_file_wall_seconds"] == 60','timeout=min(limits["audit_file_wall_seconds"], remaining)']),m.resource_limits);
 ck("Activation sequence preserves copy native imported after final order",W.indexOf("resume_compiled213.py restore")<W.indexOf("tools/verify.py --changed")&&W.indexOf("tools/verify.py --changed")<W.indexOf("run_imported_audits.py\n")&&W.indexOf("run_imported_audits.py\n")<W.indexOf("resume_compiled213.py after")&&W.indexOf("resume_compiled213.py after")<W.indexOf("/check.py\n"),null);
 ck("Failure collection and upload always run", (W.match(/if: always\(\)/g)||[]).length===2&&W.includes("include-hidden-files: true"),null);
 const sourcePins=JSON.parse(W.match(/          pins=(\{[^\n]*\})/)[1]),runPins=literalAssignment(R,"PINS");
 const fileNames={...names,"run_imported_audits.py":"imported"};
 ck("All10 workflow helper bodies match independently read full sources",Object.keys(sourcePins).length===10&&Object.entries(sourcePins).every(([n,p])=>file[fileNames[n]].git_blob===p),sourcePins);
 ck("Runner preflight and checker cross-file helper pins match",Object.entries(runPins).every(([n,p])=>file[fileNames[n]].git_blob===p)&&has(P,[file.wrapper.git_blob,file.admission.git_blob,file.fetch.git_blob,file.carrier.git_blob,file.runner.git_blob])&&K.includes(file.runner.git_blob),runPins);
 const reg=JSON.parse(txt("registry")),entry=reg[t.APPLICATION_PROJECT];
 ck("Registry exactly retains13 roots20 endpoints and their module mapping",eq(Object.keys(reg),[t.APPLICATION_PROJECT])&&eq(entry.roots,t.APPLICATION_MODULES)&&eq(entry.modules,t.APPLICATION_MODULES)&&eq(entry.endpoints,t.APPLICATION_AUDITS)&&eq(entry.endpoint_modules,Object.fromEntries(t.APPLICATION_MODULES.flatMap(z=>t.APPLICATION_ENDPOINTS[z].map(e=>[e,z])))),null);
 ck("No whole-conjecture or actual-history realization claim",has(K,["no complete residual110 elimination is asserted","no whole F8 or original196 resolution is claimed"])&&has(E,["No whole F8 exclusion or original196 resolution is claimed."]),null);

 const exports=new Set(["__file__","__name__"]);
 for(const src of [txt("wrapper"),txt("targets"),...Object.values(x.authority).map(r=>r.text)]){
  for(const z of src.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm))exports.add(z[1]);
  for(const z of src.matchAll(/^([A-Za-z_]\w*)\s*=/gm))exports.add(z[1]);
 }
 const callers=["carrier","runner","checker","preflight","collector","imported","admission"].map(txt).join("\n");
 const apis=[...new Set([...callers.matchAll(/(?<![A-Za-z0-9_.])(?:t|current|old|c|original)\.([A-Za-z_]\w*)/g)].map(z=>z[1]))].sort();
 ck("All72 concrete inherited helper APIs resolve",apis.length===72&&apis.every(n=>exports.has(n)),apis);
 const main=wf.main,initial=main.slice(main.indexOf("state = {"),main.indexOf("    write_receipt(receipt, state)"));
 const assigned=new Set([...main.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(z=>z[1]));
 for(const z of initial.matchAll(/"([^"]+)":/g))assigned.add(z[1]);
 const fields=[...new Set([...K.matchAll(/\bintake\["([^"]+)"\]/g)].map(z=>z[1]))].sort();
 ck("All38 consumed current intake fields have writers",fields.length===38&&fields.every(n=>assigned.has(n)),fields);
 const types=[];
 function binders(h){let i=h.indexOf("\n")+1;const ns=[];while(i<h.length){while(/\s/.test(h[i]||""))i++;if(h[i]!=="(")break;let j=i,depth=0;for(;j<h.length;j++){if(h[j]==="(")depth++;if(h[j]===")"&&--depth===0)break;}if(j===h.length)throw Error("unclosed full binder");const st=h.slice(i+1,j),c=st.indexOf(":");if(c<0)throw Error("binder type");ns.push(...st.slice(0,c).trim().split(/\s+/));i=j+1;}return ns;}
 for(const row of t.APPLICATION_IMPORTED_AUDIT_INPUTS){
  const audit=x.audits[row.git_blob];if(git(audit)!==row.git_blob)throw Error("full audit identity "+row.module);
  if((audit.match(/^example\b/gm)||[]).length!==row.endpoints.length)throw Error("example scope "+row.module);
  for(const endpoint of row.endpoints){
   const h=t.APPLICATION_PUBLIC_TYPES[endpoint],n=endpoint.split(".").pop(),args=binders(h),eh="example"+h.slice(("theorem "+n).length);
   if(audit.split(eh+" := by").length!==2||!h.endsWith(t.APPLICATION_RESULT_TYPES[endpoint])||args.length!==t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint])throw Error("full type "+endpoint);
   const joined=audit.replace(/\s+/g," "),suffix=args.length?" "+args.join(" "):"";
   const fullCall="exact "+endpoint+suffix,shortCall="exact "+n+suffix;
   const openModule=audit.split("\n").includes("open "+row.module);
   if(!joined.includes(fullCall)&&!(openModule&&joined.includes(shortCall)))throw Error("full applied audit "+endpoint);
   types.push({module:row.module,endpoint,explicit_arguments:args.length,header_exact:true,result_exact:true,full_applied_call:true});
  }
 }
 ck("All20 full imported types and373 explicit arguments checked from actual bytes",types.length===20&&types.reduce((s,z)=>s+z.explicit_arguments,0)===373,types);
 ck("All21 fixed historical source-route identities preserved",cs.source_route_evidence.length===21&&cs.source_route_evidence.every(r=>r.match&&r.expected===r.actual&&cs.fixed_files[r.path]===r.actual),{route_count:cs.source_route_evidence.length});
 const metadata=x.final_metadata;
 if(!metadata)throw Error("Final author records are required");
 for(const [name,row]of Object.entries(metadata.records))if(git(row.text)!==row.git_blob)throw Error("final record identity "+name);
 const ix=JSON.parse(metadata.records.index.text),contract=JSON.parse(metadata.records.contract.text);
 const allMetadataFiles=[...ix.files,...ix.unchanged_files],keyFor=n=>n.startsWith("lean/registry.d/")?"registry":fileNames[n];
 ck("Complete final package binds all14 selected files and12 inverse pairs",
  ix.status==="AUTHOR76_PASS_SOURCE_ONLY_NATIVE_PENDING"&&ix.base_commit===null&&contract.base_commit===null&&allMetadataFiles.length===14&&allMetadataFiles.every(row=>file[keyFor(row.filename)]&&file[keyFor(row.filename)].git_blob===row.git_blob)&&eq(ix.files,contract.source_files)&&ix.records.contract===metadata.records.contract.git_blob&&ix.records.full_inverse===git(JSON.stringify(x.inverse,null,2)+"\n")&&ix.inverse_scope.files===12&&ix.inverse_scope.stages===72&&ix.inverse_scope.positions===118,
  {index:metadata.records.index.git_blob,contract:metadata.records.contract.git_blob,selected_files:14});
 const ft=contract.full_target_contract;
 ck("Final contract preserves all20 full headers results imports and373 arguments",
  eq(ft.modules,t.APPLICATION_MODULES)&&eq(ft.source_blobs,t.APPLICATION_BLOBS)&&eq(ft.imports,t.APPLICATION_IMPORTS)&&eq(ft.endpoints,t.APPLICATION_ENDPOINTS)&&eq(ft.ordered_audits,t.APPLICATION_AUDITS)&&eq(ft.full_public_types,t.APPLICATION_PUBLIC_TYPES)&&eq(ft.explicit_arguments,t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&eq(ft.result_types,t.APPLICATION_RESULT_TYPES)&&eq(ft.source_prints,t.APPLICATION_SOURCE_AUDITS)&&eq(ft.imported_audits,t.APPLICATION_IMPORTED_AUDIT_INPUTS),
  {full_headers:20,arguments:373,source_inputs:13});
 const scope=contract.target_scope,epochs=contract.snapshot_epochs;
 ck("Final scope and all historical/current epochs remain distinct",
  scope.prior_complete_source_compilations_reused===4&&scope.prior_products===28&&scope.remaining_builds===9&&scope.first_official_replays===13&&scope.full_source_endpoints===20&&scope.explicit_arguments===373&&scope.actual_old_imports===29&&scope.restored_old_modules===38&&scope.old_products===266&&scope.before_native_products===294&&scope.final_products===357&&epochs.original213.after_present===false&&epochs.original213.real_before_pin.computed_git_blob==="475b89dee291ba788ff396cbbd3bbd0eb9ef5e72"&&epochs.current.real_before_products===294&&epochs.current.after_same_original_products===294&&epochs.current.post_build_total===357&&contract.ledger_phases.archived_original213_and194.bytes===6535&&contract.ledger_phases.before_current_native.fresh_keys===0&&contract.ledger_phases.after_current_native.fresh_keys===13&&contract.ledger_phases.imported_audits.compare_to_raw6535===false&&contract.ledger_phases.archived_actual1359.installed===false&&contract.ledger_phases.archived_actual1359.merged===false&&contract.ledger_phases.synthetic_entries===0,
  {compiled_reused:4,builds_remaining:9,FIRST:13,source_endpoints:20,arguments:373,current_before:294,current_final:357,original_after:false});
 const required=t.APPLICATION_MODULES.map(z=>"lean/"+z.replaceAll(".","/")+".lean").concat("lean/registry.d/"+t.APPLICATION_PROJECT+".json");
 ck("Exact14 future-base retirements and immutable resource contract remain",
  eq(contract.required_future_base.canonical_paths_absent,required)&&contract.required_future_base.count===14&&contract.required_future_base.activation_requires_all_fourteen_added===true&&eq(contract.resource_limits,m.resource_limits)&&contract.workflow_job_timeout_minutes===60,
  {paths:required,resources:contract.resource_limits});
 const ar=metadata.records,authorFunction=Function("return "+ar.author_verifier.text)();
 const reproduced=authorFunction(JSON.parse(ar.author_input.text)),savedAuthor=JSON.parse(ar.author_mechanical.text);
 ck("Author76 pure-JS source checks reproduce the complete saved result exactly",
  reproduced.status==="PASS"&&reproduced.check_count===76&&eq(reproduced,savedAuthor)&&ix.records.verifier===ar.author_verifier.git_blob&&ix.records.verifier_input===ar.author_input.git_blob&&ix.records.mechanical===ar.author_mechanical.git_blob,
  {verifier:ar.author_verifier.git_blob,input:ar.author_input.git_blob,result:ar.author_mechanical.git_blob,checks:76,full_result_exact:true});
 return {schema:"p196-original213-carried194-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,files:Object.fromEntries(Object.entries(file).map(([k,v])=>[k,{git_blob:v.git_blob,bytes:utf8(v.text).length}])),inverse:{files:12,stages,positions,rows:inverseRows},scope:cs.scope,old_import_closure:[...closure].sort(),original213:{source:cs.source_commit,run:cs.run_id,job:cs.job_id,attempt:cs.run_attempt,artifact:cs.artifact.id,payloads:18887,missing:64},base_commit:m.base_commit,author_reproduction:{checks:76,exact:true},execution:{pure_JS_static_source_checks:true,python_controller:0,Lean_proofs:0,provider_requests:0,archives:0,refs:0},qualifications:{original213_large_raw_receipts_independently_acquired:false,binary_bytes_independently_acquired:false,current_native_result:"PENDING"}};
}
