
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
function verifier(input){
  const checks=[];const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const c=JSON.parse(input.contract),m=JSON.parse(input.manifest),sp=JSON.parse(input.spec),t=pyConstants(input.constants);
  const p=input.preflight,r=input.runner,f=c.frontend_assignment;
  check("Exact two selected frontend blobs",gitBlob(p)===input.pins.preflight&&gitBlob(r)===input.pins.runner);
  check("Exact selected immutable interfaces",["core","manifest","admission","selected_resume","constants","contract","spec"].every(k=>gitBlob(input[k])===input.pins[k]));
  check("Complete28-stage forward and reverse",input.inverse.stages.length===28&&input.inverse.occurrence_count===34&&["preflight","runner"].every(role=>{
    let s=input.inverse.baseline_files[role].source;
    if(gitBlob(s)!==input.inverse.baseline_files[role].git_blob)return false;
    const stages=input.inverse.stages.filter(x=>x.role===role);
    for(const st of stages){
      if(gitBlob(s)!==st.before_git_blob||utf8(s).length!==st.before_utf8_bytes)return false;
      for(const pos of [...st.positions].reverse()){if(s.slice(pos,pos+st.before.length)!==st.before)return false;s=s.slice(0,pos)+st.after+s.slice(pos+st.before.length);}
      if(gitBlob(s)!==st.after_git_blob||utf8(s).length!==st.after_utf8_bytes)return false;
    }
    if(s!==input[role]||gitBlob(s)!==input.inverse.selected_files[role].git_blob)return false;
    for(const st of [...stages].reverse()){
      for(const pos of [...st.reverse_positions].reverse()){if(s.slice(pos,pos+st.after.length)!==st.after)return false;s=s.slice(0,pos)+st.before+s.slice(pos+st.after.length);}
      if(gitBlob(s)!==st.before_git_blob)return false;
    }
    return s===input.inverse.baseline_files[role].source;
  }));
  check("Distinct current packet and schema",p.includes('packet = root / "'+c.packet+'"')&&r.includes('packet = root / "'+c.packet+'"')&&r.includes('"schema":"'+f.imported_schema+'"')&&t.APPLICATION_PACKET===c.packet);
  check("Manifest remains39 fields with base NULL",Object.keys(m).length===39&&m.base_commit===null&&m.restorer_source_git_blob===input.pins.core);
  check("Fourteen ordered source peer indexes",m.source_peer_indexes.length===14&&eq(m.source_peer_indexes,f.source_peer_indexes)&&p.includes('len(manifest["source_peer_indexes"]) == 14'));
  check("Exact current helper filenames and pins",p.includes('"admit_compiled223.py": "'+input.pins.admission+'"')&&p.includes('"resume_compiled223.py": "'+input.pins.selected_resume+'"')&&!p.includes("admit_compiled215.py")&&!p.includes("resume_compiled215.py"));
  check("Corrected resume has exactly the two current filename repairs",input.old_resume.replaceAll('PINS["admit_compiled215.py"]','PINS["admit_compiled223.py"]').replace('load_exact(packet, "admit_compiled215.py"','load_exact(packet, "admit_compiled223.py"')===input.selected_resume);
  check("Actual admission SPEC current source identity",eq(sp.current_core,{git_blob:input.pins.core,target_git_blob:input.pins.constants,registry_git_blob:c.selected_target_files["registry.json"]})&&eq(sp.modules,t.APPLICATION_MODULES)&&eq(sp.current_source_blobs,t.APPLICATION_BLOBS));
  check("Three complete originals,21 products,two rejected partials",sp.selected_modules.length===3&&sp.selected_product_paths.length===21&&sp.rejected_partial_product_paths.length===2&&p.includes('len(admission.SPEC["selected_modules"]) == 3')&&p.includes('len(admission.SPEC["selected_product_paths"]) == 21')&&p.includes('len(admission.SPEC["rejected_partial_product_paths"]) == 2'));
  check("Exact deeper223 to208 directory view",sp.future_carrier.original208_view===f.original208_view&&f.original208_view==="original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/"&&p.includes(JSON.stringify(f.original208_view)));
  check("Historical failure is not native acceptance",sp.future_carrier.native_outcomes_required===false&&sp.future_carrier.native_acceptance===false&&p.includes('admission.SPEC["future_carrier"]["native_outcomes_required"] is False'));
  check("Only logical completed208 authority remains live",eq(f.producer_tags,["continuation202"])&&m.live_ledger_donor==="continuation202"&&p.includes('t.PRODUCER_TAGS == ["continuation202"]')&&p.includes('manifest["live_ledger_donor"] == "continuation202"'));
  check("No ledger union; membership and absence guards retained",p.includes('manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS')&&p.includes('manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"')&&sp.accepted_scope.products===315);
  check("Eighteen current sources and FIRSTs",t.APPLICATION_MODULES.length===18&&m.targets.length===18&&m.expected_fresh_modules===18&&m.expected_fresh_replays===18&&p.includes('manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 18'));
  check("Twenty-nine complete endpoints and321 arguments",t.APPLICATION_AUDITS.length===29&&m.expected_audited_endpoints===29&&eq(Object.values(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),c.ordered_argument_counts)&&c.ordered_argument_counts.reduce((a,b)=>a+b,0)===321);
  check("Both exact current arity guards",p.includes(JSON.stringify(c.ordered_argument_counts).replaceAll(",",", "))&&r.includes(JSON.stringify(c.ordered_argument_counts))&&p.includes("sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321")&&r.includes('sum(n for row in inputs for n in row["explicit_arguments"]) == 321'));
  check("Old scope45 modules,3 actual imports,315 products,316 files,24 owners",Object.keys(m.accepted_dependencies).length===45&&Object.keys(m.imported_dependencies).length===3&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&Object.keys(m.ownership_file_blobs).length===24&&p.includes("len(t.APPLICATION_ACCEPTED_MODULES) == 45 and len(t.APPLICATION_IMPORTED_MODULES) == 3"));
  check("All12 authority helpers guarded",Object.keys(m.authority_helper_blobs).length===12&&p.includes("len(t.APPLICATION_AUTHORITY_HELPERS) == 12")&&p.includes('assert git("hash-object", row["path"]) == row["git_blob"]'));
  const exports=coreExports(input.core,t),refs=[...new Set([...(p+"\n"+r).matchAll(/\bt\.(\w+)/g)].map(x=>x[1]))].sort();
  check("Every concrete frontend CORE API resolves",refs.every(n=>exports.has(n)),{count:refs.length,names:refs});
  const fields=[...new Set([...(p+"\n"+r).matchAll(/\bmanifest\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
  check("Every literal current manifest field exists",fields.every(n=>Object.hasOwn(m,n)),{count:fields.length,fields});
  check("Current manifest equality and restorer hash guards retained",p.includes('assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], base)')&&r.includes('assert manifest == t.expected_manifest(t.git_blob(t.regular_bytes(packet, "restore_inputs.py")), manifest["base_commit"])'));
  check("Exact18 canonical roots and registry must be new additions",p.includes('expected = {t.source_path(module) for module in t.APPLICATION_MODULES} | {manifest["registry_path"]}')&&p.includes('assert active == expected')&&p.includes('base + ":" + name')&&p.includes('== "A", name'));
  const protectedBlock=s=>s.slice(s.indexOf("protected = ["),s.indexOf('assert manifest["ownership_file_blobs"]'));
  check("Complete historical protected-path guard byte-exact",protectedBlock(p)===protectedBlock(input.inverse.baseline_files.preflight.source));
  const sourceBlock=s=>s.slice(s.indexOf('for target in manifest["targets"]:'),s.indexOf("registry = json.loads"));
  check("Full source and imported-header coupling byte-exact",sourceBlock(p)===sourceBlock(input.inverse.baseline_files.preflight.source));
  check("All18 literal source headers and imported audit bodies match",c.source_inventory.every((row,i)=>{
    const source=input.source_bodies[row.source_git_blob],audit=input.audit_bodies[row.full_audit.git_blob];
    if(typeof source!=="string"||typeof audit!=="string"||gitBlob(source)!==row.source_git_blob||gitBlob(audit)!==row.full_audit.git_blob)return false;
    if(row.module!==t.APPLICATION_MODULES[i]||t.APPLICATION_BLOBS[row.module]!==row.source_git_blob||!eq(imports(source),row.direct_imports))return false;
    if((audit.match(/^example\b/gm)||[]).length!==row.endpoints.length)return false;
    for(const e of row.endpoints){
      if(source.split(e.header+" := by").length-1!==1||audit.split(e.header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example")+" := by").length-1!==1||e.header!==t.APPLICATION_PUBLIC_TYPES[e.qualified]||splitHeader(e.header).args.length!==e.arity)return false;
    }
    return true;
  }));
  check("Two zero-argument audits remain unspecialized",c.source_inventory.flatMap(x=>x.endpoints).filter(e=>e.arity===0).length===2&&c.ordered_argument_counts.filter(x=>x===0).length===2);
  check("Imported input records exactly match target constants",eq(m.imported_audit_inputs,t.APPLICATION_IMPORTED_AUDIT_INPUTS)&&m.imported_audit_inputs.length===18&&m.imported_audit_inputs.every((row,i)=>row.module===t.APPLICATION_MODULES[i]&&row.git_blob===c.source_inventory[i].full_audit.git_blob));
  check("Both consumers retain exact complete header delimiter",p.includes('text.count(header + " := by") == 1')&&r.includes('source.count(header + " := by") == 1'));
  check("Final441 complete product scope",45*7+18*7===441&&c.scope.protected_products_before_build===336&&r.includes("assert len(before) == 441")&&r.includes("t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES"));
  check("Full441 before and after stat receipts",r.includes('"all441_product_fingerprints_before":before')&&r.includes('receipt["all441_product_fingerprints_after"] = after')&&r.includes("assert after == before"));
  check("Post-canonical ledger preserved during imported audits",r.includes("ledger_before = t.regular_bytes(root, t.LEDGER)")&&r.includes("assert t.regular_bytes(root,t.LEDGER) == ledger_before")&&!r.includes("7514"));
  check("Imported900/60 wall limits exact",m.resource_limits.imported_audit_wall_seconds===900&&m.resource_limits.audit_file_wall_seconds===60&&r.includes('limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60')&&r.includes('timeout=min(limits["audit_file_wall_seconds"], remaining)'));
  check("Audit command emits no object files",r.includes('command = ["lake", "env", "lean", str(local)]')&&!r.includes('"lake", "build"')&&!/["']-o["']|["']-i["']/.test(r));
  check("Whole audit directory exact and regular",r.includes("assert {path.name for path in work.iterdir()} == expected_files")&&r.includes("assert all(path.is_file() and not path.is_symlink() for path in work.iterdir())"));
  check("Exact imported schema and success status",r.includes('"schema":"'+f.imported_schema+'"')&&r.includes('receipt["status"] = "'+f.imported_success_status+'"')&&f.imported_success_status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED");
  check("Full failure receipt path retained",r.includes('receipt["status"]="FAILED_CLOSED"')&&r.includes('receipt["error"]={"type":type(error).__name__,"message":str(error)}')&&r.trimEnd().endsWith("raise"));
  check("No accepted compilation or replay invocation introduced",r.includes('"accepted_input_compilations":0, "kernel_replay_invocations":0')&&!/lean4checker|verify\.py/.test(r));
  check("Controls/toolchain hashes remain checked",p.includes('for name, digest in t.CONTROL_PINS.items():')&&p.includes('assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN'));
  check("Guarded inputs remain inactive",m.base_commit===null&&c.base_commit===null&&input.runtime_actions===0);
  return {schema:"p196-eighteen-source-two-frontend-author-checks-v1",status:"PASS_SOURCE_AND_INTERFACE_ONLY",check_count:checks.length,checks,scope:{sources:18,FIRSTs:18,endpoints:29,arguments:321,original_compiled_reuses:3,remaining_builds:15,protected_before_native:336,final_products:441,old_modules:45,old_products:315,old_installed_files:316,old_owners:24},native_or_controller_executions:0,provider_actions:0,ref_actions:0,limitation:"Pure JavaScript source, literal-interface and complete-inverse verification; Python and Lean bodies were not executed."};
}
