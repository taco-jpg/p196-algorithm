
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

function stable(v) {
  if (Array.isArray(v)) return "["+v.map(stable).join(",")+"]";
  if (v && typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function equal(a,b) { return stable(a)===stable(b); }
function countText(s,t) { if(!t)throw Error("empty literal");return s.split(t).length-1; }
function pythonFunctions(s) {
  const rows=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)], out={};
  for(let i=0;i<rows.length;i++){
    const start=rows[i].index,end=i+1<rows.length?rows[i+1].index:s.length;
    let body=s.slice(start,end);const top=body.search(/\nif __name__\s*==/);if(top>=0)body=body.slice(0,top);
    out[rows[i][1]]=body.trimEnd();
  }return out;
}
function jsonAssignment(s,name) {
  const marker=name+" = json.loads(r'''",start=s.indexOf(marker);
  if(start<0)throw Error("missing embedded JSON "+name);
  const end=s.indexOf("''')",start+marker.length);if(end<0)throw Error("unterminated embedded JSON "+name);
  return JSON.parse(s.slice(start+marker.length,end));
}
function lineAssignment(s,name) {
  const m=new RegExp("^"+name+" = (.+)$","m").exec(s);if(!m)throw Error("missing assignment "+name);
  return JSON.parse(m[1]);
}
function productPaths(m) {
  const p=m.replace(/\./g,"/"),lib="lean/.lake/build/lib/lean/"+p,ir="lean/.lake/build/ir/"+p;
  return [lib+".olean",lib+".olean.hash",lib+".ilean",lib+".ilean.hash",lib+".trace",ir+".c",ir+".c.hash"];
}
function sourcePath(m){return "lean/"+m.replace(/\./g,"/")+".lean";}
function verifyPair(p) {
  if(gitBlob(p.baseline)!==p.before_git_blob||utf8(p.baseline).length!==p.before_utf8_bytes)throw Error(p.name+" baseline identity");
  if(gitBlob(p.selected)!==p.after_git_blob||utf8(p.selected).length!==p.after_utf8_bytes)throw Error(p.name+" selected identity");
  let value=p.baseline;let positions=0;
  const reverse=[];
  for(const st of p.stages){
    if(gitBlob(value)!==st.before_git_blob)throw Error(p.name+" intermediate before "+st.label);
    const found=[];for(let i=0;(i=value.indexOf(st.old,i))>=0;i+=st.old.length) {if(!st.old)throw Error("empty old literal");found.push(i);}
    if(!equal(found,st.positions)||st.occurrences!==found.length)throw Error(p.name+" exact occurrences "+st.label);
    for(const pos of [...st.positions].reverse())value=value.slice(0,pos)+st.new+value.slice(pos+st.old.length);
    if(gitBlob(value)!==st.after_git_blob)throw Error(p.name+" intermediate after "+st.label);
    reverse.push(st.positions.map((p,i)=>p+i*(st.new.length-st.old.length)));positions+=st.occurrences;
  }
  if(value!==p.selected)throw Error(p.name+" full forward");
  for(let i=p.stages.length-1;i>=0;i--){
    const st=p.stages[i];if(gitBlob(value)!==st.after_git_blob)throw Error(p.name+" reverse identity");
    for(const pos of [...reverse[i]].reverse()){
      if(value.slice(pos,pos+st.new.length)!==st.new)throw Error(p.name+" reverse literal");
      value=value.slice(0,pos)+st.old+value.slice(pos+st.new.length);
    }
    if(gitBlob(value)!==st.before_git_blob)throw Error(p.name+" reverse prior identity");
  }
  if(value!==p.baseline)throw Error(p.name+" full inverse");
  return {name:p.name,stages:p.stages.length,positions,before:p.before_git_blob,after:p.after_git_blob};
}
function verifyNative18(input) {
  const checks=[],check=(name,condition,detail)=>{
    checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});
    if(!condition)throw Error("FAIL "+name+(detail===undefined?"":" "+JSON.stringify(detail)));
  };
  const pin=(name,row)=>check("Literal blob identity: "+name,typeof row.text==="string"&&gitBlob(row.text)===row.git_blob);
  const inverse=input.inverse, files=Object.fromEntries(inverse.files.map(x=>[x.name,x]));
  const source=Object.fromEntries(inverse.files.map(x=>[x.name,x.selected]));
  const c=source["restore_inputs.py"],a=source["admit_compiled223.py"],r=source["resume_compiled223.py"];
  const checker=source["check.py"],collector=source["collect_evidence.py"],workflow=source["workflow.yml"];
  const imported=source["run_imported_audits.py"],preflight=source["preflight.py"];
  const t=pyConstants(source["target_constants.py"]),m=JSON.parse(source["candidate-inputs.json"]),s=JSON.parse(source["compiled223-admission-spec.json"]);
  const inv=JSON.parse(input.inventory.text),types=JSON.parse(input.full_types.text),rows=inv.source_inventory;
  const functions=pythonFunctions(c),oldFunctions=pythonFunctions(files["restore_inputs.py"].baseline);
  const af=pythonFunctions(a),rf=pythonFunctions(r);
  const argVector=[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8,23,10,10,5,5,8,23,10,10,23,0,0,10,10];
  check("No runtime/provider/ref actions in author input",Object.values(input.actions).every(v=>v===0));
  check("Exactly twelve selected runtime files",inverse.files.length===12&&new Set(inverse.files.map(x=>x.name)).size===12);
  check("Complete inverse raw identity",gitBlob(JSON.stringify(inverse,null,2)+"\n")===input.inverse_git_blob);
  const whole=inverse.files.map(p=>{const z=verifyPair(p);check("Whole forward/inverse: "+p.name,true,z);return z;});
  check("Complete182 stages and257 exact positions",whole.reduce((n,x)=>n+x.stages,0)===182&&whole.reduce((n,x)=>n+x.positions,0)===257);
  check("Selected twelve pins are exact",inverse.files.every(p=>input.runtime_pins[p.name]===p.after_git_blob));
  const corePairs=inverse.core_function_derivations.map(verifyPair);
  check("Three CORE component derivations18 stages",corePairs.length===3&&corePairs.reduce((n,x)=>n+x.stages,0)===18);
  for(const p of inverse.core_function_derivations)check("CORE component appears unchanged: "+p.name,
     functions[p.name]===p.selected.trim()&&oldFunctions[p.name]===p.baseline.trim());
  const changed=["require_application_target_pins","expected_manifest","main"],inherited=Object.keys(oldFunctions).filter(k=>!changed.includes(k));
  check("All seventeen inherited CORE bodies exact",inherited.length===17&&inherited.every(k=>oldFunctions[k]===functions[k]));
  check("Exactly twenty CORE functions",Object.keys(functions).length===20);
  const admissionPairs=inverse.admission_function_derivations.map(verifyPair);
  check("Twelve admission component pairs71 stages111 positions",admissionPairs.length===12&&admissionPairs.reduce((n,x)=>n+x.stages,0)===71&&admissionPairs.reduce((n,x)=>n+x.positions,0)===111);
  const oldAF=pythonFunctions(files["admit_compiled223.py"].baseline);
  for(const p of inverse.admission_function_derivations){const [oldName,newName]=p.name.split("→");check("Admission exact component: "+newName,
       oldAF[oldName]===p.baseline.trim()&&af[newName]===p.selected.trim());}
  const added=inverse.new_historical223_prefix_function;
  check("Complete new historical223 prefix function creation",added.baseline===""&&added.selected===added.forward_reconstruction&&added.inverse_reconstruction===""&&gitBlob(added.selected)===added.selected_git_blob&&af.validate_original223_prefix===added.selected.trim());
  const alteredOld=new Set(inverse.admission_function_derivations.map(x=>x.name.split("→")[0]));
  check("All seven unaffected admission bodies exact",Object.keys(oldAF).filter(n=>!alteredOld.has(n)).length===7&&Object.keys(oldAF).filter(n=>!alteredOld.has(n)).every(n=>oldAF[n]===af[n]));
  check("Twenty admission and eight runner functions",Object.keys(af).length===20&&Object.keys(rf).length===8);
  for(const key of ["inventory","full_types","original223_bound_manifest","sparse_contract","official_checkout_sources","interface_contract"])pin(key,input[key]);
  for(const [k,v] of Object.entries(input.original223_metadata))pin(k,v);
  for(const [k,v] of Object.entries(input.historical_authority_sources))pin(k,v);
  check("18 ordered roots match inventory and full types",rows.length===18&&equal(rows.map(x=>x.module),t.APPLICATION_MODULES)&&equal(types.ordered_modules,t.APPLICATION_MODULES));
  const allEndpoints=[],allArities=[],oldImports=new Set(),freshEdges={};
  for(let n=0;n<rows.length;n++){
    const row=rows[n],mod=row.module,body=input.source_bodies[row.source_git_blob],audit=input.audit_bodies[row.full_audit.git_blob];
    check("Source identity: "+mod,gitBlob(body)===row.source_git_blob&&utf8(body).length===row.source_utf8_bytes&&t.APPLICATION_BLOBS[mod]===row.source_git_blob);
    check("Audit identity: "+mod,gitBlob(audit)===row.full_audit.git_blob&&utf8(audit).length===row.full_audit.utf8_bytes);
    const imps=imports(body);check("Exact source imports: "+mod,equal(imps,row.direct_imports)&&equal(imps,t.APPLICATION_IMPORTS[mod]));
    freshEdges[mod]=imps.filter(x=>t.APPLICATION_MODULES.includes(x));
    for(const d of imps)if(d.startsWith("P196.")&&!t.APPLICATION_MODULES.includes(d))oldImports.add(d);
    check("Fresh dependency topological order: "+mod,freshEdges[mod].every(d=>t.APPLICATION_MODULES.indexOf(d)<n)&&equal(freshEdges[mod],t.APPLICATION_FRESH_DEPENDENCIES[mod]));
    const auditInput=t.APPLICATION_IMPORTED_AUDIT_INPUTS[n];
    check("Relocated exact full imported audit: "+mod,auditInput.module===mod&&auditInput.git_blob===row.full_audit.git_blob&&auditInput.path===t.APPLICATION_PACKET+"/imported_audits/"+mod.split(".").pop()+".lean.txt");
    const prints=[...body.matchAll(/^#print axioms ([A-Za-z0-9_.]+)/gm)].map(x=>x[1].split(".").pop());
    check("Source prints remain exact: "+mod,equal(prints,row.source_prints)&&equal(prints.map(x=>mod+"."+x),t.APPLICATION_SOURCE_AUDITS[mod]));
    check("Full type bundle retains every module header: "+mod,equal(types.public_types[mod],row.endpoints.map(e=>e.header))&&equal(types.explicit_argument_counts[mod],row.endpoints.map(e=>e.arity))&&equal(types.argument_names[mod],row.endpoints.map(e=>e.args))&&equal(types.result_types[mod],row.endpoints.map(e=>e.result)));
    check("Exact complete imported example count: "+mod,(audit.match(/^example\b/gm)||[]).length===row.endpoints.length);
    for(const endpoint of row.endpoints){
      const parsed=splitHeader(endpoint.header),ep=endpoint.qualified,example=endpoint.header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("Complete declaration/proof boundary: "+ep,countText(body,endpoint.header+" := by")===1&&countText(audit,example+" := by")===1);
      check("Unabridged type, result, argument order: "+ep,equal(parsed.args,endpoint.args)&&parsed.args.length===endpoint.arity&&parsed.result===endpoint.result&&t.APPLICATION_PUBLIC_TYPES[ep]===endpoint.header&&t.APPLICATION_RESULT_TYPES[ep]===endpoint.result&&t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]===endpoint.arity);
      allEndpoints.push(ep);allArities.push(endpoint.arity);
    }
    check("Module endpoint ownership: "+mod,equal(row.endpoints.map(x=>x.qualified),t.APPLICATION_ENDPOINTS[mod])&&equal(auditInput.endpoints,t.APPLICATION_ENDPOINTS[mod])&&equal(auditInput.explicit_arguments,row.endpoints.map(x=>x.arity)));
  }
  check("Full29 endpoints321 explicit arguments",allEndpoints.length===29&&equal(allEndpoints,t.APPLICATION_AUDITS)&&equal(allArities,argVector)&&allArities.reduce((a,b)=>a+b,0)===321);
  check("Exact three old imports and21-node closure",equal([...oldImports].sort(),t.APPLICATION_IMPORTED_MODULES.slice().sort())&&oldImports.size===3&&oldImports.has("P196.Foundations.LychrelDigitSums")&&oldImports.has("P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes")&&oldImports.has("P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"));
  check("Only declared standard imports",rows.every(row=>row.direct_imports.filter(x=>!x.startsWith("P196.")).every(x=>t.APPLICATION_STANDARD_IMPORTS.includes(x))));
  check("All44 full support definitions retained",types.full_support_definitions.length===44&&types.full_support_definitions.every(d=>d.definition.length>0&&input.source_bodies[d.source_git_blob].includes(d.definition)));
  const oldManifest=JSON.parse(files["candidate-inputs.json"].baseline),expected=JSON.parse(files["candidate-inputs.json"].baseline);
  Object.assign(expected,{base_commit:null,targets:t.APPLICATION_MODULES.map(mod=>({module:mod,source_path:sourcePath(mod),source_git_blob:t.APPLICATION_BLOBS[mod],source_checkpoint_path:t.APPLICATION_PACKET+"/"+mod.split(".").pop()+".lean.txt",imports:t.APPLICATION_IMPORTS[mod],endpoints:t.APPLICATION_ENDPOINTS[mod]})),
    registry_path:"lean/registry.d/"+t.APPLICATION_PROJECT+".json",registry_key:t.APPLICATION_PROJECT,workflow_path:t.APPLICATION_WORKFLOW,endpoints:t.APPLICATION_AUDITS,
    imported_audit_inputs:t.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:t.APPLICATION_PUBLIC_TYPES,
    audit_result_types:t.APPLICATION_RESULT_TYPES,source_audit_declarations:t.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:t.APPLICATION_STANDARD_IMPORTS,
    fresh_module_dependencies:t.APPLICATION_FRESH_DEPENDENCIES,expected_fresh_modules:18,expected_fresh_replays:18,expected_audited_endpoints:29,
    source_peer_indexes:[...lineAssignment(c,"SOURCE_PEER_INDEXES"),lineAssignment(c,"SOURCE_REPAIR_PEER")],restorer_source_git_blob:input.runtime_pins["restore_inputs.py"]});
  const oldConstantKey=Object.keys(expected.authority_helper_blobs).find(k=>expected.authority_helper_blobs[k]===files["target_constants.py"].before_git_blob);
  check("Exactly one current target-constant authority",typeof oldConstantKey==="string");delete expected.authority_helper_blobs[oldConstantKey];
  expected.authority_helper_blobs[t.APPLICATION_PACKET+"/target_constants.py"]=input.runtime_pins["target_constants.py"];
  check("Exactly39 current manifest fields",Object.keys(m).length===39&&equal(Object.keys(m),Object.keys(expected)));
  for(const field of Object.keys(expected))check("Complete manifest projection: "+field,equal(m[field],expected[field]));
  const changedManifest=Object.keys(m).filter(k=>!equal(m[k],oldManifest[k]));
  check("Seventeen manifest fields changed;22 historical fields exact",changedManifest.length===17);
  check("Base remains explicitly unresolved",m.base_commit===null&&s.base_commit===null&&inverse.base_commit===null);
  check("Original45/315/316/24 and live ledger remain exact",Object.keys(m.accepted_dependencies).length===45&&Object.keys(m.imported_dependencies).length===3&&m.retained_not_imported_modules.length===42&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&m.ownership_files.length===24&&m.live_ledger_donor==="continuation202");
  const registry=JSON.parse(source["registry.json"]),entry=registry[t.APPLICATION_PROJECT];
  check("Exact single project registry",equal(Object.keys(registry),[t.APPLICATION_PROJECT])&&equal(entry.roots,t.APPLICATION_MODULES)&&equal(entry.modules,t.APPLICATION_MODULES)&&equal(entry.endpoints,t.APPLICATION_AUDITS)&&equal(entry.endpoint_modules,Object.fromEntries(rows.flatMap(x=>x.endpoints.map(e=>[e.qualified,x.module])))));
  check("Embedded admission SPEC equals full separate spec",equal(jsonAssignment(a,"SPEC"),s));
  const oldSpec=JSON.parse(files["compiled223-admission-spec.json"].baseline);
  check("Historical215/211/208 scopes preserved",["original215","original211","original208"].every(k=>equal(s[k],oldSpec[k]))&&equal(s.original218,oldSpec.future_carrier));
  check("Historical223 ten-target scope distinct from current18",equal(s.historical223_scope,{modules:10,prior_compiled_modules:2,prior_compiled_products:14,remaining_build_plan:8,first_replay_plan:10,audit_plan:15,explicit_arguments:174,original_first_replays:0,original_full_imported_examples:0}));
  const originalManifest=JSON.parse(input.original223_bound_manifest.text),historicalExpected=JSON.parse(files["candidate-inputs.json"].baseline);historicalExpected.base_commit=s.original223.base_commit;
  check("Original223 bound manifest differs only in actual historical base",equal(originalManifest,historicalExpected)&&s.historical_core.bound_manifest_git_blob===input.original223_bound_manifest.git_blob);
  check("Historical producer JSON constants are byte-preserving",["CONTINUATION_PRODUCER","CARRIER211"].every(k=>equal(jsonAssignment(c,k),jsonAssignment(files["restore_inputs.py"].baseline,k))));
  const provider=JSON.parse(input.original223_metadata.original223Provider.text),loc=JSON.parse(input.original223_metadata.original223Locator.text),receipts=JSON.parse(input.original223_metadata.original223Receipts.text),col=JSON.parse(input.original223_metadata.original223Collector.text),orig=s.original223;
  check("Actual223 provider metadata exact",orig.source_commit===provider.source&&orig.source_tree===provider.tree&&orig.run_id===provider.run&&orig.job_id===provider.job&&orig.run_attempt===provider.attempt&&provider.conclusion==="failure");
  check("Actual223 sole artifact exact",orig.artifact.id===provider.artifact.id&&orig.artifact.name===provider.artifact.name&&orig.artifact.bytes===provider.artifact.size_in_bytes&&"sha256:"+orig.artifact.sha256===provider.artifact.digest&&provider.archive_acquisitions===0);
  check("Original223 actual binding and raw pins",equal(orig.raw_receipt_pins,receipts.pins)&&equal(orig.binding_pin,receipts.pins["artifact-bindings.json"])&&orig.binding_pin.bytes===9655280);
  check("Original223 actual20983 payloads50 absences0 custody errors",orig.expected_bound_payloads===20983&&col.copied_files===20983&&equal(orig.expected_missing,col.missing)&&orig.expected_missing.length===50&&equal(orig.expected_custody_errors,col.custody_errors)&&col.custody_errors.length===0);
  check("Historical failed sources remain in original source map",loc.failures.every(f=>s.original_source_blobs["P196.Actual196NongrowthAdjacency."+f.module]===f.source&&s.current_source_blobs["P196.Actual196NongrowthAdjacency."+f.module]===f.proposed_source));
  check("Current18 source map exact",equal(s.current_source_blobs,t.APPLICATION_BLOBS)&&equal(s.current_imports,t.APPLICATION_IMPORTS)&&equal(s.modules,t.APPLICATION_MODULES));
  const selectedRows=rows.filter(x=>x.compiled_reuse),selected=selectedRows.map(x=>x.module),selectedProducts=selected.flatMap(productPaths);
  check("Exactly three unchanged compiled-only roots selected",selected.length===3&&equal(selected,s.selected_modules)&&selectedRows.every(x=>x.source_git_blob===s.original_source_blobs[x.module]&&!x.current_build_required));
  check("Exact21 selected product paths",equal(selectedProducts,s.selected_product_paths)&&new Set(selectedProducts).size===21);
  check("Reuse imports avoid both failed source modules",selectedRows.every(x=>x.direct_imports.every(d=>selected.includes(d)||oldImports.has(d))));
  const allOldProducts=s.original_modules.flatMap(productPaths),missingProducts=col.missing.filter(x=>x.startsWith("lean/.lake/build/")),remaining=allOldProducts.filter(p=>!missingProducts.includes(p)&&!selectedProducts.includes(p));
  check("Old70 partition into21 selected47 missing2 rejected partial",allOldProducts.length===70&&missingProducts.length===47&&equal(missingProducts,s.missing_original_products)&&equal(remaining.slice().sort(),s.rejected_partial_product_paths.slice().sort())&&remaining.length===2&&remaining.every(x=>x.endsWith(".ilean")));
  check("Three absent original final receipts preserved",s.missing_original_receipts.length===3&&equal(s.missing_original_receipts,col.missing.filter(x=>!x.startsWith("lean/.lake/build/"))));
  check("Current15 builds18 FIRST29 full321 arguments336 before441 final",equal(s.continuation_scope,{reused_compiled_modules:3,reused_compiled_products:21,remaining_build_modules:15,remaining_build_products:105,first_official_replays:18,source_audit_endpoints:29,imported_examples:29,imported_files:18,explicit_arguments:321,before_products:336,final_products:441}));
  check("Unobserved product hashes and pending keys remain NULL",s.report_review.full_raw_body_reviewed===false&&s.report_review.review_git_blob===null&&s.report_review.observed_projection===null&&Object.values(s.report_review.selected_product_records).every(v=>v===null)&&Object.values(s.report_review.original_pending_module_keys).every(v=>v===null));
  check("Exact831884 raw report and17 bounded chunks",s.report_review.raw_report_pin.bytes===831884&&s.report_review.raw_report_pin.computed_git_blob===loc.raw_current_report.git_blob&&s.report_review.raw_report_pin.sha256===loc.raw_current_report.sha256&&s.report_review.raw_report_export.raw_chunk_bytes===49152&&s.report_review.raw_report_export.chunks===17&&Math.ceil(831884/49152)===17);
  check("Original failed build facts only",s.report_review.known_build_phase.status==="failed"&&s.report_review.known_build_phase.returncode===1&&s.original223.native_acceptance===false&&s.future_carrier.native_outcomes_required===false);
  check("All historical nested views retained",orig.original218_view==="original/compiled215-carrier/"&&orig.original215_view===orig.original218_view+"original/compiled211-carrier/"&&orig.original211_view===orig.original215_view+"original/carrier211/"&&orig.original208_view===orig.original211_view+"original/continuation202/");
  const has=(body,parts)=>parts.every(x=>body.includes(x));
  check("Immutable historical215 admission is imported and validated once",has(af.read_future_carrier,["historical.read_future_carrier(","historical.validate_original215(nested, historical_core)","len(prior[\"selected_products\"]) == 14","prior[\"ledger_raw\"] == t.regular_bytes(directory, t.LEDGER)"])&&countText(af.read_future_carrier,"historical.validate_original215(")===1);
  check("Whole original223 member-set validation preserved",has(af._read_bound_directory,["binding","is_symlink","custody_errors","expected_missing","raw_receipt_pins"]));
  check("Raw223 report authenticated before parse",af.validate_original223.indexOf("old.check_pin(report_raw,")>=0&&af.validate_original223.indexOf("old.check_pin(report_raw,")<af.validate_original223.indexOf("old.parse_json(report_raw,")&&has(af.validate_original223_report,["known_build_phase","COMPILED_ONLY_NO_OFFICIAL_FIRST_REPLAY_OR_AUDIT_ACCEPTANCE"]));
  check("Historical prefix14 objects and329 before scope retained",has(af.validate_original223_prefix,["len(pending) == 14","raw == prior[\"selected_products\"][name]","\"historical_before_fingerprints_validated\": 329","\"historical_after329_stats_claimed\": False","prepared == expected_preparation","prefix == expected_prefix"]));
  check("Historical directories treated as recorded provenance",has(af.validate_original223_prefix,["str(original_path).startswith(\"/home/runner/work/\")","original_path.name == SPEC[\"original218\"][\"directory_name\"]"]));
  check("Selected21 plan forbids ledger and source writes",has(af.validate_copy_plan,["len(validated[\"selected_products\"]) == 21","old.LEDGER not in validated[\"selected_products\"]","\"ledger_write_permitted\": False","\"source_write_permitted\": False","rejected_partial_product_paths"]));
  check("One shared current preparation context validates module and source identity",has(functions.main,["verified_context[\"current\"].main is main","verified_context[\"root\"] == root","verified_context[\"manifest\"] == manifest","verified_context[\"manifest_raw\"] == manifest_raw","pinned_admission_git_blob","bundle[\"inner211\"] == carrier","parent, selected = validated[\"parent\"], validated[\"selected_old\"]"]));
  check("One combined preparation path",has(rf.main,["prepare_restore_admit","verified_context=context","load_context(root, tmp,"])&&countText(rf.main,"load_context(")===1);
  check("Fresh validation on both post-native entry points",has(rf.main,['after_native=mode == "after"'])&&has(rf.validate_resume,["after_native=after"]));
  check("Phase-aware exact baseline and plus18 ledger",has(af.check_current_restore,["after_native=False","if not after_native:","ledger_raw == validated[\"ledger_raw\"]","len(new_keys) == 18","current_ledger == {**validated[\"ledger\"], **new_keys}"]));
  check("Current336 fingerprints remain compared after native",has(af.validate_preservation,["accepted_product_fingerprints","installed_pending_fingerprints","installed_file_fingerprint","len","Final ledger is not genuine7514 plus exactly eighteen FIRST keys"]));
  check("Reused keys remain exact and derived from actual bytes",has(af.validate_original223,[".olean",".trace","original_pending_module_keys"])&&has(af.validate_preservation,["original_pending_module_keys","new_keys"]));
  check("Canonical completion forbids rebuilding originals",has(af.validate_canonical_completion,["An accepted or reused compiled original was compiled again","\"first_official_replays\": 18","\"full_source_audits\": 29","\"explicit_arguments\": 321"]));
  const runnerPins=JSON.parse(/PINS = (\{[\s\S]*?\n\})/.exec(r)[1]),loadNames=[...r.matchAll(/load_exact\(packet, "([^"]+)"/g)].map(x=>x[1]);
  check("Every current runner exact-load selector resolves",loadNames.length>0&&loadNames.every(n=>runnerPins[n]&&runnerPins[n]===input.runtime_pins[n]));
  check("Two stale current admission filename uses corrected",!r.includes("admit_compiled215.py")&&countText(r,'PINS["admit_compiled223.py"]')===1&&countText(r,'load_exact(packet, "admit_compiled223.py"')===1);
  const correction=inverse.current_filename_peer_correction;
  check("Exact two-position filename correction retained",correction.old==="admit_compiled215.py"&&correction.new==="admit_compiled223.py"&&correction.occurrences===2&&files["resume_compiled223.py"].stages.some(x=>equal(x,correction)));
  check("Historical215 filenames deliberately preserved",a.includes('"admit_compiled215.py": SPEC["historical215_admission"]["git_blob"]'));
  check("All companion runner pin bindings corrected",checker.includes(input.runtime_pins["resume_compiled223.py"])&&preflight.includes(input.runtime_pins["resume_compiled223.py"])&&workflow.includes(input.runtime_pins["resume_compiled223.py"]));
  check("Final checker exact18/29/321 and336/441 guards",has(checker,["len(t.APPLICATION_MODULES) == 18","len(t.APPLICATION_AUDITS) == 29","sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321","preserved_before_native_products\"] == 336","current_final_products\"] == 441","all441_product_fingerprints_before","all441_product_fingerprints_after","resume.validate_resume(root, tmp, after=True, current_core=t)"]));
  check("Complete acceptance file retained with bounded stdout",has(checker,[".write_text(json.dumps(result, indent=2)","compact_stdout","len(compact_stdout.encode(\"utf-8\")) < 200000"]));
  check("Full imported audit boundaries and no product-output options",has(imported,["source.count(header + \" := by\") == 1","command = [\"lake\", \"env\", \"lean\", str(local)]","all441_product_fingerprints_before","all441_product_fingerprints_after","ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED","len(inputs) == 18","== 321","audit_file_wall_seconds","remaining"]));
  check("Imported files preserve full product fingerprints and genuine ledger",has(imported,["assert after == before","assert t.regular_bytes(root,t.LEDGER) == ledger_before","assert len(before) == 441","timeout=min(limits[\"audit_file_wall_seconds\"], remaining)"]));
  check("Collector copy implementation inherited exactly",pythonFunctions(collector).copy.split(/\n(?=\S)/)[0].trimEnd()===pythonFunctions(files["collect_evidence.py"].baseline).copy.split(/\n(?=\S)/)[0].trimEnd());
  check("Collector retains one complete original223 and all failure receipts",has(collector,["carrier_prefix = \"original/compiled223-carrier/\"","link_original=True","-compiled-prefix-failure.json","preserved_original_view_prefixes","original215","continuation202"]));
  check("Collector exports exact original raw223 independently of native result",has(collector,["t.check_pin(original_raw, original_pin","base64.b64encode(chunk).decode(\"ascii\")","original_raw[offset:offset + 49152]","assert len(original_chunks) == 17","ORIGINAL223_SELECTED_RAW_EXPORT_UNAVAILABLE"])&&!collector.includes("original_raw = json.dumps("));
  check("Exactly one physical archive download",countText(workflow,"uses: actions/download-artifact@v4")===1&&has(workflow,["17901211101,51917189506,160515730305,1","carrier['native_outcomes_required'] is False","original/compiled215-carrier/"]));
  check("One shared preparation workflow command",countText(workflow,"resume_compiled223.py prepare_restore_admit")===1&&!workflow.includes("resume_compiled223.py prepare\n")&&!workflow.includes("resume_compiled223.py admit\n"));
  check("Native verifier command retained exact",workflow.includes('timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT" --report-json')&&countText(workflow,"tools/verify.py --changed")===1);
  check("Resource and serial limits unchanged",equal(m.resource_limits,oldManifest.resource_limits)&&equal(s.resources,m.resource_limits)&&has(workflow,["timeout-minutes: 60","LEAN_NUM_THREADS: \"1\"","KERNEL_REPLAY_JOBS: \"1\"","KERNEL_REPLAY_BATCH_SIZE: \"1\"","ulimit -v 8388608","ulimit -t 1800","timeout 300 python3","timeout 900 python3"]));
  check("Fail-closed guarded toolchain installer retained",has(workflow,["set -euo pipefail","--retry 3 --retry-all-errors --retry-delay 2 --retry-max-time 90 --connect-timeout 15 --max-time 45","sh \"$installer\" -y --default-toolchain none","test -x \"$HOME/.elan/bin/lake\"","test -x \"$HOME/.elan/bin/lean\""]));
  const sparse=JSON.parse(input.sparse_contract.text),official=JSON.parse(input.official_checkout_sources.text);
  const patterns=/sparse-checkout: \|\n([\s\S]*?)      - name:/.exec(workflow)[1].trim().split("\n").map(x=>x.trim());
  check("Separate reviewed20 sparse patterns exact",patterns.length===20&&equal(patterns,sparse.patterns)&&has(workflow,["fetch-depth: 2","sparse-checkout-cone-mode: false"]));
  check("All official checkout source hashes exact",official.files.length===3&&official.files.every(f=>gitBlob(f.content)===f.git_blob)&&sparse.official_source_record===input.official_checkout_sources.git_blob);
  check("Sparse mode implies blob filtering in actual official source",official.files.some(f=>f.path==="git-source-provider.ts"&&f.content.includes("blob:none")&&f.content.includes("sparseCheckout")));
  const covered=p=>patterns.some(pattern=>{if(pattern==="**/AGENTS.md")return p==="AGENTS.md"||p.endsWith("/AGENTS.md");const q=pattern.replace(/^\//,"");return q.endsWith("/")?p.startsWith(q):p===q;});
  const paths=[...t.APPLICATION_MODULES.map(sourcePath),...Object.keys(m.accepted_dependencies).map(sourcePath),...m.ownership_files,...Object.keys(m.authority_helper_blobs),...t.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.path),...Object.keys(input.runtime_pins).map(x=>t.APPLICATION_PACKET+"/"+x),t.APPLICATION_WORKFLOW,"AGENTS.md","lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","lean/lakefile.lean","lean/registry.json","lean/registry_policy.json","tools/verify.py","tools/lean_source.py",".github/workflows/verify.yml",s.reader_authority.path,s.reader_authority.target_path];
  check("All identified runtime worktree paths covered",paths.every(covered),{unique_paths:new Set(paths).size});
  check("All repository instruction files retained by sparse patterns",patterns.includes("/AGENTS.md")&&patterns.includes("**/AGENTS.md"));
  check("Sparse change is one complete separate inverse hunk",inverse.files.find(x=>x.name==="workflow.yml").stages.some(x=>equal(x,inverse.sparse_workflow_stage)));
  for(const [k,v] of Object.entries(input.frontend_author).filter(([k,v])=>["verifier","input_text","checks_text"].includes(k))){
    const p=k==="verifier"?"verifier_git_blob":k==="input_text"?"input_git_blob":"checks_git_blob";
    check("Frontend author literal pin: "+k,gitBlob(v)===input.frontend_author[p]);
  }
  const frontend=new Function("input",input.frontend_author.verifier+"\nreturn verifier(input);")(JSON.parse(input.frontend_author.input_text));
  check("Exact reproducible CG40 frontend verdict",JSON.stringify(frontend,null,2)+"\n"===input.frontend_author.checks_text&&frontend.check_count===40);
  const cfx=JSON.parse(input.interface_contract.text);
  check("Final sources match the separately peer-reviewed interface",Object.entries(cfx.current_runtime_files).every(([n,v])=>input.runtime_pins[n]===v.git_blob));
  check("No source or runtime authority action occurred",Object.values(input.actions).every(x=>x===0)&&m.base_commit===null&&Object.values(s.execution).every(x=>x===0));
  return {schema:"p196-eighteen-source-original223-host-author-checks-v1",status:"PASS_SOURCE_INVERSE_AND_INTERFACE_ONLY",check_count:checks.length,checks,
    scope:{targets:18,builds:15,reused_compiled_modules:3,first_replays:18,full_endpoints:29,explicit_arguments:321,old_modules:45,old_products:315,reused_products:21,preserved_before:336,final_products:441,owners:24},
    selected_runtime_pins:input.runtime_pins,full_inverse:{git_blob:input.inverse_git_blob,files:12,stages:182,positions:257,core_component_stages:18,admission_component_stages:71,admission_component_positions:111},
    frontend_reproduction:{status:frontend.status,check_count:frontend.check_count,index:input.frontend_author.index},
    base_commit:null,actions:input.actions,limitations:input.limitations};
}
