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


function verifySixHostIndependent(input){
 const checks=[],details={};
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const ordered=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const has=(s,a)=>a.every(t=>s.includes(t));
 const files=input.files,core=files.core.text,pre=files.preflight.text,run=files.imported_runner.text,
       ck=files.checker.text,co=files.collector.text,wf=files.workflow.text;
 const constants={};
 for(const m of files.constants.text.matchAll(/^(APPLICATION_[A-Z_]+)\s*=/gm))constants[m[1]]=literalAssignment(files.constants.text,m[1]);
 const c=constants,m=JSON.parse(files.manifest.text),reg=JSON.parse(files.registry.text);
 const fixed={"core":"e36cd329194fd37247323802c77e99751f751b97","manifest":"6a808ad7783a624a63040bae06f4b0cf559ea71d","constants":"87005d099b76527cd6761045a9ef3cfc1ed6790e","registry":"6172a53e290d9ee95c8d3630eb0579f10ce50e41","checker":"68c1b9fe9f4c856145435edbe96fc904560ae177","collector":"ac2cf8efe6e26e857e4d4b05fb73a861c34e104a","preflight":"bc14f3bfe05a24240dfccd70b24b86ef133fdb5b","imported_runner":"178e36ea710bac95944280363c93f7c6403da3e0","workflow":"9456b88c64d005a1eb89f35e9d3c186932a57e95"};
 details.selected_files=Object.fromEntries(Object.entries(files).map(([k,v])=>[k,{git_blob:git(v.text),utf8_bytes:utf8(v.text).length,sha256:sha256Text(v.text)}]));
 check("Nine independently read exact selected files",Object.keys(files).length===9&&Object.entries(fixed).every(([k,p])=>files[k].pin===p&&git(files[k].text)===p));
 const fileMap={"restore_inputs.py":"core","candidate-inputs.json":"manifest","target_constants.py":"constants","registry.json":"registry","check.py":"checker","collect_evidence.py":"collector","preflight.py":"preflight","run_imported_audits.py":"imported_runner","workflow.yml":"workflow"};
 const invRows=[];let stageCount=0,positionCount=0;
 for(const row of input.inverse.files){
  let s=row.before;
  const beforePin=git(s);
  for(const st of row.stages){
   if(git(s)!==st.before_git_blob)throw Error("before identity "+row.name);
   if(st.spans){
    let last=-1;
    for(const x of st.spans){if(x.offset<last||s.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("bad source span");last=x.offset+x.before.length;}
    for(const x of [...st.spans].reverse())s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);
    positionCount+=st.spans.length;
   }else{
    if(!st.old.length)throw Error("empty search");
    let at=0,positions=[];
    while((at=s.indexOf(st.old,at))>=0){positions.push(at);at+=st.old.length;}
    if(!ordered(positions,st.positions)||positions.length!==st.occurrences)throw Error("replacement positions");
    s=s.split(st.old).join(st.new);positionCount+=positions.length;
   }
   if(git(s)!==st.after_git_blob)throw Error("after identity "+row.name);
   stageCount++;
  }
  if(s!==row.after||s!==files[fileMap[row.name]].text)throw Error("whole final mismatch");
  const afterPin=git(s);
  for(const st of [...row.stages].reverse()){
   if(st.spans){
    let shift=0;const adjusted=st.spans.map(x=>{const a={...x,pos:x.offset+shift};shift+=x.after.length-x.before.length;return a;});
    for(const x of adjusted.reverse()){if(s.slice(x.pos,x.pos+x.after.length)!==x.after)throw Error("reverse source span");s=s.slice(0,x.pos)+x.before+s.slice(x.pos+x.after.length);}
   }else{
    for(let j=st.positions.length-1;j>=0;j--){const pos=st.positions[j]+j*(st.new.length-st.old.length);if(s.slice(pos,pos+st.new.length)!==st.new)throw Error("inverse replacement");s=s.slice(0,pos)+st.old+s.slice(pos+st.new.length);}
   }
   if(git(s)!==st.before_git_blob)throw Error("inverse identity");
  }
  if(s!==row.before)throw Error("whole initial mismatch");
  invRows.push({name:row.name,before_git_blob:beforePin,after_git_blob:afterPin,stages:row.stages.length,whole_forward_and_inverse:true});
 }
 details.inverses=invRows;
 check("All nine whole forward and reverse derivations",invRows.length===9&&stageCount===150&&positionCount===185,{stages:stageCount,positions:positionCount});
 check("Original nine-gate derivation starts at reviewed exact baseline",git(input.baseline_core)==="e9326de5700ff96edd549802c4c774ab4629ae6f"&&input.inverse.files.find(x=>x.name==="restore_inputs.py").before===input.baseline_core);
 function functions(source){const starts=[...source.matchAll(/^def (\w+)\(/gm)],out={};for(let i=0;i<starts.length;i++){let end=starts[i+1]?.index??source.indexOf("\nif __name__",starts[i].index);out[starts[i][1]]=source.slice(starts[i].index,end<0?source.length:end);}return out;}
 const oldFns=functions(input.baseline_core),fns=functions(core);
 const changed=Object.keys(oldFns).filter(n=>oldFns[n]!==fns[n]),added=Object.keys(fns).filter(n=>!(n in oldFns));
 details.core_functions={before:Object.keys(oldFns),after:Object.keys(fns),changed,added,unchanged:Object.keys(oldFns).filter(n=>oldFns[n]===fns[n])};
 check("Fourteen inherited validators and readers are byte-exact",Object.keys(oldFns).length===17&&Object.keys(fns).length===20&&ordered(changed,["require_application_target_pins","expected_manifest","main"])&&ordered(added,["carrier_metadata","require_carrier211_pins","read_carried_completed_continuation"]));
 const p=literalAssignment(core,"CONTINUATION_PRODUCER"),carrier=literalAssignment(core,"CARRIER211"),oldP=literalAssignment(input.baseline_core,"CONTINUATION_PRODUCER");
 check("Unchanged completed208 original authority literal",equal(p,oldP)&&p.run_id===51898600920&&p.artifact.id===17892881541&&core.match(/CONTINUATION_PRODUCER = json.loads\(r'''[\s\S]*?'''\)/)[0]===input.baseline_core.match(/CONTINUATION_PRODUCER = json.loads\(r'''[\s\S]*?'''\)/)[0]);
 check("Carrier211 is explicit transport-only authority",carrier.status==="BOUND_ORIGINAL211_FAILED_TRANSPORT_CARRIER_ONLY"&&carrier.native_outcomes_required===false&&carrier.run_id===51901881711&&carrier.job_id===160467011697&&carrier.run_attempt===1&&carrier.artifact.id===17894378096&&carrier.artifact.bytes===1583817843&&carrier.source_commit==="65eaba2e39b3b30f590d1f5d0dcf8eadc802b5ae");
 const records=input.original211_saved_metadata;
 const rawPins=records.find(r=>r.value.status==="ORIGINAL_RECEIPT_IDENTITIES"),inventory=records.find(r=>r.value.copied_files!==undefined);
 check("Actual saved original211 collection and raw-pin metadata match",records.length===2&&rawPins.line===479&&inventory.line===478&&equal(carrier.raw_receipt_pins,rawPins.value.pins)&&inventory.value.copied_files===19474&&ordered(carrier.expected_missing,inventory.value.missing)&&ordered(inventory.value.custody_errors,[])&&carrier.expected_missing.length===42&&rawPins.value.source_commit===carrier.source_commit&&String(rawPins.value.run_id)===String(carrier.run_id));
 check("Complete binding identity and no omitted nested208 member",equal(carrier.binding_pin,carrier.raw_receipt_pins["artifact-bindings.json"])&&carrier.binding_pin.computed_git_blob==="5d87239a9219f7bf0935b2024d6d129c2236aed2"&&carrier.binding_pin.bytes===7756877&&!carrier.expected_missing.some(n=>n.startsWith("original/continuation202/")));
 check("All excluded nine outer modules are disjoint from admitted and new roots",carrier.excluded_native_modules.length===9&&carrier.excluded_native_modules.every(n=>!m.targets.some(t=>t.module===n)&&!(n in m.accepted_dependencies)));
 const reader=fns.read_carried_completed_continuation;
 check("Complete inventory, safe-member and streamed-byte carrier validation",has(reader,['check_pin(raw, p["binding_pin"]','binding["missing"] == p["expected_missing"]','binding["custody_errors"] == p["expected_custody_errors"]','len(files) == p["expected_bound_payloads"]','disk == set(files) | {"artifact-bindings.json"}','not path.is_symlink()','name == Path(name).as_posix()','not Path(name).is_absolute()','".." not in Path(name).parts','set(pin) == {"bytes", "sha256"}','_c.stream_record(safe_path(carrier, name)) == pin']));
 check("Only unchanged nested208 reader receives original authority",has(reader,['inner = safe_path(carrier, p["original208_view"].rstrip("/"))','inner, inner_binding = read_completed_continuation(inner, checkout)','return carrier, binding, inner, inner_binding'])&&!/exec_module|subprocess|install_exact|replay_key/.test(reader));
 check("Original code is imported read-only with no historical main",has(core,['PARENT_HELPER_BLOB = "a98c4482e1e198ae16debbeccdb4aefd1d226fc7"','require(module.__name__ != "__main__"','_t = _c.import_authority(_CHECKOUT)'])&&!/(?:_t|_c)\.APPLICATION_\w+\s*=/.test(core));
 const legacy=literalAssignment(input.authorities.legacy_authority,"APPLICATION_ACCEPTED_MODULES"),extra=literalAssignment(input.authorities.extra_admission,"ADDITIONAL_MODULES"),pm=input.authorities.parent_manifest,om=input.authorities.old_manifest;
 const modules=[...legacy,...extra,...pm.source_modules],keys={...om.accepted_dependencies,...p.original_first_replay_keys};
 const imported=Object.fromEntries(c.APPLICATION_IMPORTED_MODULES.map(n=>[n,keys[n]]));
 const retained=modules.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n));
 const auth=Object.fromEntries(modules.map(n=>[n,{donor:"continuation202",path:p.original202_view+(legacy.includes(n)||extra.includes(n)?pm.original.view_prefixes[om.acceptance_authorities[n].donor]+om.acceptance_authorities[n].path:pm.original.original_report)}]));
 const ownerList=[...om.ownership_files,"lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json"];
 const ownerPins={...om.ownership_file_blobs,[ownerList.at(-1)]:"70433433d7f306f38dd5ef7f7725d09cbdb7dee2"};
 const helpers={...om.authority_helper_blobs,[p.packet+"/restore_inputs.py"]:"6ddc03aa51c748ae7499374e3d367738414245b9",[p.packet+"/continue_original202.py"]:"a98c4482e1e198ae16debbeccdb4aefd1d226fc7",[c.APPLICATION_PACKET+"/target_constants.py"]:files.constants.pin};
 const sourcePeers=literalAssignment(core,"SOURCE_PEER_INDEXES").concat(literalAssignment(core,"PREVENTIVE_SOURCE_PEER"));
 const expected={
 base_commit:null,targets:input.math.map(x=>({module:x.module,source_path:"lean/"+x.module.replaceAll(".","/")+".lean",source_git_blob:x.pin,source_checkpoint_path:c.APPLICATION_PACKET+"/"+x.module.split(".").at(-1)+".lean.txt",imports:c.APPLICATION_IMPORTS[x.module],endpoints:c.APPLICATION_ENDPOINTS[x.module]})),
 registry_path:"lean/registry.d/"+c.APPLICATION_PROJECT+".json",registry_key:c.APPLICATION_PROJECT,workflow_path:c.APPLICATION_WORKFLOW,endpoints:c.APPLICATION_AUDITS,
 imported_audit_inputs:c.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:c.APPLICATION_PUBLIC_TYPES,audit_result_types:c.APPLICATION_RESULT_TYPES,source_audit_declarations:c.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:c.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:c.APPLICATION_FRESH_DEPENDENCIES,
 expected_fresh_modules:6,expected_fresh_replays:6,expected_audited_endpoints:9,expected_imported_project_modules:3,expected_restored_project_modules:45,expected_original_product_count:315,expected_installed_file_count:316,
 accepted_dependencies:keys,imported_dependencies:imported,dependency_donors:Object.fromEntries(modules.map(n=>[n,"continuation202"])),retained_not_imported_modules:retained,acceptance_authorities:auth,
 ownership_files:ownerList,ownership_file_blobs:ownerPins,ownership_file_donors:Object.fromEntries(ownerList.map(n=>[n,"continuation202"])),support_file_blobs:om.support_file_blobs,authority_helper_blobs:helpers,
 donors:[p],acquisition_carrier:carrier,source_peer_indexes:sourcePeers,live_ledger_donor:"continuation202",known_absent_accepted_ledger_keys:om.known_absent_accepted_ledger_keys,additional_ledger_membership:"OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
 provenance_only_modules:[...new Set([...om.provenance_only_modules.filter(n=>!c.APPLICATION_IMPORTED_MODULES.includes(n)),...retained])],
 resource_limits:{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1},
 restorer_source_git_blob:files.core.pin};
 details.expected_manifest_fields=Object.keys(expected).map(k=>({field:k,exact:equal(expected[k],m[k]),ordered_arrays_preserved:true}));
 check("All39 manifest fields independently reconstructed",Object.keys(m).length===39&&equal(m,expected),details.expected_manifest_fields);
 check("Exact34+4+7 original list and all45 key authorities",legacy.length===34&&extra.length===4&&pm.source_modules.length===7&&modules.length===45&&Object.keys(keys).length===45&&Object.keys(auth).length===45&&ordered(retained,m.retained_not_imported_modules)&&retained.length===42);
 check("Unchanged24-owner order and12 authenticated helpers",ownerList.length===24&&Object.keys(helpers).length===12&&ordered(ownerList,m.ownership_files)&&equal(ownerPins,m.ownership_file_blobs)&&equal(helpers,m.authority_helper_blobs));
 check("Only deferred field is actual future clean base",m.base_commit===null&&!JSON.stringify({...m,base_commit:0}).includes(":null"));
 const oldModuleMap=Object.fromEntries(input.old_import_sources.map(x=>[x.module,x]));
 const directOld=new Set(),freshEdges=[],moduleOrder=input.math.map(x=>x.module);
 for(const row of input.math){for(const dep of row.source.matchAll(/^import\s+(\S+)\s*$/gm)){if(moduleOrder.includes(dep[1]))freshEdges.push([row.module,dep[1]]);else directOld.add(dep[1]);}}
 const oldClosure=new Set();function visitOld(n){if(oldClosure.has(n))return;const r=oldModuleMap[n];if(!r)throw Error("unbound old import "+n);if(git(r.source)!==r.pin)throw Error("old source identity");oldClosure.add(n);for(const x of r.source.matchAll(/^import\s+(P196\.\S+)\s*$/gm))visitOld(x[1]);}
 for(const n of directOld)visitOld(n);
 details.import_graph={fresh_edges:freshEdges,actual_old:[...oldClosure].sort(),restored_unimported:retained};
 check("Actual old closure independently resolves exactly3",equal([...oldClosure].sort(),[...c.APPLICATION_IMPORTED_MODULES].sort())&&oldClosure.size===3&&freshEdges.length===5&&freshEdges.every(([n,d])=>moduleOrder.indexOf(d)<moduleOrder.indexOf(n)));
 function header(source,name){const re=new RegExp("^theorem "+name+"\\b","m"),hit=re.exec(source);if(!hit)throw Error("missing theorem");const end=source.indexOf(" := by",hit.index);if(end<0)throw Error("missing source proof boundary");return source.slice(hit.index,end);}
 function arity(h){let i=h.indexOf("\n")+1,n=0,parameters=[];while(i<h.length){while(/\s/.test(h[i]||""))i++;if(h[i]!=="(")break;let depth=1,j=i+1;for(;j<h.length&&depth;j++){if(h[j]==="(")depth++;if(h[j]===")")depth--;}if(depth)throw Error("unclosed binder");const b=h.slice(i+1,j-1),colon=b.indexOf(":");if(colon<0)throw Error("binder type");const names=b.slice(0,colon).trim().split(/\s+/);parameters.push(...names);n+=names.length;i=j;}return {count:n,parameters};}
 const endpointRows=[];
 for(const row of input.math){
  if(git(row.source)!==row.pin||git(row.audit)!==row.auditPin)throw Error("math source readback");
  if(!ordered([...row.source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),c.APPLICATION_IMPORTS[row.module]))throw Error("math imports");
  for(const e of row.endpoints){const h=header(row.source,e.name),full=row.module+"."+e.name,ah=h.replace(/^theorem\s+\w+/,"example"),a=arity(h);endpointRows.push({name:full,arity:a.count,arguments:a.parameters,header:h,result:e.result,source_pin:row.pin,audit_pin:row.auditPin,source_boundary_count:row.source.split(h+" := by").length-1,audit_boundary_count:row.audit.split(ah+" := by").length-1});if(h!==c.APPLICATION_PUBLIC_TYPES[full]||a.count!==c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[full]||!h.trimEnd().endsWith(c.APPLICATION_RESULT_TYPES[full].trimEnd()))throw Error("full type mismatch");}
 }
 details.endpoints=endpointRows;
 check("Six complete source and imported-audit identities",input.math.length===6&&input.math.every((x,i)=>c.APPLICATION_BLOBS[x.module]===x.pin&&c.APPLICATION_IMPORTED_AUDIT_INPUTS[i].git_blob===x.auditPin));
 check("Nine literal full boundaries and exact106 arguments",endpointRows.every(x=>x.source_boundary_count===1&&x.audit_boundary_count===1)&&ordered(endpointRows.map(x=>x.arity),[13,10,10,12,9,9,23,10,10])&&endpointRows.reduce((s,x)=>s+x.arity,0)===106);
 check("Complete result types and all source audits agree",ordered(endpointRows.map(x=>x.name),c.APPLICATION_AUDITS)&&input.math.every(x=>ordered([...x.source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(a=>a[1].startsWith(x.module+".")?a[1]:x.module+"."+a[1]),c.APPLICATION_SOURCE_AUDITS[x.module]))&&ordered(input.math.map(x=>c.APPLICATION_ENDPOINTS[x.module].length),[1,2,1,2,1,2]));
 check("Only reviewed preventive source adjustment is selected",c.APPLICATION_BLOBS[moduleOrder[0]]==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb"&&sourcePeers.includes("87201e6e445a352f67eb449c95a24e2e1a4cf5fa")&&!carrier.excluded_native_modules.includes(moduleOrder[0]));
 check("Fresh registry owns only exact6 roots and9 endpoints",ordered(Object.keys(reg),[c.APPLICATION_PROJECT])&&ordered(reg[c.APPLICATION_PROJECT].roots,moduleOrder)&&ordered(reg[c.APPLICATION_PROJECT].modules,moduleOrder)&&ordered(reg[c.APPLICATION_PROJECT].endpoints,c.APPLICATION_AUDITS)&&equal(reg[c.APPLICATION_PROJECT].endpoint_modules,Object.fromEntries(input.math.flatMap(x=>c.APPLICATION_ENDPOINTS[x.module].map(e=>[e,x.module])))));
 const main=fns.main;
 check("Main accepts only exact carrier path and validates all inputs before install",has(main,['carrier == tmp / (APPLICATION_RUNTIME + "-carrier211-donor")','manifest == expected_manifest(git_blob(runner_raw), base)','parent = validate_completed_continuation(root, directory, binding)','selected = validate_selected_inputs(parent, parser)','state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"'])&&main.indexOf('state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"')<main.indexOf("install_exact(root, name, data)"));
 check("Only authentic315 old products plus7514 ledger are restored",has(main,['install = {name: selected[m][name] for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}','len(install) == 315','install[LEDGER] = original_ledger_raw','len(install) == 316','regular_bytes(root, LEDGER) == original_ledger_raw'])&&equal(carrier.raw_receipt_pins["lean/.lake/kernel-replay-ok.json"],p.ledger_pin)&&p.ledger_pin.bytes===7514);
 check("All42 fresh product paths absent before and after intake",has(main,['len(target_products) == 42','not safe_path(root, name).exists(), "Fresh target product already exists: "','not safe_path(root, name).exists(), "Intake created a fresh target product: "']));
 check("Own315 restore stat epoch and protected instruction snapshots",has(main,['authorities["uniform"].agent_snapshots(root, list(protected))','state["installed_dependency_fingerprints"]','len(state["installed_dependency_fingerprints"]) == 315','not safe_path(root, name).exists(), "Intake created an instruction file: "']));
 check("No synthesized ledger union or accepted compilation in intake",has(main,['"compiler_invocations": 0','"lake_build_invocations": 0','"kernel_replay_invocations": 0','"ledger_entries_synthesized": 0','"entries_synthesized": 0','membership = observed_ledger_membership(original_ledger)'])&&!/subprocess|lake env|verify\.py/.test(main));
 check("Strict immediate-parent base and exact fresh path additions",has(pre,['git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base','assert active == expected','base + ":" + name','== "A"','subprocess.run(["git", "diff", "--exit-code", base, "HEAD"']));
 check("Preflight freezes all source controls owners helpers and source boundaries",has(pre,['assert len(manifest) == 39','len(t.APPLICATION_OWNER_PINS) == 24','len(t.APPLICATION_AUTHORITY_HELPERS) == 12','header + " := by"','ast.parse(path.read_text()','assert (root / "lean/lean-toolchain").read_text().strip() == t.TOOLCHAIN']));
 check("Canonical checker requests6 builds and6 first replays only",has(ck,['report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)','report["phases"]["build"]["selected_module_count"] == 6','replay["module_count"] == replay["requested_replay_count"] == 6','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)']));
 check("Exactly9 full source audits with standard allowed axioms",has(ck,['report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 9','audit["requested"] == t.APPLICATION_AUDITS','set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)','set(axioms) <= t.AXIOMS']));
 check("Checker reauthenticates carrier plus all45 original authority reports",has(ck,['read_carried_completed_continuation(carrier, root)','t.validate_completed_continuation(root, directory, binding)','accepted_report["status"] == "passed"','accepted_report["source_modules_sha256"][module] == t.sha(source)','accepted_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key','data == selected_originals[module][name]']));
 check("All315 original bytes and current restore stat fingerprints unchanged",has(ck,['len(products) == 315','set(intake["installed_dependency_fingerprints"]) == products','t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name]','t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name]']));
 check("Ledger requires authentic old bytes and exactly6 fresh keys",has(ck,['assert len(original_raw) == 7514','assert t.FOUNDATION not in original_ledger','module not in original_ledger','replay["accepted_module_keys"][module] == key == ledger[module]','assert ledger == {**original_ledger, **new_keys}','t.observed_ledger_membership(ledger) == membership']));
 check("Original module token guard cannot confuse longer fresh module names",has(ck,['r"(?<![A-Za-z0-9_.])" + re.escape(module)','r"(?![A-Za-z0-9_.])"','("Built ", "Rebuilt ", "Building ", "Compiling ")','assert not unexpected, unexpected']));
 check("Imported runner checks6 complete files9 full examples106 args",has(run,['len(inputs) == 6','== [13,10,10,12,9,9,23,10,10]','== 106','source.count(header + " := by") == 1','command = ["lake", "env", "lean", str(local)]'])&&!/command = \[[^\n]*["']-(?:o|i|c)["']/.test(run));
 check("Imported command has no product output and records only its own epoch",has(run,['"accepted_input_compilations":0, "kernel_replay_invocations":0','"all357_product_fingerprints_before":before','receipt["all357_product_fingerprints_after"] = after','assert after == before','assert t.regular_bytes(root,t.LEDGER) == ledger_before']));
 check("Imported runner validates deadlines and exact12 workfiles",has(run,['limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60','timeout=min(limits["audit_file_wall_seconds"], remaining)','{path.name for path in work.iterdir()} == expected_files','all(path.is_file() and not path.is_symlink()','time.monotonic() <= audit_deadline']));
 check("Checker authenticates full imported file source command log and357 current stats",has(ck,['len(full_audits["results"]) == 6','assert len(all_products) == 357','fingerprints == full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]','outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]','outcome["log"] == t.record(t.regular_bytes(audit_work, log_name))','outcome["returncode"] == 0']));
 check("Full acceptance remains file authority; stdout is bounded exact-pin index",has(ck,['.write_text(json.dumps(result, indent=2) + "\\n")','"evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE"','"computed_git_blob": t.git_blob(raw_receipt)','len(compact_stdout.encode("utf-8")) < 200000','"outer211_new_proof_results_admitted": 0']));
 check("Complete physical211 preserved once and nested logical208 path kept exact",has(co,['prefix = "original/carrier211/"','for name in sorted(set(original_files) | {"artifact-bindings.json"}):','copy(t.safe_path(carrier, name), prefix + name, link_original=True)','"continuation202": prefix + t.CARRIER211["original208_view"]'])&&(co.match(/copy\(t\.safe_path\(carrier, name\), prefix \+ name, link_original=True\)/g)||[]).length===1);
 check("Collector distinguishes immutable donor links from live product copies",has(co,['def copy(source, name, link_original=False)','os.link(source, destination)','shutil.copyfile(source, destination)','if copied.get(prefix + name) != identity:','for name, identity in consumed.get("continuation202", {}).items():','if custody_errors:\n    raise RuntimeError']));
 check("Raw208 selected3 receipts are exact bounded existing bytes",has(co,['raw = t.regular_bytes(directory, name)','t.check_pin(raw, pin, "Selected original208 raw export: " + name)','assert len(raw) <= 512 * 1024','sum(len(raw) for _, raw, _ in export_payloads) <= 1024 * 1024','"json_reserialization": False','"new_original_acquisitions": 0']));
 check("Additional raw211 export preserves834998 diagnostic bytes in17chunks",has(co,['assert len(raw) == 834998','assert len(chunks) == 17','"data": base64.b64encode(chunk).decode("ascii")','"mathematical_acceptance_claim": False'])&&Math.ceil(834998/49152)===17&&[344663,255867,398029].reduce((s,n)=>s+Math.ceil(n/49152),0)===23);
 check("One carrier211 download and no original208 download", (wf.match(/uses: actions\/download-artifact@v4/g)||[]).length===1&&has(wf,["steps.input_pins.outputs.carrier211_id","steps.input_pins.outputs.carrier211_run","repository: taco-jpg/p196-algorithm"])&&!wf.includes("steps.input_pins.outputs.continuation202_id"));
 check("Workflow pins every executed companion before materialization",Object.entries({"preflight.py":"preflight","check.py":"checker","collect_evidence.py":"collector","run_imported_audits.py":"imported_runner"}).every(([n,k])=>wf.includes("'"+n+"':'"+files[k].pin+"'"))&&wf.indexOf("Pin exact six-target companion bodies")<wf.indexOf("Download one exact original211")&&wf.indexOf("Check exact source additions")<wf.indexOf("Download one exact original211"));
 check("Workflow exact future scope executes canonical verifier once", (wf.match(/python3 -B tools\/verify\.py/g)||[]).length===1&&has(wf,["len(m['targets'])==6 and len(m['endpoints'])==9","[13,10,10,12,9,9,23,10,10]","expected_imported_project_modules']==3","expected_restored_project_modules']==45"]));
 check("Original resource bounds are unchanged",equal(m.resource_limits,expected.resource_limits)&&has(wf,["timeout-minutes: 60",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',"ulimit -v 8388608","timeout 300 python3 -B","timeout 1800 python3 -B tools/verify.py","timeout 900 python3 -B"]));
 check("Guarded installer and isolated host remain checked",has(wf,['set -euo pipefail','--retry-all-errors --retry-delay 2 --retry-max-time 90 --connect-timeout 15 --max-time 45','test -x "$HOME/.elan/bin/lake"',"os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'","usage.free>=8*1024**3"]));
 check("Workflow is restricted to owned branch with read-only permissions",has(wf,["branches: [research/serotine90-zero-gap-predecessor-20261224]","contents: read","actions: read","cancel-in-progress: false"])&&!/contents:\s*write|actions:\s*write/.test(wf));
 const globals=new Set([...core.matchAll(/^([A-Za-z_]\w*)\s*=/gm)].map(x=>x[1]));Object.keys(fns).forEach(n=>globals.add(n));Object.keys(c).forEach(n=>globals.add(n));
 ["sha","record","git_blob","source_path","object_stem","build_paths","safe_path","regular_bytes","check_record","parse_json","replay_key","validate_report","write_receipt","install_exact","installed_file_fingerprint","declared_audits","load_pinned_parser","TOOLCHAIN","CONTROLS","CONTROL_PINS","LEDGER","FOUNDATION","AXIOMS"].forEach(n=>globals.add(n));
 const apis=[...new Set([pre,run,ck,co,wf].flatMap(s=>[...s.matchAll(/\bt\.(\w+)/g)].map(x=>x[1])))].sort();
 details.companion_apis=apis;
 check("All72 concrete companion APIs resolve in selected CORE",apis.length===72&&apis.every(n=>globals.has(n)),{missing:apis.filter(n=>!globals.has(n))});
 const reads=[...new Set([...ck.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]))].sort(),writes=new Set([...main.matchAll(/state\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
 const init=main.slice(main.indexOf("state = {"),main.indexOf("write_receipt(receipt, state)"));for(const x of init.matchAll(/"(\w+)":/g))writes.add(x[1]);
 details.intake_fields=reads;
 check("All41 direct intake fields are written",reads.length===41&&reads.every(n=>writes.has(n)));
 const ir=[...new Set([...ck.matchAll(/\bfull_audits\["([^"]+)"\]/g)].map(x=>x[1]))].sort(),iw=new Set([...run.matchAll(/receipt\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
 const rinit=run.slice(run.indexOf("receipt = {"),run.indexOf("receipt_path ="));for(const x of rinit.matchAll(/"(\w+)":/g))iw.add(x[1]);
 details.imported_fields=ir;
 check("All12 direct imported fields are written",ir.length===12&&ir.every(n=>iw.has(n)));
 check("Full final metadata binds selected nine outputs",Object.entries(input.final_contract.selected_files).every(([k,v])=>files[k]&&v.git_blob===files[k].pin&&v.bytes===utf8(files[k].text).length)&&input.final_contract.base_commit===null);
 check("Author234 independently reproduces without runtime execution",input.author_reproduction.status==="PASS_SOURCE_ONLY_BASE_NULL"&&input.author_reproduction.passed===234&&input.author_reproduction.failed.length===0&&equal(input.author_reproduction,input.author_recorded));

 const aPins={parent_helper:"a98c4482e1e198ae16debbeccdb4aefd1d226fc7",old_wrapper:"6ddc03aa51c748ae7499374e3d367738414245b9",legacy_authority:"a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",extra_admission:"41abf702088991b589464ce82e07d11343171f6d",parent_manifest_text:"807cb3c59dab8026d03482f2272ce501a8423c4c"};
 check("Five complete historical authority bodies match authenticated pins",Object.entries(aPins).every(([k,pin])=>git(input.authorities[k])===pin));
 const apiChange=input.refinement_api_inverse.files[0],apiStage=apiChange.stages[0];
 let apiAt=[],pos=0;while((pos=apiChange.before.indexOf(apiStage.old,pos))>=0){apiAt.push(pos);pos+=apiStage.old.length;}
 const apiForward=apiChange.before.split(apiStage.old).join(apiStage.new);
 let apiBack=apiChange.after;
 for(let j=apiAt.length-1;j>=0;j--){const p=apiAt[j]+j*(apiStage.new.length-apiStage.old.length);apiBack=apiBack.slice(0,p)+apiStage.old+apiBack.slice(p+apiStage.new.length);}
 check("Separate one-stage refinement metadata inverse preserves all code and full types",input.refinement_api_inverse.files.length===1&&apiChange.stages.length===1&&apiStage.occurrences===1&&ordered(apiAt,apiStage.positions)&&apiForward===apiChange.after&&apiBack===apiChange.before&&git(apiChange.before)==="5aaf04e0f5ce89437c53441a6e20019f2efd4804"&&git(apiChange.after)==="b5ec23b3815ed896325715903e3192845b9aedea"&&input.refinement_api_inverse.source_changes===0&&input.refinement_api_inverse.public_type_changes===0&&input.refinement_api_inverse.proof_changes===0&&input.refinement_api_inverse.audit_changes===0);
 return {schema:"p196-six-source-host-independent-source-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_BASE_NULL":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,details,
 scope:{fresh:6,first_replays:6,full_endpoints:9,explicit_arguments:106,actual_old_imports:3,restored_modules:45,restored_products:315,installed_files:316,owners:24,fresh_products:42,final_products:357},
 limits:expected.resource_limits,
 qualifications:{native_run:false,python_run:false,artifact_or_binary_acquisition:false,provider_log_reacquisition:false,source_proof_reexecution:false,ref_mutation:false,full_raw208_receipt_intake:false,physical_zip_rehash:false,original_metadata_only_from_saved_log:true,runtime_carrier_byte_validation_pending:true,mathematical_acceptance_claim:false,base_commit:null}};
}
