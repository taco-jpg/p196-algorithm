function utf8Bytes(text) {
  const out=[]; for (const c of text) { const p=c.codePointAt(0);
    if(p<128)out.push(p); else if(p<2048)out.push(192|(p>>>6),128|(p&63));
    else if(p<65536)out.push(224|(p>>>12),128|((p>>>6)&63),128|(p&63));
    else out.push(240|(p>>>18),128|((p>>>12)&63),128|((p>>>6)&63),128|(p&63));
  } return out;
}
function sha256Text(text) {
 const b=utf8Bytes(text),n=b.length,lo=(n*8)>>>0,hi=Math.floor(n/536870912);
 b.push(128);while(b.length%64!==56)b.push(0);
 for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);
 for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  const w=[];for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
  for(let t=16;t<64;t++){const a=w[t-15],z=w[t-2];w[t]=(w[t-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[t-7]+(ro(z,17)^ro(z,19)^(z>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let t=0;t<64;t++){const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
  [a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
 }
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}

function sha1Bytes(input) {
 const n=input.length, size=Math.ceil((n+9)/64)*64;
 const data=new Uint8Array(size);data.set(input);data[n]=128;
 const bits=BigInt(n)*8n;for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(8*i))&255n);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let off=0;off<size;off+=64){
  for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let a=h0,b=h1,c=h2,d=h3,e=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
   const temp=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=temp;
  }
  h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
 }
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobText(text,utf8Bytes) {
 const body=utf8Bytes(text),head=utf8Bytes("blob "+body.length+"\0");
 const both=new Uint8Array(head.length+body.length);both.set(head);both.set(body,head.length);
 return sha1Bytes(both);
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

function verifySevenCompanions(F,Pins) {
 const chk=[],detail={};
 const add=(name,ok,evidence)=>{chk.push({name,status:ok?"PASS":"FAIL",evidence});if(!ok)throw Error(name);};
 const has=(s,a)=>a.every(x=>s.includes(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=s=>({bytes:utf8Bytes(s).length,sha256:sha256Text(s),git_blob:gitBlobText(s,utf8Bytes)});
 const C=JSON.parse(F.contract),M=JSON.parse(F.manifest),R=JSON.parse(F.registry),J=JSON.parse(F.core_index),D=JSON.parse(F.inverse);
 const PF=F.preflight,CK=F.checker,CO=F.collector,IR=F.imported,WF=F.workflow,WR=F.wrapper;
 detail.identities=Object.fromEntries(Object.entries(F).map(([k,v])=>[k,id(v)]));
 add("01_all_selected_text_identities",Object.keys(Pins).length===13&&Object.entries(Pins).every(([k,v])=>detail.identities[k].git_blob===v),detail.identities);
 const kinds={preflight:"preflight",checker:"checker",collector:"collector",importedRunner:"imported",workflow:"workflow"};
 detail.inverses=[];
 for(const f of D.files){let s=f.before;const steps=[];if(id(s).git_blob!==f.before_git_blob)throw Error("baseline");for(const q of f.stages){if(id(s).git_blob!==q.before_git_blob||s.slice(q.position,q.position+q.before.length)!==q.before)throw Error("forward");s=s.slice(0,q.position)+q.after+s.slice(q.position+q.before.length);if(id(s).git_blob!==q.after_git_blob)throw Error("intermediate");steps.push({name:q.name,position:q.position,before:q.before_git_blob,after:q.after_git_blob});}if(s!==f.after||s!==F[kinds[f.label]]||id(s).git_blob!==f.after_git_blob)throw Error("final");for(const q of [...f.stages].reverse()){if(s.slice(q.position,q.position+q.after.length)!==q.after)throw Error("inverse span");s=s.slice(0,q.position)+q.before+s.slice(q.position+q.after.length);}if(s!==f.before)throw Error("inverse whole");detail.inverses.push({label:f.label,before:f.before_git_blob,after:f.after_git_blob,count:steps.length,steps,forward:true,inverse:true});}
 add("02_all_five_complete_inverses_and104_intermediates",detail.inverses.length===5&&detail.inverses.reduce((n,x)=>n+x.count,0)===104,detail.inverses.map(x=>({label:x.label,count:x.count,before:x.before,after:x.after})));
 const V={};for(const name of Object.keys(C.target_values))V[name]=literalAssignment(F.constants,name);
 add("03_nineteen_concrete_target_declarations",Object.keys(V).length===19&&eq(V,C.target_values),Object.keys(V));
 const A=C.original_authority,O=C.ordered_runtime_authority;
 const expected={
  base_commit:null,targets:V.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:V.APPLICATION_BLOBS[m],source_checkpoint_path:V.APPLICATION_PACKET+"/"+m.split(".").pop()+".lean.txt",imports:V.APPLICATION_IMPORTS[m],endpoints:V.APPLICATION_ENDPOINTS[m]})),registry_path:"lean/registry.d/"+V.APPLICATION_PROJECT+".json",registry_key:V.APPLICATION_PROJECT,workflow_path:V.APPLICATION_WORKFLOW,endpoints:V.APPLICATION_AUDITS,imported_audit_inputs:V.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:V.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:V.APPLICATION_PUBLIC_TYPES,audit_result_types:V.APPLICATION_RESULT_TYPES,source_audit_declarations:V.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:V.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:V.APPLICATION_FRESH_DEPENDENCIES,expected_fresh_modules:7,expected_fresh_replays:7,expected_audited_endpoints:20,expected_imported_project_modules:1,expected_restored_project_modules:38,expected_original_product_count:266,expected_installed_file_count:267,accepted_dependencies:A.accepted_dependencies,imported_dependencies:V.APPLICATION_IMPORTED_KEYS,dependency_donors:A.dependency_donors,retained_not_imported_modules:O.retained_not_imported_modules,acceptance_authorities:A.acceptance_authorities,ownership_files:O.ownership_files,ownership_file_blobs:A.ownership_file_blobs,ownership_file_donors:A.ownership_file_donors,support_file_blobs:A.support_file_blobs,authority_helper_blobs:A.authority_helper_blobs,donors:A.donors,live_ledger_donor:A.live_ledger_donor,known_absent_accepted_ledger_keys:A.known_absent_accepted_ledger_keys,additional_ledger_membership:A.additional_ledger_membership,provenance_only_modules:O.provenance_only_modules,resource_limits:C.resource_limits,restorer_source_git_blob:Pins.wrapper};
 detail.manifest_comparison=Object.keys(expected).map(k=>({field:k,exact:eq(expected[k],M[k])}));
 add("04_all37_manifest_interface_fields_exact",Object.keys(M).length===37&&detail.manifest_comparison.every(x=>x.exact),detail.manifest_comparison);
 const B=JSON.parse(F.baseline_manifest),authorityFields=["accepted_dependencies","dependency_donors","acceptance_authorities","ownership_files","ownership_file_blobs","ownership_file_donors","support_file_blobs","donors","live_ledger_donor","known_absent_accepted_ledger_keys","additional_ledger_membership","retained_not_imported_modules","provenance_only_modules"];
 add("05_thirteen_prior_authority_fields_and_list_orders_unchanged",authorityFields.every(k=>eq(M[k],B[k])),authorityFields);
 const modules=V.APPLICATION_MODULES,counts=Object.values(V.APPLICATION_EXPLICIT_ARGUMENT_COUNTS);
 add("06_exact_seven_twenty188_target_scope",modules.length===7&&V.APPLICATION_AUDITS.length===20&&counts.reduce((a,b)=>a+b,0)===188&&eq(counts,[8,8,9,10,10,10,10,7,9,9,11,11,11,11,9,9,8,8,10,10])&&eq(modules.map(m=>V.APPLICATION_ENDPOINTS[m].length),[3,2,2,1,2,4,6]),{modules,counts});
 const edges=modules.flatMap(m=>V.APPLICATION_IMPORTS[m].filter(d=>modules.includes(d)).map(d=>({from:m,to:d}))),old=[...new Set(modules.flatMap(m=>V.APPLICATION_IMPORTS[m].filter(d=>!modules.includes(d)&&!["Std","Lean"].includes(d))))];
 add("07_fresh_DAG_and_exact_old_import",edges.length===7&&edges.every(e=>modules.indexOf(e.to)<modules.indexOf(e.from))&&eq(old,["P196.Foundations.LychrelDigitSums"])&&eq(old,V.APPLICATION_IMPORTED_MODULES),{edges,old});
 const entry=R[V.APPLICATION_PROJECT];
 add("08_registry_roots_endpoints_and_owners",eq(Object.keys(R),[V.APPLICATION_PROJECT])&&eq(entry.roots,modules)&&eq(entry.modules,modules)&&eq(entry.endpoints,V.APPLICATION_AUDITS)&&eq(entry.endpoint_modules,Object.fromEntries(modules.flatMap(m=>V.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))),{project:V.APPLICATION_PROJECT,roots:modules.length,endpoints:entry.endpoints.length});
 const refs=[...new Set([PF,CK,CO,IR,WF].flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(m=>m[1])))].sort();
 const available=new Set([...WR.matchAll(/^([A-Za-z_]\w*)\s*=/gm)].map(x=>x[1]).concat([...WR.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>x[1]),Object.keys(V),[...WR.matchAll(/for _name in \(([\s\S]*?)\):/g)].flatMap(x=>[...x[1].matchAll(/"([A-Za-z_]\w*)"/g)].map(y=>y[1]))));
 detail.apis=refs;add("09_all67_concrete_CORE_APIs_resolve",refs.length===67&&refs.every(n=>available.has(n)),refs);
 const intakeReads=[...new Set([...CK.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]))].sort(),written=new Set([...WR.matchAll(/\bstate\["([^"]+)"\]\s*=/g)].map(x=>x[1]));
 const state=WR.slice(WR.indexOf("    state = {"),WR.indexOf("    write_receipt(receipt, state)",WR.indexOf("    state = {")));for(const m of state.matchAll(/"([^"]+)"\s*:/g))written.add(m[1]);
 detail.intake_fields=intakeReads;add("10_all38_intake_fields_resolve",intakeReads.length===38&&intakeReads.every(k=>written.has(k)),intakeReads);
 const importedFields=[...new Set([...CK.matchAll(/\bfull_audits\["([^"]+)"\]/g)].map(x=>x[1]))].sort(),outcomeFields=[...new Set([...CK.matchAll(/\boutcome\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
 add("11_all12_imported_receipt_fields_and8_result_fields",importedFields.length===12&&outcomeFields.length===8&&importedFields.every(k=>IR.includes('"'+k+'"'))&&outcomeFields.every(k=>IR.includes('"'+k+'"')),{receipt:importedFields,outcomes:outcomeFields});
 add("12_workflow_exact_four_companion_pins",["preflight","checker","collector","imported"].every(k=>WF.includes(Pins[k]))&&WF.includes("ast.parse(raw.decode('utf-8'),filename=name)"),["preflight.py","check.py","collect_evidence.py","run_imported_audits.py"]);
 add("13_current_packet_schema_and_filenames",has(PF,['"check.py"','"run_imported_audits.py"'])&&CK.includes('"'+C.receipt_contract.intake_schema+'"')&&WR.includes('"schema": "'+C.receipt_contract.intake_schema+'"')&&IR.includes('"'+C.receipt_contract.imported_receipt_schema+'"')&&CK.includes('"'+C.receipt_contract.imported_receipt_schema+'"')&&[PF,CK,CO,IR,WF].every(s=>!s.includes("outer-five-third-growth-controls")),{intake:C.receipt_contract.intake_schema,imported:C.receipt_contract.imported_receipt_schema});
 add("14_baseNULL_and_immediate_parent_guard",M.base_commit===null&&has(PF,['git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base','manifest == t.expected_manifest','isinstance(base, str)'])&&WF.includes("m==t.expected_manifest"),"No candidate base or activation was supplied.");
 add("15_only_seven_new_canonical_sources_and_registry",has(PF,['active == expected','base + ":" + name','== "A"','git", "diff", "--exit-code"','"tools/verify.py", "tools/lean_source.py"']),"Immediate-parent changed roots and protected canonical controls retained.");
 const rows=V.APPLICATION_IMPORTED_AUDIT_INPUTS;
 add("16_complete20_source_and_imported_types",Object.keys(V.APPLICATION_PUBLIC_TYPES).length===20&&Object.keys(V.APPLICATION_RESULT_TYPES).length===20&&eq(rows.map(r=>r.module),modules)&&eq(rows.flatMap(r=>r.endpoints),V.APPLICATION_AUDITS)&&eq(rows.flatMap(r=>r.explicit_arguments),counts)&&[PF,CK,IR].every(s=>s.includes('header + " := by"')),rows.map(r=>({module:r.module,endpoints:r.endpoints.length,args:r.explicit_arguments,git_blob:r.git_blob})));
 add("17_full_source_print_and_import_binding",has(PF,['t.require_application_audit_contract(manifest, module, source)','t.APPLICATION_IMPORTS[module]','t.APPLICATION_SOURCE_AUDITS[module]','source == (root / target["source_checkpoint_path"]).read_bytes()'])&&CK.includes('t.declared_audits(module, source) == t.APPLICATION_SOURCE_AUDITS[module]'),"Exact source/import/full-type/axiom endpoints bound.");
 add("18_official7build7FIRST20audit_report",has(CK,['selected_module_count"] == 7','endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 20','replay["module_count"] == replay["requested_replay_count"] == 7','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)']),"No unchanged accepted replay is counted as a fresh FIRST.");
 add("19_current_same_object_keys_and_exact_ledger_growth",has(CK,['key = t.replay_key(t.regular_bytes(root, stem + ".olean")','key == ledger[module]','ledger == {**original_ledger, **new_keys}','len(new_keys) == 7','t.observed_ledger_membership(ledger) == membership']),"New keys are derived from actual produced olean/trace and official replay report.");
 add("20_all266_original_product_bytes_and_stats",has(CK,['len(products) == 266','t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name]','intake["installed_original_files"][name]','len(intake["installed_original_files"]) == 267']),"Restored old objects cannot be replaced by unnoticed rebuilds.");
 add("21_all49_fresh_products_absent_before_build",has(CK,['len(intake["target_products_absent"]) == len(target_products) == 49','set(new_products) == target_products and len(new_products) == 49'])&&WR.includes('for name in target_products:'),"Exactly seven product sets become fresh outputs.");
 add("22_all315_products_and_postcanonical_ledger_stable",has(IR,['assert len(before) == 315','assert after == before','t.regular_bytes(root,t.LEDGER) == ledger_before'])&&has(CK,['assert len(all_products) == 315','full_audits["all315_product_fingerprints_before"] == full_audits["all315_product_fingerprints_after"]','full_audits["ledger_before"] == full_audits["ledger_after"]']),"Imported audits preserve all old/fresh bytes and stat identities.");
 add("23_exact_imported_audit_command_no_object_output",has(IR,['command = ["lake", "env", "lean", str(local)]','local.write_bytes(raw)','t.git_blob(raw) == row["git_blob"]','source.count(header + " := by") == 1'])&&has(CK,['outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]','t.regular_bytes(audit_work, local_name) == raw','outcome["log"] == t.record(t.regular_bytes(audit_work, log_name))']),"No -o output file or accepted proof replay command.");
 add("24_seven_audit_files_fourteen_workfiles_900_60_limits",has(IR,['len(inputs) == 7','limits["imported_audit_wall_seconds"] == 900','limits["audit_file_wall_seconds"] == 60','timeout=min(limits["audit_file_wall_seconds"], remaining)','assert remaining > 0','assert time.monotonic() <= audit_deadline'])&&has(CK,['name for ordinal in range(7)','assert {path.name for path in audit_work.iterdir()} == expected_audit_files']),"One full example file per target, no unexpected work product.");
 add("25_imported_errors_fail_closed",has(IR,['assert completed.returncode == 0','receipt["status"]="FAILED_CLOSED"','except BaseException as error:','raise'])&&CK.includes('outcome["returncode"] == 0'),"Failure never becomes an accepted imported audit.");
 add("26_exact_two_downloads_four_original_views",WF.split("uses: actions/download-artifact@v4").length-1===2&&has(WF,['steps.input_pins.outputs.centralone_id','steps.input_pins.outputs.actual1359_id'])&&has(CK,['centralone_directory / "original" / "uniform"','centralone_directory / "original" / "history"','assert len({path.resolve(strict=True) for path in donors.values()}) == 4']),"Original uniform/history remain nested views, not fresh downloads.");
 add("27_complete_original_archive_inventory_counts",has(CK,['len(bindings["centralone"]["files"]) == 15809','len(bundles["centralone"]["payload"]) == 15810','len(bindings["actual1359"]["files"]) == 1976','len(bundles["actual1359"]["payload"]) == 1977'])&&has(CO,['"original/centralone/", 15809','"original/actual1359/", 1976']),"The same two complete inventories are validated and retained.");
 add("28_original38_23owners_and_four_extra_keys",Object.keys(A.accepted_dependencies).length===38&&Object.keys(A.ownership_file_blobs).length===23&&has(CK,['len(extra_modules) == 4 and len(old_modules) == 34','len(extra["selected_products"]) == 28','len(extra_owners) == 2','selected_module_keys']),"Genuine separate admission preserves four additional accepted sources/products.");
 add("29_genuine6535_no6517_union_Foundation_absent",has(CK,['len(original_raw) == 6535','len(archived_extra_raw) == 6517','extra["receipt"]["archived_ledger"]["installed"] is False','extra["receipt"]["archived_ledger"]["merged"] is False','extra["receipt"]["live_ledger_baseline"]["entries_synthesized"] == 0','t.FOUNDATION not in original_ledger']),"Historical absent keys remain supported by original receipts without insertion.");
 add("30_exact_old_module_log_boundaries",has(CK,['r"(?<![A-Za-z0-9_.])" + re.escape(module)','r"(?![A-Za-z0-9_.])"','("Built ", "Rebuilt ", "Building ", "Compiling ")','assert not unexpected, unexpected']),"Whole-module-token test avoids shorter-name false matches.");
 function block(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<0)throw Error("block");return s.slice(i,j);}
 const oldFiles=Object.fromEntries(D.files.map(f=>[f.label,f.before]));
 detail.unchanged_blocks=[["checker","centralone_directory = tmp /","target_products = {"],["checker","products = {name for module in t.APPLICATION_ACCEPTED_MODULES","new_keys = {}"],["collector","def copy(","paths = ["],["collector","physical_originals = {","audit_directory = tmp /"]].map(([k,a,b])=>({file:k,characters:block(F[k],a,b).length,exact:block(F[k],a,b)===block(oldFiles[k],a,b)}));
 add("31_full_original_custody_and_copy_blocks_unchanged",detail.unchanged_blocks.every(x=>x.exact),detail.unchanged_blocks);
 add("32_collector_retains_all_bound_and_consumed_bytes",has(CO,['set(original_files) | {"artifact-bindings.json"}','copied.get(prefix + name) != identity','actual != identity','if custody_errors:','raise RuntimeError("Consumed original authority']),"Both complete archives, all consumed originals and nested view paths are retained.");
 add("33_compact_stdout_keeps_full_acceptance_authority",has(CK,['write_text(json.dumps(result, indent=2) + "\\n")','"complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES)','"original_producer_histories": intake["original_producer_histories"]','"fresh_build_products": new_products','"COMPACT_ACCEPTANCE_ACTUAL_INCOMING_PREFIX_EXCLUSIONS_V1"','len(compact_stdout.encode("utf-8")) < 200000','"computed_git_blob": t.git_blob(raw_receipt)']),"Full original types/history/products stay in acceptance.json; stdout is an explicit bounded index.");
 add("34_collector_diagnostics_keep_report_identity",has(CO,['"status": "ORIGINAL_BUILD_DIAGNOSTIC_TAIL"','"report_identity": pins[diagnostic_name]','"build_phase": diagnostic_build','"status": "ORIGINAL_RECEIPT_IDENTITIES"']),"Only the already retained report diagnostic tail is exposed; no synthesized native result.");
 add("35_full_resource_and_serial_envelope",eq(C.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1})&&has(WF,['timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"','ulimit -v 8388608','timeout 300 python3','timeout 1800 python3','timeout 900 python3']),C.resource_limits);
 add("36_preflight_and_host_bounds_before_materialization",WF.indexOf('preflight.py\n')<WF.indexOf('uses: actions/download-artifact@v4')&&WF.indexOf('ISOLATED_GITHUB_HOSTED_STORAGE_CONFIRMED')<WF.indexOf('uses: actions/download-artifact@v4')&&WF.includes("shutil.disk_usage(tmp)"),"Exact hashes, base, protected controls and isolated storage precede donor materialization.");
 add("37_nine_helpers_and_full_original_control_hashes",Object.keys(A.authority_helper_blobs).length===9&&has(PF,['len(t.APPLICATION_OWNER_PINS) == 23','t.APPLICATION_AUTHORITY_HELPERS.values()','hashlib.sha256((root / name).read_bytes()).hexdigest() == digest','== t.TOOLCHAIN']),"Existing controls/toolchain/owner support hashes remain enforced.");
 add("38_current_packet_sources_stay_inactive",M.base_commit===null&&C.workflow_activation===null&&C.current_run===null&&C.actions.native_execution===0&&C.actions.refs===0,"Source-only packet; root retains binding and activation.");
 return {schema:"p196-seven-incoming-prefix-companion-independent-mechanical-v1",status:"PASS_SOURCE_ONLY",check_count:chk.length,checks:chk,details:detail,actions:{Python:0,Lean:0,original_reader:0,provider:0,binary_payload:0,refs:0},limit:"The verification evaluates source text and interfaces only. It neither executes controllers nor establishes successful native proof acceptance."};
}
