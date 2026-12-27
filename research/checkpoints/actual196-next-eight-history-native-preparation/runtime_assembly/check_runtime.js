function checkNextEightRuntime(input,out,H){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const files=out.files,c=out.controller,r=out.reader,w=out.workflow,s=out.scope;
 add("fixed8 full11 stages24 old114",s.targets.length===8&&s.new_endpoint_count===11&&s.new_native_stages===24&&s.old_module_count===114);
 add("inactive five freeze fields",s.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 add("actual DATA binding",s.actual_data_snapshot===input.data_core&&s.actual_data_binding===input.data_binding&&s.origin_cache_snapshot_binding_pending===false);
 add("current48 roles",Object.keys(out.contract.roles).length===48);
 for(const[k,p]of Object.entries(out.contract.roles)){const n=p.path.slice(input.prefix.length+1);add("role "+k,p.path===input.prefix+"/"+out.role_files[k]&&eq(H(files[n]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 for(const[n,p]of Object.entries(out.input_pins))add("input "+n,eq(H(files[n]),p));
 for(const n of out.executable_files)add("complete executable "+n,typeof files[n]==="string");
 const blocks=text=>Object.fromEntries([...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)].map((m,i,a)=>[m[1],text.slice(m.index,a[i+1]?.index??text.length)])),b=blocks(input.controller.text),a=blocks(c);
 add("five changed blocks",eq(out.changed_blocks,["load_scope","bind_control_review","preflight","prepare","NativeGate"]));add("23 literal blocks",out.unchanged_blocks.length===23);
 for(const n of out.unchanged_blocks)add("literal "+n,b[n]===a[n]);
 const method=(text,name)=>{const m=text.match(new RegExp("^    def "+name+"\\(","m"));if(!m)throw Error(name);const tail=text.slice(m.index),j=tail.slice(1).search(/^    def /m);return j<0?tail:tail.slice(0,j+1);};
 for(const n of ["sources","objects","require_integrity","direct_dependencies","stage"])add("literal NativeGate."+n,method(b.NativeGate,n)===method(a.NativeGate,n));
 add("strict native flags",c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 add("proof resources unchanged",c.includes("CAP=8*1024**3\nBUDGET=1200\n")&&w.includes("ulimit -v 8388608\n          ulimit -s 65536\n          ulimit -t 1200"));
 add("original markers",["R95_HEAD117_STAGE ","R95_HEAD117_MODULE_ACCEPTED ","R95_HEAD117_BUNDLE "].every(x=>c.includes(JSON.stringify(x))));
 add("cache346/57/36",r.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 346, 57, 36"));
 add("cache current prefix",r.includes('CACHE_PREFIX = "'+input.prefix+'/origin-cache"'));
 add("derived cache manifest guard",/str\(relative\(origin\["path"\]\)\)\.startswith\(CACHE_PREFIX\.rsplit\("\/",\s*1\)\[0\]\s*\+\s*"\/"\)/.test(r));
 for(const n of ["restore_original_members.py","restore_union91.py","restore_received_git3.py","restore_existing_git4.py","restore_received_git6.py","validate_received_originals.py","restore_received_git1.py","EXTRA_PROVIDER_RESTORATION_PLAN.json","EXTRA_EXISTING_GIT4_PLAN.json","EXTRA_RECEIVED_GIT6_PLAN.json","EXTRA_RECEIVED_GIT1_PLAN.json","restore_received_history6.py","restore_existing_history3.py"])add("retained restorer/plan "+n,files[n]===input.files[n]);
 const u=Object.fromEntries([104,110,111,114].map(n=>[n,JSON.parse(files["PROVIDER_UNION"+n+".json"])]));
 for(const[x,y]of[[104,110],[110,111],[111,114]])add("literal union prefix "+x+" to "+y,eq(u[y].providers.slice(0,x),u[x].providers)&&eq(u[y].order.slice(0,x),u[x].order));
 const p=JSON.parse(files["PROJECT_CLOSURE.json"]),seen=new Set();for(const n of [...p.old_modules,...p.new_modules]){add("prior imports "+n.module,n.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(n.module);}add("122 exact DAG",seen.size===122);
 for(const t of input.targets){for(const role of ["source","audit"]){const text=files[t[role+"_path"].slice(input.prefix.length+1)];add("exact "+role+" "+t.module,eq(H(text),{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]}));}const q=t.original_source_review;add("exact genuine "+t.module,eq(H(files[q.local_file]),{bytes:q.bytes,sha256:q.sha256,git_blob:q.git_blob}));add("accepted exclusion "+t.module,!u[114].order.includes(t.module));}
 add("literal full inventory",files["FULL_TYPE_INVENTORY.json"]===input.files["FULL_TYPE_INVENTORY.json"]);
 for(const term of ['len(old)==110 and len(old)*2==220','len(old)==111 and len(old)*2==222','len(old)==114 and len(old)*2==228','record("retained94-subset.json",restoration94)','received174_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)','history6_result["source_object_files"]==12','received174_result["source_object_files"]==2','existing3_result["source_object_files"]==6'])add("prepare "+term,a.prepare.includes(term));
 for(const term of ['self.bound["source_object_files"]==228','retained94["source_object_files"]==188','received174_result["provider_count"]==95','history6_result["provider_count"]==110','existing3_result["provider_count"]==114','len(self.receipts)==24 and len(self.accepted)==8','"endpoint_count":11,"explicit_imported_types":11'])add("native "+term,a.NativeGate.includes(term));
 add("old91 boundary retained",a.prepare.includes('restoration["provider_count"]==91 and restoration["source_object_files"]==182'));
 add("literal git1 verified94 input",files["restore_received_git1.py"].includes('base_result["provider_count"] == 94')&&files["restore_received_git1.py"].includes('base_result["source_object_files"] == 188'));
 add("Prefix original key preserved",files["restore_existing_history3.py"].includes('output[MODULES[1]]["accepted_key"] == plan["prefix"]["accepted_key"]'));
 add("Physical exact43 subset",files["restore_existing_history3.py"].includes('"portable_members": 43')&&files["restore_existing_history3.py"].includes('"original_inventory_members": 47'));
 add("workflow current path",!w.includes(input.baseline_prefix)&&w.includes(input.prefix+"/prepare_next_history_gate.py"));
 add("workflow read-only permissions and no manual trigger",w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("workflow_dispatch:"));
 add("workflow original envelope",w.includes("timeout-minutes: 40")&&w.includes("fetch-depth: 2")&&w.includes('KERNEL_REPLAY_BATCH_SIZE: "1"'));
 let inv={controller:c,reader:r,workflow:w};add("58 exact frames",out.frames.length===58);
 for(const f of [...out.frames].reverse()){add("inverse "+f.label,inv[f.file].split(f.after).length-1===f.count);inv[f.file]=inv[f.file].split(f.after).join(f.before);}
 add("complete program inverses",inv.controller===input.controller.text&&inv.reader===input.reader.text&&inv.workflow===input.workflow.text);
 return {schema:"p196-next-eight-runtime-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,outputs:Object.keys(files).length,changed_blocks:out.changed_blocks,unchanged_block_count:out.unchanged_blocks.length,frame_count:out.frames.length,role_count:48,operations:{python:0,lean:0,native_processes:0,original_requests:0,original_parser_invocations:0,opaque_payload_reads:0,accepted_proof_replays:0,ref_mutations:0},qualification:"Pure JavaScript source/identity/boundary checks; no Python syntax, Lean elaboration or native outcome claim."};
}
