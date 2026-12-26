function verifyRootEight84Eight83(d) {
 const checks=[];const ck=(check,v)=>checks.push({check,passed:!!v});
 const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const cur=new Map(d.current.tree.filter(r=>r.type==="blob").map(r=>[r.path,r])),old=new Map(d.baseline.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 const whole=new Map(d.bindings.map(r=>[r.path,r])),decl=new Map(d.bodymap.rows.map(r=>[r.path,r])),reuse=new Map(d.reuse.rows.map(r=>[r.path,r]));
 ck("actual current1835 packet",d.current.sha==="6d81f35c7c31fa78a42042201e1b2fa2d5bd336e"&&d.current.truncated===false&&cur.size===1835);
 ck("actual prior1572 packet",d.baseline.sha==="86fcf12bffd36ac8e2e525f961197d8672948644"&&d.baseline.truncated===false&&old.size===1572);
 ck("original43 unchanged subtree",d.current.tree.find(r=>r.path==="original43")?.sha===d.baseline.sha);
 ck("1834 pins and1833 approvals",Object.keys(d.pins.files).length===1834&&Object.keys(d.pins.files).filter(p=>p!=="INDEPENDENT_CONTROL_REVIEW.json").length===1833);
 for(const [p,r] of cur){const x=whole.get(p)||decl.get(p)||reuse.get(p);ck("actual current Git size mode "+p,!!x&&r.sha===x.git_blob_sha1&&r.size===x.bytes&&r.mode===x.mode);if(p!=="gate_pins.json")ck("operative exact SHA256 "+p,!!x&&x.sha256===d.pins.files[p]);ck("safe current path "+p,!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>!x||x==="."||x===".."||x.toUpperCase()==="TRANSFER_PRIVATE.JSON"));}
 for(const [p,r] of old){const c=cur.get("original43/"+p),x=decl.get("original43/"+p)||whole.get("original43/"+p);ck("actual entire original row "+p,!!c&&c.sha===r.sha&&c.size===r.size&&c.mode===r.mode);ck("original exact SHA256 pin "+p,!!x&&x.sha256===(p==="gate_pins.json"?whole.get("original43/gate_pins.json").sha256:d.oldpins.files[p]));}
 const authored=[...cur.keys()].filter(p=>!reuse.has(p));ck("whole44 operative authored files",authored.length===44&&authored.every(p=>whole.has(p)&&typeof d.files[p]==="string"));
 ck("same original5372 check predicates",eq(d.authorChecks.checks,d.reproduced.checks)&&d.reproduced.check_count===5372&&d.reproduced.failed.length===0);
 ck("source/review subtrees genuine exact saved authorities",d.current.tree.find(r=>r.path==="source84")?.sha==="047793715a9c166df42c289fb3ff80e3388c99ec"&&d.current.tree.find(r=>r.path==="source83")?.sha==="09839e9ce1ac7cc484ce4654d72eb96dde3cb4c2"&&d.current.tree.find(r=>r.path==="review84")?.sha==="018455af02c0eadd214598b2a9630c6b8d9834a1"&&d.current.tree.find(r=>r.path==="review83")?.sha==="bf73f296436f1d51fc3f5d3c0b1ae6192118ef67");
 ck("genuine original root admission bytes",whole.get("admission/root_acceptance/ROOT_NATIVE_ACCEPTANCE.json")?.sha256==="19594412b91f2a24fe1d376f3a0d9de90f801a24acf1bfb71737c1ced8042def");
 for(let i=0;i<43;i++)ck("unchanged entire accepted43 record "+i,eq(d.manifest.imports[i],d.oldManifest.imports[i]));
 const transport=JSON.parse(d.files["CACHE_CHAIN3_TRANSPORT.json"]);
 ck("exact six cache payload coordinates",eq(transport.files.map(r=>[r.manifest_index,r.role]),[43,44,45].flatMap(i=>[[i,"source"],[i,"object"]])));
 for(const r of transport.files){const c=cur.get(r.packet_file),accepted=d.admission.targets[r.manifest_index-43][r.role],provider=d.manifest.imports[r.manifest_index][r.role];ck("same original accepted data provider "+r.module+" "+r.role,eq(provider,r.provider)&&provider.commit==="f5d120363c63386ff6cb3a8e4213c277a262995e"&&provider.sha256===accepted.sha256&&provider.git_blob===accepted.git_blob_sha1&&provider.bytes===accepted.bytes&&provider.original_mode===420);ck("actual complete accepted payload identity "+r.module+" "+r.role,c?.sha===accepted.git_blob_sha1&&c?.size===accepted.bytes&&c?.mode==="100644"&&d.pins.files[r.packet_file]===accepted.sha256);}
 ck("exact three original object transports",transport.files.filter(r=>r.role==="object").length===3&&[...cur.keys()].filter(p=>p.endsWith(".olean")).length===3);
 for(const [p,spec] of Object.entries(d.handoff.code))ck("whole actual code "+p,whole.get(p)?.sha256===spec.sha256&&whole.get(p)?.git_blob_sha1===spec.git_blob_sha1&&d.pins.files[p]===spec.sha256);
 ck("whole actual workflow",whole.get("WORKFLOW.yml")?.sha256===d.handoff.workflow.sha256);
 const workflow=d.files["WORKFLOW.yml"],pre=d.files["preseed_chain.py"];
 const prior=d.files["original43/WORKFLOW.yml"].split("          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n")[1].split("          P196_EIGHT49_CACHE_PRESEED\n")[0].split("\n").filter((s,i,a)=>i<a.length-1).map(s=>s.slice(10)+"\n").join("");
 const adapted=prior.replaceAll("r64-eight16-symbolic-chain-native-cache","r64-eight16-eightyfour-eightythree-native-cache").replace('source_relative = "current_source/reference/accepted_sources/','source_relative = "original43/current_source/reference/accepted_sources/').replace('CARRIER_RELATIVE = "object_cache_carrier"','CARRIER_RELATIVE = "original43/object_cache_carrier"');
 ck("whole original49 narrow path adaptation",adapted===d.files["CACHE_PRESEED.py.txt"]);
 const block="          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n"+adapted.split("\n").slice(0,-1).map(s=>"          "+s+"\n").join("")+"          P196_EIGHT49_CACHE_PRESEED\n";
 ck("exact single saved49 preseed workflow body",workflow.split(block).length===2);
 ck("preflight before all cache/native effects",workflow.indexOf(" --check\n")<workflow.indexOf(block)&&workflow.indexOf("preseed_chain.py\"")>workflow.indexOf(block)&&workflow.indexOf("preseed_chain.py\"")<workflow.indexOf("      - name: Restore the exact previously exported runtime"));
 ck("data helper no subprocess/network", ["subprocess","urllib","requests","socket","importlib"].every(n=>!pre.includes("import "+n)&&!pre.includes("from "+n+" import")));
 ck("exclusive nonfollowing immutable cache writes",pre.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW")&&pre.includes("os.fchmod(output.fileno(), 0o444)")&&pre.includes("os.fsync(output.fileno())")&&pre.includes("exact_bytes(target, spec) == raw"));
 ck("all8 cache names exact and original2 preserved",pre.includes("len(expected_names) == 8")&&pre.includes("{p.name for p in payloads.iterdir()} == expected_names")&&pre.includes("exact_bytes(payloads / spec[\"sha256\"], spec)"));
 ck("full source types and bounded scope retained",d.pins.targets.length===2&&eq(d.pins.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));ck("whole original native stage loop unchanged",native(d.files["run_gate.py"])===native(d.files["original43/run_gate.py"]));
 ck("limits unchanged8GiB1200s1CPU64MiB",eq(d.pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("genuine currently held native fence1",d.lease.taskId==="p196-r64-eight16-eightyfour-eightythree-native-46-2-2"&&d.lease.fence===1&&d.lease.status==="active");
 ck("current approval is honestly pending",d.pins.enabled===false&&JSON.parse(d.files["INDEPENDENT_CONTROL_REVIEW.json"]).status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW");
 const failed=checks.filter(c=>!c.passed);return{schema:1,status:failed.length?"FAIL_CURRENT_ROOT_CONTROL_REVIEW":"PASS_CURRENT_ROOT_DATA_CONTROL_SUPPLEMENT",check_count:checks.length,failed_count:failed.length,checks,complete_whole_bodies:d.bindings.length,exact_new_authored_files:authored,prior_binary_reuse:"Three original objects were already independently decoded/SHA/Git/CRC checked by root at1ac2858c. This review binds those complete identities to the current actual three Git bodies without rereading or executing them."};
}
