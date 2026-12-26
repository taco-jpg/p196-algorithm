function review(p,e,old,hash) {
const checks=[],ok=(n,v)=>{if(!v)throw Error(n);checks.push(n);},eq=(n,a,b)=>ok(n,JSON.stringify(a)===JSON.stringify(b)),len=s=>unescape(encodeURIComponent(s)).length;
const f=Object.fromEntries(Object.entries(p.files).map(([n,x])=>[n,x.content])),m=JSON.parse(f["payload_manifest.json"]),c=JSON.parse(f["CONTROL_PREVIEW.json"]),i=JSON.parse(f["input.json"]),r=JSON.parse(f["reviews/support_source_review.json"]),s=JSON.parse(f["source/SOURCE_PACKET.json"]),d=JSON.parse(f["CONTROLLER_DERIVATION.json"]);
for(const[n,x]of Object.entries(p.files)){ok("file identity "+n,len(x.content)===x.bytes&&hash(x.content)===x.sha256);if(n!=="payload_manifest.json")eq("manifest "+n,m.files[n],{bytes:x.bytes,sha256:x.sha256});}
eq("member set",Object.keys(m.files).sort(),Object.keys(f).filter(n=>n!=="payload_manifest.json").sort());
eq("scope",p.scope,{new_module_count:1,new_endpoint_count:2,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2});
eq("Foundation",c.dependencies,{"P196.Foundations.LychrelDigitSums":old});eq("current module",c.modules,[i.module]);eq("one import",i.module.imports,["P196.Foundations.LychrelDigitSums"]);
ok("two types",i.module.type_examples.length===2&&new Set(i.module.endpoints).size===2);eq("independent endpoints",i.module.endpoints,r.endpoints);
eq("source",f["sources/ElevenFiveFourMirroredInletCore.lean.txt"],s.files["ElevenFiveFourMirroredInletCore.lean.txt"].content);eq("audit",f[i.module.audit_path],s.files["ImportedAudit.lean.txt"].content);
eq("complete full types",f[i.module.audit_path],i.module.audit_header+i.module.type_examples.join("\n")+"\n"+i.module.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
ok("reviewed identities",hash(f["sources/ElevenFiveFourMirroredInletCore.lean.txt"])===r.source.sha256&&hash(f[i.module.audit_path])===r.audit.sha256);
eq("control SHA",hash(f["CONTROL_PREVIEW.json"]),p.expected_prepared_control.sha256);
eq("prepared file set",Object.keys(c.files).sort(),Object.keys(p.prepared_file_pins).sort());
for(const[n,x]of Object.entries(p.prepared_file_pins))eq("prepared "+n,c.files[n],{bytes:x.bytes,sha256:x.sha256});
for(const n of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])eq("unchanged engine "+n,f[n],p.review_baseline[n].content);
let expected=d.driver_prefix.new_prefix+p.review_baseline.driver.content.slice(d.driver_prefix.original_prefix_bytes);
for(const x of d.driver_replacements){eq("replacement "+checks.length,expected.split(x.old).length-1,x.count);expected=expected.split(x.old).join(x.new);}eq("complete driver derivation",expected,f["mirrored_inlet_core_gate.py"]);
const g=f["mirrored_inlet_core_gate.py"],prep=f["prepare_packet.py"];
ok("three stages", (g.match(/h\.run_stage\(/g)||[]).length===3&&g.includes('h.require(h.NATIVE_PROCESSES == 3'));
ok("same object",g.includes('snapshots[str(obj)] = object_hash')&&g.includes('h.require(digest(obj) == object_hash'));
ok("full audit and failure evidence",g.includes("h.parse_axioms")&&g.includes('"completed_records": records'));
ok("data-only preparation",prep.includes("class NoRedirect")&&prep.includes('path.open("xb")')&&!/subprocess|Popen|os\.system/.test(prep));
ok("zero old native",c.dependency_compilations===0&&c.dependency_replays===0);
ok("export identity",len(e.source)===e.source_pin.bytes&&hash(e.source)===e.source_pin.sha256);
const rows=[...e.source.matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(x=>[x[1],+x[2]]);
ok("31 unique literal paths",rows.length===31&&new Set(rows.map(x=>x[0])).size===31);
ok("no old Foundation",rows.every(x=>!x[0].includes("/Foundations/")));
eq("single new binary",rows.filter(x=>x[0].endsWith(".olean")).map(x=>x[0]),["r91-mirrored-inlet-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredInletCore.olean"]);
ok("no exporter external effects",!/\bsubprocess\b|\burllib\b|\brequests\b|\bgetenv\b|os\.environ|write_bytes|write_text|os\.system|shutil|\.rglob\(/.test(e.source));
ok("read-only stable regular files",e.source.includes("os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK")&&e.source.includes("stat.S_ISREG")&&e.source.includes("CHANGED_DURING_READ"));
ok("bounded indexed exact frames",e.source.includes("handle.read(limit + 1)")&&e.source.includes('"index": index, "chunks": count')&&e.source.includes('"sha256": sha256(part)')&&e.source.includes('"members_sha256": sha256(canonical_summary)'));
ok("explicit omissions",["TOTAL_RAW_LIMIT","CONSOLE_LIMIT","FILE_LIMIT"].every(x=>e.source.includes(x)));
ok("bounded data-only export",e.source.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&e.source.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&e.source.includes('"acceptance_claimed": False'));
return {status:"PASS_INDEPENDENT_CONTROLLER_SOURCE_REVIEW",checks_passed:checks.length,checks,scope:p.scope,prepared_control_sha256:p.expected_prepared_control.sha256,corrections:["Explicit bash shell failure propagation.","Always-step read-only console custody exporter after actual job outcomes."],source_and_proof_engine_unchanged:true,executed:{javascript:true,python:false,lean:false,checker:false},limitations:["Actual hosted preparation and native stages remain unexecuted.","No theorem acceptance or P196 resolution is claimed."]};
}
