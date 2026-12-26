function verifyRootEight83(c,H){
const checks=[],check=(id,passed)=>checks.push({id,passed:!!passed}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),f=c.files,p=JSON.parse(f["gate_pins.json"]),actual=Object.fromEntries(c.packet.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
check("raw-current",c.commit.sha==="d6b50a16288d4a21be7a4189b836eac9dd286a51"&&c.commit.tree.sha==="db1765add635072085792da98c0f120821448e3f"&&same(c.commit.parents.map(x=>x.sha),["e349c72d2192719debe4c3b9a3f46ed4b138c2c8"]));
check("complete2057",!c.packet.truncated&&c.packet.sha==="c33c88b7d0167c7abbeda75eb0bc85c4cb305714"&&Object.keys(actual).length===2057&&c.rows.length===2057);
check("pins2056",Object.keys(p.files).length===2056&&same(Object.keys(p.files).sort(),Object.keys(actual).filter(x=>x!=="gate_pins.json").sort()));
for(const r of c.rows){const a=actual[r.path];check("actual:"+r.path,a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode&&r.mode==="100644"&&(r.path==="gate_pins.json"||p.files[r.path]===r.sha256));}
check("fresh-whole147",Object.keys(f).length===147);
for(const [name,text] of Object.entries(f)){const r=actual[name],v=H.fingerprint(text);check("whole:"+name,r&&r.sha===v.git_blob_sha1&&r.size===v.bytes&&(name==="gate_pins.json"||p.files[name]===v.sha256));}
check("baseline1928",!c.baseline.truncated&&c.baseline.sha==="c75101f589f941d118963e8e66da0e1c2e9f52ca"&&c.baseline.tree.filter(x=>x.type==="blob").length===1928);
for(const r of c.baseline.tree.filter(x=>x.type==="blob")){const a=actual["original46/"+r.path];check("preserved:"+r.path,a&&a.sha===r.sha&&a.mode===r.mode&&a.size===r.size);}
check("genuine-source51",!c.source.truncated&&c.source.sha==="7816170d15d746bc7a0aa397956d06703124bba0"&&c.source.tree.filter(x=>x.type==="blob").length===51);
for(const r of c.source.tree.filter(x=>x.type==="blob")){const a=actual["current_source/"+r.path];check("source-graft:"+r.path,a&&a.sha===r.sha&&a.mode===r.mode&&a.size===r.size);}
check("actual-ancestry",c.ancestry.baselinePacketAttached&&c.ancestry.sourcePacketAttached&&c.ancestry.exact2057Additions&&c.ancestry.outsideChanges===0&&c.ancestry.sidecarExact5);
const m=JSON.parse(f["accepted_imports.json"]),old=JSON.parse(f["original46/accepted_imports.json"]),target=p.targets[0],review=JSON.parse(f["current_source/INDEPENDENT_SOURCE_REVIEW.json"]),ad=JSON.parse(f["accepted_eight84/ROOT_NATIVE_ACCEPTANCE.json"]);
check("old46-exact-plus84",m.imports.length===47&&same(m.imports.slice(0,46),old.imports)&&same(m.imports[46],JSON.parse(f["EIGHT84_INPUT_RECORD.json"])));
check("one-unaccepted-target",p.targets.length===1&&!m.imports.some(x=>x.module===target.module)&&same(target.source_imports,[m.imports[46].module])&&same(target.audit_imports,[target.module]));
check("genuine84-admission",H.fingerprint(f["accepted_eight84/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="8078a6943114aec7d4e41de0b709bfbc643f24ce20673f16775d39c7346425c6"&&ad.status==="ACCEPTED_ORIGINAL_PREFIX_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&same(ad.excluded_modules,[target.module]));
check("original84-object",m.imports[46].object.bytes===2284392&&m.imports[46].object.sha256==="9f96d92367034c00e6fd4dcb94955a1dc794d37b4e9efe1844d0848602448ec6"&&m.imports[46].object.git_blob==="9a98cf1ba43ff5a0493e4e5f99102203d992d881");
const src=f[target.source_file],audit=f[target.audit_file],stem=target.endpoints[0].split(".").pop();
check("full17-14-five",review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5&&src.split("theorem "+stem)[1].split(" := by")[0]===review.complete_source_type&&audit.split("\nexample")[1].split(" :=")[0]===review.complete_literal_audit_type);
check("scope",same(p.new_scope,{accepted_inputs:47,new_modules:1,new_endpoints:1,native_stages:3}));
check("limits",same(p.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
check("inactive",p.enabled===false&&p.activation_blockers.length===2);
check("author4498-exact",c.author.check_count===4498&&c.author.failed.length===0&&same(c.author,JSON.parse(f["AUTHOR_DATA_CHECKS.json"])));
check("map8378-exact",c.map.check_count===8378&&c.map.failed.length===0&&same(c.map,c.mapExpected)&&c.map.packet_tree===c.packet.sha);
const failed=checks.filter(x=>!x.passed);
return {schema:1,status:failed.length?"FAIL":"PASS_ROOT_INDEPENDENT_EIGHT83_DATA",check_count:checks.length,passed:checks.length-failed.length,failed,checks,execution:{Lean:0,controller:0,helper:0,python_ast:0,model:0,original_provider:0,ref_mutation:0}};
}
