function inspect(I,D,H) {
 const checks=[];const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const B=I.bodies,M=JSON.parse(B.manifest),C=JSON.parse(B.cache),Old=JSON.parse(B.baselineManifest);
 function stable(v){return JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(stable(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(stable(v[k]))]))):v);}
 function eq(a,b){return stable(a)===stable(b);}
 function block(s,name){const a=s.split("\n"),r=new RegExp("^( *)def "+name+"\\(");let p=-1,n=0;for(let i=0;i<a.length;i++){const m=a[i].match(r);if(m){p=i;n=m[1].length;break;}}if(p<0)throw Error(name);let e=p+1;while(e<a.length){if(a[e].trim()&&a[e].match(/^ */)[0].length<=n)break;e++;}return a.slice(p,e).join("\n").trimEnd();}
 function apply(s,patches,reverse){const a=s.split("\n");let shift=0;for(const p of patches){const start=(reverse?p.new_line:p.old_line)-1+shift,old=reverse?p.new:p.old,newer=reverse?p.old:p.new;if(!eq(a.slice(start,start+old.length),old))return null;a.splice(start,old.length,...newer);shift+=newer.length-old.length;}return a.join("\n");}
 for(const[k,v]of Object.entries(B)){const z=H.identity(v),p=I.pins[k];ck("exact body:"+k,z.computed_git_blob===p.computed_git_blob&&z.bytes===p.bytes&&z.sha256===p.sha256);}
 for(const k of ["runner","workflow","exporter"]){const base=B["baseline"+k[0].toUpperCase()+k.slice(1)];ck("exact delta forward/inverse:"+k,apply(base,D[k],false)===B[k]&&apply(B[k],D[k],true)===base);}
 const helpers=["now","identity","file_identity","require_identity","write_json","persist","api_json","get_blob","artifact_file","unchanged","command"];
 ck("eleven original helper bodies literal",helpers.every(n=>block(B.runner,n)===block(B.baselineRunner,n)),helpers);
 const nr=s=>s.slice(s.indexOf("class NoRedirect"),s.indexOf("def main")).trim();
 ck("NoRedirect body literal",nr(B.runner)===nr(B.baselineRunner));
 for(const key of ["repository","branch","platform","toolchain","lean_version_exact","donor","checker","runtime_pins","driver","limits","allowed_axioms"])ck("original fixed authority:"+key,eq(M[key],Old[key]));
 ck("runner manifest exact",B.runner.includes('EXPECTED_MANIFEST = "'+I.pins.manifest.computed_git_blob+'"'));
 ck("three exact target constant rows",eq(JSON.parse(B.runner.match(/^EXPECTED_TARGETS = (.*)$/m)[1]),M.targets.map(t=>[t.module,t.source.git_blob,t.audit.git_blob]))&&M.targets.length===3);
 ck("empty provider closure guard",eq(M.providers,[])&&B.runner.includes('if M["providers"] != []:')&&B.runner.includes('"provider_count": 0')&&B.runner.includes('restored_providers = []')&&!B.runner.includes("EXPECTED_FOUNDATION")&&!B.runner.includes("supplemental"));
 const req=[];for(const t of M.targets)req.push({...t.source,labels:[t.module+":source"],path:t.source.git_blob+".txt"},{...t.audit,labels:[t.module+":audit"],path:t.audit.git_blob+".txt"});
 req.push({...M.driver.identity,labels:["existing-three-gate-driver"],path:M.driver.identity.git_blob+".txt"},{...M.donor.original_result,labels:["original-donor-result"],path:M.donor.original_result.git_blob+".txt"});
 ck("eight exact cache entries",eq(C,{schema:"p196.std-scalar-first-native-cache.v1",entries:req})&&M.input_cache.expected_entries===8&&C.entries.length===8);
 ck("cache index pinned",H.identity(B.cache).computed_git_blob===M.input_cache.index.git_blob&&H.identity(B.cache).sha256===M.input_cache.index.sha256);
 for(const e of C.entries){const b=I.cache_bodies[e.git_blob],p=H.identity(b);ck("full cached bytes:"+e.labels[0],p.bytes===e.bytes&&p.computed_git_blob===e.git_blob&&p.sha256===e.sha256);}
 let endpointCount=0;
 for(const t of M.targets){const s=I.cache_bodies[t.source.git_blob],a=I.cache_bodies[t.audit.git_blob];const im=x=>[...x.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);const ep=x=>[...x.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1].trim()).map(n=>n.startsWith("P196.")?n:t.module+"."+n);endpointCount+=t.axiom_endpoints.length;ck("exact Std/source/full-audit binding:"+t.module,eq(im(s),["Std"])&&eq(im(a),[t.module])&&eq(ep(s),t.axiom_endpoints)&&eq(ep(a),t.axiom_endpoints)&&t.native_prior_calls===0);}
 ck("nine exact endpoints",endpointCount===9);
 const donor=JSON.parse(I.cache_bodies[M.donor.original_result.git_blob]);
 ck("exact original donor RESULT",Number(donor.run_id)===M.donor.run_id&&donor.source_commit===M.donor.source_commit&&donor.status===M.donor.original_result_status&&eq(donor.checker.executable,M.checker.executable)&&donor.checker.source_commit===M.checker.source_commit);
 const driver=I.cache_bodies[M.driver.identity.git_blob];
 ck("unchanged original driver pin",M.driver.identity.git_blob==="fc6315a812dd8905164073197ae289cf51a753ba"&&B.runner.includes('EXPECTED_DRIVER = "fc6315a812dd8905164073197ae289cf51a753ba"'));
 ck("strict three gates and original per-stage caps",driver.includes('run("compile",[str(lean),"--trust=1"')&&driver.includes('run("official-replay",[str(checker),"--verbose",m["module"]])')&&driver.includes('run("imported-full-audit",[str(lean),"--trust=1"')&&driver.includes('"wall_limit_seconds":210')&&driver.includes("resource.setrlimit(resource.RLIMIT_CPU,(180,180))")&&driver.includes("resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))")&&driver.includes('"-DwarningAsError=true"'));
 ck("fresh output paths and exactly one loop entry",B.runner.includes("out.mkdir(parents=True, exist_ok=False)")&&B.runner.includes('native_out = out / "native" / str(ordinal)')&&(B.runner.match(/command\("existing-three-gate-driver-/g)||[]).length===1&&B.runner.includes("for ordinal, target in enumerate(targets):")&&B.runner.includes('"accepted_new_modules": []'));
 ck("each original failure retained before continuation",B.runner.indexOf('result["modules"].append(child)')<B.runner.indexOf('if child.get("status") != "PASS":')&&B.runner.includes('if child.get("status") != "FAILED_OR_INTERRUPTED" or driver_failure is None:')&&B.runner.includes('"driver_failure": driver_failure')&&B.runner.includes('raise RuntimeError("No original native receipt; do not infer or retry")'));
 ck("passed child original gates required",B.runner.includes('["compile", "official-replay", "imported-full-audit"]')&&B.runner.includes('any(x["returncode"] != 0 or x.get("timeout") for x in child["stages"])')&&B.runner.includes('if driver_failure is not None:')&&B.runner.includes('if obj_pin["bytes"] <= 0:'));
 ck("passed object and exact axioms protected",B.runner.includes('protected.append((pathlib.Path(child["object"]["path"]), obj_pin))')&&B.runner.includes('if set(child["observed_axioms"]) != set(target["axiom_endpoints"]):')&&B.runner.includes('not set(a).issubset(set(M["allowed_axioms"]))'));
 ck("partial batch not reported as PASS",B.runner.includes('if result["accepted_module_count"] != len(targets):')&&B.runner.includes('raise RuntimeError("Independent scalar first-native batch includes a failure; originals retained")')&&B.runner.includes('result["status"] = "PASS_STD_SCALAR_BATCH"'));
 ck("source commit original receipt checked",B.runner.includes('if child.get("source_commit") != source_commit:')&&B.runner.includes('if actual_ref != "refs/heads/" + EXPECTED_BRANCH')&&B.runner.includes('os.environ.get("GITHUB_REPOSITORY") != EXPECTED_REPOSITORY'));
 ck("read-only fixed artifact API/token isolation",B.runner.includes('if method != "GET" or payload is not None')&&B.runner.includes('r"/actions/artifacts/[0-9]+"')&&B.runner.includes('if "TOKEN" not in key')&&!B.exporter.includes("TOKEN"));
 ck("checker copied and never rebuilt",B.runner.includes('shutil.copyfile(checker_input, executable)')&&B.runner.includes('executable.chmod(0o755)')&&B.runner.includes('require_identity(file_identity(executable), checker_pin')&&B.runner.includes('recompiled=False'));
 const wf=B.workflow,bwf=B.baselineWorkflow;
 ck("same permissions/concurrency",wf.slice(wf.indexOf("permissions:"),wf.indexOf("jobs:"))===bwf.slice(bwf.indexOf("permissions:"),bwf.indexOf("jobs:")));
 ck("same branch/active path/root activation",wf.includes("research/serotine90-zero-gap-predecessor-20261224")&&wf.includes(".github/workflows/serotine90-incoming-continuation.yml")&&wf.includes('test "$(git rev-parse HEAD)" = "$GITHUB_SHA"')&&wf.includes("--execute"));
 ck("workflow exact four control hashes",[I.pins.runner.computed_git_blob,I.pins.manifest.computed_git_blob,I.pins.cache.computed_git_blob,I.pins.exporter.computed_git_blob].every(x=>wf.includes(x)));
 ck("same original donor download identity",wf.includes('artifact-ids: "18135378743"')&&wf.includes('run-id: "52501904599"')&&wf.includes("repository: taco-jpg/p196-algorithm")&&wf.includes("actions/download-artifact@v4"));
 ck("same pinned bootstrap hash",wf.includes("4e745b036b1b79a11c88efd607032cf10bf81ed51eada7a8428078975cb26727")&&wf.includes("--default-toolchain none")&&wf.includes('persist-credentials: false'));
 ck("sixty-minute job with unchanged target caps",wf.includes("timeout-minutes: 60")&&eq(M.limits,Old.limits));
 ck("fresh evidence/export/upload always",wf.includes('p196-std-scalar-first-native-evidence')&&(wf.match(/if: always\(\)/g)||[]).length===2&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 ck("export identity/read helpers unchanged",block(B.exporter,"ident")===block(B.baselineExporter,"ident")&&block(B.exporter,"read_member")===block(B.baselineExporter,"read_member"));
 let reb=block(B.exporter,"export_target").split("\n").slice(1).map(l=>l.startsWith("    ")?l.slice(4):l).join("\n").trimEnd();
 reb=reb.replace('receipt_path = root / ("native/" + str(ordinal) + "/RESULT.json")','receipt_path = root / "native/RESULT.json"')
 .replace('    return','    raise SystemExit(0)')
 .replace('raw_receipt = read_member(("native/" + str(ordinal) + "/RESULT.json"), 2097152)','raw_receipt = read_member("native/RESULT.json", 2097152)')
 .replace('"module": target["module"], "ordinal": ordinal, ',"")
 .replaceAll('target["module"]','manifest["target"]["module"]').replaceAll('target[name]','manifest["target"][name]')
 .replace('members = [("native/" + str(ordinal) + "/RESULT.json"), ("logs/existing-three-gate-driver-" + str(ordinal) + ".log")]','members = ["native/RESULT.json", "logs/existing-three-gate-driver.log"]')
 .replaceAll('"native/" + str(ordinal) + "/" + name','"native/" + name');
 const oldExp=B.baselineExporter.slice(B.baselineExporter.indexOf("receipt_path =")).trimEnd();
 ck("export body exact after ordinal/loop normalization",reb===oldExp);
 ck("export pure custody/no proof invocation",!/(\bsubprocess\b|\bos\.system\b|\.write_bytes\(|\.write_text\(|\.unlink\()/.test(B.exporter)&&B.exporter.includes('for ordinal, target in enumerate(manifest["targets"]):')&&B.exporter.includes("export_target(ordinal, target)"));
 ck("only PASS object exported with exact bytes",B.exporter.includes('if receipt["status"] == "PASS":')&&B.exporter.includes('if ident(data) != receipt["object"]["identity"]:')&&B.exporter.includes("gzip.compress(data, mtime=0)")&&B.exporter.includes("len(transport_bytes) > 4194304"));
 ck("original logs authenticated without rewriting",B.exporter.includes('if ident(raw_log) != stage["log"]["identity"]:')&&B.exporter.includes('if text.encode("utf-8") != data:')&&B.exporter.includes('read_member(relative, 2097152)'));
 return {status:checks.every(x=>x.pass)?"PASS_STATIC_CONTROL_REVIEW_NO_BLOCKER_FOUND":"OBSERVED_CONTROL_CHECK_FAILURE",checks,counts:{passed:checks.filter(x=>x.pass).length,total:checks.length,targets:3,endpoints:9,new_proof_gates_if_all_successful:9,accepted_provider_calls:0},delta_counts:Object.fromEntries(Object.entries(D).map(([k,v])=>[k,v.length])),verification:{python_parser:0,controller_execution:0,native:0,downloads:0,activation:0,refs:0}};
}
