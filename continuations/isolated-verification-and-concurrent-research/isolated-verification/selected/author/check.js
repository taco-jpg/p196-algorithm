return function check(X,H) {
 const checks=[],models=[]; const need=(v,s)=>{checks.push({label:s,pass:!!v});if(!v)throw Error(s);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=p=>X.records[p].body,j=p=>JSON.parse(get(p));
 for(const[p,r]of Object.entries(X.records))need(same(H.pin(r.body),r.identity),"whole "+p);
 const m=j("manifest.json"),subject=j("subjects.json"),official=j("checker-source.json"),prov=j("runtime-provenance.json");
 const counts={files:subject.files.length,modules:0,audits:0};const rawMap=new Map();
 for(const row of subject.files){need(!rawMap.has(row.path),"distinct subject "+row.path);need(row.mode==="100644"&&same(H.pin(row.complete_utf8),row.identity),"exact subject "+row.path);rawMap.set(row.path,row);}
 need(subject.files.length===56,"whole56 subject files");
 const project=JSON.parse(rawMap.get("SOURCE-MANIFEST.json").complete_utf8);
 need(same(rawMap.get("verify.py").identity,m.project_verifier)&&same(rawMap.get("SOURCE-MANIFEST.json").identity,m.project_manifest),"literal adopted verifier and manifest");
 need(same(subject.Root_adoption,m.Root_physical_adoption),"genuine project adoption pin");
 need(project.modules.length===14&&project.audits.length===12,"14 module12 imported driver domains");
 need(project.modules.reduce((n,r)=>n+r.axiom_queries,0)===194,"194 source query observations");
 need(project.audits.reduce((n,r)=>n+r.axiom_queries,0)===78,"78 imported query observations");
 need(project.modules[0].axiom_queries===126&&project.modules.find(r=>r.module.endsWith("Prefix739.PalindromeBridge")).axiom_queries===7,"distinct legacy133 query scope");
 for(const row of project.files)need(same(row.identity,rawMap.get(row.path)?.identity),"project manifest "+row.path);
 need(rawMap.size===project.files.length+2,"no omitted or extra project files");
 function concat(parts){let n=0;for(const a of parts)n+=a.length;const b=new Uint8Array(n);let o=0;for(const a of parts){b.set(a,o);o+=a.length;}return b;}
 function hex(s){const a=new Uint8Array(s.length/2);for(let i=0;i<a.length;i++)a[i]=parseInt(s.slice(2*i,2*i+2),16);return a;}
 function tree(files){const dirs=new Map([["",new Map()]]);for(const row of files){const bits=row.path.split("/");let dir="";for(let i=0;i<bits.length-1;i++){const next=dir?dir+"/"+bits[i]:bits[i];if(!dirs.has(next))dirs.set(next,new Map());dirs.get(dir).set(bits[i],{mode:"40000",dir:next});dir=next;}dirs.get(dir).set(bits.at(-1),{mode:row.mode,sha:row.identity.git_blob});}
 const hashes={};for(const d of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){const entries=[...dirs.get(d)].sort(([a,x],[b,y])=>{const A=a+(x.dir?"/":""),B=b+(y.dir?"/":"");return A<B?-1:A>B?1:0;});const raw=concat(entries.map(([name,r])=>concat([H.utf8(r.mode+" "+name+"\0"),hex(r.dir?hashes[r.dir]:r.sha)])));hashes[d]=H.sha1(concat([H.utf8("tree "+raw.length+"\0"),raw]));}return hashes[""];}
 need(tree(subject.files)===m.subject.subtree,"full subject raw Git subtree");
 need(official.files.length===21&&new Set(official.files.map(r=>r.path)).size===21,"whole21 official source");
 for(const r of official.files)need(same(H.pin(r.complete_utf8),r.identity),"official source "+r.path);
 need(tree(official.files)===official.tree&&official.tree==="2153faeae5e2e0fd2a8bc04bde47f0c81174dc20","complete official checker Git tree");
 need(official.commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f","exact official checker commit");
 need(JSON.parse(official.files.find(r=>r.path==="lake-manifest.json").complete_utf8).packages.length===0,"no checker dependency packages");
 need(same(prov.selected_runtime.binaries,project.runtime.binaries),"all3 historical runtime pins");
 const old=prov.historical_installer.original_runtime_receipt;need(same(H.pin(old.complete_utf8),old.identity),"whole historical runtime receipt");
 const receipt=JSON.parse(old.complete_utf8);need(receipt.checker_native.sha256===project.runtime.binaries.checker.sha256&&receipt.lean.native.sha256===project.runtime.binaries.lean.sha256,"historical official runtime proof");
 need(prov.selected_release_asset.published_digest===null&&prov.current_official_library_identity===null,"absent old stdlib/digest qualification");
 need(prov.selected_release_asset.id===250981932&&prov.selected_release_asset.size===343842845,"exact official release asset");
 need(same(Object.keys(m.files).sort(),["policy.py","supervisor.py","runtime.py","test_wrapper.py","driver.py","subjects.json","runtime-provenance.json","checker-source.json"].sort()),"exact8 source/bundle files");
 for(const[p,pin]of Object.entries(m.files))need(same(pin,X.records[p].identity),"manifest current pin "+p);
 need(m.future_ownership_fences.assembly===32&&m.future_ownership_fences.transport===34&&m.future_ownership_fences.organization===38,"current fences");
 const tests=[...get("test_wrapper.py").matchAll(/^    def (test_\w+)\(/gm)].map(x=>x[1]);
 need(tests.length===22&&same(tests,m.required_test_names),"exact22 synthetic names, not executed");
 const native=project.command_contract;
 for(const[k,v]of Object.entries({source_compile_count:14,official_replay_count:14,literal_imported_audit_count:12,successful_command_count:41,fresh_output_file_count:52,address_space_bytes:8589934592,stack_bytes:67108864,file_wall_seconds:1200,cpu_soft_seconds:1200,cpu_hard_seconds:1201,term_seconds:10,reap_seconds:5,stream_limit_each_bytes:4194304,object_file_bytes:1073741824,object_total_bytes:2147483648,network_calls:0}))need(native[k]===v,"literal native policy "+k);
 const patterns={
 "policy.py":['"Duplicate JSON key"','os.O_NOFOLLOW','before.st_nlink == 1','"ownership_fences") == FENCES','"source_review") == source_pin','"input_review") == input_pin','"original_Actions_ZIP": 0','"active_7492_runs": 0','start <= now < end','7*3600','len(rows) == 56','len(project["modules"]) == 14','len(project["audits"]) == 12','"Insufficient genuine authority','len(objects) == 52','library-before.json','library-after.json'],
 "supervisor.py":['libc.prctl(36, 1','table[pid]["start"] == start','len(tracked) <= LIMITS["process_limit"]','start_new_session=True','preexec_fn=child_limits','receipt["true_returncode"] = process.poll()','signal.SIGTERM','signal.SIGKILL','os.waitpid(-1, os.WNOHANG)','"complete_streams"','"unexpected_descendants"','stream_limit <= 4*MIB','term_seconds <= 20','reap_seconds <= 5'],
 "runtime.py":['ssl.create_default_context()','self.count <= 3','signal.setitimer(signal.ITIMER_REAL, seconds)','opener.open(request, timeout=min(seconds, 45))','"Only the two fixed official runtime endpoints"','"Exact HTTP asset size"','mode="r|"','ignore_zeros=True','not member.issparse()','members <= 65536','total <= 8*GIB','member.size <= GIB','len(seen) < 64','"independent-single-link-copy"','process.wait(timeout=5) == 0','P.validate_asset(before, selected)','P.validate_asset(after, selected)','"Every library file has whole official archive provenance"','("Lean4Checker", "lean4checker")','source_before == source_after','"Complete fresh default checker custody"'],
 "driver.py":['P.validate_controls(','P.validate_context(','P.check_phase_time(','summary["tests"] = validate_tests','runtime["passed"]','native["passed"]','P.validate_verification(','catalog["complete"] is True','"All22 actual methods once in order"','Zero test errors failures skips','"source_unchanged"','listing["bytes"]+len(custody_raw)','listing["count"]+1','"original_Actions_requests": 0','"ref_writes": 0']
 };
 for(const[p,strings]of Object.entries(patterns))for(const s of strings)need(get(p).includes(s),"guard "+p+" "+s);
 const wf=get("workflow.yml");for(const s of ["timeout-minutes: 360","timeout-minutes: 330","timeout-minutes: 20","github.event.created == false","github.event.forced == false","github.event.before == '682d49d01b369983335b0ed353319161e884b9f0'","persist-credentials: false","include-hidden-files: true","if-no-files-found: error","compression-level: 0",m._identity||X.records["manifest.json"].identity.sha256])need(wf.includes(s),"workflow "+s);
 need((wf.match(/if: always\(\)/g)||[]).length===3,"always-run admission and both artifact steps");
 for(const role of ["SOURCE","INPUT","AUTHORITY"]){const token="__ROOT_"+role+"_SHA256__";need(wf.split(token).length===2,"exact render token "+role);}
 for(const role of["SOURCE","INPUT"])need(j("Root-"+role+".json").status==="DISABLED_UNBOUND","inert "+role);
 need(j("Root-AUTHORITY.json").enabled===false&&j("Root-AUTHORITY.json").not_before===null,"inert authority");
 const sourceTemplates={SOURCE:get("Root-SOURCE.json"),INPUT:get("Root-INPUT.json"),AUTHORITY:get("Root-AUTHORITY.json")};
 const synth=Object.fromEntries(Object.entries(sourceTemplates).map(([k,v])=>[k,JSON.parse(v)])),syntheticPin=H.pin("synthetic wrapper model only");
 synth.SOURCE.status="PASS_SOURCE";synth.SOURCE.SOURCE_packet=syntheticPin;synth.SOURCE.independent_review=syntheticPin;synth.SOURCE.issued_at="2026-01-01T00:00:00Z";
 synth.INPUT.status="PASS_INPUT";synth.INPUT.issued_at="2026-01-01T00:00:00Z";
 let genuine={SOURCE:JSON.stringify(synth.SOURCE),INPUT:JSON.stringify(synth.INPUT)};
 Object.assign(synth.AUTHORITY,{enabled:true,source_review:H.pin(genuine.SOURCE),input_review:H.pin(genuine.INPUT),ownership_receipts:{assembly:syntheticPin,transport:syntheticPin,organization:syntheticPin},not_before:"2026-01-01T00:00:00Z",expires_at:"2026-01-01T06:00:00Z"});
 genuine.AUTHORITY=JSON.stringify(synth.AUTHORITY);
 const base={templates:sourceTemplates,genuine,workflow_before:wf,current_SOURCE_pin:syntheticPin,independent_review_pin:syntheticPin,now:"2026-01-01T00:01:00Z"},render=new Function(get("render.js"))();
 let y=render(base,H);need(y.workflow.spans.length===3&&y.authority_issued_by_this_function===false,"pure renderer positive model");
 models.push({label:"Exact synthetic approved-input rendering",pass:true,qualification:"Pure JS synthetic data; no actual authority is issued or published."});
 const cases=[
 ["expired",q=>q.now="2026-01-02T00:00:00Z"],
 ["wrong source",q=>q.current_SOURCE_pin=H.pin("wrong")],
 ["altered template",q=>q.templates.SOURCE+=" "],
 ["altered workflow",q=>q.workflow_before+="\n"],
 ["missing receipt",q=>{const a=JSON.parse(q.genuine.AUTHORITY);a.ownership_receipts={};q.genuine.AUTHORITY=JSON.stringify(a);}],
 ["changed bounds",q=>{const a=JSON.parse(q.genuine.AUTHORITY);a.limits.verification_seconds=1;q.genuine.AUTHORITY=JSON.stringify(a);}],
 ["wrong control parent",q=>{const a=JSON.parse(q.genuine.AUTHORITY);a.expected_parent="0".repeat(40);q.genuine.AUTHORITY=JSON.stringify(a);}],
 ["wrong control pin",q=>{const a=JSON.parse(q.genuine.AUTHORITY);a.source_review=syntheticPin;q.genuine.AUTHORITY=JSON.stringify(a);}]
 ];
 for(const[label,mutate]of cases){const q=JSON.parse(JSON.stringify(base));mutate(q);let rejected=false;try{render(q,H);}catch(e){rejected=true;}need(rejected,"renderer rejects "+label);models.push({label,pass:rejected,qualification:"Pure JS model only"});}
 const c=j("correspondence.json");for(const pair of c.pairs){need(same(H.pin(pair.complete_before_utf8),pair.before)&&same(H.pin(pair.complete_after_utf8),pair.after),"full pair "+pair.label);let raw=H.utf8(pair.complete_before_utf8);
 const splice=(s,inverse)=>{const a=H.utf8(inverse?s.after_utf8:s.before_utf8),b=H.utf8(inverse?s.before_utf8:s.after_utf8),o=s.offset_utf8;need(o+a.length<=raw.length,"span bounds "+pair.label);for(let i=0;i<a.length;i++)if(raw[o+i]!==a[i])throw Error("span content "+pair.label);raw=concat([raw.subarray(0,o),b,raw.subarray(o+a.length)]);};
 for(const s of pair.spans)splice(s,false);need(same(H.identity(raw),pair.after),"whole forward "+pair.label);for(const s of [...pair.spans].reverse())splice(s,true);need(same(H.identity(raw),pair.before),"whole inverse "+pair.label);}
 const seed=j("seed-proof.json");need(seed.complete_workflows.length===17&&seed.parent==="682d49d01b369983335b0ed353319161e884b9f0","whole17 parent workflows");
 for(const r of seed.complete_workflows){need(same(H.pin(r.complete_utf8),r.identity),"parent workflow "+r.path);const a=r.complete_utf8.indexOf("\non:"),b=r.complete_utf8.indexOf("\npermissions:",a),s=r.complete_utf8.slice(a,b<0?a+1500:b);
 if(s.includes("\n  push:")){const branches=s.match(/branches:\s*\[([^\]]+)\]/);need(branches&&!branches[1].includes(seed.selected_branch),"seed excluded "+r.path);}else need(r.path==="retire-consolidated-branches.yml"&&r.complete_utf8.includes("if: \u0024{{ false }}"),"non-push inert retirement");}
 need(j("contract.json").commands.total===41&&j("contract.json").wrapper_tests.actual_result===null,"contract no runtime inference");
 need(j("recipe.json").actual_tree.complete_count===13&&j("recipe.json").actual_tree.paths.length===13,"complete controller13-path recipe");

 const previous=new Map(X.predecessor.records.map(r=>[r.path,r]));
 need(get("policy.py")===previous.get("policy.py").body.replace('FENCES = {"assembly": 31, "transport": 33, "organization": 37}','FENCES = {"assembly": 32, "transport": 34, "organization": 38}'),"only policy fence literals changed");
 need(same(m.limits,JSON.parse(previous.get("manifest.json").body).limits),"all resource and original/native limits unchanged");
 const job=wf.slice(0,wf.indexOf("    steps:"));
 need(!job.includes("runner.temp"),"job-level env has no runner context");
 const prefix=String.fromCharCode(36,123,123);
 for(const [name,value]of [["P196_WORK",prefix+" runner.temp }}/p196-isolated14-"+prefix+" github.run_id }}-"+prefix+" github.run_attempt }}"],["P196_BOOTSTRAP",prefix+" runner.temp }}/p196-isolated14-bootstrap-"+prefix+" github.run_id }}-"+prefix+" github.run_attempt }}"]]){
   need(wf.split("          "+name+": "+value+"\n").length===4,"same "+name+" expression at three using steps");
 }
 need(wf.includes("id: preflight")&&wf.includes("id: publication"),"explicit gate step identities");
 need(wf.includes("if: always() && steps.preflight.outcome == 'success'"),"publication cannot run unverified source");
 need(wf.includes("if: always() && steps.publication.outputs.publish_complete == 'true'"),"complete upload requires positive publication admission");
 need(wf.indexOf("Admit complete publication")<wf.indexOf("Preserve full original runtime archive"),"admission precedes full upload");
 const oldRuntime=previous.get("runtime.py").body,newRuntime=get("runtime.py"),guard='if __name__ == "__main__":';
 need(oldRuntime.slice(0,oldRuntime.indexOf(guard))===newRuntime.slice(0,newRuntime.indexOf(guard)),"all runtime functions literal");
 need(newRuntime.endsWith('        exit_code = 1\n    sys.exit(exit_code)\n')&&newRuntime.includes('        exit_code = main()\n'),"success exit occurs outside handler");
 need(!newRuntime.includes('sys.exit(main())'),"successful SystemExit cannot be intercepted");
 function methods(text){const starts=[...text.matchAll(/^    def (test_\w+)\(/gm)];const map=new Map();for(let i=0;i<starts.length;i++){const end=i+1<starts.length?starts[i+1].index:text.indexOf('\nif __name__',starts[i].index);map.set(starts[i][1],text.slice(starts[i].index,end));}return map;}
 const oldMethods=methods(previous.get("test_wrapper.py").body),newMethods=methods(get("test_wrapper.py"));
 let literal=0;for(const[name,body]of oldMethods){const n=Number(name.slice(5,7));if(![13,18,20].includes(n)){need(newMethods.get(name)===body,"literal owned method "+name);literal++;}else need(newMethods.get(name)!==body,"focused changed owned method "+name);}
 need(literal===19&&oldMethods.size===22&&newMethods.size===22,"exact22 names19 literal methods");
 for(const text of ['ast.get_source_segment(source, entry)','("success", "return 0", 0)','("nonzero", "return 7", 7)','"raise ValueError(\'synthetic\')"','patch.dict(S.LIMITS, {"process_limit": 0})','bounded["true_returncode"]','bounded["cleanup_census_error"]','patch.dict(D.P.LIMITS, {"evidence_bytes": 2})','self.assertEqual(payload.read_bytes(), b"abc")','contextlib.redirect_stdout(io.StringIO())'])need(get("test_wrapper.py").includes(text),"focused regression "+text);
 for(const text of ['def cleanup_view():','return None, living','table, living = cleanup_view()','os.killpg(process.pid, number)','tracked[(process.pid, initial["start"])] = initial','table is not None and not living','need(len(tracked) < LIMITS["process_limit"]'])need(get("supervisor.py").includes(text),"bounded fallback "+text);
 const driver=get("driver.py");
 for(const text of ['def admit_publication(work, bootstrap):','"publish_complete": False','"payload_deleted": False','"complete_custody_claim": False','result["evidence"]["count"]+result["bootstrap"]["count"]+1','result["evidence"]["bytes"]+result["bootstrap"]["bytes"]+len(raw)','bootstrap/"publication-admission.json"','"GITHUB_OUTPUT"','return 0 if result["publish_complete"] else 1','sys.argv[1] == "--publication"'])need(driver.includes(text),"publication boundary "+text);
 need(!/unlink\(|rmtree\(/.test(driver),"failed publication never deletes payload");
 return{schema:"p196.isolated14.author-static-checks.v1",status:"PASS_STATIC_ONLY",checks,check_count:checks.length,qualified_JS_models:models,Python_execution:null,native_execution:null,authority:null,ref_mutations:0,original_requests:0};
};