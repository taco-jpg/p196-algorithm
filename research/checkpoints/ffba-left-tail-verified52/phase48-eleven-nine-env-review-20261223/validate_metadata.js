// Independent static metadata/API validation. No Lean, object, archive, native or scalar-search execution.
function validatePhase48Peer(files, input, H) {
 const checks=[], ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>({sha256:H.sha256(t),bytes:H.utf8(t).length,git_blob:H.gitBlobOfText(t,H.utf8)});
 const imports=t=>Array.from(t.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]);
 const src=files["RootEightPhaseFortyEightElevenNineExclusion.lean"];
 const manifest=JSON.parse(files["manifest.json"]),binding=input.author_binding;
 const core=JSON.parse(files["authority/accepted580_core.json"]);
 const deps=JSON.parse(files["accepted_dependency_bindings.json"]),apis=JSON.parse(files["api_contracts.json"]);
 const headers=JSON.parse(files["complete_headers.json"]),registry=JSON.parse(files["registry.json"]);
 const closure=JSON.parse(files["accepted_import_closure.json"]);
 ck("author actual commit",input.actual_commit.sha==="8c99b8de174c606630deec8f60d0d625761cfe4a");
 ck("author actual tree",input.actual_commit.tree==="8b0c8f8e0f615b943fe346b66a64ba4e2cc67082");
 ck("author sole parent",eq(input.actual_commit.parents,["71daaaf8e641bd1c5eaa8d11611609dfbe26ca0a"]));
 ck("twenty-nine actual additions",input.actual_commit.files.length===29 && input.actual_commit.files.every(x=>x.status==="added"&&x.deletions===0));
 ck("complete author file set",Object.keys(files).length===29&&binding.files.length===29);
 let total=0;
 for(const r of binding.files){
   const p=pin(files[r.path]),a=input.actual_commit.files.find(x=>x.filename===binding.prefix+"/"+r.path);
   total+=p.bytes;
   ck("exact body "+r.path,p.sha256===r.sha256&&p.bytes===r.bytes&&p.git_blob===r.git_blob);
   ck("actual leaf "+r.path,a&&a.sha===p.git_blob);
 }
 ck("aggregate author bytes",total===982181&&binding.total_bytes===total);
 ck("exact source",eq(pin(src),{sha256:"5b06396ce03c0497d185dafbaa490eeacccc227b3eddff42b4c3295020ea2eab",bytes:7171,git_blob:"3f17017557f311b7c5a5aac1a349a40f095aad2f"}));
 ck("manifest exact",pin(files["manifest.json"]).sha256==="71810cc746d9bc719baf3164a75f425b03ce807ba1e8b7c0dcedb6c6a1c9ffa1");
 ck("manifest file set",manifest.files.length===28&&!manifest.files.some(x=>x.path==="manifest.json"));
 for(const r of manifest.files) ck("manifest "+r.path,pin(files[r.path]).sha256===r.sha256&&pin(files[r.path]).bytes===r.bytes);
 ck("single accepted direct import",eq(imports(src),["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion"]));
 ck("exact three headers",headers.length===3&&(src.match(/^theorem /gm)||[]).length===3);
 const auditNames=Array.from(src.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
 ck("three exact audits",eq(auditNames,["phase48_eleven_nine_factor","phase48_eleven_nine_following_zero","returning_phase48_eleven_nine_exclusion"]));
 ck("three full endpoint records",registry.endpoints.length===3&&registry.source_sha256===pin(src).sha256);
 for(const h of headers){
   ck("complete header "+h.name,src.includes(h.header)&&h.header.endsWith(":=")&&h.private===false);
   ck("registry header "+h.name,registry.endpoints.some(x=>x.name===h.name&&x.header===h.header&&x.audit_name===h.name));
 }
 for(const s of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
   ck("fixed option "+s,src.split("\n").includes(s));
 ck("bounded namespace explicit",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ck("no placeholders or extra proof admissions",!/\b(sorry|admit|native_decide|unsafe)\b/.test(src)&&!/^axiom\s/m.test(src));
 ck("historical accepted580 exact",core.accepted_count===580&&core.pairs.length===580&&pin(files["authority/accepted580_core.json"]).sha256==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0");
 ck("eight exact accepted suppliers",deps.length===8&&new Set(deps.map(x=>x.module)).size===8);
 const suppliers={};
 for(const d of deps){
   const p="support/"+d.module.replace(/\./g,"/")+".lean",t=files[p],pinned=pin(t),q=core.pairs[d.core580_index];
   suppliers[d.module]={text:t,record:d};
   ck("supplier source "+d.module,pinned.sha256===d.source_sha256&&pinned.bytes===d.bytes&&pinned.git_blob===d.git_blob);
   ck("supplier accepted tuple "+d.module,q&&q.module===d.module&&q.source_sha256===d.source_sha256&&q.object_sha256===d.object_sha256&&eq(q.imports,d.imports));
   ck("supplier source imports "+d.module,eq(imports(t),d.imports));
 }
 ck("fourteen full API contracts",apis.length===14);
 for(const r of apis){
   const s=suppliers[r.module];
   ck("full API "+r.name,s&&s.text.includes(r.text)&&H.sha256(r.text)===r.sha256&&s.record.source_sha256===r.source_sha256&&s.record.git_blob===r.source_git_blob);
 }
 const byModule=new Map(core.pairs.map(x=>[x.module,x])),seen=new Set(),external=new Set(),missing=new Set();
 function visit(m){if(!m.startsWith("P196.")){external.add(m);return;}if(seen.has(m))return;const r=byModule.get(m);if(!r){missing.add(m);return;}seen.add(m);r.imports.forEach(visit);}
 imports(src).forEach(visit);
 ck("accepted-only P196 import closure",seen.size===244&&missing.size===0&&closure.accepted_module_count===244&&closure.missing_p196_imports.length===0);
 ck("exact closure module set",eq([...seen].sort(),[...closure.accepted_modules].sort()));
 ck("exact external imports",eq([...external].sort(),[...closure.external_imports].sort()));
 ck("closure historical core and direct imports",closure.accepted_core_count===580&&closure.accepted_core_sha256===pin(files["authority/accepted580_core.json"]).sha256&&eq(closure.direct_imports,imports(src)));
 const h12=apis.find(x=>x.name==="Head12CompleteTrace").text.split(":=")[1].split("∧").map(x=>x.trim());
 const h50=apis.find(x=>x.name==="FiftyHeadTrace").text.split(":=")[1].split("∧").map(x=>x.trim());
 ck("physical source trace projection",h12.length===11&&h12[5]==="FortySixFiftyTrace Q"&&src.includes("have htrace := hkeep.2.2.2.2.2.1"));
 ck("actual head4 guard projection",h50.length===7&&h50[5]==="((Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1)"&&src.includes("hhead.2.2.2.2.2.1 hnew.1"));
 const oldApi=apis.find(x=>x.name==="returning_phase50_head_exclusions").text;
 ck("full prior conclusion retained",oldApi.includes("Head12CompleteTrace Q ∧ FiftyHeadTrace Q")&&headers[2].header.includes("Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧")&&src.includes("refine ⟨hkeep,hhead,?_⟩"));
 for(const fragment of [
   "List.zipWith (·+·) (digits N 1++[2+exitCarry N 1])",
   "(((9+exitCarry N.reverse 0)%10)::(digits N.reverse 0).reverse)",
   "4::(1+exitCarry (9::N).reverse 0)::elevenNineResidual N",
   "phase48Prefix (11::9::N)=A++[4]",
   "have hbad : 1+exitCarry (9::N).reverse 0=0",
   "have hbad : 1+exitCarry (9::N).reverse 0=4",
   "have hb : b=1+exitCarry (9::N).reverse 0",
   "have hq : (b+exitCarry T.reverse 0)/10=0",
   "exitCarry (b::T).reverse 0=0",
   "(congrArg phase48Prefix hwhole).symm.trans h48map",
   "(Q 48).tail.tail (Q 49) hN hb49 hmap",
   "(hnew.2.symm.trans hone)"
 ])ck("complete boundary/port "+fragment,src.includes(fragment));
 ck("two explicit reverse-cons membership transports",(src.match(/\(fun x hx => h9N x \(List\.mem_reverse\.mp hx\)\)/g)||[]).length===2);
 ck("explicit final suffix membership transport",src.includes("(fun x hx => hT x (List.mem_reverse.mp hx))"));
 ck("observed other-module simp pattern absent",!src.includes("(by simpa [bounded] using h9N)"));
 const delta=JSON.parse(files["history/zero_add_preflight_delta.json"]),old=files["history/RootEightPhaseFortyEightElevenNineExclusion_pre_zero_add.lean.txt"];
 ck("preflight predecessor exact",pin(old).sha256===delta.before_source.sha256&&pin(old).git_blob===delta.before_source.git_blob&&pin(old).bytes===7158);
 ck("one-site preflight inverse",src.split(delta.after_text).length===2&&old.split(delta.before_text).length===2&&src.replace(delta.after_text,delta.before_text)===old);
 ck("preflight adds only zero_add",delta.after_text===delta.before_text.replace("List.zipWith_cons_cons,","List.zipWith_cons_cons,Nat.zero_add,")&&delta.observed_compiler_failure===false&&delta.native_calls===0);
 for(const h of headers)ck("unchanged preflight header "+h.name,old.includes(h.header));
 ck("actual Nat.zero_add defining source",files["standard_sources/Init_Data_Nat_Basic.lean.txt"].includes("protected theorem zero_add : ∀ (n : Nat), 0 + n = n"));
 ck("actual reduceAdd source retained",files["standard_sources/Lean_Meta_Tactic_Simp_BuiltinSimprocs_Nat.lean.txt"].includes("builtin_dsimproc [simp, seval] reduceAdd"));
 const av=JSON.parse(files["author_validation/validation.json"]),execution=JSON.parse(files["author_validation/execution.json"]);
 ck("separate original164 author checks preserved",av.status==="PASS"&&av.checks_passed===164&&av.checks_failed===0&&execution.checks_passed===164);
 for(const key of ["script","input","report"])ck("author saved "+key+" pin",pin(files[execution[key].path]).sha256===execution[key].sha256);
 ck("every readback exact",input.readbacks.length===29&&input.readbacks.every(x=>x.exact));
 return {schema:"p196-independent-source-data-review/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,
   failed:checks.filter(x=>!x.pass),checks,method:"Pure source/hash/API/import-metadata checks; mathematical review recorded separately.",
   compiler_calls:0,checker_calls:0,native_process_calls:0,proof_replays:0,object_reads:0,archive_reads:0,scalar_enumeration_calls:0,ref_mutations:0};
}
