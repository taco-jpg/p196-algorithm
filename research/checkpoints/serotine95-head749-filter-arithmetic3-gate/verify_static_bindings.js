function checkFilterArithmetic(input, U, G) {
 const checks=[]; const add=(name,pass,details=null)=>checks.push({name,pass:!!pass,details}); const P=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b)}}; const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function literal(original, revised, patches,label){let text=original;for(const p of patches){const offsets=[];for(let i=text.indexOf(p.before);i>=0;i=text.indexOf(p.before,i+p.before.length))offsets.push(i);add(label+" forward "+p.id,same(offsets,p.sequential_offsets)&&offsets.length===p.occurrences);for(let i=offsets.length-1;i>=0;i--)text=text.slice(0,offsets[i])+p.after+text.slice(offsets[i]+p.before.length);}add(label+" whole forward",text===revised);for(const p of [...patches].reverse()){for(let i=p.sequential_offsets.length-1;i>=0;i--){const n=p.sequential_offsets[i]+i*(p.after.length-p.before.length);add(label+" inverse occurrence "+p.id+" "+i,text.slice(n,n+p.after.length)===p.after);text=text.slice(0,n)+p.before+text.slice(n+p.after.length);}}add(label+" whole inverse",text===original);}
 literal(input.oldController,input.controller,input.controllerPatches,"controller"); literal(input.oldWorkflow,input.workflow,input.workflowPatches,"workflow");
 function spans(t,pattern){const mm=[...t.matchAll(pattern)];return Object.fromEntries(mm.map((m,i)=>[m[1],t.slice(m.index,i+1<mm.length?mm[i+1].index:(t.indexOf('\nif __name__',m.index)>=0?t.indexOf('\nif __name__',m.index):t.length))]));}
 const old=spans(input.oldController,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm),now=spans(input.controller,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm),allowed=["load_scope","bind_control_review","preflight","NativeGate","collect"];
 add("top-level declaration inventory unchanged",same(Object.keys(old),Object.keys(now)));
 const blocks=Object.keys(old).map(name=>{const eq=old[name]===now[name];add("protected top-level "+name,eq||allowed.includes(name));return {name,baseline:P(old[name]),revised:P(now[name]),byte_identical:eq,case_changed:!eq};});
 const om=spans(old.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm),nm=spans(now.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm);
 add("seven native methods retained",Object.keys(om).length===7&&same(Object.keys(om),Object.keys(nm)));
 const methods=Object.keys(om).map(name=>{const eq=om[name]===nm[name];add("protected native method "+name,eq||["direct_dependencies","execute"].includes(name));return {name,baseline:P(om[name]),revised:P(nm[name]),byte_identical:eq};});
 add("strict stage body exactly unchanged",om.stage===nm.stage);
 add("old project branches in direct_dependencies retained",nm.direct_dependencies.endsWith(om.direct_dependencies.slice(om.direct_dependencies.indexOf('            if module in self.bound["dependencies"]'))));
 const std='7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1';
 add("Std fixed-runtime identity",nm.direct_dependencies.includes(std)&&nm.direct_dependencies.includes('Path(self.lean).parent.parent/"lib/lean"/module_path("Std",".olean")')&&nm.direct_dependencies.includes('assert item["path"]==str(path)'));
 add("Std lookup unique, checked and continued",nm.direct_dependencies.includes('assert len(originals)==1')&&nm.direct_dependencies.includes('check(path,item["sha256"])')&&nm.direct_dependencies.includes('                continue\n'));
 add("runtime identity checked before direct dependencies",nm.stage.indexOf("self.require_integrity()")<nm.stage.indexOf("self.direct_dependencies(target)")&&nm.require_integrity.includes('for item in self.bound["standard_imports"]: check(item["path"],item["sha256"])'));
 add("original Std pin in unchanged closure",input.closure.standard_imports.filter(x=>x.module==="Std").length===1&&input.closure.standard_imports.find(x=>x.module==="Std").sha256===std);
 add("old seven closure identities unchanged",same(input.project.old_modules,input.oldProject.old_modules)&&input.project.old_modules.length===7);
 add("new project nodes exactly source imports",same(input.project.new_modules,input.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 add("two new modules three endpoints six stages seven old",input.scope.new_module_count===2&&input.scope.new_endpoint_count===3&&input.scope.new_native_stages===6&&input.scope.old_module_count===7);
 add("old execution counts zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>input.scope[k]===0));
 add("scope inactive with genuine null fields",input.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>input.scope[k]===null));
 add("original fifty-nine grafts retained",input.originalBindings.grafts.length===59&&input.originalBindings.original_payload_downloads===0);
 add("four former targets excluded",input.oldScope.targets.every(t=>!input.targets.some(n=>n.module===t.module)));
 add("no pending physical or actual target",input.targets.every(t=>!/(?:Physical|Actual196FifthTuple34)$/.test(t.module)));
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 add("complete target descriptor",U.sha256(U.utf8encode(canonical(input.targets)))===input.descriptor);
 const typeEntries=[];
 input.targets.forEach((t,i)=>{
  const item=input.material[i],source=item.source.content,audit=item.audit.content,review=JSON.parse(item.review.content);
  add("target "+i+" exact source pin",same(P(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  add("target "+i+" exact audit pin",same(P(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  add("target "+i+" authentic review pin",same(P(item.review.content),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  add("target "+i+" complete exact review schema",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&same(review.blockers,[]));
  add("target "+i+" original source identity",review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&same(review.endpoints,t.endpoints));
  for(const role of ["source","audit"]){const e=review[role];add("target "+i+" review "+role+" exact origin",e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&e.bytes===t[role+"_bytes"]&&e.sha256===t[role+"_sha256"]&&e.git_blob_sha1===t[role+"_git_blob"]);}
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  add("target "+i+" actual imports",same(imports(source),t.imports)&&same(imports(audit),[t.module]));
  add("target "+i+" source and audit qualified axiom inventory",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints)&&same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
  const pub={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){pub[t.module+"."+m[1]]=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)).trim();}
  const examples=[...audit.matchAll(/^example\b/gm)],exp={};examples.forEach((m,k)=>{exp[t.endpoints[k]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)).trim();});
  add("target "+i+" full public and expanded types exact",same(pub,review.full_public_types)&&same(exp,review.full_expanded_types)&&same(pub,exp)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  add("target "+i+" exact endpoint counts",Object.keys(pub).length===t.endpoints.length&&examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
  for(const name of t.endpoints)typeEntries.push({endpoint:name,full_type:pub[name],bytes:U.utf8encode(pub[name]).length,source_and_audit_equal:true});
 });
 add("all three full inventory entries match",typeEntries.length===3&&same(typeEntries.map(x=>x.full_type),input.inventory.types.map(x=>x.full_public_type)));
 add("scalar review metadata-only successor inverse",input.scalarSuccessor.replace('  "native_acceptance": false,\n',"")===input.scalarOriginal);
 for(const s of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200'])add("strict constant "+s,input.controller.includes(s)&&input.oldController.includes(s));
 for(const s of ["ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200",'taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200','timeout-minutes: 40','KERNEL_REPLAY_JOBS: "1"'])add("workflow resource "+s,input.workflow.includes(s)&&input.oldWorkflow.includes(s));
 add("workflow activation branch unchanged",input.workflow.includes("branches: [research/serotine95-mixed-prefix-20261224]"));
 const p=input.controllerPatches.find(x=>x.id==="same-generic-review-parser-for-two-new-targets");
 add("generic original source review checks unchanged",p.before.slice(p.before.indexOf('            assert reviewed["schema"]=="p196-independent-source-api-review-v1"')).replace(/^    /gm,"")===p.after.slice(p.after.indexOf('        assert reviewed["schema"]=="p196-independent-source-api-review-v1"')));
 add("protected original adapter pin retained",input.controller.includes('ADAPTER_SHA="728ba3a199d6aa506a8d4cb83e15c3902930156197f1cac152dfc05f0e00d1dd"')&&input.controller.includes("ADAPTER_BYTES=17907"));
 return {schema:"p196-r95-head749-filter-arithmetic-static-compatibility-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blocks,methods,full_types:typeEntries,controller:P(input.controller),workflow:P(input.workflow),native_invocations:0,source_reviews_repeated:0};
}
