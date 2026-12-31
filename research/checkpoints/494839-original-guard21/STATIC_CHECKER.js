function verifyGuard21(input,texts,H){
const checks=[],same=(a,b)=>JSON.stringify(normal(a))===JSON.stringify(normal(b));
function normal(x){return Array.isArray(x)?x.map(normal):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normal(x[k])])):x}
function check(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id)}
function pin3(p){return {git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}}
const verified=new Set();
function textPin(p){check("text-present:"+p.git_blob,typeof texts[p.git_blob]==="string");if(!verified.has(p.git_blob)){check("text-identity:"+p.git_blob,same(H.textPin(texts[p.git_blob]),pin3(p)));verified.add(p.git_blob)}return texts[p.git_blob]}
function raw(k){return textPin(input.references[k])}
function data(k){return JSON.parse(raw(k))}
function at(x,p){return p.reduce((v,k)=>v[k],x)}
function functions(src){const a=[...src.matchAll(/^(?:def|class) [A-Za-z_][A-Za-z_0-9]*[(:]/gm)],o={};for(let i=0;i<a.length;i++){const n=a[i][0].replace(/^(def|class) /,"").replace(/[(:]$/,"");o[n]=src.slice(a[i].index,i+1<a.length?a[i+1].index:src.indexOf("\nif __name__",a[i].index))}return o}
const m=data("manifest"),s=data("selection"),a=data("authority"),g=data("graph"),d=data("descriptor"),c=data("catalogue"),b=data("bundle"),types=data("types"),o=data("owner"),ctx=data("consumption"),prior=data("prior_consumption"),batch=data("actual_batch"),adopt=data("actual_adoption");
check("fixed-counts",same(m.counts,input.expected_counts));check("authority-disabled",a.status==="DISABLED_PREPARATION"&&a.execution_authorized===false);
for(const k of ["selection","counts","limits","guard20_snapshot","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","prior_carrier_catalog","current_owner_overlay","workflow_path","activation_path"])check("authority:"+k,same(a[k],m[k]));
check("selection-literal",same(Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k)))));
check("runtime-limits",same(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));check("four-targets",m.build_order.length===4&&b.rows.length===4&&types.modules.length===4&&types.rows.length===26);
check("provider-count",d.rows.length===24&&c.rows.length===24);check("provider-native",d.rows.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length===22);check("provider-bytes",d.rows.reduce((n,r)=>n+r.object.bytes,0)===29846296);
check("graph-providers",same(g.providers,d.rows.map(r=>Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,r[k]])))));
check("graph-selected",same(g.selected,m.build_order.map(r=>Object.fromEntries(["index","module","source","imports"].map(k=>[k,r[k]])))));
check("owners",same(o.provider_owners,g.providers)&&same(o.selected_owners,g.selected)&&same(o.guard20_adoption,d.root_adoption));
const seen=new Set(["Std","Lean"]);for(const r of [...g.providers,...g.selected]){check("topology:"+r.module,!seen.has(r.module)&&r.imports.every(n=>seen.has(n)));seen.add(r.module)}
const all=new Map([...g.providers,...g.selected].map(r=>[r.module,r])),reached=new Set();function visit(n){if(["Std","Lean"].includes(n)||reached.has(n))return;check("import:"+n,all.has(n));reached.add(n);all.get(n).imports.forEach(visit)}m.build_order.forEach(r=>visit(r.module));check("exact-cone",reached.size===28&&reached.size===all.size);
const expectedTypes=[11,3,8,4],expectedAudits=[6,3,6,3],names=x=>x.split("\n").filter(v=>v.startsWith("#print axioms ")).map(v=>v.slice(14));
for(const[i,t]of m.build_order.entries()){
const source=textPin(t.source),dr=textPin(t.public_type_audit.source),api=JSON.parse(textPin(t.author_api)),peer=JSON.parse(textPin(t.independent_peer)),db=t.driver_authority,binding=t.source_authority_binding,driverPeer=JSON.parse(textPin(db.independent_peer));
check("source-peer:"+i,same(pin3(at(api,binding.api_source_path)),t.source)&&same(pin3(at(peer,binding.peer_source_path)),t.source)&&peer.status===binding.peer_status);
check("driver-peer:"+i,same(pin3(at(driverPeer,db.peer_driver_path)),t.public_type_audit.source)&&driverPeer.status===db.peer_status&&same(pin3(at(api,db.api_driver_path)),t.public_type_audit.source)&&(db.api_driver_text_path===null||at(api,db.api_driver_text_path)===dr));
check("whole-bundle:"+i,b.rows[i].full_source===source&&b.rows[i].full_driver===dr&&same(b.rows[i].driver,t.public_type_audit));
check("source-options:"+i,same(source.split("\n").filter(v=>v.startsWith("set_option ")),t.options));
check("source-audits:"+i,same(names(source),t.literal_ordered_audits)&&same(names(source).map(n=>n.includes(".")?n:t.audit_namespace+"."+n),t.audits));
check("driver-audits:"+i,same(names(dr),t.public_type_audit.literal_ordered_audits)&&same(names(dr).map(n=>n.includes(".")?n:t.audit_namespace+"."+n),t.audits));
check("exact-type-count:"+i,t.public_type_count===expectedTypes[i]&&t.audits.length===expectedAudits[i]&&(dr.match(/^example\b/gm)||[]).length===expectedTypes[i]);
check("source-no-bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(source));check("driver-no-bypass:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dr));
const decls=at(api,t.type_authority.declarations_path).filter(x=>x.visibility==="public"),rows=types.rows.filter(x=>x.source_index===i);check("all-public:"+i,rows.length===decls.length&&rows.length===t.public_type_count);
for(const[j,r]of rows.entries()){const dec=decls[j],path=r.api_declaration_locator.match(/[A-Za-z_][A-Za-z0-9_]*|[0-9]+/g).map(x=>/^[0-9]+$/.test(x)?Number(x):x);
check("declaration:"+i+":"+j,same(at(api,path),dec)&&r.qualified_name===dec.qualified_name&&r.complete_source_header===dec.full_header&&r.complete_source_type===dec.full_type);
check("example:"+i+":"+j,dr.includes(r.complete_imported_example)&&r.complete_imported_example.startsWith("example")&&r.complete_imported_example.includes(r.qualified_name)&&r.complete_imported_example.includes(r.imported_example_header)&&source.includes(r.complete_source_header));
check("type-pins:"+i+":"+j,same(r.source,t.source)&&same(r.driver,t.public_type_audit.source)&&same(r.api,t.author_api));
}}
check("consumed-size",prior.count===915&&ctx.count===921&&new Set(ctx.excluded_source_ids).size===921);
check("all-six-entered",same(ctx.entered_guard20.map(r=>r.index),[0,1,2,3,4,5])&&same(ctx.entered_guard20.map(r=>r.status),["PASS","PASS","REJECTED","REJECTED","PASS","PASS"])&&batch.uninvoked.length===0&&ctx.guard20_uninvoked.length===0);
check("exact-consumed-extension",same(ctx.excluded_source_ids,[...prior.excluded_source_ids,...batch.results.map(r=>r.source.git_blob)]));
for(const r of ctx.entered_guard20){const marker=JSON.parse(textPin(r.consumed.pin)),started=JSON.parse(textPin(r.started.pin));check("entry:"+r.index,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&same(pin3(marker.target.source),r.source)&&same(pin3(started.source),r.source)&&started.new_guard_source_compiler_invocations===1&&started.dependency_cache_compiler_invocations===0)}
check("fresh-identities",m.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
const code=raw("controller"),old=raw("parent_controller"),parts=functions(code),parent=functions(old),changed=new Set(["validate_inputs","restore_guard19_subset","main","finalize_prior_cloud_inventory","activation_guard"]);
for(const[name,body]of Object.entries(parent))if(!changed.has(name))check("literal-function:"+name,parts[name]===body);
check("activation-path-only",parts.activation_guard===parent.activation_guard.replace('"original-guard20-ACTIVATE.json"','"original-guard21-ACTIVATE.json"'));
check("literal-failure-tail",code.slice(code.indexOf("\nif __name__"))===old.slice(old.indexOf("\nif __name__")));
check("reviewed-restorer-literal",code.includes(raw("restorer")));check("validation-component",code.includes(raw("validation")));check("main-component",code.includes(raw("main")));check("finalizer-component",code.includes(raw("finalizer")));
check("disabled-controller",code.includes('PLAN_STATUS="DISABLED_PREPARATION"'));
check("current-fresh-origin",parts.main.includes('"origin":"ORIGINAL_GUARD21_SOURCE_BUILD"')&&!parts.main.includes("ORIGINAL_GUARD20_SOURCE_BUILD"));
check("template-inert",data("template").status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&data("template").stage_commit===null);
check("all-prior-no-replay",a.restored_provider_compiler_invocations===0&&a.prior_imported_type_audit_reexecutions===0&&a.old_archive_downloads===0&&a.old_original_endpoint_requests===0);
function invert(name,v){let before=textPin(v.parent),after=textPin(v.current),f=before;for(const op of v.operations){check(name+":forward-region",f.slice(op.offset,op.offset+op.before.length)===op.before);f=f.slice(0,op.offset)+op.after+f.slice(op.offset+op.before.length)}check(name+":whole-forward",f===after);let r=after;for(const op of [...v.operations].reverse()){check(name+":reverse-region",r.slice(op.offset,op.offset+op.after.length)===op.after);r=r.slice(0,op.offset)+op.before+r.slice(op.offset+op.after.length)}check(name+":whole-reverse",r===before)}
for(const k of ["controller_inverse","workflow_inverse","restorer_inverse","validation_inverse","main_inverse","finalizer_inverse"])invert(k,data(k));
for(const f of data("data_inverse").files)invert("data:"+f.name,{parent:f.parent,current:f.current,operations:[f.operation]});
check("root-only-authority",a.owner==="Root"&&a.execution_authorized===false);
return {schema:"P196_GUARD21_AUTHOR_STATIC_CHECKS_V1",status:"STATIC_TEXT_AND_DATA_COMPARISONS_ONLY",checks,counts:{comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass).length,unique_text_inputs:verified.size},source_provider_type_controller_invocations:0,original_endpoint_requests:0,binary_or_archive_acquisitions:0};
}
