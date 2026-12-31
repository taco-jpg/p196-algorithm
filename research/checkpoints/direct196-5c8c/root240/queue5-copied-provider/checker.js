function checkComponent(inputs,H){
const I=inputs.fixture_artifacts,checks=[];
const check=(name,value)=>checks.push({name,pass:!!value});
const D=JSON.parse(inputs.delta.body);
let f=inputs.original_function.body;
for(const e of D.edits){check("forward occurrence "+e.index,f.split(e.old).length-1===e.occurrences);f=f.split(e.old).join(e.new);}
check("forward complete function",f===inputs.candidate_function.body);
for(const e of [...D.edits].reverse()){check("inverse occurrence "+e.index,f.split(e.new).length-1===e.occurrences);f=f.split(e.new).join(e.old);}
check("inverse complete original",f===inputs.original_function.body);
const P=JSON.parse(I.selected_plan.body),old=JSON.parse(I.provider_plan.body),base=JSON.parse(I.queue_ready.body),C=JSON.parse(I.config.body),S=JSON.parse(I.selection.body);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pk=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const common=Object.keys(old.providers).filter(m=>m in P.providers);
check("original providers88",Object.keys(old.providers).length===88);
check("original context191",base.context_files.length===191&&new Set(base.context_files.map(x=>x.path)).size===191);
check("current exact intersection87",common.length===87);
check("only original finite absent",eq(Object.keys(old.providers).filter(m=>!(m in P.providers)),["P196.Direct196Overflow.COneAOneFiveParentFinite"]));
for(const [m,p] of Object.entries(old.providers)){
const xs=base.restored_accepted_objects.filter(x=>x.module===m);check(m+":unique",xs.length===1);const x=xs[0];
check(m+":source",x.source_git_blob===p.source.git_blob&&x.source_identity.bytes===p.source.bytes&&x.source_identity.sha256===p.source.sha256&&x.source_identity.permissions===292);
check(m+":object",x.object_git_blob===p.object.git_blob&&x.bytes===p.object.bytes&&x.sha256===p.object.sha256&&x.permissions===292);
check(m+":no replay",x.provider_compilation_or_replay===false);
check(m+":original config",eq(C.provider_basis.providers[m],{source:p.source,object:p.object}));
if(m in P.providers){const q=P.providers[m];check(m+":selected source/object/import",eq(pk(p.source),pk(q.source))&&eq(pk(p.object),pk(q.object))&&eq(p.imports,q.imports));
for(const k of ["audit","imported_audit","contracts","theorem_endpoints","definition_endpoints"])check(m+":public "+k,eq(p[k],q[k]));}}
for(const [role,count] of [["leaf_e2d2",87],["leaf_c29",88],["leaf_002",89]]){
const R=JSON.parse(I[role].body),xs=R.restored_accepted_objects,matched=xs.filter(x=>x.module in P.providers);
check(role+":unique rows",new Set(xs.map(x=>x.module)).size===xs.length);check(role+":intersection",matched.length===count);
check(role+":metadata only",eq(xs.filter(x=>!(x.module in P.providers)).map(x=>x.module).sort(),["P196.Direct196Overflow.COneAOneFiveParentActual","P196.Direct196Overflow.COneAOneFiveParentFinite"]));
for(const x of matched){const p=P.providers[x.module],imports=old.providers[x.module]?.imports||S.targets.find(y=>y.module===x.module).spec.source_imports;
check(role+":"+x.module+":pair imports",x.source_git_blob===p.source.git_blob&&x.source_identity.bytes===p.source.bytes&&x.source_identity.sha256===p.source.sha256&&x.object_git_blob===p.object.git_blob&&x.bytes===p.object.bytes&&x.sha256===p.object.sha256&&x.provider_compilation_or_replay===false&&eq(p.imports,imports));}}
for(const [role,a]of Object.entries(I))check("fixture hash:"+role,eq(H.pin(a.body),a.pin));
const T=inputs.tests.body;
check("fourteen declared Python regressions",(T.match(/    def test\d+/g)||[]).length===14);
check("no binary fixture role",!Object.keys(I).some(x=>/accepted_object|work_object/.test(x)));
return {schema:"P196_QUEUE5_QUEUE3_COMPONENT_AUTHOR_COMPARISONS_V1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_METADATA_COMPARISONS":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass).length,comparisons:checks,python14:"NOT_RUN",native_calls:0,provider_replays:0,object_acquisitions:0};
}
return checkComponent;
