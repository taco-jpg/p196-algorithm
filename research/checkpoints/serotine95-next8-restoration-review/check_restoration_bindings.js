function reviewRestorationBindings(i,H){
const checks=[];function ck(name,ok,details=null){checks.push({name,pass:!!ok,details:ok?null:details});}
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
const mapsEqual=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const stable=x=>JSON.stringify(x);const equal=(a,b)=>stable(a)===stable(b);const pair=x=>({bytes:x.bytes,sha256:x.sha256});
const u104=i.unions[104],u110=i.unions[110],u111=i.unions[111],u114=i.unions[114],p6=i.plan6,p3=i.plan3;
for(const n of [104,110,111,114]){const u=i.unions[n];ck("complete "+n+" unique ordered provider rows",u.provider_count===n&&u.source_object_files===2*n&&u.providers.length===n&&new Set(u.order).size===n&&equal(u.order,u.providers.map(r=>r.module)));}
ck("literal104 retained through110",equal(u110.providers.slice(0,104),u104.providers)&&equal(u110.order.slice(0,104),u104.order));
ck("literal110 retained through111",equal(u111.providers.slice(0,110),u110.providers)&&equal(u111.order.slice(0,110),u110.order));
ck("literal111 retained through114",equal(u114.providers.slice(0,111),u111.providers)&&equal(u114.order.slice(0,111),u111.order));
ck("history6 exact selected module order",equal(u110.order.slice(104),p6.module_order));
ck("existing3 exact selected module order",equal(u114.order.slice(111),p3.module_order));
ck("unchanged174 local certificate explicitly distinguished",equal(u111.git1_local_subset_certificate,{input_provider_count:94,input_source_object_files:188,local_result_provider_count:95,returned_extra_rows:1,complete_input_count:110,complete_output_count:111}));
ck("history6 exact actual union pins",equal(p6.base_union_pin,H(i.unionTexts[104]))&&equal(p6.complete_union_pin,H(i.unionTexts[110])));
ck("existing3 exact actual union pins",equal(p3.base_union_pin,H(i.unionTexts[111]))&&equal(p3.complete_union_pin,H(i.unionTexts[114])));
const by=new Map(u114.providers.map(r=>[r.module,r])),proposal=new Map(i.prospective.providers.map(r=>[r.module,r]));
ck("same114 module order as sealed source intake",equal(u114.order,i.prospective.order));
const mismatches=[];for(const [m,r]of by){const q=proposal.get(m);if(!q||!equal(r.imports,q.imports)||!equal(pair(r.source),pair(q.source))||!equal(pair(r.object),pair(q.object)))mismatches.push(m);}
ck("all114 source object and direct import identities unchanged",mismatches.length===0,mismatches);
ck("parser frozen old object map agrees with actual114",Object.keys(i.parserOldObjects).length===114&&u114.providers.every(r=>equal(i.parserOldObjects[r.module],pair(r.object))));
const standards=new Set(u114.standard_modules),seen=new Set(standards),bad=[];for(const r of u114.providers){for(const d of r.imports)if(!seen.has(d))bad.push({module:r.module,dependency:d});seen.add(r.module);}
ck("complete114 imports are topologically ordered",bad.length===0,bad);
const currently=new Map(u104.providers.map(r=>[r.module,r])),selected=[];for(const g of p6.groups){
 const c=i.cases.find(x=>x.case_id===g.case_id),d=i.descriptors.find(x=>x.case_id===g.case_id);
 ck(g.case_id+" complete historical descriptor retained",!!c&&!!d&&equal(g.original,c.original)&&equal(g.original_partition,c.original_partition)&&g.historical_context_provider_count===c.original_old_module_count&&mapsEqual(d.expected_old_objects,c.expected_old_objects)&&d.historical_context_provider_count===c.original_old_module_count&&equal(g.carrier,d.carrier));
 const missing=[];for(const r of c.providers){for(const dep of r.imports){const a=currently.get(dep);if(!a||!equal(pair(a.source),r.direct_dependency_pins[dep].source)||!equal(pair(a.object),r.direct_dependency_pins[dep].object))missing.push({module:r.module,dep});}const target=by.get(r.module);if(!target||!equal(d.providers[r.module].source,pair(target.source))||!equal(d.providers[r.module].object,pair(target.object)))missing.push({module:r.module,identity:"selected output pair"});currently.set(r.module,target);selected.push(r.module);}
 ck(g.case_id+" selected imports available at actual104-to110 stage",missing.length===0,missing);
}
ck("all six selected exactly once",equal(selected,p6.module_order)&&currently.size===110);
const m174="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",case95=i.cases.find(c=>c.original_old_module_count===95);
ck("95 historical174 intentionally absent until111",Object.hasOwn(case95.expected_old_objects,m174)&&!u104.order.includes(m174)&&!u110.order.includes(m174)&&u111.order[110]===m174);
ck("history6 fixed resource bounds cover pinned actual members",p6.measured_selected_and_descriptor_bytes<=p6.limits.max_total_bytes&&p6.measured_largest_object_bytes<=p6.limits.max_object_bytes);
ck("existing3 original trace authority retained",p3.prefix.trace.bytes===550&&p3.prefix.accepted_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"&&p3.prefix.canonical_report_complete_body_read_claimed===false&&p3.standalone.accepted_key===null&&p3.physical.accepted_key===null);
ck("Physical exact portable inventory43 excludes original4",Object.keys(p3.physical.portable_inventory).length===43&&Object.keys(p3.physical.full_inventory).length===47&&p3.physical.excluded_original_members.length===4&&p3.physical.excluded_original_members.every(k=>!Object.hasOwn(p3.physical.portable_inventory,k)&&Object.hasOwn(p3.physical.full_inventory,k)));
ck("both programs are actual fully pinned blobs",i.programs.every(p=>H(p.content).git_blob===p.actual_git_blob));
return {schema:"p196-root-next8-restoration-binding-review-v1",status:checks.every(c=>c.pass)?"RESTORATION_SOURCE_AND_BINDING_REVIEW_PASSED_CONTROLLER_PENDING":"REVIEW_FAILED",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,source_commit:"52f2097c419d68c8b7719eb357ba611c780779bf",original_requests:0,python_executions:0,lean_executions:0,proof_credit:0,original196_status:"UNDECIDED"};
}
