async function(){
const H=eval(load("RootRecoveryUtilitiesSource")),V=eval("("+load("Root188CreateVerifiedTextBlobFunction")+")"),a=load("Root190D5Tail5Author"),h=load("Root190D5Tail5Handoff"),i=load("Root190D5Tail34Inventory"),active=load("Root190CurrentHostedControls");
const same=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y)),eq=(x,y)=>!!x&&!!y&&x.bytes===y.bytes&&x.sha256===y.sha256&&(x.git_blob||x.git_blob_sha)===(y.git_blob||y.git_blob_sha),checks=[],check=(p,n)=>{checks.push({check:n,pass:!!p});if(!p)throw Error(n);};
check(a.checks.length===1031&&a.checks.every(x=>x.pass===true)&&a.check_counts.total===1031&&a.check_counts.failed===0,"Closed1031 source/control checks");
check(i.checks.length===956&&i.checks.every(x=>x.pass===true)&&eq(h.all34_inventory.pin||h.all34_inventory,load("Root190D5Tail34InventoryPin")),"Exact complete34 original inventory");
for(const k of ["plan","workflow","bootstrap"]){check(eq(a.baseline[k].pin,active[k])&&eq(H.textPin(a.baseline[k].complete),active[k]),"Actual active baseline "+k);check(eq(H.textPin(a.current[k].complete),h.control_pins[k]),"Exact selected "+k);}
for(const k of ["controller","gate"]){check(eq(a.current[k].pin,active[k])&&eq(H.textPin(a.current[k].complete),active[k])&&eq(h.control_pins[k],active[k]),"Unchanged accepted "+k);}
check(eq(a.current.cache_index.pin,load("Root190D6CacheIndexPin"))&&eq(H.textPin(a.current.cache_index.complete),load("Root190D6CacheIndexPin")),"Unchanged sealed cache33 index");
const p=JSON.parse(a.current.plan.complete),base=JSON.parse(a.baseline.plan.complete),rev=JSON.parse(a.current.plan.complete),inv=a.whole_control_inverses.plan;
check(same(inv.fields,["groups","activation_preflight"])&&same(Object.keys(base),Object.keys(p)),"Only two declared plan fields");
for(const k of inv.fields){check(same(p[k],inv.after[k])&&same(base[k],inv.before[k]),"Exact forward plan field "+k);rev[k]=inv.before[k];}
check(same(rev,base)&&JSON.stringify(rev)+"\n"===a.baseline.plan.complete,"Whole plan inverse byte equality");
let wf=a.current.workflow.complete;
check(a.whole_control_inverses.workflow.edits.length===4,"Only four workflow substitutions");
for(const e of [...a.whole_control_inverses.workflow.edits].reverse()){check(wf.split(e.after).length===2,"Unique workflow replacement "+e.label);wf=wf.replace(e.after,e.before);}
check(wf===a.baseline.workflow.complete,"Whole workflow inverse byte equality");
const bi=a.whole_control_inverses.bootstrap;
check(a.current.bootstrap.complete.split(bi.after).length===2&&a.current.bootstrap.complete.replace(bi.after,bi.before)===a.baseline.bootstrap.complete,"Whole bootstrap inverse byte equality");
check(same(p.runtime,base.runtime)&&same(p.limits,base.limits)&&same(p.allowed_axioms,base.allowed_axioms)&&same(p.restore_cache,base.restore_cache)&&same(p.restore_plan,base.restore_plan),"Original runtime proof caps axioms restore and quota path unchanged");
check(a.current.workflow.complete.includes("group: e8-root190-d5-tail34-prefix5-exclusive")&&a.current.workflow.complete.includes("cancel-in-progress: false")&&a.current.workflow.complete.includes("cohort: [d5tail34prefix5]"),"Exclusive independent cohort; active jobs preserved");
check(same(Object.keys(p.groups),["d5tail34prefix5"])&&p.groups.d5tail34prefix5.length===5&&same(i.selected_ordinals,[1,2,3,4,5])&&i.deferred_ordinals.length===29,"Only five new original targets selected");
const accepted=load("Root190CurrentD5Providers"),sel=i.rows.filter(x=>x.selected_for_current_prefix);
check(eq(load("Root190CurrentD5ProvidersPin"),{git_blob:"cf7b17fbc66f27469c8418d209552ed3ac8dc123",bytes:170595,sha256:"c7d579dd819f518d8c398fb1d0bab97453f3d020f497eae23ee96fd09e3f324f"})&&accepted.records.length===15,"Current accepted15 exclusion baseline");
check(sel.length===5&&same(sel.map(x=>x.range.start),[56384,57408,58432,59456,60480])&&same(sel.map(x=>x.original_module_sequence),[6,7,8,9,10]),"Exact selected original intervals and sequences");
for(let j=0;j<5;j++){const row=sel[j],t=p.groups.d5tail34prefix5[j];check(row.status==="EXACT_ORIGINAL_UNATTEMPTED_SOURCE_ONLY"&&row.original_classification.status==="NOT_REACHED_BY_NATIVE_DRIVER_IN_COMPLETE_TERMINAL_CENSUS"&&row.original_classification.evidence_members.length===0&&row.original_classification.native_output_members.length===0,"Original complete terminal non-entry "+j);check(!accepted.records.some(x=>x.module===row.module)&&![51264,54336].includes(row.range.start),"No accepted or failed original duplicate "+j);check(row.module===t.module&&eq(row.source_pin,t.source_pin)&&eq(H.textPin(row.source_body),t.source_pin)&&same(row.endpoints,t.endpoints)&&row.relative===t.relative,"Original source selection unchanged "+j);check(row.range.count===1024&&row.range.end_exclusive===row.range.start+1024&&row.imports.length===2&&row.imports.includes("P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5")&&row.imports.includes("P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"),"Original1024 leaf interface "+j);}
const small=a.original332_restore.value,large=JSON.parse(a.unchanged514_restore.complete),ls=new Map(large.files.map(x=>[x.module+":"+x.kind,x]));
check(small.module_count===332&&small.files.length===664&&large.module_count===514&&large.files.length===1028&&eq(H.textPin(a.unchanged514_restore.complete),p.restore_plan),"Exact514 accepted superset identity");
check(small.files.every(x=>{const y=ls.get(x.module+":"+x.kind);return eq(x,y)&&x.relative===y.relative;}),"All664 original D5 logical source/object identities contained");
const largeModules=new Set(large.files.map(x=>x.module)); check(largeModules.size===514&&small.module_order.length===332&&sel.every(x=>x.imports.every(m=>largeModules.has(m)))&&small.module_order.every(m=>largeModules.has(m)),"All332 required providers retained");
const jobs=load("Root190ResumedRead1").jobs;
check(jobs.some(x=>x.run_id===52593336571&&x.id===162740225793&&x.steps.some(s=>s.number===3&&s.conclusion==="success")),"First cached restoration independently observed SUCCESS");
check(h.timing.selected_targets===5&&h.timing.timeout_extension===0&&h.timing.completion_guaranteed===false&&h.timing.native_step_seconds===5400&&h.timing.total_planning_seconds<5400,"Bounded five-target scheduling with unchanged native90");
check(a.activation_entries.length===9&&same(a.activation_entries,h.activation_entries)&&a.activation_entries.filter(x=>x.path.endsWith(".lean")).every(x=>sel.some(y=>y.relative===x.path&&y.source_pin.git_blob===x.sha)),"Exact nine activation entries");
const result={schema:"p196.root190.d5-tail5-root-control-composition.v1",status:"ROOT_ADOPTED_D5_FIRST_FIVE_ORIGINAL_UNATTEMPTED_CONTROLS",checks,author:load("Root190D5Tail5AuthorPin"),handoff:load("Root190D5Tail5HandoffPin"),inventory:load("Root190D5Tail34InventoryPin"),baseline:active,current:h.control_pins,selected_modules:sel.map(x=>({module:x.module,source:x.source_pin,range:x.range,original_group:x.original_group,original_sequence:x.original_module_sequence})),potential_indices:5120,finite_credit:0,restoration:{"modules":514,"D5_required_modules":332,"cache_carriers":33},native_calls:0,original_artifact_requests:0,accepted_recompile:0,accepted_replay:0,P196:"UNRESOLVED"};
await V(JSON.stringify(result,null,2)+"\n","Root190D5Tail5RootComposition");
return{review:load("Root190D5Tail5RootCompositionPin"),checks:checks.length,selected:sel.length};
}
