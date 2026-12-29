return function checkExact31Binding(H,prepared,draftText){
 const checks=[],check=(label,ok)=>checks.push({label,pass:Boolean(ok)});
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const p=JSON.parse(prepared),by=Object.fromEntries(p.changed_records.map(r=>[r.path,r]));
 const old=Object.fromEntries(JSON.parse(draftText).records.map(r=>[r.path,r]));
 for(const r of [...p.changed_records,...p.literal_mechanisms])check("complete whole output "+r.path,eq(H.pin(r.complete_utf8),r.identity));
 for(const pair of p.whole_pairs){
  for(const side of ["before","after"])check("whole pair "+side+" "+pair.after.path,eq(H.pin(pair[side].complete_utf8),pair[side].identity));
  const apply=(raw,list)=>{for(const h of list){if(raw.slice(h.at,h.at+h.old_text.length)!==h.old_text)return null;raw=raw.slice(0,h.at)+h.new_text+raw.slice(h.at+h.old_text.length);}return raw;};
  check("whole forward "+pair.after.path,apply(pair.before.complete_utf8,pair.forward)===pair.after.complete_utf8);
  check("whole inverse "+pair.after.path,apply(pair.after.complete_utf8,pair.inverse)===pair.before.complete_utf8);
 }
 check("Exactly six metadata pairs",p.whole_pairs.length===6);
 const m=JSON.parse(by["controller/manifest.json"].complete_utf8),b=JSON.parse(by["controller/subjects.json"].complete_utf8),c=JSON.parse(by["templates/Root-controls.json"].complete_utf8),ct=JSON.parse(by["contracts/runtime-contract.json"].complete_utf8),recipe=JSON.parse(by["reproduction/recipe.json"].complete_utf8);
 const getBefore=path=>JSON.parse(p.whole_pairs.find(r=>r.after.path===path).before.complete_utf8);
 const bm=getBefore("controller/manifest.json"),bc=getBefore("templates/Root-controls.json"),bct=getBefore("contracts/runtime-contract.json");
 check("Complete11 subjects",b.files.length===11&&new Set(b.files.map(r=>r.path)).size===11);
 for(const r of b.files){check("complete selected source "+r.path,eq(H.pin(r.complete_utf8),r.identity));check("selected source mode/bound "+r.path,r.mode==="100644"&&r.identity.bytes<=1048576);check("manifest row "+r.path,m.subject_files.filter(x=>x.path===r.path&&x.mode===r.mode&&eq(x.identity,r.identity)).length===1);}
 const plan=JSON.parse(b.files.find(r=>r.path==="core/controls/final11-plan.json").complete_utf8);
 check("Count derived from genuine bound plan",m.subject_selection.actual_canonical_count===plan.maintenance.test_count);
 check("Runtime IDs preserved",eq(m.subject_selection.ordered_ids_identity,plan.maintenance.ordered_test_ids_identity));
 check("Original968 outcome preserved",plan.maintenance.historical_discovery_test_count===968&&eq(p.historical_discovery_outcome,plan.maintenance.actual_discovery.historical_outcome));
 check("No canonical or native execution credit",m.subject_selection.canonical_execution===0&&m.subject_selection.native_execution===0&&m.subject_selection.real_map_input===null);
 check("Bundle whole pin",eq(m.subjects,by["controller/subjects.json"].identity)&&by["controller/subjects.json"].identity.bytes<=2097152);
 for(const k of ["caps","phases","outputs","uses","ownership","controller_files","controller_parent","checkout","actual","branch","repository","runner","publisher"])check("Literal manifest "+k,eq(m[k],bm[k]));
 for(const k of ["scope","execution","phases","output_contract","controller","historical_qualification"])check("Literal runtime contract "+k,eq(ct[k],bct[k]));
 for(const k of ["fillable_control_pointers","fixed_null_control_pointers","render_substitutions","actual_controller","actual_tree","activation"])check("Literal unissued control domain "+k,eq(c[k],bc[k]));
 const pointer=(v,fragment)=>fragment.slice(1).split("/").reduce((r,k)=>r[k.replace(/~1/g,"/").replace(/~0/g,"~")],v);
 for(const x of [...c.fillable_control_pointers,...c.fixed_null_control_pointers]){const [path,fragment]=x.split("#");check("Unissued/fixed null "+x,pointer(c.templates[path],fragment)===null);}
 for(const name of ["SOURCE","INPUT","AUTHORITY"])check("Control whole manifest "+name,eq(c.templates["control/Root-"+name+".json"].manifest,by["controller/manifest.json"].identity));
 const source=c.templates["control/Root-SOURCE.json"],input=c.templates["control/Root-INPUT.json"];
 check("Control exact workflow",eq(source.workflow_template,by["workflow/infrastructure-probe.yml"].identity));
 check("Control exact subjects",eq(input.subjects,m.subjects)&&eq(input.subject_selection,m.subject_selection));
 for(const k of ["final11_bound_source","final11_bound_review","discovery_data","discovery_adoption"])check("Complete current source selection "+k,eq(source[k],m[k])&&m[k]!==null);
 const wf=by["workflow/infrastructure-probe.yml"].complete_utf8;
 for(const t of ["__ROOT_SOURCE_PIN_JSON__","__ROOT_INPUT_PIN_JSON__","__ROOT_AUTHORITY_PIN_JSON__"])check("Unissued workflow control "+t,wf.split(t).length===2);
 check("Manifest placeholder rendered exactly once",!wf.includes("__BOUND_MANIFEST_PIN_JSON__"));
 const runtimeEncoding=JSON.stringify(sorted(m)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
 check("Actual run_all canonical manifest bytes",runtimeEncoding===by["controller/manifest.json"].complete_utf8);
 check("Actual run_all canonical manifest pin",eq(H.pin(runtimeEncoding),by["controller/manifest.json"].identity));
 check("No controls or runtime generated",Object.entries(p.current_runtime).every(([k,v])=>k.endsWith("_executed")?v===0:v===null));
 check("Exactly14 plus17 methods",m.phases.length===2&&m.phases[0].methods.length===14&&m.phases[1].methods.length===17&&p.measurements.methods===31);
 check("Literal eight static fixture/input bodies",b.files.slice(3).every(r=>eq(getBefore("controller/subjects.json").files.find(x=>x.path===r.path),r)));
 for(const r of p.literal_mechanisms)check("Root-selected mechanism literal "+r.path,eq(r,old[r.path]));
 check("Two literal mechanisms",p.literal_mechanisms.length===2&&p.literal_mechanisms.every(r=>r.complete_utf8===old[r.path].complete_utf8));
 check("Recipe current complete manifest",eq(recipe.mechanisms.manifest,by["controller/manifest.json"].identity));
 check("Recipe current controls",eq(recipe.mechanisms.controls_template,by["templates/Root-controls.json"].identity));
 return {schema:"p196.final11-source-fixtures.bound-source-author-checks.v1",binding:H.pin(prepared),passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,Python:null,current31_actual:null,qualification:"Structural checks within author lane; not a peer review or runtime result."};
};
