return (function buildOwnershipMetadata(H,R,B,C){
 const copy=x=>JSON.parse(JSON.stringify(x)),all=[];
 function change(path,edit){
  const before=R[path],v=JSON.parse(before.raw),ops=[];
  if(JSON.stringify(v,null,2)+"\n"!==before.raw)throw Error("metadata serialization "+path);
  function at(keys){let q=v;for(const k of keys)q=q[k];return q;}
  function set(keys,value){let q=v;for(const k of keys.slice(0,-1))q=q[k];const k=keys.at(-1),existed=Object.prototype.hasOwnProperty.call(q,k);ops.push({path:keys,existed,before:existed?copy(q[k]):null,after:copy(value)});q[k]=copy(value);}
  edit(v,set,at);
  const raw=JSON.stringify(v,null,2)+"\n",identity=H.pin(raw);
  const inverse=copy(v);for(const op of [...ops].reverse()){let q=inverse;for(const k of op.path.slice(0,-1))q=q[k];const k=op.path.at(-1);if(op.existed)q[k]=copy(op.before);else delete q[k];}
  if(JSON.stringify(inverse,null,2)+"\n"!==before.raw)throw Error("whole metadata inverse "+path);
  const out={path,raw,identity,value:v,operations:ops,before:{raw:before.raw,identity:before.identity}};all.push(out);return out;
 }
 const oldB=R["controls/account-and-render.bootstrap.fixed.py"].identity;
 const fixtureNote={identity:R["tests/test_preparation_mode.py"].identity,subject_bootstrap:oldB,prior_bootstrap:R["reused/original-account-bootstrap.py"].identity,workflow:R[".github/workflows/union-accounting.template.yml"].identity,methods:20,actual_Python:null,scope:"The exact20 historical capture SOURCE fixtures remain bound to retained de70423/25 and the original d4ea None placeholders. They are not relabeled as execution of the new24/26 whole bootstrap. The47 production declaration regions are byte-exact across this two-constant port; current owner guards receive separate qualified static checks.",isolated_fixture_SOURCE:C.fixture_packet};
 const ownership={schema:"p196.preparation.current-ownership-successor.v1",predecessor_complete_source:C.source,predecessor_manifest:R["source-manifest.json"].identity,accepted_predecessor_peer:C.peer,before_bootstrap:oldB,current_bootstrap:B,live_changes:[{constant:"ASSEMBLY_FENCE",before:23,after:24},{constant:"TRANSPORT_FENCE",before:25,after:26}],unchanged:"Every other bootstrap byte, all46 top-level function bodies and one class, workflow, three inactive control templates, all14 worker files and mandatory20+16 runtime methods remain literal. No DATA/plan/candidate/resource/native/ref change.",historical_fixture_subject:fixtureNote,control_templates:"All three retain genuinely null current Root fields; only Root may fill current24/26 in a separately reviewed actual activation. No code/template relaxation.",actual_SOURCE:null,actual_INPUT:null,actual_authority:null,actual_controller:null,actual_runtime:null,final_action569_or_capacity8a_propagation:null};
 const contract=change("runtime-contract.json",(v,set,at)=>{
  set(["existing_source","bootstrap_template"],B);
  set(["hosted_controls","exactly_three_files",1,"template"],B);
  set(["focused_capture_retention_successor","fixed","assembly_fence"],24);
  set(["focused_capture_retention_successor","fixed","transport_fence"],26);
  set(["focused_capture_retention_successor","current_bootstrap"],B);
  set(["preparation_action","source_fixtures","subject_bootstrap"],oldB);
  set(["preparation_action","source_fixtures","scope"],fixtureNote.scope);
  set(["current_ownership_successor"],ownership);
 });
 let fixturePlan=copy(R["templates/instantiation.recipe.json"].value.new_source_fixture_plan);
 fixturePlan.argv[4]="<exact-retained-de704-capture-bootstrap-f23-f25>";
 fixturePlan.subject_bootstrap=oldB;
 fixturePlan.qualification=fixtureNote.scope;
 fixturePlan.isolated_fixture_SOURCE=C.fixture_packet;
 const recipe=change("templates/instantiation.recipe.json",(v,set,at)=>{
  set(["known_template","bootstrap"],B);
  set(["contract"],contract.identity);
  set(["focused_capture_retention_successor","fixed","assembly_fence"],24);
  set(["focused_capture_retention_successor","fixed","transport_fence"],26);
  set(["focused_capture_retention_successor","current_bootstrap"],B);
  set(["focused_capture_retention_successor","contract"],contract.identity);
  set(["new_source_fixture_plan"],fixturePlan);
  set(["focused_capture_retention_successor","source_fixture_plan"],fixturePlan);
  set(["preparation_action","source_fixtures","subject_bootstrap"],oldB);
  set(["preparation_action","source_fixtures","scope"],fixtureNote.scope);
  set(["order",0,"action"],"Reuse independently accepted c042 capture/retention SOURCE and its exact20 unchanged historical SOURCE fixtures against de70423/25, preferably the separately reviewed isolated fixture controller. Independently review this complete two-constant23/25-to24/26 ownership inverse and current owner guards. Do not relabel historical fixture execution as testing the new whole24/26 identity. All14 worker files and mandatory20+16 runtime suites, fixed30-component/126-alias DATA7909 and plan d573 remain exact.");
  set(["order",2,"action"],"Select the complete fixed ownership-successor bootstrap without source substitution. Candidate a886/1f55, DATA7909, worker07a/2654 and review2d803 remain literal; only the reviewed current ownership constants are24/26. A subsequent literal change requires another separately reviewed SOURCE successor.");
  set(["current_ownership_successor"],{...ownership,current_contract:contract.identity});
 });
 const manifest=change("source-manifest.json",(v,set,at)=>{
  set(["files","controls/account-and-render.bootstrap.fixed.py"],{...B,filesystem_mode:420});
  set(["files","runtime-contract.json"],{...contract.identity,filesystem_mode:420});
  set(["files","templates/instantiation.recipe.json"],{...recipe.identity,filesystem_mode:420});
  set(["preparation_action","bootstrap"],B);
  set(["preparation_action","contract"],contract.identity);
  set(["preparation_action","recipe"],recipe.identity);
  set(["focused_capture_retention_successor","fixed","assembly_fence"],24);
  set(["focused_capture_retention_successor","fixed","transport_fence"],26);
  set(["focused_capture_retention_successor","current_bootstrap"],B);
  set(["focused_capture_retention_successor","current_contract"],contract.identity);
  set(["focused_capture_retention_successor","current_recipe"],recipe.identity);
  set(["current_ownership_successor"],{...ownership,current_contract:contract.identity,current_recipe:recipe.identity});
 });
 return {after_records:all,contract:contract.identity,recipe:recipe.identity,manifest:manifest.identity,operations:all.flatMap(r=>r.operations.map(x=>({file:r.path,...x}))),unchanged_control_template_paths:["controls/activation.template.json","templates/bootstrap-source-review.template.json","templates/input-review.template.json"]};
});
