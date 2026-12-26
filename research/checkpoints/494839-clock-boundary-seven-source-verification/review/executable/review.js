function reviewNative7Fixture(input,H) {
  const checks=[];
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const pin=(x)=>H.pin(x);
  function blocks(text) {
    const re=/^(    )?def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*\):[^\n]*\n/gm;
    const hits=[...text.matchAll(re)];
    return hits.map((m,i)=>{
      let end=i+1<hits.length?hits[i+1].index:text.indexOf('\nif __name__',m.index);
      if(end<0)end=text.length;
      const full=text.slice(m.index,end).replace(/\n+$/,'')+'\n';
      const signature=full.slice(0,full.indexOf('\n'));
      const body=full.slice(full.indexOf('\n')+1);
      return {name:m[2],indent:m[1]?4:0,signature,body,full,pin:pin(full),signature_pin:pin(signature),body_pin:pin(body)};
    });
  }
  const old=blocks(input.baseline.text),cur=blocks(input.tests.text);
  const numbered=(rows)=>rows.filter(x=>/^test_\d\d_/.test(x.name));
  const oldTests=numbered(old),newTests=numbered(cur);
  check('baseline pin',eq(pin(input.baseline.text),input.baseline.pin));
  check('current pin',eq(pin(input.tests.text),input.tests.pin));
  check('35 old test numbers',eq(oldTests.map(x=>x.name.slice(5,7)),Array.from({length:35},(_,i)=>String(i+1).padStart(2,'0'))));
  check('36 current test numbers',eq(newTests.map(x=>x.name.slice(5,7)),Array.from({length:36},(_,i)=>String(i+1).padStart(2,'0'))));
  check('43 and44 complete blocks',old.length===43&&cur.length===44);
  check('fixed mandatory count',input.tests.text.includes('EXPECTED_TESTS = 36\n'));
  const changes=new Set(['10','32','34','35']);
  for(const b of oldTests) {
    const id=b.name.slice(5,7),n=newTests.find(x=>x.name.slice(5,7)===id);
    check('retained case '+id,!!n);
    if(!changes.has(id))check('unchanged complete case '+id,b.full===n.full);
    else check('changed case confined '+id,b.full!==n.full);
  }
  for(const b of old.filter(x=>!/^test_/.test(x.name))) {
    const n=cur.find(x=>x.name===b.name);
    check('unchanged helper/main '+b.name,!!n&&b.full===n.full);
  }
  let forward=input.baseline.text;
  const operations=[];
  check('exact six inverse regions',input.delta.operations.length===6);
  for(const [i,op] of input.delta.operations.entries()) {
    check('region before pin '+i,eq(pin(op.before),op.before_pin));
    check('region after pin '+i,eq(pin(op.after),op.after_pin));
    check('unique before region '+i,forward.split(op.before).length===2);
    forward=forward.replace(op.before,op.after);
    operations.push({label:op.label,before:op.before,after:op.after,before_pin:pin(op.before),after_pin:pin(op.after)});
  }
  check('whole forward exact',forward===input.tests.text);
  let inverse=input.tests.text;
  for(const [i,op] of [...input.delta.operations].reverse().entries()) {
    check('unique reverse region '+i,inverse.split(op.after).length===2);
    inverse=inverse.replace(op.after,op.before);
  }
  check('whole inverse exact',inverse===input.baseline.text);
  for(const a of input.api.apis) {
    check('API full exact '+a.name,input.controller.text.includes(a.full));
    check('API full pin '+a.name,eq(pin(a.full),a.pin));
    check('API signature pin '+a.name,eq(pin(a.signature),a.signature_pin));
    check('API body pin '+a.name,eq(pin(a.body),a.body_pin));
  }
  const test=n=>newTests.find(x=>x.name.startsWith('test_'+n+'_')).full;
  const t10=test('10'),t32=test('32'),t34=test('34'),t35=test('35'),t36=test('36');
  check('scope10 exact new/current numbers',t10.includes('87)')&&t10.includes('7)')&&t10.includes('16)'));
  for(const part of ['list(C.SELECTED_OFFICIAL_MODULES), []','C.STD2_MODULE, restored','C.STD2_MODULE, selected','receipt["original_imports"], 87','receipt["new_subject_destinations"], 7','len(receipt["links"]), 94'])
    check('shared-root contract '+part,t32.includes(part));
  for(const part of ['ZERO_SELECTED_HISTORICAL_ORIGINALS_AUTHENTICATED','receipt["selected_modules"], []','receipt["objects"], []','receipt["historical_originals_authenticated"], 4','receipt["new_compile_count"], 0','receipt["proof_replay_count"], 0'])
    check('empty-history contract '+part,t34.includes(part));
  check('full historical metadata unchanged fixture',t34.includes('(manifest, basis, authenticated), before'));
  check('no vacuous singleton reversal',!t34.includes('.reverse()'));
  check('retained namespace matches core',t35.includes('P196_CLOCK_BOUNDARY7_RETAINED_BEGIN_BASE64=')&&input.controller.text.includes('P196_CLOCK_BOUNDARY7_RETAINED_BEGIN_BASE64='));
  check('retained schema matches core',t35.includes('p196-clock-boundary-seven-retained-text-parts-v1')&&input.controller.text.includes('p196-clock-boundary-seven-retained-text-parts-v1'));
  for(const part of ['EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING','"raw_decode_completed": False','"raw_object_installed": False','"historical_original_successes_preserved": 2','len(receipt["original_axioms"]), 4','all(not audit["axioms"]'])
    check('Std2 receipt field '+part,t36.includes(part));
  check('exact six staged records',t36.includes('len(metadata), 6')&&Object.keys(input.api.std2_metadata_pins).length===6);
  for(const [filename,p] of Object.entries(input.api.std2_metadata_pins)) {
    const r=input.metadata[filename];
    check('actual staged metadata pin '+filename,!!r&&eq(r.pin,p)&&eq(pin(r.text),p));
    check('controller staged pin '+filename,input.controller.text.includes('"'+filename+'"')&&input.controller.text.includes(p.git_blob)&&input.controller.text.includes(p.sha256));
  }
  for(const name of ['git_blob','api_json','bounded_gzip','decode_object','copy_original','run_process'])
    check('metadata-only mocked operation '+name,t36.includes('mock.patch.object(C, "'+name+'"'));
  const tuple=t36.match(/changes = \(([\s\S]*?)\)\n            for change/);
  const negatives=tuple?[...tuple[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]):[];
  check('50 distinct Std2 negatives',negatives.length===50&&new Set(negatives).size===50);
  check('both old Std2 subjects excluded',t36.includes('for module in (C.STD2_MODULE, prior["original_successes"][0]["module"])'));
  check('RuntimeError required for every negative',t36.includes('self.assertRaises(RuntimeError):\n                    C.authenticate_std2_original(bad_manifest, bad)'));
  check('immutable metadata after negatives',t36.trimEnd().endsWith('self.assertEqual((manifest, metadata), before)'));
  check('baseline main exact and mandatory count',cur.find(x=>x.name==='main').full===old.find(x=>x.name==='main').full);
  for(const p of input.author_index.files) {
    const record=Object.values(input.all_records).find(r=>r.pin&&r.pin.git_blob===p.git_blob);
    check('packet pin '+p.path,!!record&&eq(record.pin,{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}));
  }
  check('current author bindings',eq(input.handoff.tests,input.tests.pin)&&eq(input.handoff.controller,input.controller.pin)&&eq(input.handoff.restoration,input.restoration.pin));
  check('core review remains pass',input.core_review.status==='PASS_CORE_AND_INERT_TEMPLATES_FULL_FIXTURE36_REVIEW_PENDING');
  check('independent restoration peer exact',input.metadata_peer.current.git_blob===input.restoration.pin.git_blob&&input.metadata_peer.status==='PASS_COMPLETE_METADATA_AND_CURRENT_CONSUMER_SHAPE_NO_EXECUTION');
  const cfg=input.bound_inputs.value,base=input.template_inputs.value,bind=input.binding_delta.value;
  let patched=JSON.parse(JSON.stringify(base));
  check('six final configuration fields',bind.operations.length===6);
  for(const op of bind.operations) {
    check('configuration old field '+op.field,eq(patched[op.field],op.old));
    patched[op.field]=op.current;
  }
  check('configuration whole projection',eq(patched,cfg));
  check('configuration serialized bytes',JSON.stringify(patched,null,2)+'\n'===input.bound_inputs.text);
  let back=JSON.parse(JSON.stringify(cfg));
  for(const op of [...bind.operations].reverse()) {
    check('configuration current field '+op.field,eq(back[op.field],op.current));
    back[op.field]=op.old;
  }
  check('configuration whole inverse',JSON.stringify(back,null,2)+'\n'===input.template_inputs.text);
  let wf=input.template_workflow.text;
  check('one workflow digest operation',bind.workflow_operations.length===1);
  for(const op of bind.workflow_operations) {
    check('unique old workflow digest',wf.split(op.old).length===2);
    check('old digest exact',op.old===input.template_inputs.pin.sha256);
    check('new digest exact',op.current===input.bound_inputs.pin.sha256);
    wf=wf.replace(op.old,op.current);
  }
  check('workflow whole projection',wf===input.bound_workflow.text);
  check('workflow whole inverse',input.bound_workflow.text.replace(input.bound_inputs.pin.sha256,input.template_inputs.pin.sha256)===input.template_workflow.text);
  for(const [field,record] of [['controller',input.controller],['tests',input.tests],['restoration',input.restoration],['restoration_review',input.metadata_peer_record],['restoration_comparison',input.metadata_comparison_record],['fixture_author',input.handoff_record],['fixture_inverse',input.delta_record],['author_comparison',input.bound_author]]) {
    check('operative bound field '+field,eq(cfg[field],record.pin));
  }
  check('ready false',cfg.ready===false);
  check('36 required',cfg.required_synthetic_tests===36&&input.restoration.value.stage_needs.required_synthetic_cases===36);
  check('source-stage placeholders retained',cfg.source_stage_commit===base.source_stage_commit&&cfg.source_stage_tree===base.source_stage_tree);
  check('future peer placeholders retained',eq(cfg.controller_review,base.controller_review)&&eq(cfg.controller_comparison,base.controller_comparison));
  check('limits retained',eq(cfg.limits,base.limits));
  check('scope retained',eq(cfg.scope,base.scope)&&eq(cfg.scope,input.restoration.value.scope));
  check('selected historical originals empty',eq(cfg.selected_official_modules,[]));
  check('exact one Std2 selection',eq(cfg.selected_std2_modules,['P196.W20ScalarT240.ClockZeroThreeRowCellFinite']));
  return {schema:'p196-native7-independent-fixture36-and-final-templates-comparison-v1',
    status:checks.every(x=>x.pass)?'PASS_FULL_SOURCE_API_COMPARISON_NO_EXECUTION':'FAIL',
    baseline:input.baseline.pin,current:input.tests.pin,controller:input.controller.pin,restoration:input.restoration.pin,
    inputs:input.bound_inputs.pin,workflow:input.bound_workflow.pin,
    previous_core_review:input.core_review_pin,metadata_peer:input.metadata_peer_pin,
    checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    complete_old_blocks:old,complete_current_blocks:cur,complete_inverse_regions:operations,
    full_called_api:input.api,negative_names:negatives,final_binding:bind,
    qualification:'Independent complete source/API/metadata comparison. The reviewed Python fixture and controller were not parsed or executed. No original object/archive/log was accessed.',
    execution:{python:0,fixtures:0,controller:0,lean:0,payload:0,archive:0,refs:0}};
}
