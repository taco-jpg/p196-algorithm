function checkGuard4Fixture(p,H) {
  const checks=[];
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  function defs(t,allowed){
    const a=[...t.matchAll(/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)]
      .map(m=>({name:m[2],start:m.index,indent:m[1].length})).filter(x=>allowed.includes(x.indent));
    return a.map((x,i)=>{
      const next=a.slice(i+1).find(y=>y.indent<=x.indent);
      let end=next?next.start:t.length;
      const footer=t.indexOf('\nif __name__ ==',x.start);
      if(footer>=0&&footer+1<end)end=footer+1;
      const full=t.slice(x.start,end),header=full.match(/^(?: {4})?def [\s\S]*?\):\n/);
      check("header:"+x.name,!!header);
      const line=header[0].length-1;
      return {...x,end,full,type:full.slice(0,line),separator:"\n",body:full.slice(line+1)};
    });
  }
  for(const [name,x]of Object.entries(p.inputs))check("whole_input:"+name,equal(H.pin(x.text),x.pin));
  const old=defs(p.inputs.baseline.text,[0,4]),own=defs(p.inputs.source.text,[0,4]),called=defs(p.inputs.controller.text,[0]);
  check("all_definition_names",equal(old.map(x=>x.name),own.map(x=>x.name)));
  const tests=own.filter(x=>/^test_\d+_/.test(x.name));
  check("35_exact_case_ids",tests.length===35&&tests.every((x,i)=>x.name.startsWith("test_"+String(i+1).padStart(2,"0")+"_")));
  check("35_count_constant",p.inputs.source.text.includes("EXPECTED_TESTS = 35\n"));
  const changed=new Set(p.inverse.regions.map(x=>x.name));
  check("six_changed_cases",equal(p.inverse.changed_cases,[9,10,21,32,34,35]));
  for(const x of old)if(!changed.has(x.name))check("unchanged_definition:"+x.name,x.full===own.find(y=>y.name===x.name).full);
  let forward=p.inputs.baseline.text;
  for(const r of [...p.inverse.regions].sort((a,b)=>b.original_start-a.original_start)){
    check("inverse_original:"+r.name,forward.slice(r.original_start,r.original_start+r.before.length)===r.before);
    forward=forward.slice(0,r.original_start)+r.after+forward.slice(r.original_start+r.before.length);
  }
  check("whole_forward",forward===p.inputs.source.text);
  let reverse=p.inputs.source.text;
  for(const r of [...p.inverse.regions].sort((a,b)=>b.current_start-a.current_start)){
    check("inverse_current:"+r.name,reverse.slice(r.current_start,r.current_start+r.after.length)===r.after);
    reverse=reverse.slice(0,r.current_start)+r.before+reverse.slice(r.current_start+r.after.length);
  }
  check("whole_reverse",reverse===p.inputs.baseline.text);
  const manifest=JSON.parse(p.inputs.restoration.text),contract=JSON.parse(p.inputs.contract.text);
  check("scope4_25_29_18",equal(manifest.scope,contract.scope)&&manifest.scope.subjects===4&&manifest.scope.original_dependencies===25&&manifest.scope.total_modules===29&&manifest.scope.new_source_axiom_commands===18);
  check("metadata35",manifest.required_synthetic_cases===35&&contract.required_synthetic_cases===35);
  check("foundation25",manifest.foundation_bundle.selected.length===25&&manifest.original_objects.length===0);
  check("unchanged_empty_selector",manifest.selected_official_modules.length===0);
  check("four_subjects",manifest.subjects.length===4);
  check("source_identities",equal(manifest.subjects.map(x=>[x.module,x.source]),contract.subjects.map(x=>[x.module,x.source])));
  check("print_counts",equal(manifest.subjects.map(x=>x.axiom_commands.length),[4,8,0,6]));
  check("all_uninvoked",manifest.subjects.every(x=>x.prior_status==="NOT_INVOKED"));
  const by=id=>own.find(x=>x.name.startsWith("test_"+String(id).padStart(2,"0")+"_")).full;
  const gate=by(9),scope=by(10),audit=by(21),shared=by(32),selector=by(34),retained=by(35);
  for(const literal of ["original_loop.body[:4]","for mask in range(8):","ast.Continue","synthetic-prerequisite-gate","{guard: set(), carry: set(), data: set(), context: {carry, data}}","sorted(failed.intersection({carry, data}))"])
    check("actual_gate_fixture:"+literal,gate.includes(literal));
  check("gate_is_not_native_loop",gate.includes('isolated_loop.body = copy.deepcopy(original_loop.body[:4]) + ast.parse(')&&!gate.includes("run_process("));
  const main=called.find(x=>x.name==="main").full;
  const start=main.indexOf('        for index, subject in enumerate(manifest["subjects"]):');
  const stop=main.indexOf('            relative = module_file(module, ".lean")',start);
  check("actual_gate_interval",start>=0&&stop>start);
  const gateText=main.slice(start,stop);
  for(const literal of ['row = result["subjects"][index]','module = subject["module"]','prerequisites = subject_names.intersection(manifest["imports"][module])','if not prerequisites <= passed:','unmet_dependencies=sorted(prerequisites-passed)','continue'])
    check("current_gate_body:"+literal,gateText.includes(literal));
  const expectedPrints=Object.fromEntries(contract.subjects.map(x=>[x.module,x.axiom_commands]));
  const marker='        expected = ',first=audit.indexOf(marker),last=audit.indexOf('\n        self.assertEqual({row["module"]',first);
  check("exact_print_map",first>=0&&last>first&&equal(JSON.parse(audit.slice(first+marker.length,last)),expectedPrints));
  check("empty_Data_audit",audit.includes('C.audit_axioms("", data_module, [])')&&audit.includes("Synthetic.unexpected"));
  for(const literal of ['len(C.validate_scope(manifest)), 25','len(manifest["subjects"]), 4','for x in manifest["subjects"]), 18','len(manifest["imports"]), 29'])
    check("fixture_scope:"+literal,scope.includes(literal));
  for(const literal of ['len(restored), 25','len(selected), 4','receipt["original_imports"], 25','receipt["new_subject_destinations"], 4','len(receipt["links"]), 29'])
    check("shared_root:"+literal,shared.includes(literal));
  const schema="p196-phase53-actual-guards-four-empty-selected-official-originals-v1";
  check("selector_schema",selector.includes(schema)&&called.find(x=>x.name==="select_official_originals").full.includes(schema));
  const emit=called.find(x=>x.name==="emit_retained_text").full;
  for(const marker of ["BEGIN","PART","END"]){const s="P196_PHASE53_ACTUAL_GUARDS_FOUR_RETAINED_"+marker+"_BASE64=";check("retained_marker:"+marker,retained.includes(s)&&emit.includes(s));}
  check("retained_schema",retained.includes("p196-phase53-actual-guards-four-retained-text-parts-v1")&&emit.includes("p196-phase53-actual-guards-four-retained-text-parts-v1"));
  check("no_old_protocol",!p.inputs.source.text.includes("P196_PARTIAL_PREFIX_PROJECTION_RETAINED_")&&!p.inputs.source.text.includes("p196-partial-prefix-projection-retained-text-parts-v1"));
  for(const id of [4,5,6,7,12,13,14,15,16,18,19,20,22,28,29,30,31,33]){
    const name=old.find(x=>x.name.startsWith("test_"+String(id).padStart(2,"0")+"_")).name;
    check("retained_raw_audit_regression:"+id,old.find(x=>x.name===name).full===own.find(x=>x.name===name).full);
  }
  return {schema:"p196-guard4-fixed35-static-source-comparison-v1",status:"STATIC_PASS_FIXTURE_NOT_INVOKED",checks,
    counts:{checks:checks.length,passed:checks.length,failed:0,own_definitions:own.length,controller_functions:called.length,fixture_cases:35,changed_cases:6,unchanged_cases:29,synthetic_dependency_masks:8},
    own,called,actual_gate_source:gateText,exact_print_map:expectedPrints,
    invocations:{fixture:0,controller:0,Python_AST:0,native:0,original_endpoint:0,raw_payload_read:0}};
}
