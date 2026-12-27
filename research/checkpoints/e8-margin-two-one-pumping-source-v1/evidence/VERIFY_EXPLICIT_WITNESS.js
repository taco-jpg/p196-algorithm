(function verifyPumpingUnit(bundle, pin, parse, evaluator) {
  const checks=[];
  const ok=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const src=bundle.source,api=bundle.api,dep=bundle.dependencies,lasso=bundle.lasso;
  ok("source pin",same(pin(src.text),src.pin),src.pin);
  const declarations=parse(src.text);
  ok("complete own declarations",declarations.length===14,{count:declarations.length});
  ok("complete API declarations",same(declarations,api.declarations),api.source);
  for(const d of api.declarations) {
    ok("own header "+d.name,src.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
    ok("own definition "+d.name,src.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
    ok("own header pin "+d.name,same(pin(d.header),d.header_pin),d.header_pin);
    ok("own definition pin "+d.name,same(pin(d.definition),d.definition_pin),d.definition_pin);
  }
  for(const d of api.complete_supplier_declarations) {
    const source=bundle[d.role];
    ok("supplier source "+d.role+"."+d.name,same(source.pin,d.source),d.source);
    ok("supplier header "+d.name,source.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
    ok("supplier full definition "+d.name,source.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
    ok("supplier header pin "+d.name,same(pin(d.header),d.header_pin),d.header_pin);
    ok("supplier definition pin "+d.name,same(pin(d.definition),d.definition_pin),d.definition_pin);
  }
  const codes=[...new Set([...lasso.entry,...lasso.cycle,...lasso.exit])];
  for(const code of codes) {
    const s=evaluator.decode(code);
    ok("state encode/decode "+code,evaluator.encode(s)===code,{code,state:s});
    ok("state bounded "+code,evaluator.bounded(s),{code,state:s});
  }
  const legs=[["entry",lasso.entry,[1,8]],["cycle",lasso.cycle,Array.from({length:14},(_,i)=>i%2===0?1:8)],["exit",lasso.exit,[...Array.from({length:13},(_,i)=>i%2===0?1:8),1,4]]];
  for(const [name,cs,labels] of legs) {
    ok(name+" edge cardinality",cs.length===labels.length+1,{states:cs.length,edges:labels.length});
    for(let i=0;i<labels.length;i++) {
      const eq=evaluator.equations(evaluator.decode(cs[i]),evaluator.decode(cs[i+1]),labels[i]);
      ok(name+" relation arity "+i,eq.length===10,{from:cs[i],to:cs[i+1],label:labels[i]});
      eq.forEach((pass,j)=>ok(name+" edge "+i+" equation "+j,pass,{from:cs[i],to:cs[i+1],label:labels[i]}));
    }
  }
  ok("cycle closes",lasso.cycle[0]===lasso.cycle.at(-1),lasso.cycle);
  ok("entry joins cycle",lasso.entry.at(-1)===lasso.cycle[0],lasso.entry);
  ok("cycle joins exit",lasso.cycle[0]===lasso.exit[0],lasso.exit);
  ok("cycle parity preserved",(lasso.cycle.length-1)%2===0,{length:14});
  ok("terminal predicate",evaluator.terminal(evaluator.decode(lasso.exit.at(-1))),lasso.terminal_state);
  ok("fixed endpoint selector",same(api.printed_endpoints,["NeutralNineCap.EightBulkMarginTwoOnePumping.residue_one_unbounded_abstract_words"]),api.printed_endpoints);
  ok("one public theorem",api.public_endpoint_count===1,api.public_types.map(x=>x.name));
  const prior=bundle.initial.text,inverse=bundle.inverse;
  let forward=prior;
  for(const e of inverse.edits){ok("inverse old uniqueness",forward.split(e.old).length===2,e.old_pin);forward=forward.replace(e.old,e.new);}
  ok("complete forward inverse",forward===src.text,src.pin);
  let reverse=src.text;
  for(const e of inverse.edits.slice().reverse()){ok("inverse new uniqueness",reverse.split(e.new).length===2,e.new_pin);reverse=reverse.replace(e.new,e.old);}
  ok("complete reverse inverse",reverse===prior,bundle.initial.pin);
  ok("original records count",Object.keys(dep.original622_records).length===100,{count:100});
  for(const module of dep.original622_order)ok("complete original record "+module,same(dep.original622_records[module],bundle.original_dependencies.original622_records[module]),dep.original622_records[module]);
  ok("original order",same(dep.original622_order,bundle.original_dependencies.original622_order),{count:dep.original622_order.length});
  ok("pending providers",same(dep.pending_providers,bundle.original_dependencies.pending_providers),dep.pending_providers);
  ok("logical closure",dep.logical_order.length===103&&new Set(dep.logical_order).size===103,{count:dep.logical_order.length});
  ok("runtime input absent",dep.runtime_input_map===null&&!dep.accepted_object_union_created,{runtime_input_map:dep.runtime_input_map});
  ok("source acceptance absent",!api.native_acceptance&&!api.scope.actual_row_or_return_claim,{native_acceptance:false,actual_return:false});
  return {schema:"e8-margin-two-one-pumping-static-checks-v1",status:"PASS_SOURCE_AND_EXPLICIT_WITNESS_CHECKS_ONLY_UNCOMPILED",source:src.pin,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:0,compiler_invoked:false,new_transition_census:false};
})
