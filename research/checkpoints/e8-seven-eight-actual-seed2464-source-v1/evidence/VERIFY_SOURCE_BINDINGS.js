(function verifySevenEight(bundle,pin,parse) {
const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
for(const [sourceRole,apiRole] of [["source","api"],["seed_application_source","seed_application_api"]]) {
 const src=bundle[sourceRole],api=bundle[apiRole];
 ok("source "+sourceRole,same(pin(src.text),api.source),api.source);
 ok("full declaration extraction "+sourceRole,same(parse(src.text),api.declarations),{count:api.declarations.length});
 for(const d of api.declarations) {
  ok(sourceRole+" exact header "+d.name,src.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
  ok(sourceRole+" exact body "+d.name,src.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
  ok(sourceRole+" header hash "+d.name,same(pin(d.header),d.header_pin),d.header_pin);
  ok(sourceRole+" body hash "+d.name,same(pin(d.definition),d.definition_pin),d.definition_pin);
 }
 for(const d of api.complete_supplier_declarations) {
  const src=bundle[d.role];ok(sourceRole+" supplier identity "+d.role+"."+d.name,same(src.pin,d.source),d.source);
  ok(sourceRole+" supplier header "+d.name,src.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
  ok(sourceRole+" supplier full body "+d.name,src.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
  ok(sourceRole+" supplier header hash "+d.name,same(pin(d.header),d.header_pin),d.header_pin);
  ok(sourceRole+" supplier body hash "+d.name,same(pin(d.definition),d.definition_pin),d.definition_pin);
 }
 ok(sourceRole+" single print",src.text.split("#print axioms ").length===2,api.printed_endpoints);
 ok(sourceRole+" exact options",same(src.text.split("\n").filter(x=>x.startsWith("set_option ")),api.options),api.options);
}
ok("shared trace",bundle.preservation.shared_trace.old.definition===bundle.preservation.shared_trace.current.definition,bundle.preservation.shared_trace.old.definition_pin);
ok("shared actual adapter",bundle.preservation.shared_physical_adapter.old.definition.replaceAll("SevenThirteen","SevenEight")===bundle.preservation.shared_physical_adapter.current.definition,bundle.preservation.shared_physical_adapter.current.definition_pin);
for(const x of bundle.scalar.cases) {
 const out=x.stages.map(s=>s.output);
 ok("scalar phase9 "+x.mask,same(out[0],[7,15,17,18]),out[0]);
 ok("scalar phase10 "+x.mask,same(out[1].slice(0,3),[16,11,16])&&17<=out[1][3]&&out[1][3]<=18,out[1]);
 ok("scalar phase11 "+x.mask,same(out[2].slice(0,3),[7,9,9])&&15<=out[2][3]&&out[2][3]<=16,out[2]);
 ok("scalar phase12 "+x.mask,same(out[3].slice(0,3),[16,9,9])&&10<=out[3][3]&&out[3][3]<=13,out[3]);
 ok("scalar phase13 "+x.mask,same(out[4].slice(0,2),[7,7]),out[4]);
 ok("scalar actual high bound implication "+x.mask,same(x.phase13_high9_for_either_next_bit,[0,0]),x.phase13_high9_for_either_next_bit);
}
for(const [module,record] of Object.entries(bundle.dependencies.original622_records))
 ok("core original record "+module,same(record,bundle.prior_dependencies.original622_records[module]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
ok("core accepted Crop record",same(bundle.dependencies.accepted_crop,bundle.prior_dependencies.accepted_crop),bundle.dependencies.accepted_crop.source);
ok("core exact101",bundle.dependencies.accepted_dependency_count===101&&bundle.dependencies.pending_provider_count===0&&bundle.dependencies.logical_count===102,{accepted:101,pending:0,logical:102});
for(const [module,record] of Object.entries(bundle.application_dependencies.original622_records))
 ok("application original record "+module,same(record,bundle.prior_even_dependencies.original622_records[module]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
ok("application logical124",bundle.application_dependencies.logical_order.length===124&&new Set(bundle.application_dependencies.logical_order).size===124,{logical:124});
ok("no runtime input union",bundle.dependencies.runtime_input_map===null&&bundle.application_dependencies.runtime_input_map===null&&!bundle.application_dependencies.accepted_object_union_created,{maps:null});
let current=bundle.initial_application.text;
for(const edit of bundle.application_inverse.edits){ok("application inverse old uniqueness",current.split(edit.old).length===2,edit);current=current.replace(edit.old,edit.new);}
ok("application forward exact",current===bundle.seed_application_source.text,bundle.seed_application_source.pin);
for(const edit of bundle.application_inverse.edits.slice().reverse()){ok("application inverse new uniqueness",current.split(edit.new).length===2,edit);current=current.replace(edit.new,edit.old);}
ok("application reverse exact",current===bundle.initial_application.text,bundle.initial_application.pin);
ok("genuine even source pin",bundle.even_source.pin.git_blob==="878339736697d79c0cf875ed3ce6fb0103ae521b",bundle.even_source.pin);
ok("actual Carry admission source",same(bundle.carry_acceptance.accepted_source,bundle.carry.pin),bundle.carry.pin);
ok("actual Carry status",bundle.carry_acceptance.status==="ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX",bundle.carry_acceptance.status);
return {schema:"e8-seven-eight-and-seed2464-static-checks-v1",status:"PASS_SOURCE_API_SCALAR_AND_DEPENDENCY_CHECKS_ONLY_UNCOMPILED",source:bundle.source.pin,application_source:bundle.seed_application_source.pin,checks,count:checks.length,failed:0,compiler:false,new_graph_census:false};
})
