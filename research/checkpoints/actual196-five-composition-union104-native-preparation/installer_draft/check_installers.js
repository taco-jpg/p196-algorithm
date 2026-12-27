function checkInstallers(I,O,H) {
 const checks=[],stable=x=>{if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x);};
 const eq=(a,b)=>stable(a)===stable(b),ok=(name,value)=>checks.push({name,pass:!!value});
 const inverse=(source,frames)=>{for(const f of [...frames].reverse()){if(source.split(f.after).length!==2)throw Error("inverse ambiguity "+f.label);source=source.replace(f.after,f.before);}return source;};
 const p4=I.existing.plan,p6=I.received.plan,u94=JSON.parse(I.base94_text),u98=JSON.parse(I.existing.union_text),u104=JSON.parse(I.received.complete_union_text);
 ok("existing4 whole inverse",inverse(O.existing.source,O.existing.frames)===I.existing.baseline);
 ok("received6 whole inverse",inverse(O.received.source,O.received.frames)===I.received.baseline);
 ok("existing4 all output pins",eq(H(O.existing.source),O.existing.source_pin));
 ok("received6 all output pins",eq(H(O.received.source),O.received.source_pin));
 ok("four and six unique selections",new Set(p4.module_order).size===4&&new Set(p6.module_order).size===6&&!p4.module_order.some(x=>p6.module_order.includes(x)));
 ok("fixed3 group sizes",eq(p6.groups.map(g=>g.module_order.length),[3,1,2]));
 ok("fixed union sizes",eq([u94.provider_count,u98.provider_count,u104.provider_count],[94,98,104]));
 ok("exact source object counts",eq([u94.source_object_files,u98.source_object_files,u104.source_object_files],[188,196,208]));
 ok("literal94 in98",eq(u98.providers.slice(0,94),u94.providers)&&eq(u98.order.slice(0,94),u94.order));
 ok("literal94 in104",eq(u104.providers.slice(0,94),u94.providers)&&eq(u104.order.slice(0,94),u94.order));
 const b98=new Map(u98.providers.map(x=>[x.module,x])),b104=new Map(u104.providers.map(x=>[x.module,x]));
 ok("literal98 rows in104",u98.providers.every(x=>eq(b104.get(x.module),x)));
 ok("exact union orders",u98.order.every((x,i)=>x===u98.providers[i].module)&&u104.order.every((x,i)=>x===u104.providers[i].module));
 ok("whole original94 source pin in plan",eq(H(I.base94_text),p4.base_union_pin));
 ok("actual existing plan pin",O.existing.source.includes("PLAN_PIN = "+JSON.stringify(H(I.existing.plan_text))));
 ok("actual received plan pin",O.received.source.includes("PLAN_PIN = "+JSON.stringify(H(I.received.plan_text))));
 ok("literal validator pin",eq(H(I.validator_text),p6.validator_pin)&&O.received.source.includes("VALIDATOR_PIN = "+JSON.stringify(H(I.validator_text))));
 ok("actual original94 guard",O.existing.source.includes('union["providers"][:94] == original94["providers"]'));
 ok("fixed object cap admits all10",p4.providers.every(p=>p.members.object.bytes<=4194304)&&p6.groups.every(g=>Object.entries(g.carrier.members).every(([k,v])=>!k.endsWith("/object")||v.bytes<=4194304)));
 const total4=p4.providers.reduce((n,p)=>n+Object.values(p.members).reduce((s,v)=>s+v.bytes,0),0);
 const total6=p6.groups.reduce((n,g)=>n+g.descriptor_origin.bytes+Object.values(g.carrier.members).reduce((s,v)=>s+v.bytes,0),0);
 ok("bounded four transport",total4<=8388608);
 ok("bounded six transport",total6<=16777216);
 for(const p of p4.providers){
  ok(p.module+" direct imports in94",p.imports.every(d=>u94.order.includes(d)));
  ok(p.module+" all full endpoints",eq(p.endpoints,p.accepted_record.endpoints)&&eq(p.endpoints,p.full_type.endpoints)&&eq(p.full_type.full_public_types,p.full_type.full_expanded_types));
  ok(p.module+" null accepted key",p.accepted_key===null&&b98.get(p.module).accepted_key===null);
  ok(p.module+" original carrier roles",Object.keys(p.members).length===10&&Object.values(p.members).every(x=>x.commit===p.carrier_commit));
 }
 for(const row of I.original_stages){
  const p=p4.providers.find(p=>p.module===row.module),stage=JSON.parse(row.content),saved=p.saved_stage_records.filter(s=>s.kind===row.kind);
  ok(row.module+" "+row.kind+" original text pin",eq(H(row.content),{bytes:row.origin.bytes,sha256:row.origin.sha256,git_blob:row.origin.git_blob}));
  const exp={...saved[0]},receipt=p.accepted_record.stage_receipts.find(s=>s.name.split("-")[1]===row.kind);
  ok(row.module+" "+row.kind+" unique saved stage",saved.length===1&&!!receipt);
  if("name" in exp){ok(row.module+" "+row.kind+" exact saved name",exp.name===receipt.name);delete exp.name;}
  ok(row.module+" "+row.kind+" complete original stage",eq(stage,exp));
  ok(row.module+" "+row.kind+" PASS status",stage.status==="PASS"&&stage.returncode===0&&!stage.warning_seen&&!stage.timed_out&&!stage.interrupted&&stage.failure===null);
 }
 const available=new Map(u98.providers.map(x=>[x.module,x]));
 for(const g of p6.groups){
  const c=JSON.parse(I.received.case_texts[g.case_file]),drow=I.descriptors.find(d=>d.case_id===g.case_id),d=JSON.parse(drow.content);
  ok(g.case_id+" exact descriptor pin",eq(H(drow.content),{bytes:g.descriptor_origin.bytes,sha256:g.descriptor_origin.sha256,git_blob:g.descriptor_origin.git_blob}));
  ok(g.case_id+" literal CASE pin",eq(H(I.received.case_texts[g.case_file]),g.case_pin));
  ok(g.case_id+" descriptor original identity",eq(d.original,c.original)&&eq(d.original_partition,c.original_partition)&&d.original_source_packet_commit===c.original_source_packet_commit);
  ok(g.case_id+" exact accepted records/types",eq(d.accepted_records,c.providers.map(p=>p.accepted_record))&&eq(d.full_public_types,Object.fromEntries(c.providers.map(p=>[p.module,p.full_type]))));
  ok(g.case_id+" actual portable carrier",eq(d.carrier,g.carrier)&&eq(d.case_origin,g.case_origin)&&eq(d.receiver,g.receiver_identity));
  ok(g.case_id+" process boundaries",d.received_original_requests===1&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0);
  ok(g.case_id+" full historical context binding",d.dependency_context_sha256===c.dependency_context_sha256&&eq(d.expected_old_objects,c.expected_old_objects));
  ok(g.case_id+" selected roles",Object.keys(g.carrier.members).length===3+7*c.providers.length);
  for(const p of c.providers){
   ok(p.module+" current direct deps available",p.imports.every(dep=>available.has(dep)));
   ok(p.module+" direct source object equality",p.imports.every(dep=>["source","object"].every(role=>eq(p.direct_dependency_pins[dep][role],{bytes:available.get(dep)[role].bytes,sha256:available.get(dep)[role].sha256}))));
   ok(p.module+" exact current provider pairs",["source","object"].every(role=>eq(d.providers[p.module][role],{bytes:b104.get(p.module)[role].bytes,sha256:b104.get(p.module)[role].sha256})));
   available.set(p.module,b104.get(p.module));
  }
 }
 ok("complete restored closure104",available.size===104&&u104.order.every(m=>available.has(m)));
 ok("SevenSix historical only",!u104.order.some(m=>m.endsWith(".SevenSixElevenAffineIncomingProfile")));
 ok("174 excluded",!u104.order.some(m=>m.endsWith(".TenSeventeenFourIncomingProfile")));
 for(const [label,source]of [["git4",O.existing.source],["git6",O.received.source]]){
  ok(label+" no subprocess or endpoint import",!/(?:^|\n)(?:import|from) (?:subprocess|urllib|requests|http|socket|os)\b/.test(source));
  ok(label+" no process API",!/(?:Popen|subprocess\.|os\.system|eval\(|exec\()/.test(source));
  ok(label+" no overwrite",source.includes('"xb"')&&source.includes('"Refuse overwrite"'));
  ok(label+" no trace or ledger",source.includes('context.rglob("*.trace")')&&source.includes('context.rglob("kernel-replay-ok.json")'));
 }
 ok("received helpers literal",O.received.literal_helpers_preserved===true);
 return {schema:"p196-five104-installer-static-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,transport_bytes:{existing4:total4,received6:total6},qualification:"Pure JavaScript source/data checks only. Python syntax/runtime, restored payloads and native stages remain unexecuted."};
}
