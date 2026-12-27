function buildReceivedHistorySix(input,H){
 const require=(v,m)=>{if(!v)throw Error(m);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const json=x=>JSON.stringify(x,null,2)+"\n",pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const base=JSON.parse(input.base_union_text),prospective=JSON.parse(input.prospective_union_text);
 require(base.provider_count===104&&base.providers.length===104,"exact base104");
 const wanted=prospective.providers.slice(104,110).map(x=>x.module);
 const groups=[],extra=[],addresses=[];
 for(const pair of input.groups){
  const d=JSON.parse(pair.descriptor.text),c=JSON.parse(pair.case.text);
  require(d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED","actual v2 descriptor");
  require(d.case_id===c.case_id&&eq(d.module_order,c.providers.map(x=>x.module)),"exact group module order");
  require(eq(d.original,c.original)&&eq(d.original_partition,c.original_partition)&&eq(d.accepted_records,c.providers.map(p=>p.accepted_record)),"original acceptance/partition");
  require(d.received_original_requests===1&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0,"actual receiver boundary");
  require(d.selected_member_count===3+7*c.providers.length&&Object.keys(d.carrier.members).length===d.selected_member_count,"complete selected members");
  require(eq(H(pair.case.text),pin(d.case_origin))&&pair.case.commit===d.case_origin.commit&&pair.case.path===d.case_origin.path,"actual received CASE");
  const descriptorOrigin={commit:pair.descriptor.commit,path:pair.descriptor.path,...H(pair.descriptor.text)};
  addresses.push({...descriptorOrigin,content_kind:"utf8",read_roles:["received_history6_descriptor"]});
  for(const [role,o]of Object.entries(d.carrier.members)){
   const m=input.members.find(x=>x.case_id===d.case_id&&x.role===role);
   require(m&&m.binding.entry.sha===o.git_blob&&m.binding.entry.size===o.bytes&&m.metadata.sha===o.commit,"actual received member path");
   if(!m.opaque)require(eq(H(m.text),pin(o)),"whole ordinary member bytes");
   addresses.push({...o,content_kind:m.opaque?"opaque":"utf8",read_roles:["received_history6_"+role]});
  }
  groups.push({case_id:c.case_id,case_file:"received-history-groups/"+c.case_id+"/CASE.json",case_pin:H(pair.case.text),module_order:d.module_order,
   purpose:c.purpose,original:c.original,original_partition:c.original_partition,historical_context_provider_count:c.original_old_module_count,
   selected_member_count:d.selected_member_count,descriptor_origin:descriptorOrigin,case_origin:d.case_origin,receiver_identity:d.receiver,carrier:d.carrier});
  for(const provider of c.providers){
   const old=prospective.providers.find(x=>x.module===provider.module),v=d.providers[provider.module];
   require(old&&eq({bytes:old.source.bytes,sha256:old.source.sha256},v.source)&&eq({bytes:old.object.bytes,sha256:old.object.sha256},v.object),"saved accepted pair unchanged");
   require(eq(provider.imports,old.imports)&&eq(v.imports,old.imports)&&v.accepted_key===null,"exact direct imports and null key");
   const source=d.carrier.members[provider.module+"/source"],object=d.carrier.members[provider.module+"/object"];
   extra.push({...old,source,object,imports:provider.imports,restoration:"received_history6",accepted_key:null,
    acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",original_source_authority:old.source,
    transport_status:"VERIFIED_RECEIVED_GIT_BINDING_NATIVE_RESTORATION_PENDING",carrier:d.carrier,
    received:{case_id:c.case_id,descriptor_origin:descriptorOrigin,carrier_commit:d.carrier.commit,original:c.original,original_partition:c.original_partition}});
  }
 }
 require(eq(extra.map(p=>p.module),wanted)&&extra.length===6,"fixed six provider order");
 require(addresses.length===50&&new Set(addresses.map(x=>x.commit+":"+x.path)).size===50,"two descriptors plus48 members");
 const union={schema:"p196-next-eight-provider-union110-v1",status:"VERIFIED_ORIGINAL_TRANSPORT_BINDINGS_NATIVE_PENDING",
  provider_count:110,source_object_files:220,legacy_module_count:6,legacy_graft_count:111,base_union_pin:H(input.base_union_text),
  standard_modules:base.standard_modules,order:base.order.concat(wanted),providers:base.providers.concat(extra),
  original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,ref_mutations:0};
 const unionText=json(union);
 const actualBytes=addresses.reduce((n,o)=>n+o.bytes,0),largest=Math.max(...addresses.filter(o=>o.content_kind==="opaque").map(o=>o.bytes));
 require(actualBytes===12322856&&largest===4572216,"measured six member bounds");
 const plan={schema:"p196-next8-received-history6-restoration-plan-v1",status:"VERIFIED_RECEIVED_MEMBERS",
  module_order:wanted,provider_count_before:104,provider_count_after:110,extra_provider_count:6,
  source_object_files_before:208,source_object_files_added:12,source_object_files_after:220,
  base_union_pin:H(input.base_union_text),complete_union_pin:H(unionText),validator_pin:H(input.validator_text),
  groups,limits:{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216},
  measured_selected_and_descriptor_bytes:actualBytes,measured_largest_object_bytes:largest,
  original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,canonical_keys_created:0,trace_files_created:0,ref_mutations:0,
  production_intake_performed_by_this_preparation:false,
  qualification:"Actual six accepted providers are installed from already published original Git members; each full historical context is preserved and each selected direct import is checked against the restored current closure. Transport caps do not alter proof resources."};
 const planText=json(plan),frames=[];let s=input.baseline_restorer;
 const replace=(oldText,newText,count=1)=>{require(s.split(oldText).length-1===count,"exact frame "+oldText.slice(0,60));frames.push({old:oldText,new:newText,count});s=s.split(oldText).join(newText);};
 const line=(name,value)=>{const old=s.match(new RegExp("^"+name+" = .+$","m"))?.[0];require(old,"global "+name);replace(old,name+" = "+value);};
 const pyTuple=xs=>"("+xs.map(x=>JSON.stringify(x)).join(", ")+",)";
 line("MODULES",pyTuple(wanted));line("MAX_OBJECT_BYTES","8388608");line("PLAN_PIN",JSON.stringify(H(planText)));
 line("BASE_UNION_PIN",JSON.stringify(H(input.base_union_text)));line("COMPLETE_UNION_PIN",JSON.stringify(H(unionText)));
 line("CASE_ORDER",pyTuple(groups.map(x=>x.case_id)));
 line("CASE_PINS",JSON.stringify(Object.fromEntries(groups.map(x=>[x.case_id,x.case_pin]))));
 line("CASE_MODULES",JSON.stringify(Object.fromEntries(groups.map(x=>[x.case_id,x.module_order]))));
 line("CASE_PURPOSES",JSON.stringify(Object.fromEntries(input.groups.map(x=>{const c=JSON.parse(x.case.text);return[c.case_id,c.purpose];}))));
 line("CASE_CONTEXT_COUNTS",JSON.stringify(Object.fromEntries(groups.map(x=>[x.case_id,x.historical_context_provider_count]))));
 const all=(a,b)=>replace(a,b,s.split(a).length-1);
 all("EXTRA_RECEIVED_GIT6","EXTRA_RECEIVED_HISTORY6");
 all("p196-five104-received-git6-restoration-plan-v1","p196-next8-received-history6-restoration-plan-v1");
 all("VERIFIED_RECEIVED_GIT6_DATA_ONLY","VERIFIED_RECEIVED_HISTORY6_DATA_ONLY");
 all('"received_git6"','"received_history6"');
 all("received-groups/","received-history-groups/");
 all("PROVIDER_UNION98.json","PROVIDER_UNION__BASE__.json");
 all("PROVIDER_UNION104.json","PROVIDER_UNION110.json");
 all("PROVIDER_UNION__BASE__.json","PROVIDER_UNION104.json");
 all("== 104","== __COMPLETE__");all(": 104",": __COMPLETE__");
 all("== 98","== 104");all(": 98",": 104");
 all("== __COMPLETE__","== 110");all(": __COMPLETE__",": 110");
 all("== 208","== 220");all("== 196","== 208");
 all("selected_members == 51","selected_members == 48");
 all("three groups","two groups");
 for(const [a,b]of [["exact98","exact104"],["Exact98","Exact104"],["base98","base104"],["Base98","Base104"],["current98","current104"],["Current98","Current104"],["complete104","complete110"],["Complete104","Complete110"]])if(s.includes(a))all(a,b);
 let inv=s;for(const f of [...frames].reverse()){require(inv.split(f.new).length-1===f.count,"inverse frame cardinality");inv=inv.split(f.new).join(f.old);}
 require(inv===input.baseline_restorer,"complete installer inverse");
 return{plan,planText,union,unionText,installer:s,frames,addresses,case_files:Object.fromEntries(input.groups.map(x=>{const c=JSON.parse(x.case.text);return["received-history-groups/"+c.case_id+"/CASE.json",x.case.text];}))};
}
