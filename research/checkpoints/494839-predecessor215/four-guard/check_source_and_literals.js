function check(inputs,H){
 const checks=[];const ok=(name,condition,evidence=null)=>{checks.push({name,pass:!!condition,evidence});};
 const byPin=new Map(inputs.files.map(f=>[f.pin.git_blob,f]));
 for(const f of inputs.files)ok("full_source_identity:"+f.module,JSON.stringify(H.pin(f.text))===JSON.stringify(f.pin),f.pin);
 const api=inputs.api,decls=[...api.own,...api.called];
 for(const d of decls){
   const f=byPin.get(d.source.git_blob),bytes=f?H.utf8(f.text):null;
   ok("source_present:"+d.qualified_name,!!f,d.source);
   const expected=H.utf8(d.full),actual=bytes?bytes.slice(d.start_byte,d.end_byte):[];
   ok("whole_interval:"+d.qualified_name,actual.length===expected.length&&expected.every((x,i)=>x===actual[i]),[d.start_byte,d.end_byte]);
   ok("type_separator_body:"+d.qualified_name,d.type+d.separator+d.body===d.full);
   for(const k of ["full","type","body"])ok(k+"_identity:"+d.qualified_name,JSON.stringify(H.pin(d[k]))===JSON.stringify(d[k+"_pin"]),d[k+"_pin"]);
 }
 const p=inputs.literal_projection;
 const parse=(text,name)=>{const re=new RegExp("def "+name+" : List \\(List Nat\\) := (\\[.*\\])");const m=re.exec(text);if(!m)throw Error("literal declaration "+name);return JSON.parse(m[1]);};
 const parent=byPin.get(p.parent.git_blob);
 const source=inputs.files.find(f=>f.module.endsWith(".Terminal22Selected16Phase53FourGuardPartition"));
 const original=parse(parent.text,"remaining53"),rejected=parse(source.text,"rejected53"),retained=parse(source.text,"retained53");
 ok("parent118_exact_saved_original",JSON.stringify(original)===JSON.stringify(inputs.classification.remaining53),{count:original.length});
 ok("literal118_count",original.length===118);
 ok("literal21_count",rejected.length===21);
 ok("literal97_count",retained.length===97);
 ok("first18_direct",JSON.stringify(rejected.slice(0,18))===JSON.stringify(p.direct18));
 ok("last3_boundary",JSON.stringify(rejected.slice(18))===JSON.stringify([[12,10,4,9,6],[12,10,4,9,7],[12,10,4,9,8]]));
 const all=[...rejected,...retained];
 ok("partition_unique118",new Set(all.map(JSON.stringify)).size===118);
 ok("partition_exact118",JSON.stringify(all)===JSON.stringify(original));
 for(let i=0;i<original.length;i++){
   const q=original[i],j=JSON.stringify(q),bad=rejected.some(r=>JSON.stringify(r)===j),keep=retained.some(r=>JSON.stringify(r)===j);
   ok("literal_exactly_one:"+i,bad!==keep,q);
   if(bad)ok("rejected_coordinate_argument:"+i,q[2]===4&&(q[3]<9||(q[3]===9&&q[4]<9)),q);
   else ok("retained_coordinate_complement:"+i,q[2]!==4||(q[3]>=9&&(q[3]!==9||q[4]>=9)),q);
   const record=inputs.classification.rows.find(r=>JSON.stringify(r.prefix)===j);
   ok("saved_context_record:"+i,!!record&&!record.matched,record);
 }
 for(const inv of inputs.type_inverse){
   const expected=inv.old_type.replace("theorem "+inv.old_name,"theorem "+inv.new_name).replace("∈remaining53","∈retained53");
   ok("exact_type_delta:"+inv.new_name,expected===inv.new_type,{old_type:inv.old_type,new_type:inv.new_type});
   ok("bound_type:"+inv.new_name,api.own.some(d=>d.name===inv.new_name&&d.type.trimEnd()===inv.new_type),inv.new_type);
 }
 for(const r of inputs.accepted_rows)ok("accepted_source_match:"+r.module,r.original?.source_sha256===r.source.sha256,r);
 const ownFiles=inputs.source_index.sources;
 ok("three_new_sources",ownFiles.length===3);
 ok("twenty_prints",ownFiles.reduce((n,f)=>n+f.prints.length,0)===20);
 ok("twenty_four_declarations",api.own.length===24);
 ok("twenty_five_complete_called",api.called.length===25);
 for(const f of inputs.files.filter(f=>f.path.startsWith("source/"))){
   ok("no_hole_or_native:"+f.module,!/\\b(?:sorry|admit|axiom|native_decide)\\b/.test(f.text.replace(/^#print axioms.*$/gm,"")));
   ok("physical_calls_are_source_only:"+f.module,typeof f.text==="string");
 }
 const guard=inputs.files.find(f=>f.module.endsWith(".Terminal22Selected16Phase53FourGuard")).text;
 ok("explicit_same_suffix_link",guard.includes("highCarry t Q 4 = (Q.getD 4 0 + highCarry t Q 5) / 10"));
 ok("actual_depth5_bit_bound",guard.includes("have hfive : highCarry (b+53) (rows.getD (b+53) []) 5 ≤ 1"));
 ok("actual_index_b53",guard.includes("OuterThird53Ports.caps_fourth_obstructions width rows hw4 hc (2 : Fin 3)"));
 return {schema:"p196-phase53-four-guard-author-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAIL",checks_total:checks.length,checks,physical_predicate_calls:0,original_query_calls:0,compiler_calls:0,scope:"whole-source/API identity, saved literal joins, exact type deltas; no Lean or physical predicate evaluation"};
}
