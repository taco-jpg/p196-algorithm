function deriveQ13SourceCollector(I,G,unchanged){
 const c=I.config,input=I.unchanged_generator_input;
 if(c.producer.head!=="4ef562956ea8c8f711e488dd5251344f9f68cca0"||c.producer.run!==52359914395||c.producer.job!==161948897033||c.producer.conclusion!=="success")throw Error("Exact successful q13 preparation02 producer required");
 if(JSON.stringify(c.actual_acquisition_order)!==JSON.stringify([18076259557,18076873548])||JSON.stringify(input.config.archives.map(a=>a.id))!==JSON.stringify([18076873548,18076259557]))throw Error("Exact actual/generator orders required");
 const intermediate=unchanged(input,G),groups={publisher:intermediate.groups.publisher.map(x=>({...x})),workflow:intermediate.groups.workflow.map(x=>({...x}))},postGroups={publisher:[],workflow:[]};
 function edit(role,s,label,before,after){
  const at=[];let pos=-1;while((pos=s.indexOf(before,pos+1))>=0)at.push(pos);
  if(at.length!==1)throw Error("Expected one exact post-derivation occurrence "+label);
  const out=s.slice(0,at[0])+after+s.slice(at[0]+before.length),r={label,before,after,count:1,positions_utf16:at,before_source:G.textPin(s),after_source:G.textPin(out)};
  groups[role].push(r);postGroups[role].push(r);return out;
 }
 let publisher=edit("publisher",intermediate.publisher,"restore_baseline_natural_sorted_archive_header","for aid in [18076873548, 18076259557]:","for aid in sorted(EXPECTED):");
 const pin=G.textPin(publisher);
 let workflow=edit("workflow",intermediate.workflow,"bind_final_publisher_byte_guard","assert p.stat().st_size == "+intermediate.pins.publisher.bytes,"assert p.stat().st_size == "+pin.bytes);
 workflow=edit("workflow",workflow,"bind_final_publisher_digest_guard",intermediate.pins.publisher.sha256,pin.sha256);
 const loop=s=>s.slice(s.indexOf("        for aid in "),s.indexOf("\n        flush()",s.indexOf("        for aid in ")));
 if(loop(publisher)!==loop(input.baseline.publisher))throw Error("Final whole archive loop changed");
 return{publisher,workflow,pins:{publisher:pin,workflow:G.textPin(workflow)},baseline:intermediate.baseline,groups,post_groups:postGroups,intermediate_pins:intermediate.pins,intermediate_generator_order:input.config.archives.map(a=>a.id),actual_acquisition_order:c.actual_acquisition_order,complete_archive_loop_unchanged:true,limits_unchanged:true};
}