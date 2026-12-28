(function(c,baselinePublisher,baselineWorkflow,G){
 const edits=[
 ["SOURCE01","SOURCE02"],
 ["e8-phase-nine-fifth-carry624-source01-first-collector01",c.slug],
 ["e8_phase_nine_fifth_carry624_source01_first_collector01_v1",c.dir.split("/").pop()],
 ["e8-phase-nine-fifth-carry624-source-prepare01","e8-phase-nine-fifth-carry624-source-prepare02"],
 ["EightPhaseNineFifthCarry624Source01","EightPhaseNineFifthCarry624Source02"],
 ["52188121482",String(c.producer.run)],["161381209438",String(c.producer.job)],
 ["5678c3f2328262623695687b3ee293b80f12a274",c.producer.commit],
 ["18007437282",String(c.originals[0].id)],["18006169950",String(c.originals[1].id)],
 ["(483, \"9bdc5d5abfa41337584d38ed0203e52900bb530001be8dc43d69ea82708a5e19\"","("+c.originals[0].bytes+", \""+c.originals[0].sha256+"\""],
 ["(7981072, \"7a679bba3e5a34d845daa5555247929392f17e0bd900efad97853a51c97756eb\"","("+c.originals[1].bytes+", \""+c.originals[1].sha256+"\""]
 ];
 function apply(s,rs){return rs.reduce((v,[a,b])=>v.split(a).join(b),s);}
 const publisher=apply(baselinePublisher,edits),pin=G.textPin(publisher);
 const workflowEdits=[...edits,["15240",String(pin.bytes)],["2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0",pin.sha256]];
 const workflow=apply(baselineWorkflow,workflowEdits);
 const inversePublisher=apply(publisher,[...edits].reverse().map(([a,b])=>[b,a]));
 const inverseWorkflow=apply(workflow,[...workflowEdits].reverse().map(([a,b])=>[b,a]));
 if(inversePublisher!==baselinePublisher||inverseWorkflow!==baselineWorkflow)throw Error("full inverse mismatch");
 const count=(s,x)=>s.split(x).length-1;
 return {publisher,workflow,publisher_pin:pin,workflow_pin:G.textPin(workflow),edits:edits.map(([from,to])=>({from,to,publisher_count:count(baselinePublisher,from),workflow_count:count(baselineWorkflow,from)})),workflow_pin_edits:workflowEdits.slice(edits.length),inverse_publisher:inversePublisher,inverse_workflow:inverseWorkflow,full_inverse_exact:true};
})