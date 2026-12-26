function formatOriginalQuery12TupleOnce(rawQuery12,rawSavedFive,dataTemplate,definitions,pilot,hash){
"use strict";
const need=(v,m)=>{if(!v)throw Error(m);};
const nat=n=>Number.isSafeInteger(n)&&n>=0;
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pins={
query12:{blob:"34e51feeb460308d24487d4054d88c1c344cd030",sha256:"37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63",bytes:930382},
savedFive:{blob:"642a5de5fa93045b2b7ec841391702f179562c58",sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",bytes:1412837},
dataTemplate:{sha256:"e1f46f9ac0c98b99f0071ab5cd68ee4983719b0fa9cb80a72d4c5a165eaee919",bytes:825},
definitions:{sha256:"a89e0255ea7212d9d474c91e0df76b5e24e4d065aeeec2b5124226fe2c14cd54",bytes:5061},
pilot:{sha256:"69a9119ff7a5af9bee2e0cf8c21345f8aea5f3a64a76fc32be61c9830dfde429",bytes:437}
};
for(const [name,text]of Object.entries({query12:rawQuery12,savedFive:rawSavedFive,dataTemplate,definitions,pilot})){
need(typeof text==="string","input text "+name);const id=hash(text);need(id.sha256===pins[name].sha256&&id.bytes===pins[name].bytes,"exact input "+name);}
const q=JSON.parse(rawQuery12),five=JSON.parse(rawSavedFive);
need(q.schema==="p196-saved-eleventh-two-eight-words-product-v1"&&q.product_nodes===2957&&q.remaining_product_transitions===4743,"exact saved Query12 identity");
need(five.graph?.five_row_nodes?.length===2911,"original saved five-row shape");
const fields=[
["eleventh_parent_id","eight_word_prefix_code"],["tenth_parent_id"],
["ninth_parent_id","high_tail_prefix_code"],["eighth_parent_id"],
["seventh_parent_id","ninth_prefix_code"],["sixth_parent_id","triple_zero_prefix_code"],
["fifth_parent_id","new_interval_prefix_code"]];
const sizes=[2957,2946,2946,2943,2943,2933,2929],graphs=[];
let g=q.graph;
for(let d=0;d<7;d++){need(g&&same(g.node_fields,fields[d])&&Array.isArray(g.nodes)&&g.nodes.length===sizes[d],"literal ancestor schema "+d);graphs.push(g);if(d<6)g=g.parent_graph;}
need(!g.parent_graph,"no hidden parent graph");
need(same(g.parent_node_fields,["parent_id","twelve_prefix_code"])&&g.parent_node_payloads?.length===2921,"twelve literal table");
need(same(g.middle_node_fields,["parent_product_id","new_prefix_code"])&&g.middle_node_payloads?.length===2915,"second literal table");
need(same(g.ancestor_node_fields,["parent_five_row_id","prefix_code"])&&g.ancestor_node_payloads?.length===2913,"first literal table");
const radices=[512,512,1728,729,2097152,68719476736,2097152,2744];
const rows=[],records=[];let reads=0;
function at(a,i,len,label){need(nat(i)&&i<a.length,"literal index "+label);const r=a[i];reads++;need(Array.isArray(r)&&r.length===len&&r.every(nat),"literal row "+label);return r;}
for(let p=0;p<2957;p++){
 let id=p;const chain=[];
 for(let d=0;d<7;d++){const node=at(graphs[d].nodes,id,fields[d].length,"depth"+d);chain.push({id,node:node.slice()});id=node[0];}
 const twelve=at(g.parent_node_payloads,id,2,"twelve"),twelveId=id;
 const secondId=twelve[0],second=at(g.middle_node_payloads,secondId,2,"second");
 const firstId=second[0],first=at(g.ancestor_node_payloads,firstId,2,"first");
 const fiveId=first[0];need(fiveId<2911,"original five-row index");
 const history=five.graph.five_row_nodes[fiveId];need(history&&Array.isArray(history.path)&&history.path.length===5&&history.path.every(v=>nat(v)&&v<159),"literal original history");
 const codes=[first[1],second[1],twelve[1],chain[6].node[1],chain[5].node[1],chain[4].node[1],chain[2].node[1],chain[0].node[1]];
 codes.forEach((v,i)=>need(nat(v)&&v<radices[i],"exact component bound "+p+"/"+i));
 if(p<2911)need(chain.every(r=>r.id===p&&r.node[0]===p)&&twelveId===p&&secondId===p&&firstId===p&&fiveId===p,"original canonical identity "+p);
 rows.push(codes);records.push({parent:p,chain,twelve:{id:twelveId,row:twelve.slice()},second:{id:secondId,row:second.slice()},first:{id:firstId,row:first.slice()},five_id:fiveId,five_row:history.path.slice(),codes});
}
need(reads===29570,"fixed literal read budget");
const bounds=new Map();rows.forEach(row=>row.forEach((v,i)=>{const key=radices[i]+"_"+v;bounds.set(key,{v,radix:radices[i]});}));
const proofName=(r,v)=>"bound_"+r+"_"+v;
const boundText=[...bounds.values()].sort((a,b)=>a.radix-b.radix||a.v-b.v).map(x=>"private theorem "+proofName(x.radix,x.v)+" : "+x.v+" < "+x.radix+" := by decide").join("\n");
const rowText=rows.map(row=>"  ⟨"+row.map((v,i)=>"⟨"+v+","+proofName(radices[i],v)+"⟩").join(",")+"⟩").join(",\n");
need(dataTemplate.split("__BOUND_LEMMAS__").length===2&&dataTemplate.split("__TUPLE_ROWS__").length===2,"unique literal slots");
const data=dataTemplate.replace("__BOUND_LEMMAS__",boundText).replace("__TUPLE_ROWS__",rowText);
need(!/__[A-Z_]+__/.test(data),"all literal slots filled");
const sourceList=[
{module:"P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Data",source:data,endpoints:["UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.data_shape"]},
{module:"P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Definitions",source:definitions,endpoints:["UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.seed_state","UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.encoded_seed","UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.original_observation","UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.original_encoded_seed"]},
{module:"P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Block000",source:pilot,endpoints:["UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Block000.certified"]}
];
for(const s of sourceList){s.source_identity=hash(s.source);need(s.source_identity.bytes<=1048576,"source limit");s.audit=s.endpoints.join("\n")+"\n";s.audit_identity=hash(s.audit);}
return {schema:"p196-original-query12-inherited-tuples-format.v1",status:"FORMATTED_LITERAL_DATA_SOURCE_ONLY_UNCOMPILED",inputs:pins,modules:sourceList,rows:records,counts:{parents:2957,original_seeds:2911,components:8,literal_parent_reads:reads,bound_lemmas:bounds.size,new_modules:3,new_audits:6,pilot_seed_rows:16},activity:{formatter_invocations:1,monitor_invocations:0,graph_queries:0,old_graph_rebuilds:0,old_proof_calls:0,compiler_calls:0,object_decodes:0},qualifications:{all_old_component_codes_preserved:true,original_numeric_id_identity_checked:true,only_block000_attempted_by_source:true,remaining_blocks_not_generated:true,all_rows_seed_proof_claimed:false,original196_entry_claimed:false,physical_realization_claimed:false}};
}