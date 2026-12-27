function compareFresh25ProjectedProviders(texts, boundary, H) {
"use strict";
const started=Date.now(),checks=[];
function demand(ok,name){if(!ok)throw new Error(name);checks.push(name);}
function budget(){if(Date.now()-started>15000)throw new Error("LITERAL_CHECK_WALL_LIMIT");}
function samePin(a,b){return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function key(q){return JSON.stringify(q);}
demand(boundary.schema==="p196-fresh25-projected-provider-boundary-v1","boundary_schema");
demand(boundary.scope==="LITERAL_PROJECTION_MEMBERSHIP_ONLY","literal_only_scope");
demand(Object.keys(texts).sort().join("|")===Object.keys(boundary.inputs).sort().join("|"),"exact_input_keys");
let inputBytes=0;
for(const [name,pin] of Object.entries(boundary.inputs)){
 demand(typeof texts[name]==="string","input_text:"+name);
 const observed=H.pin(texts[name]);demand(samePin(observed,pin),"input_pin:"+name);
 inputBytes+=observed.bytes;budget();
}
demand(inputBytes<=4194304,"input_byte_cap");
const api=JSON.parse(texts.api),decisions=JSON.parse(texts.selection),locators=JSON.parse(texts.locators);
demand(api.schema==="p196-fresh25-projected-provider-exact-api-v1","api_schema");
demand(api.sources.length===7&&api.declarations.length===34,"complete_source_api_counts");
const declarations=new Map();
for(const d of api.declarations){
 demand(!declarations.has(d.key),"unique_declaration:"+d.key);
 const sourceKey=d.key.split(".")[0],source=texts[sourceKey],position=source.indexOf(d.full);
 demand(position>=0&&source.indexOf(d.full,position+1)<0,"whole_declaration_unique:"+d.key);
 demand(H.utf8(source.slice(0,position)).length===d.start_byte,"declaration_start:"+d.key);
 demand(d.start_byte+H.utf8(d.full).length===d.end_byte,"declaration_end:"+d.key);
 demand(d.full===d.type+d.separator+d.body,"complete_declaration_boundary:"+d.key);
 demand(samePin(H.pin(d.full),d.full_pin)&&samePin(H.pin(d.type),d.type_pin)&&samePin(H.pin(d.body),d.body_pin),"declaration_pins:"+d.key);
 demand(samePin(d.source,boundary.inputs[sourceKey]),"declaration_source:"+d.key);
 declarations.set(d.key,d);
}
const expectedOne=["old25.pTree25","mid25.nTree25","column.rTree25","mixed25.aTree25","three25.aTree25","earlier25.aTree25"];
const expectedTwo=["mixed25.twoTree25","three25.bTree25","earlier25.bTree25"];
demand(key(api.one_provider_leaf_order)===key(expectedOne),"exact_one_leaf_order");
demand(key(api.two_provider_leaf_order)===key(expectedTwo),"exact_two_leaf_order");
const compositions={
 "earlier25.oneTree25":".join Terminal22PersistentThreeColumnFourCut.oneTree25 (.leaf aTree25)",
 "earlier25.twoTree25":".join Terminal22PersistentThreeColumnFourCut.twoTree25 (.leaf bTree25)",
 "three25.oneTree25":".join Terminal22PersistentTwoColumnFourCut.oneTree25 (.leaf aTree25)",
 "three25.twoTree25":".join (.leaf Terminal22PersistentTwoColumnFourCut.twoTree25) (.leaf bTree25)",
 "mixed25.priorTree25":"Terminal22TenOneFiveEighteenColumn.fTree25",
 "mixed25.oneTree25":".join priorTree25 (.leaf aTree25)",
 "column.fTree25":".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree25) (.leaf Terminal22PersistentColumnFiveCut.nTree25)) (.leaf rTree25)"
};
const normalize=s=>s.replace(/\s+/g,"");
for(const [name,body]of Object.entries(compositions))demand(normalize(declarations.get(name).body)===normalize(body),"forest_composition:"+name);
demand(texts.tree_reference.includes("| .node left value right => members left ++ [value] ++ members right"),"accepted_tree_members_order");
demand(texts.forest_reference.includes("| .leaf t => members t")&&texts.forest_reference.includes("| .join a b => forestMembers a ++ forestMembers b"),"accepted_forest_members_order");
let totalLiteralNodes=0;
function literalRows(name,width){
 const body=declarations.get(name).body;let position=0;
 const skip=()=>{while(position<body.length&&/\s/.test(body[position]))position++;};
 function take(token){skip();if(!body.startsWith(token,position))throw new Error("TREE_TOKEN:"+name+":"+position);position+=token.length;}
 function row(){
  skip();const match=body.slice(position).match(/^\[\s*(?:\d+(?:\s*,\s*\d+)*)?\s*\]/);
  if(!match)throw new Error("ROW_LITERAL:"+name+":"+position);
  position+=match[0].length;const q=JSON.parse(match[0]);
  if(q.length!==width||q.some(x=>!Number.isInteger(x)||x<0||x>18))throw new Error("ROW_BOUND:"+name);
  return q;
 }
 function tree(depth){
  if(depth>64)throw new Error("TREE_DEPTH");skip();
  if(body[position]==="("){take("(");const rows=tree(depth+1);take(")");return rows;}
  if(body.startsWith(".empty",position)){take(".empty");return[];}
  take(".node");if(++totalLiteralNodes>10000)throw new Error("TREE_NODE_CAP");
  const left=tree(depth+1),value=row(),right=tree(depth+1);return left.concat([value],right);
 }
 const rows=tree(0);skip();demand(position===body.length,"complete_literal_body:"+name);
 demand(new Set(rows.map(key)).size===rows.length,"unique_literal_rows:"+name);
 return rows;
}
const fresh=literalRows("fresh25.fresh25Tree",14);
demand(fresh.length===1512,"fixed_fresh25_count");
const leaves={};
for(const name of expectedOne)leaves[name]=literalRows(name,12);
for(const name of expectedTwo)leaves[name]=literalRows(name,13);
function membershipMap(names){
 const map=new Map();
 for(const name of names)leaves[name].forEach((q,i)=>{
  const k=key(q),v=map.get(k)||[];v.push({declaration:name,row_index:i,full_declaration_pin:declarations.get(name).full_pin});map.set(k,v);
 });
 return map;
}
const one=membershipMap(expectedOne),two=membershipMap(expectedTwo);
demand(decisions.length===16,"fixed_selection_count");
const expectedKeys=[[171,1],[171,2],[171,5],[171,6],[165,0],[165,1],[165,2],[165,3],[164,0],[164,1],[164,2],[164,3],[166,0],[166,1],[166,2],[166,3]];
const expectedCodes=[4,2,5,3,0,4,1,5,2,6,1,5,2,6,1,5];
const choices=decisions.map((d,i)=>{
 demand(d.selection_index===i&&key(d.decision_key)===key(expectedKeys[i]),"selection_identity:"+i);
 demand(d.remaining_forced_code_at22===expectedCodes[i]&&d.saved_context.forced_code===expectedCodes[i],"selection_original_code:"+i);
 demand(d.saved_context.same_context_id===Math.floor(i/4),"selection_same_context:"+i);
 return{selection_index:i,decision_key:d.decision_key,same_context_id:d.saved_context.same_context_id,parameter:d.saved_context.parameter,original_packed_code:d.remaining_forced_code_at22,saved_row_count:0,one:0,two:0,both:0,covered:0,uncovered:0,first_uncovered:null,actual_reachability_claim:false};
});
demand(texts.phase25.endsWith("\n"),"complete_subset_newline");
const rawLines=texts.phase25.slice(0,-1).split("\n");
demand(rawLines.length===1512&&locators.records.length===1512,"exact_node_locator_count");
demand(samePin(locators.subset,boundary.inputs.phase25),"locator_subset_identity");
demand(locators.original.git_blob==="3609abd0c623880fed0419dd1e1da62161c91d4b"&&locators.original.bytes===24317457,"original_node_identity");
const byPrefix=new Map(),ids=new Set();let expectedOffset=12730294;
for(let i=0;i<rawLines.length;i++){
 const line=rawLines[i]+"\n",r=JSON.parse(rawLines[i]),l=locators.records[i];
 demand(Array.isArray(r)&&r.length===8&&/^future:25:\d+,\d+,\d+,\d+$/.test(r[0]),"saved_node_shape:"+i);
 demand(!ids.has(r[0]),"unique_saved_node:"+i);ids.add(r[0]);
 demand(Number.isInteger(r[1])&&r[1]>0&&r[1]<65536,"saved_selection_mask:"+i);
 demand(r[4]===null&&Array.isArray(r[5])&&r[5].length===14,"saved_phase25_depth:"+i);
 demand(l.original_line===42915+i&&l.start_byte===expectedOffset&&l.end_byte===expectedOffset+H.utf8(line).length,"original_line_interval:"+i);
 demand(samePin(H.pin(line),l.line_pin)&&l.node_id===r[0]&&l.selection_mask===r[1],"exact_line_mask_binding:"+i);
 expectedOffset=l.end_byte;
 const k=key(r[5]),list=byPrefix.get(k)||[];
 list.push({node_id:r[0],selection_mask:r[1],old_index:r[2],extras:r[3],remaining_forced_code:r[4],original_line:l.original_line,start_byte:l.start_byte,end_byte:l.end_byte,line_pin:l.line_pin,original_comparison_locator:r[7]});
 byPrefix.set(k,list);budget();
}
demand(expectedOffset===13174277,"final_original_byte_offset");
demand(byPrefix.size===fresh.length&&fresh.every(q=>byPrefix.has(key(q))),"source_literal_equals_saved_prefix_set");
const rows=[];let nOne=0,nTwo=0,nBoth=0,nCovered=0;
for(let index=0;index<fresh.length;index++){
 const q=fresh[index],oneMatches=one.get(key(q.slice(0,12)))||[],twoMatches=two.get(key(q.slice(0,13)))||[];
 const oneHit=oneMatches.length>0,twoHit=twoMatches.length>0,covered=oneHit||twoHit,origins=byPrefix.get(key(q));
 let mask=0;for(const o of origins)mask|=o.selection_mask;
 if(oneHit)nOne++;if(twoHit)nTwo++;if(oneHit&&twoHit)nBoth++;if(covered)nCovered++;
 for(let i=0;i<16;i++)if(mask&(1<<i)){
  const c=choices[i];c.saved_row_count++;if(oneHit)c.one++;if(twoHit)c.two++;if(oneHit&&twoHit)c.both++;if(covered)c.covered++;else{c.uncovered++;if(c.first_uncovered===null)c.first_uncovered={fresh_row_index:index,prefix:q,node_ids:origins.map(x=>x.node_id)};}
 }
 rows.push({fresh_row_index:index,prefix:q,one_projection:q.slice(0,12),two_projection:q.slice(0,13),one_matches:oneMatches,two_matches:twoMatches,covered,selection_mask:mask,origins});
 budget();
}
const output={schema:"p196-fresh25-projected-provider-literal-result-v1",status:"COMPLETE_LITERAL_MEMBERSHIP_COMPARISON_NATIVE_NOT_INVOKED",input_pins:boundary.inputs,source_api:boundary.inputs.api,scope:boundary.scope,counts:{fresh_rows:fresh.length,one_provider_literal_rows:expectedOne.reduce((n,k)=>n+leaves[k].length,0),two_provider_literal_rows:expectedTwo.reduce((n,k)=>n+leaves[k].length,0),one_provider_unique_rows:one.size,two_provider_unique_rows:two.size,one_hits:nOne,two_hits:nTwo,both_hits:nBoth,covered:nCovered,uncovered:fresh.length-nCovered,literal_nodes_parsed:totalLiteralNodes},provider_leaves:Object.fromEntries(Object.entries(leaves).map(([k,v])=>[k,{rows:v.length,full_declaration_pin:declarations.get(k).full_pin}])),all_fresh_rows_project:false===rows.some(x=>!x.covered),first_uncovered:rows.find(x=>!x.covered)||null,selection_contexts:choices,rows,checks,elapsed_ms:Date.now()-started,qualification:["Only exact stored list membership and take12/take13 projections were evaluated.","Selection masks preserve saved provenance; actual initial-cover and forced transition obligations are not supplied by this comparison.","No transition predicate, classifier, graph traversal, search, original extractor, native compiler or host tool was invoked."]};
const text=JSON.stringify(output)+"\n";if(H.utf8(text).length>2097152)throw new Error("output_byte_cap");
const pin=H.pin(text);budget();
return{text,value:output,pin,receipt:{elapsed_ms:Date.now()-started,output_bytes:pin.bytes,mathematical_transition_evaluations:0}};
}
