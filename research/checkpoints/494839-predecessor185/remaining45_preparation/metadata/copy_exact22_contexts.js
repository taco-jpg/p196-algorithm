function prepareRemaining22Input(prior, summary, previousInput, terminalSource, pins) {
"use strict";
const require=(x,m)=>{if(!x)throw Error(m);}, equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
require(prior.schema==="p196-six-phase27-endpoints-through36-result-v1"&&prior.status==="COMPLETE","PRIOR_RESULT");
require(prior.scope.source_phase===27&&prior.scope.terminal_phase===36&&prior.nodes.length===312&&prior.witnesses.length===126,"PRIOR_SCOPE");
require(summary.remaining_rows.length===22&&summary.counts.existing_earlier_forest===20,"FIXED22");
const terminalLine=terminalSource.split("\n").filter(s=>/^  \| 45 =>/.test(s));
require(terminalLine.length===1,"DOMAIN45_LINE");
const terminal45_domain=JSON.parse(terminalLine[0].slice(terminalLine[0].indexOf("=>")+2).trim());
require(terminal45_domain.length===97&&terminal45_domain.every(q=>q.length===4),"DOMAIN45_LITERAL");
const roots=[],context_table=[];
summary.remaining_rows.forEach((prefix,rootId)=>{
 const found=prior.nodes.filter(n=>n.phase===36&&equal(n.prefix,prefix));
 require(found.length===1&&prefix.length===10,"EXACT_TERMINAL_NODE");
 const node=found[0],context_ids=[];
 require(equal(node.context_ids,[21,22,23]),"THREE_ORIGINAL_CONTEXTS");
 for(const oldId of node.context_ids){
  const c=prior.context_table[oldId];
  require(c.id===oldId&&c.root===4&&equal([c.seed,c.code],[[0,4],[2,5],[4,5]][oldId-21]),"ORIGINAL_SEED_CODE");
  const matches=prior.witnesses.map((w,i)=>({w,i})).filter(x=>x.w.terminal_id===node.id&&x.w.context_id===oldId);
  require(matches.length===1&&equal(matches[0].w.terminal_prefix,prefix)&&matches[0].w.edge_ids.length===9,"EXACT_ORIGINAL_WITNESS");
  const id=context_table.length;context_ids.push(id);
  context_table.push({id,root:rootId,prior_node_id:node.id,prior_context_id:oldId,
   seed:c.seed,code:c.code,prior_root:c.root,original_phase27_context:c,
   prior_witness_position:matches[0].i,prior_witness:matches[0].w});
 }
 roots.push({id:rootId,prior_node_id:node.id,prefix:prefix.slice(),context_ids});
});
require(context_table.length===66,"ALL66_CONTEXTS");
require(new Set(roots.map(r=>JSON.stringify(r.prefix))).size===22,"ROOTS_DISTINCT");
return {schema:"p196-remaining22-phase36-through45-input-v1",
 source_phase:36,terminal_phase:45,roots,context_table,
 original_result:pins.original_result,remaining_summary:pins.remaining_summary,
 prior_inputs:pins.prior_inputs,remaining_boundary:pins.remaining_boundary,
 left_rows:previousInput.left_rows,terminal45_domain,source_pins:pins.sources,
 limits:{wall_ms:15000,max_nodes:22506,max_bit_obligations:22484,
  max_context_witnesses:33792,max_output_bytes:134217728},
 qualification:{
  source:"Only the exact22 remaining phase36 literals. All66 original terminal/context pairs are copied, with complete earlier witness locators.",
  carry:"Both eta=0 and eta=1 are required for every reachable phase36..44 physical prefix. No code gate is newly imposed after24.",
  target_guard:"Full unchanged oneGuard37..45. Phase45 includes terminalDomain45, the [4,5,10,9] exclusion and the repeated profileWidth45=4 domain check.",
  terminal:"Phase45 only. A retained terminal is unresolved beyond45; no later filtering or whole-cap conclusion.",
  inherited_search:"No original transition query, frozen4238 invocation or classifier is rerun.",
  native:"NOT_INVOKED"}
};
}
