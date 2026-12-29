function validateHighThreeFactoredRepair(input,H,extract){
 const {old,current,generated,model,state,plan,api}=input;
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{checks.push({name,pass:Boolean(pass),detail});if(!pass)throw Error("Static repair check: "+name);};
 check("current source identity",H.id(current).git_blob===input.current_id.git_blob,H.id(current));
 check("exact whole inverse",current.replace(generated.added_import,"").replace(generated.new_body,generated.old_body).replace(generated.added,"")===old,{spans:3});
 const publicNames=["phase26_phase28_high_three_prefix_check","complete_phase26_phase28_high_three_prefix_rows"];
 check("two public headers literal",publicNames.every(n=>extract(old,n).header===extract(current,n).header),{headers:2});
 check("complete second public declaration literal",extract(old,publicNames[1]).text===extract(current,publicNames[1]).text,{declarations:1});
 const definitionNames=["highThreeTargetPrefix","highThreePredecessorsLow","highThreePredecessorsHigh","highThreePredecessorRows","phase26PrefixPossible"];
 check("five definitions and twenty-two rows literal",definitionNames.every(n=>extract(old,n).text===extract(current,n).text),{definitions:5,rows:22});
 const options=t=>t.match(/^set_option .+$/gm)||[];
 check("resource and elaboration options literal",same(options(old),options(current))&&options(current).length===4,{options:options(current)});
 const imports=t=>t.match(/^import .+$/gm)||[];
 check("only accepted DAG import added",same(imports(current),[imports(old)[0],generated.added_import.trim(),imports(old)[1]]),{imports:imports(current)});
 const theoremNames=Array.from(current.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);
 const audits=Array.from(current.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm),m=>m[1]);
 check("every declaration audited once",theoremNames.length===1872&&audits.length===1872&&new Set(theoremNames).size===1872&&theoremNames.every(n=>audits.filter(a=>a===n).length===1),{bodies:1872,audits:1872});
 check("no nonstandard proof escape",!(/\b(?:sorry|admit|axiom|unsafe|native_decide|Classical)\b/.test(current)),{new_axioms:0});
 check("closed nested finite proof removed",!extract(current,publicNames[0]).text.includes("decide +kernel")&&(current.match(/decide \+kernel/g)||[]).length===475,{one_cell_checks:453,tiny_fixed_memberships:22});
 check("fresh graph and complete schedule",state.namespace===plan.namespace&&state.origin==="EMPTY_NEW_NAMESPACE"&&state.completedQueries.length===342&&state.nodes.length===3541&&new Set(state.completedQueries.map(q=>q.key)).size===342,{outer_queries:2,inner_queries:340});
 check("both outer parameters exact",state.completedQueries.filter(q=>q.kind==="outer").every(q=>same(q.word,plan.fixed_target)&&same(q.parameters,[1,0,0,q.port,7+q.port])),{root_ports:[0,1]});
 const inner=state.completedQueries.filter(q=>q.kind==="inner");
 check("all necessary inner roots empty with pad zero",inner.every(q=>q.row_count===0&&same(q.parameters,[0,0,0,q.port,0])&&q.word.length===8),{roots:inner.length});
 let expectedStart=0;
 check("all node chunks contiguous and full-readback",state.nodeChunks.every(c=>{const ok=c.query.node_start===expectedStart&&c.full_readback_exact===true;expectedStart=c.query.node_end;return ok;})&&expectedStart===state.nodes.length,{chunks:state.nodeChunks.length});
 const nodeOK=state.nodes.every((n,id)=>n[7].every(e=>e[4]<id)&&n[8]===(n[0].length?n[7].reduce((z,e)=>z+state.nodes[e[4]][8],0):1));
 check("saved postorder and row counts",nodeOK,{nodes:state.nodes.length});
 const starts=Array.from(current.matchAll(/^private theorem (hi3_[A-Za-z0-9_]+)/gm),m=>({name:m[1],start:m.index}));
 const bodyMap=new Map(starts.map(x=>[x.name,current.slice(x.start,current.indexOf("#print axioms",x.start))]));
 const transitionOK=model.transitions.every(t=>{
  const n=state.nodes[t.first_source_node];
  return n[0][0]===t.y&&same(n[1],t.seed)&&same(n.slice(2,7),t.parameters)&&same(n[7].map(e=>e.slice(0,3)),t.edges)&&
    bodyMap.get("hi3_step_"+t.id)?.includes("prefixPortTransitions "+t.y+" "+JSON.stringify(t.seed)+" "+t.parameters.join(" ")+"=");
 });
 check("one-cell facts bound to saved edges",transitionOK,{facts:model.transitions.length});
 const coreOK=model.cores.every(c=>c.source_nodes.every(id=>{const n=state.nodes[id];return n[8]===0&&same(n[0].slice(0,c.prefix.length),c.prefix)&&same(n.slice(2,7),c.parameters);})&&
  c.children.every(x=>x.core<c.id&&same(model.cores[x.core].prefix.concat(x.extra),c.prefix.slice(1)))&&
  bodyMap.get("hi3_empty_"+c.id)?.includes("(tail : List Nat)")&&
  bodyMap.get("hi3_empty_"+c.id)?.includes("PrefixPortCover ("+JSON.stringify(c.prefix)+"++tail)"));
 check("shared empty prefixes preserve arbitrary tails",coreOK,{lemmas:model.cores.length,max_prefix:Math.max(...model.cores.map(c=>c.prefix.length))});
 let childArithmetic=0;
 for(const c of model.cores)for(const x of c.children){
  const [a,b,d]=x.edge,[l,i]=c.parameters,g=(a+l)%10+(a+b)%10;
  const expected=[Math.floor((a+l)/10),Math.floor((g+i)/10),b,d,(g+d)%10];
  if(!same(model.cores[x.core].parameters,expected))throw Error("Child carry/port mismatch");
  const body=bodyMap.get("hi3_empty_"+c.id);
  if(!body.includes("hi3_empty_"+x.core+" ("+JSON.stringify(x.extra)+"++tail)"))throw Error("Child suffix argument mismatch");
  childArithmetic++;
 }
 check("empty child exact carries and suffix arguments",true,{joins:childArithmetic});
 check("excluded words require both exact roots",model.excluded.length===170&&model.excluded.every(x=>x.roots.length===2&&x.roots.every((r,k)=>r.port===k&&state.nodes[r.root][8]===0&&same(model.cores[r.core].prefix.concat(r.suffix),x.word)&&same(model.cores[r.core].parameters,[0,0,0,k,0]))),{words:170,root_joins:340});
 check("fixed allowed leaf facts only",model.leaves.filter(l=>l.kind==="allowed").length===22&&model.leaves.every(l=>l.kind==="allowed"?plan.fixed_rows[l.side===0?"low":"high"].some(w=>same(w,l.word)):same(model.excluded[l.excluded].word,l.word)),{leaf_words:model.leaves.length});
 let pathJoins=0;
 for(const p of model.paths){
  const n=state.nodes[p.source_node];
  if(!same(p.ys,n[0])||!same(p.parameters,n.slice(2,7))||p.prefix.length+p.ys.length!==8)throw Error("Outer path state");
  if(p.kind==="leaf"){if(!same(model.leaves[p.leaf].word,p.prefix)||p.ys.length!==0)throw Error("Outer terminal word");continue;}
  if(p.children.length!==n[7].length)throw Error("Outer path branch loss");
  p.children.forEach((x,k)=>{
   const e=n[7][k],child=state.nodes[e[4]];
   if(!same(x.edge,e.slice(0,3)))throw Error("Outer edge order");
   if(x.reference.kind==="path"){
    const q=model.paths[x.reference.path];
    if(q.id>=p.id||q.source_node!==e[4]||!same(q.prefix,p.prefix.concat(e[0])))throw Error("Outer exact prefix child");
   }else{
    const c=model.cores[x.reference.core];
    if(child[8]!==0||!same(c.prefix.concat(x.reference.suffix),child[0])||!same(c.parameters,child.slice(2,7)))throw Error("Outer empty branch");
   }
   pathJoins++;
  });
 }
 check("all outer branches retain exact prefixes and endpoints",true,{paths:model.paths.length,branch_joins:pathJoins});
 check("root coverage is the original two roots",model.roots.every((r,k)=>r.port===k&&r.source_node===state.completedQueries[k].root&&model.paths[r.reference.path].prefix.length===0),{roots:2});
 check("current846 supplier source hashes exact",Object.entries(api.project_sources).every(([module,x])=>api.accepted_pairs.some(p=>p.module===module&&p.source_sha256===H.id(x.text).sha256)),{suppliers:3,catalog:api.current_catalog.git_blob});
 check("complete project interface slices literal",api.project_contracts.every(c=>api.project_sources[c.module].text.slice(c.source_offset_utf16,c.source_offset_utf16+c.text.length)===c.text),{interfaces:api.project_contracts.length});
 check("complete standard interface slices literal",api.standard_contracts.every(c=>api.standard_sources[c.path].text.slice(c.source_offset_utf16,c.source_offset_utf16+c.text.length)===c.text),{interfaces:api.standard_contracts.length,files:Object.keys(api.standard_sources).length});
 check("API exact subject identity",api.subject.git_blob===H.id(current).git_blob&&api.old_subject.git_blob===H.id(old).git_blob,{subject:api.subject.git_blob});
 return {schema:"p196-high-three-f228-static-validation/v1",status:"PASS_SOURCE_MODEL_AND_API_NATIVE_PENDING",checks,passed:checks.length,failed:0,actions:{new_certificate_queries:342,old_census_queries:0,accepted_proof_replays:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},qualification:"These are static source/model/API checks. The generated local finite proofs and their composed theorem have not been compiled by this author."};
}
