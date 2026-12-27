function reviewRemaining22Finite(I,H) {
 const checks=[];function ck(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error("REVIEW_FAILED "+name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const s of I.sources)ck("source_pin:"+s.row.module,samePin(H.pin(s.text),s.pin));
 ck("original_pin",samePin(H.pin(I.original.text),I.original.pin));
 ck("same_original_as_index",samePin(I.index.value.original_result,I.original.pin));
 const D=I.original.value,idx=I.index.value,ns="W20ScalarT240.Terminal22Selected16ResidualThrough45";
 function decls(doc,namespace) {
  const a=[...doc.text.matchAll(/^(?:(private) )?(def|abbrev|theorem|inductive) ([A-Za-z_][A-Za-z_0-9]*)/gm)];
  return a.map((m,i)=>{
   const start=m.index,limit=a[i+1]?.index??doc.text.length;
   const rest=doc.text.slice(start,limit);const stop=/\n(?=#print axioms |end\b|\/--|set_option |open |namespace |import )/.exec(rest);
   const end=start+(stop?stop.index+1:rest.length),full=doc.text.slice(start,end);
   let p=full.indexOf(":="),q=full.indexOf("\n  |"),type,separator,body;
   if(m[2]==="inductive"){p=full.indexOf(" where\n");ck("inductive_boundary:"+m[3],p>=0);type=full.slice(0,p);separator=" where\n";body=full.slice(p+7);}
   else if(q>=0&&(p<0||q<p)){type=full.slice(0,q);separator="\n";body=full.slice(q+1);}
   else {ck("assign_boundary:"+m[3],p>=0);type=full.slice(0,p);separator=":=";body=full.slice(p+2);}
   ck("api_full_reconstruct:"+doc.pin.git_blob+":"+m[3],type+separator+body===full);
   return {name:m[3],kind:m[2],private:!!m[1],namespace,qualified_name:namespace+"."+m[3],source:doc.pin,start_byte:H.utf8(doc.text.slice(0,start)).length,end_byte:H.utf8(doc.text.slice(0,end)).length,full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
  });
 }
 const own=[],byModule=new Map();
 for(const s of I.sources){
  const ds=decls(s,ns);own.push(...ds);byModule.set(s.row.module,ds);
  ck("namespace:"+s.row.module,s.text.includes("namespace "+ns+"\n")&&s.text.includes("end "+ns));
  ck("imports:"+s.row.module,eq([...s.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),s.row.imports));
  ck("indexed_declarations:"+s.row.module,eq(ds.map(d=>({kind:d.kind,name:d.qualified_name})),s.row.declarations));
  const prints=[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  const indexed=s.row.prints.map(x=>typeof x==="string"?x:x.name);
  ck("print_count:"+s.row.module,prints.length===indexed.length);
  for(const p of prints)ck("print_own_name:"+s.row.module+":"+p,ds.some(d=>d.name===p||d.qualified_name===p));
  ck("no_new_axiom_or_placeholder:"+s.row.module,!/^\s*(axiom|sorry|admit)\b|native_decide|\bunsafe\b|\bimplemented_by\b/.test(s.text));
 }
 ck("14_sources_164_declarations",I.sources.length===14&&own.length===164,{sources:I.sources.length,decls:own.length});
 ck("80_prints",I.sources.reduce((n,s)=>n+[...s.text.matchAll(/^#print axioms /gm)].length,0)===80);
 const fullByName=new Map(own.map(x=>[x.name,x])),lit=I.sources.find(x=>x.row.module.endsWith("Literals"));
 function jsonBody(name){const b=fullByName.get(name);ck("literal_body_exists:"+name,!!b);return JSON.parse(b.body.trim());}
 function parseTree(body) {
  const tok=body.match(/\.empty|\.node|\(|\)|\[|\]|\d+|,/g)||[];
  ck("tree_token_alphabet",tok.join("")===body.replace(/\s/g,""));
  let i=0;
  function row(){ck("row_open",tok[i++]==="[");const a=[];if(tok[i]!=="]"){while(true){ck("row_number",/^\d+$/.test(tok[i]));a.push(Number(tok[i++]));if(tok[i]!==",")break;i++;}}
   ck("row_close",tok[i++]==="]");return a;}
  function go(){ck("tree_open",tok[i++]==="(");const k=tok[i++];let out;if(k===".empty")out={empty:true,rows:[],height:0};else{ck("tree_node",k===".node");const l=go(),v=row(),r=go();out={empty:false,left:l,value:v,right:r,rows:[...l.rows,v,...r.rows],height:1+Math.max(l.height,r.height)};ck("balanced_tree",Math.abs(l.height-r.height)<=1);}
   ck("tree_close",tok[i++]===")");return out;}
  const tree=go();ck("tree_complete_consumption",i===tok.length);return tree;
 }
 function key(q){return q.reduce((a,x)=>19n*a+BigInt(x),0n);}
 function cmp(a,b){const x=key(a),y=key(b);return x<y?-1:x>y?1:0;}
 const sourceRows={},trees={},phaseProofs=[];
 for(let s=36;s<=45;s++){
  const layer=D.layers.find(x=>x.phase===s);ck("layer_exists:"+s,!!layer);
  const rows=layer.node_ids.map(id=>D.nodes[id].prefix);
  const expected=s===36?rows:[...rows].sort(cmp);
  if(s===36){sourceRows[s]=jsonBody("pAt36");ck("seed22_order_exact",eq(sourceRows[s],expected));}
  else {
   const tr=parseTree(fullByName.get("pTree"+s).body.trim());trees[s]=tr;sourceRows[s]=tr.rows;
   ck("tree_saved_sorted_exact:"+s,eq(tr.rows,expected));
   ck("forest_leaf_exact:"+s,fullByName.get("pForest"+s).body.trim()===".leaf pTree"+s);
   ck("at_members_exact:"+s,fullByName.get("pAt"+s).body.trim()==="forestMembers pForest"+s);
   for(let j=1;j<tr.rows.length;j++)ck("strict_key_order:"+s+":"+j,key(tr.rows[j-1])<key(tr.rows[j]));
  }
  const dep=13-Math.floor((s-21)/4);ck("depth_all_rows:"+s,rows.every(q=>q.length===dep&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),{depth:dep,count:rows.length});
  ck("physical_rows_unique:"+s,new Set(rows.map(JSON.stringify)).size===rows.length);
  ck("layer_node_identity:"+s,layer.node_ids.every(id=>D.nodes[id].id===id&&D.nodes[id].phase===s));
  if(s===45)continue;
  const n=Math.ceil(expected.length/16),parts=[];
  for(let j=0;j<n;j++){const name="part"+s+"_"+j,rowset=jsonBody(name);parts.push(name);ck("part_exact:"+name,eq(rowset,expected.slice(j*16,(j+1)*16)));ck("part_bound:"+name,0<rowset.length&&rowset.length<=16);
   const th=fullByName.get(name+"_ok");ck("part_type:"+name,th.type.replace(/\s+/g," ").trim()==="theorem "+name+"_ok : forestStepClaim "+s+" "+name+" pForest"+(s+1)+" (lateOneGuard "+(s+1)+")");
   ck("part_kernel_body:"+name,th.body.trim()==="by\n  decide +kernel");
  }
  const union=parts.join(" ++ "),ur=fullByName.get("source_rows"+s);
  ck("source_rows_type:"+s,ur.type.replace(/\s+/g," ").trim()==="theorem source_rows"+s+" : pAt"+s+" = "+union);
  ck("source_rows_rfl:"+s,ur.body.trim()==="by\n  rfl");
  let pr=parts.at(-1)+"_ok";
  for(let j=parts.length-2;j>=0;j--)pr="(append_sources "+s+" "+parts[j]+" ("+parts.slice(j+1).join(" ++ ")+") pForest"+(s+1)+" (lateOneGuard "+(s+1)+") "+parts[j]+"_ok "+pr+")";
  const step=fullByName.get("step"+s);
  ck("step_type:"+s,step.type.replace(/\s+/g," ").trim()==="theorem step"+s+" : forestStepClaim "+s+" pAt"+s+" pForest"+(s+1)+" (lateOneGuard "+(s+1)+")");
  ck("step_append_proof_exact:"+s,step.body.trim()==="by\n  rw [source_rows"+s+"]\n  exact "+pr);
  phaseProofs.push({phase:s,rows:expected,parts,append_proof:pr,depth:dep,next_depth:13-Math.floor((s+1-21)/4),tree:fullByName.get("pTree"+(s+1)).full_pin,step:step.full_pin});
 }
 ck("55_parts",phaseProofs.reduce((n,p)=>n+p.parts.length,0)===55);
 ck("806_source_rows",Object.values(sourceRows).reduce((n,r)=>n+r.length,0)===806);
 ck("empty45_literal",sourceRows[45].length===0&&fullByName.get("pTree45").body.trim()==="(.empty)");
 ck("empty45_exact",fullByName.get("empty45").full.includes("change q ∈ ([] : List (List Nat)) at h\n  cases h"));
 ck("1612_obligations",D.edges.length===1612&&D.nodes.length===806);
 const edgeKeys=new Set(),joins=[];let carried=0;
 for(const e of D.edges){
  const n=D.nodes[e.source_id];ck("saved_edge_source:"+e.id,n&&n.phase===e.phase);
  ck("saved_edge_bit:"+e.id,e.eta===0||e.eta===1);
  const k=e.source_id+":"+e.eta;ck("saved_edge_unique:"+e.id,!edgeKeys.has(k));edgeKeys.add(k);
  ck("saved_source_context:"+e.id,eq(e.source_context_ids,n.context_ids));
  const accepted=e.partial_edge.value&&e.target_guard.value;
  if(accepted){carried++;const t=D.nodes[e.target_id];ck("saved_target_identity:"+e.id,!!t&&t.phase===e.phase+1&&eq(t.prefix,e.destination));ck("saved_target_literal:"+e.id,sourceRows[e.phase+1].some(q=>eq(q,e.destination)));ck("saved_accepted_context:"+e.id,eq(e.carried_context_ids,n.context_ids));joins.push({edge_id:e.id,source_id:e.source_id,target_id:e.target_id,phase:e.phase,eta:e.eta,target_full:e.destination});}
  else ck("saved_rejection_target_absent:"+e.id,e.target_id===null);
 }
 ck("1126_saved_joins",carried===1126,carried);
 for(const n of D.nodes)ck("both_saved_carries:"+n.id,edgeKeys.has(n.id+":0")&&edgeKeys.has(n.id+":1"));
 const lookup=decls(I.refs.ProviderLookup,"W20ScalarT240.Terminal22Selected16ResidualThrough36ProviderLookup");
 const remaining=lookup.find(x=>x.name==="remainingRows");ck("remainingRows_eq_literal",eq(JSON.parse(remaining.body.trim()),sourceRows[36]));
 const refs=[];
 for(const [name,doc]of Object.entries(I.refs))if(doc.namespace)for(const d of decls(doc,doc.namespace))refs.push(d);
 const ownGuard=I.guard_API.own;
 for(const d of ownGuard){const n=fullByName.get(d.name);ck("unchanged_guard_declaration:"+d.name,n.full.trimEnd()===d.full.trimEnd());}
 const called=[...I.guard_API.called,...refs.filter(x=>["Forest","forestMembers","forestContains","forestStepClaim","append_sources","caps_forest_forward_mem","PrefixTree","key","members","contains","contains_mem","oneGuard","thirdDepth","caps_shorter_guards","remainingRows","caps_residual_actual_remaining"].includes(x.name))];
 const actual=fullByName.get("caps_phase36_remaining_excluded"),transport=[];
 const header=actual.type;
 for(const needle of ["(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)","(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)","(hat36 : (rows.getD (b+36) []).take 10∈pAt36) : False"])ck("actual_exact_premise:"+needle,header.includes(needle));
 ck("same_guard_supplier",actual.body.includes("Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"));
 const calls=[...actual.body.matchAll(/caps_forest_forward_mem width rows hc b hb\n      (\d+) \(by decide\) (\d+) \(by decide\) \(by omega\)\n      pAt(\d+) pForest(\d+) \(lateOneGuard (\d+)\) (\w+) hg(\d+) step(\d+)/g)];
 ck("nine_actual_transports",calls.length===9);
 for(let j=0;j<calls.length;j++){const m=calls[j],s=36+j,k=13-Math.floor((s-21)/4),nk=13-Math.floor((s+1-21)/4);
  ck("actual_call_arguments:"+s,eq(m.slice(1),[String(s),String(k),String(s),String(s+1),String(s+1),s===36?"hat36":"at"+s,String(s+1),String(s)]));
  ck("actual_target_membership:"+s,actual.body.includes("have at"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+nk+"∈pAt"+(s+1)));
  ck("actual_target_guard:"+s,actual.body.includes("have hg"+(s+1)+" : lateOneGuard "+(s+1)+" ((rows.getD (b+"+(s+1)+") []).take "+nk+")=true"));
  ck("actual_guard_rewrite:"+s,actual.body.includes("rw [← oneGuard_late_eq "+(s+1)+" (by decide) (by decide)]"));
  ck("actual_guard_exact:"+s,actual.body.includes("exact guards "+(s+1)+" (by decide) (by decide)"));
  transport.push({source_phase:s,source_depth:k,target_phase:s+1,target_depth:nk,source_fact:s===36?"hat36":"at"+s,same_actual_arguments:["width","rows","hc","b","hb"]});
 }
 ck("actual_empty_contradiction",actual.body.includes("exact empty45 _ at45"));
 const conclusion=fullByName.get("caps_residual_actual_impossible"),prior=refs.find(x=>x.name==="caps_residual_actual_remaining");
 ck("composition_same_original_premises",conclusion.type.slice(conclusion.type.indexOf("(width : Nat)"),conclusion.type.lastIndexOf(": False")).trim()===prior.type.slice(prior.type.indexOf("(width : Nat)"),prior.type.indexOf(" :\n    (((")).trim());
 ck("composition_prior_same_arguments",conclusion.body.includes("Terminal22Selected16ResidualRemainingActual.caps_residual_actual_remaining\n    width rows hc b hb hw15 h27 h36 hhead"));
 ck("composition_same_actual_caller",conclusion.body.includes("apply caps_phase36_remaining_excluded width rows hc b hb hw15 h27 h36"));
 ck("composition_exact_same_row_projection",conclusion.body.includes("simpa only [remainingRows_eq] using prior.2.2"));
 return {schema:"p196-remaining22-through45-independent-source-data-comparison-v1",status:"SOURCE_MATH_API_PASS_NATIVE_PENDING",counts:{checks:checks.length,sources:I.sources.length,complete_own_declarations:own.length,called_API_records:called.length,closed_parts:55,prints:80,physical_rows:806,saved_both_bit_obligations:1612,saved_carried_joins:1126,actual_transports:9},checks,own,called,phase_proofs:phaseProofs,actual_transports:transport,saved_joins:joins,source_index:I.index.pin,original_result:I.original.pin,scope:"Uncompiled finite source comparison only; all source claims retain full partialEdgeB and actual target guard. No physical predicate, evaluator, compiler, native proof or old extraction was invoked.",qualifications:idx.qualifications};
}
