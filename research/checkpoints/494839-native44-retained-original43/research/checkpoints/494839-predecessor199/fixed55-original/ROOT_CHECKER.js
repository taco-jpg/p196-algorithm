function reviewFresh36Comparison(c,H){
 const checks=[];const ck=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const p of c.sourceIndex.sources){const t=c.sources[p.git_blob];ck("whole source "+p.module,typeof t==="string"&&pinEq(H.pin(t),p));}
 ck("21 whole sources",Object.keys(c.sources).length===21);
 for(const r of c.api.records){const t=c.sources[r.source.git_blob];ck("API offset "+r.qualified_name,eq(H.utf8(t).slice(r.start_byte,r.end_byte),H.utf8(r.full)));ck("API decomposition "+r.qualified_name,r.type+r.separator+r.body===r.full);for(const k of["full","type","body"])ck("API "+k+" pin "+r.qualified_name,pinEq(H.pin(r[k]),r[k+"_pin"]));}
 ck("69 complete declarations",c.api.records.length===69);
 function rec(sha,n){const a=c.api.records.filter(r=>r.source.git_blob===sha&&r.name===n);ck("unique declaration "+sha+"/"+n,a.length===1);return a[0];}
 function treeRows(body){
  const tokens=body.match(/\(|\)|\.node|\.empty|\[[0-9,\s]*\]/g)||[];
  ck("literal tree token closure",body.replace(/\(|\)|\.node|\.empty|\[[0-9,\s]*\]/g,"").trim()==="");let p=0;
  function parse(){let tok=tokens[p++];if(tok==="("){const r=parse();ck("tree closing paren",tokens[p++]===")");return r;}if(tok===".empty")return [];ck("tree node",tok===".node");const left=parse(),row=JSON.parse(tokens[p++]),right=parse();ck("tree Nat10 row",Array.isArray(row)&&row.length===10&&row.every(x=>Number.isInteger(x)&&0<=x&&x<=18));return [...left,row,...right];}
  const rows=parse();ck("tree fully consumed",p===tokens.length);return rows;
 }
 const closure=c.qual.groups[0].literal_closure;let all=[];
 for(const leaf of closure){const r=rec(leaf.source.git_blob,leaf.declaration),rows=treeRows(r.body);ck("leaf count "+leaf.id,rows.length===leaf.rows);all.push(...rows);}
 ck("exact1632 source positions",all.length===1632&&eq(all,c.input.provider_groups[0].rows));
 const bodyBy=q=>c.api.records.find(r=>r.qualified_name===q)?.body.replace(/\s+/g,"");
 const ns="W20ScalarT240.";
 const aggregate=[
 [ns+"Terminal22TenOneFiveEighteenColumn.fTree36",".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree36) (.leaf Terminal22PersistentColumnFiveCut.nTree36)) (.leaf rTree36)"],
 [ns+"Terminal22PersistentTwoColumnFourCut.priorTree36","Terminal22TenOneFiveEighteenColumn.fTree36"],
 [ns+"Terminal22PersistentTwoColumnFourCut.oneTree36",".join priorTree36 (.leaf aTree36)"],
 [ns+"Terminal22PersistentThreeColumnFourCut.oneTree36",".join Terminal22PersistentTwoColumnFourCut.oneTree36 (.leaf aTree36)"],
 [ns+"Terminal22Preimage171Earlier.oneTree36",".join Terminal22PersistentThreeColumnFourCut.oneTree36 (.leaf aTree36)"]];
 for(const[q,w]of aggregate)ck("forest order "+q,bodyBy(q)===w.replace(/\s+/g,""));
 const member=bodyBy(ns+"PrefixTreeMembership.members"),forest=bodyBy(ns+"PrefixTreeForest.forestMembers");
 ck("tree inorder semantic",member.includes("membersleft++[value]++membersright"));ck("forest concatenation semantic",forest.includes("forestMembersa++forestMembersb"));
 const residual=JSON.parse(rec("ce0add0cfcaa77335319480e9e8f9535ca53af86","allTerminalRows").body.trim()),pending=JSON.parse(rec("77ae09a71afabfeb747e8cf8ccc71c1a84935588","pAt36").body.trim());
 ck("exact42 residual rows",residual.length===42&&eq(residual,c.input.provider_groups[1].rows));
 ck("exact36 pending rows",pending.length===36&&eq(pending,c.input.provider_groups[2].rows));
 const initial=JSON.parse(rec("29e1c737ddc7a1149440c3e08d510cc6e76ae9b4","initial36").body.trim());ck("pending equals initial36 ordered",eq(initial,pending));
 const query=JSON.parse(rec("2282c5d0dbb03f1fdd3462bcf4badd3abbde81ca","rows36").body.trim());ck("exact55 query literals",query.length===55&&eq(query,c.input.query_rows));
 ck("query tree same order",eq(treeRows(rec("2282c5d0dbb03f1fdd3462bcf4badd3abbde81ca","tree36").body),query));
 ck("saved original source",pinEq(H.pin(c.originalText),c.input.source_result));
 const last=c.original.layers.at(-1),nodeMap=new Map(c.original.nodes.map(n=>[n.id,n]));ck("original55 phase36",last.phase===36&&last.node_ids.length===55);
 const ids=new Set(),contexts=[];for(const q of c.input.query_contexts){const n=nodeMap.get(q.original_node_id);ck("original terminal "+q.query_index,!!n&&last.node_ids.includes(n.id)&&n.phase===36&&eq(n.prefix,q.row)&&eq(q.row,query[q.query_index])&&eq(n.context_ids,q.context_ids));ids.add(n.id);for(const cid of n.context_ids)contexts.push([n.id,cid]);}
 ck("all original nodes represented",ids.size===55);ck("same two contexts",eq(c.input.context_table,c.original.context_table));ck("70 incidences",contexts.length===70);
 ck("70 saved witness endpoints",c.original.witnesses.length===70&&c.original.witnesses.every(w=>contexts.some(([id,cid])=>id===w.terminal_id&&cid===w.context_id)));
 function inverse(current,inv,baseline){let text=current;for(const o of [...inv.operations].reverse()){ck("inverse present "+o.label,text.includes(o.after));text=text.split(o.after).join(o.before);}ck("whole inverse equality",text===baseline);ck("inverse baseline pin",pinEq(H.pin(baseline),inv.baseline));ck("inverse current pin",pinEq(H.pin(current),inv.current));}
 inverse(c.program,c.programInverse,c.baselineProgram);inverse(c.driver,c.driverInverse,c.baselineDriver);
 for(const k of["input","program","api"]){const text=k==="input"?c.inputText:k==="program"?c.program:c.apiText;ck("boundary binds "+k,pinEq(H.pin(text),c.boundary[k]));}
 ck("fixed protocol",c.boundary.attempt==="fresh36-three-provider-membership-01"&&c.boundary.single_call_protocol.maximum_original_calls===1&&c.boundary.single_call_protocol.retries===0);
 ck("fixed scope",c.input.phase===36&&c.input.depth===10&&c.input.query_count===55&&c.input.provider_count===1710);
 ck("finite comparisons",55*(1632+42+36)===94050&&c.input.limits.row_equalities===94050&&c.input.limits.coordinate_tests_max===940500);
 ck("bounds",c.input.limits.wall_ms===10000&&c.input.limits.output_utf8_bytes===1048576);
 ck("all groups and indices",c.program.includes("for(let group_index=0;group_index<input.provider_groups.length;group_index++)")&&c.program.includes("provider_indices.push(provider_index)")&&c.program.includes("row.every((x,i)=>x===other[i])"));
 ck("same actual prerequisites retained",c.input.actual_context.same_rows_and_base===true&&c.input.actual_context.width_minimum===15&&c.input.actual_context.row_membership_does_not_supply_historical_entry_or_code_premises===true);
 ck("no prior inference",c.qual.groups[2].direct_transport_conclusion.includes("cover, not an exclusion")&&c.qual.groups[1].actual_native_status.includes("No actual suffix"));
 ck("no forbidden proof shortcuts in new actual source",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom )/m.test(c.sources["a22d19120ba49a40263610be705d28f617dc18d7"]));
 return {schema:"p196-fresh36-membership-root-independent-peer-v1",status:"PASS_SOURCE_INPUT_CONTROL_ONLY_NOT_INVOKED",checks,counts:{checks:checks.length,whole_sources:21,complete_api:69,query_rows:55,provider_rows:[1632,42,36],original_context_incidences:70},mathematical_review:"Pure full-length10 Nat-list equality; all three groups and all index hits retained. No transition, guard, feasibility, native execution or actual exclusion. Same-actual suffix hypotheses remain separate. Complete source/readback/input provenance and4 driver substitutions checked without running the comparator.",invocations:{query:0,transition:0,guard:0,native:0}};
}
