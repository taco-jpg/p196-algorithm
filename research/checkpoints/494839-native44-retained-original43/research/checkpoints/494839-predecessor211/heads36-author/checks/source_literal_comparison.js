function compareTwelveHeadCertificateSources(R,generated,own,called,sourceDocs,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,pass,evidence={}){checks.push({id,pass:!!pass,evidence});}
 function cmp(a,b){for(let i=0;i<a.length;i++){if(a[i]<b[i])return -1;if(a[i]>b[i])return 1;}return 0;}
 function parseTree(text){
  let p=0;function white(){while(/\s/.test(text[p]||"")&&p<text.length)p++;}
  function take(t){white();if(text.slice(p,p+t.length)!==t)throw Error("tree token at "+p);p+=t.length;}
  function node(){
   white();if(text.startsWith(".empty",p)){p+=6;return {rows:[],height:0,balanced:true};}
   take("(");take(".node");const left=node();white();const start=p;take("[");while(text[p]!=="]"){if(p>=text.length||!/[0-9,\s]/.test(text[p]))throw Error("Nat literal");p++;}p++;const value=JSON.parse(text.slice(start,p));const right=node();take(")");
   return {rows:left.rows.concat([value],right.rows),height:1+Math.max(left.height,right.height),balanced:left.balanced&&right.balanced&&Math.abs(left.rows.length-right.rows.length)<=1};
  }
  const out=node();white();if(p!==text.length)throw Error("tree suffix");return out;
 }
 const byName=new Map(own.map(r=>[r.name,r])),byPin=new Map(Object.values(sourceDocs).map(d=>[d.pin.git_blob,d]));
 for(const r of own.concat(called)){
  const d=byPin.get(r.source.git_blob);
  check("api_reconstruct:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  check("api_full_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  check("api_type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  check("api_body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  check("api_source_span:"+r.qualified_name,!!d&&eq(H.utf8(d.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)),{source:r.source,span:r.span});
 }
 const parsed={},allPartEdges=[];
 for(let s=25;s<=36;s++){
  const treeRec=byName.get("tree"+s),f=byName.get("forest"+s),a=byName.get("at"+s),out=parseTree(treeRec.body.trim());
  const expected=R.nodes.filter(n=>n.phase===s).map(n=>n.prefix).sort(cmp);parsed[s]=out.rows;
  check("phase_tree_all_literal_rows:"+s,eq(out.rows,expected),{rows:out.rows.length,source:treeRec.source,row_list_pin:H.pin(JSON.stringify(out.rows)+"\n")});
  check("phase_tree_balanced:"+s,out.balanced&&out.height<=Math.ceil(Math.log2(out.rows.length+1)),{height:out.height,rows:out.rows.length});
  check("phase_tree_strict_numeric_order:"+s,out.rows.every((q,i)=>i===0||cmp(out.rows[i-1],q)<0));
  check("phase_forest_alias:"+s,f.body.trim()===".leaf tree"+s);
  check("phase_member_alias:"+s,a.body.trim()==="forestMembers forest"+s);
 }
 for(let s=25;s<=35;s++){
  const parts=generated.part_bindings.filter(p=>p.phase===s),union=[];
  for(const p of parts){
   const rows=byName.get(p.rows_name),claim=byName.get(p.theorem),literal=JSON.parse(rows.body.trim());
   check("part_literal_copy:"+p.theorem,eq(literal,parsed[s].slice(p.sorted_offset,p.sorted_offset+p.row_count)),{rows:p.row_count,node_ids:p.node_ids,edge_ids:p.edge_ids});
   check("part_bounded_rows:"+p.theorem,literal.length===p.row_count&&literal.length>0&&literal.length<=32);
   check("part_complete_edge_guard_target:"+p.theorem,claim.type.replace(/\s/g,"")==="theorem"+p.theorem+":forestStepClaim"+s+p.rows_name+"forest"+(s+1)+"(oneGuard"+(s+1)+")");
   check("part_explicit_unfold_kernel_decision:"+p.theorem,claim.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
   check("part_source_destination_same_phase:"+p.theorem,eq(p.node_ids.map(id=>R.nodes[id].prefix),literal)&&p.edge_ids.every(id=>R.edges[id].phase===s));
   union.push(...literal);allPartEdges.push(...p.edge_ids);
  }
  check("phase_parts_exhaust_exact_source:"+s,eq(union,parsed[s]),{parts:parts.length,rows:union.length});
  const st=byName.get("step"+s);
  check("phase_complete_claim_type:"+s,st.type.replace(/\s/g,"")==="theoremstep"+s+":forestStepClaim"+s+"at"+s+"forest"+(s+1)+"(oneGuard"+(s+1)+")");
  check("phase_append_count:"+s,(st.body.match(/append_sources /g)||[]).length===parts.length-1);
  check("phase_all_part_proofs_used_once:"+s,parts.every(p=>st.body.split(p.theorem).length===2));
 }
 check("all_saved_bits_have_source_part",allPartEdges.length===1484&&new Set(allPartEdges).size===1484&&R.edges.every(e=>allPartEdges.includes(e.id)),{edges:allPartEdges.length});
 const roots=R.root_ids.map(id=>R.nodes[id].prefix).sort(cmp);
 check("all_twelve_seed_rows_retained",eq(parsed[25],roots)&&roots.length===12);
 check("all_288_terminal_rows_retained",parsed[36].length===288&&R.layers.find(l=>l.phase===36).node_ids.length===288);
 check("all_root_outcomes_preserved",R.root_summaries.length===12&&R.root_summaries.every(r=>r.status==="SURVIVES_THROUGH36"));
 const cert=byName.get("certificate"),actual=byName.get("caps_endpoint36");
 check("certificate_where_header",cert.type.trim()==="def certificate : Certificate"&&cert.separator==="where");
 check("certificate_uses_all_eleven_steps",Array.from({length:11},(_,i)=>25+i).every(s=>cert.body.includes("· exact step"+s))&&(cert.body.match(/exact step/g)||[]).length===11);
 check("certificate_preserves_seed_cover",cert.body.includes("forest := finiteForest")&&cert.body.includes("exact seed_cover25 q hq"));
 check("actual_exact_existing_consumer",actual.body.trim()==="by\n  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry");
 check("actual_same_context_premises",actual.type.includes("(hc : capsB width rows=true)")&&actual.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&actual.type.includes("(hw15 : 15≤width)")&&actual.type.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&actual.type.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)")&&actual.type.includes("(hentry : (rows.getD (b+25) []).take 12∈seedRows)"));
 check("actual_endpoint_no_exclusion_claim",actual.type.trim().endsWith("(rows.getD (b+36) []).take 10∈at36")&&!/\bFalse\b/.test(actual.type));
 const modules=new Set(),allPrints=[];
 for(const file of generated.files){
  const doc=sourceDocs[file.path];check("whole_file_identity:"+file.module,!!doc&&eq(H.pin(doc.text),file.pin));
  check("whole_file_native_pending:"+file.module,file.status==="NOT_INVOKED");
  check("no_untrusted_proof_shortcut:"+file.module,!/\b(?:sorry|native_decide|admit|axiom)\b/.test(file.text.replace(/^#print axioms .*$/gm,"")));
  const generatedImports=file.imports.filter(m=>generated.files.some(f=>f.module===m));check("generated_import_order:"+file.module,generatedImports.every(m=>modules.has(m)));
  modules.add(file.module);allPrints.push(...file.prints);
 }
 check("fixed_public_inventory",own.length===111&&generated.files.length===14&&allPrints.length===45&&new Set(allPrints).size===45,{declarations:own.length,modules:generated.files.length,prints:allPrints.length});
 return checks;
}
