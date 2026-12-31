return function run(files) {
 const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))(),J=JSON.parse,checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,p,detail){checks.push({id,pass:!!p,detail});if(!p)throw Error(id+": "+JSON.stringify(detail));}
 function pin(body,p,id){ck(id+".bytes",typeof body==="string"&&utf8(body).length===p.bytes,p.bytes);ck(id+".sha256",sha256(body)===p.sha256,p.sha256);}
 function block(s,n){const a=s.split("\n"),i=a.findIndex(x=>new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b").test(x));if(i<0)return null;let j=i+1;while(j<a.length&&!/^(?:private )?(?:theorem|def|lemma|inductive|structure|abbrev|macro|namespace|end)\b|^#print /.test(a[j]))j++;return a.slice(i,j).join("\n");}
 const S=files["BNineFourteenOneFourthBound.lean"],A=files["BNineFourteenOneFourthBound.full4.audit.lean"],P=J(files["dependency_plan.json"]),O=J(files["reference/old138_plan.json"]),C=J(files["public_contract.json"]),U=J(files["utility_attribution.json"]),E=J(files["evidence/original_scalar_checks.json"]);
 ck("hash.vector0",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","empty");
 ck("hash.vector1",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","abc");
 pin(S,P.target.source,"source");pin(A,P.target.audit,"audit");pin(files["reference/old138_plan.json"],P.old138_original_plan,"old138");
 ck("source.imports",eq([...S.matchAll(/^import (\S+)/gm)].map(m=>m[1]),P.target.imports),P.target.imports);
 ck("source.clean",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S),"no admission/native tactic/unavailable by_contra");
 ck("source.new_private_only",eq([...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["growing_two_eight_ten_fourth_lower"]),"one new application bound");
 ck("source.no_defs",!/^(?:private )?(?:def|structure|inductive|axiom)\b/m.test(S),"no copied/replacement carry definition");
 const pub=[...S.matchAll(/^theorem (\w+)([\s\S]*?) := by\n/gm)].map(m=>({name:m[1],type:m[2],header:"theorem "+m[1]+m[2]}));
 ck("public.count",pub.length===4&&C.full_theorem_count===4&&P.target.full_theorem_count===4,"full4");
 ck("definitions.zero",C.definition_count===0&&P.target.definition_count===0&&P.target.definition_endpoints.length===0,0);
 const specs=[["actual_two_eight_ten_fourth_ge_two","3=[2,8,10]","2≤columnSum d n 3"],["actual_four_seventeen_zero_fourth_ge_five","3=[4,17,0]","5≤columnSum d n 3"],["actual_nine_fourteen_one_fourth_ge_ten","3=[9,14,1]","10≤columnSum d n 3"],["actual_nine_fourteen_one_two_impossible","4=[9,14,1,2]","False"]];
 for(let i=0;i<pub.length;i++){
  const p=pub[i],c=C.theorems[i],e=P.target.theorem_endpoints[i],name=C.namespace+"."+p.name;
  const expected="\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) "+specs[i][1]+") :"+(i===3?" False":"\n    "+specs[i][2]);
  ck("public."+i+".actual_scope",p.name===specs[i][0]&&p.type===expected,"only canonical and exact prefix");
  ck("public."+i+".contract",c.header===p.header&&c.raw_type===p.type&&c.name===name,name);
  ck("public."+i+".plan",e.raw_type===p.type&&e.name===name&&eq(e.callers,["t","n","d","can","head"]),name);
  ck("public."+i+".audit",A.includes("example"+p.type+" :=\n  _root_."+name+" t n d can head"),"full type/application");
  ck("public."+i+".prints",S.includes("#print axioms "+name)&&A.includes("#print axioms "+name),"both prints");
 }
 ck("audit.exact_four",(A.match(/^example\b/gm)||[]).length===4&&(A.match(/^#print axioms /gm)||[]).length===4,"four full assertions/prints");
 ck("scope.room_calls",(S.match(/accepted9141Ten\[actual_room_five_of_three\]/g)||[]).length===3,"derive own width in all entries");
 ck("scope.selections",(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===3,"one same-row selection per NG branch");
 ck("reuse.old28101",S.includes("actual_two_eight_ten_one_impossible\n        t n d room can target"),"old one case reused directly");
 ck("reuse.old1450",S.includes("actual_one_four_five_zero_impossible\n      (t-1) R r (by omega) canR source"),"same r/R, own width");
 ck("same.2810",S.includes("actual_two_eight_ten_fourth_ge_two (t-1) R r canR source"),"same source");
 ck("same.4170",S.includes("actual_four_seventeen_zero_fourth_ge_five (t-1) R r canR source"),"same source");
 ck("growing.balance_parameters",S.includes("growing_source_balance 2 6 1")&&S.includes("growing_source_balance 6 4 z")&&S.includes("growing_output_bounds 4 w v"),"2+6,6+4,lower4");
 ck("growing.nested_normalization",S.includes("rw [alow,blow,bform] at hv3\n  rw [bform] at hy3"),"both carry layers exposed");
 ck("same.q_lower",S.includes("change 2≤q 3 at sourceLower")&&S.includes("change 5≤q 3 at sourceLower"),"literal let-q normalization");
 ck("physical.low4",(S.match(/show carry q 4=0 ∨ carry q 4=1 by omega/g)||[]).length===2,"both low4 cases");
 ck("aliases.count",U.private_alias_count===9&&U.public_declared_donor_count===11&&U.donors.length===20,"9 private/11 named public");
 ck("aliases.no_copies",U.accepted_helper_copies===0&&U.accepted_utility_novelty_credit===0,0);
 for(const r of U.alias_roots){
  ck("alias."+r.macro+".macro",S.includes('macro "'+r.macro+'[" n:ident "]"'),"exact macro");
  ck("alias."+r.macro+".module",S.includes("let supplier := \x60"+r.module)&&S.includes("let space := \x60"+r.namespace),"exact original defining names");
 }
 ck("aliases.constructor",(S.match(/Lean.mkPrivateNameCore supplier \(space \+\+ n.getId\)/g)||[]).length===2,"official original-private names");
 const refSeen=new Set();
 for(const d of U.donors){
  const ref=files[d.reference_path],b=block(ref,d.local_name);
  if(!refSeen.has(d.reference_path)){pin(ref,P.providers[d.module].source,"ref."+d.module);refSeen.add(d.reference_path);}
  ck("donor."+d.name+".body",b===d.declaration_text,d.reference_path);
  ck("donor."+d.name+".header",b.split(" := by")[0].trimEnd()===d.raw_header,"complete original header");
  ck("donor."+d.name+".visibility",d.kind==="official_private_alias"?b.startsWith("private theorem "):b.startsWith("theorem "),d.kind);
  ck("donor."+d.name+".not_redeclared",!new RegExp("^(?:private )?(?:theorem|def) "+d.local_name+"\\b","m").test(S)&&d.new_proof_credit===0,"zero proof-copy credit");
 }
 for(const[m,row]of Object.entries(O.providers)){
  ck("old138."+m+".whole",eq(row,P.providers[m]),"whole original metadata retained");
  ck("old138."+m+".imports",eq(row.imports,P.graph[m]),"literal original import edge");
 }
 const added=[
 ["survivor","P196.Actual196BandP1SurvivorIncoming","config011","Actual196BandP1SurvivorIncoming"],
 ["terminal","P196.Actual196BandP1TerminalHistories","config011","Actual196BandP1TerminalHistories"],
 ["rzero","P196.Actual196BandRZeroIncoming","config015","Actual196BandRZeroIncoming"]];
 for(const[key,m,cfgName,srcName]of added){
  const row=P.providers[m],result=J(files["evidence/cp162/"+key+".result.json"]),cfg=J(files["evidence/cp162/"+cfgName+".json"]),original=cfg.parents.find(x=>x.module===m),src=files["reference/"+srcName+".lean"];
  pin(files["evidence/cp162/"+cfgName+".json"],row.evidence.original_configuration,"config."+key);
  pin(files["evidence/cp162/"+key+".result.json"],row.evidence.original_result,"result."+key);
  pin(src,row.source,"addition_source."+key);
  ck("addition."+key+".whole",eq(original,row.original_row)&&eq(result,row.evidence.original_result_record),"original full records");
  ck("addition."+key+".source",result.target.source.blob===row.source.git_blob&&result.target.source.sha256===row.source.sha256&&result.target.source.bytes===row.source.bytes,"exact original source");
  ck("addition."+key+".object",result.object.blob===row.object.git_blob&&result.object.sha256===row.object.sha256&&result.object.bytes===row.object.bytes,"original object metadata, no raw read");
  ck("addition."+key+".imports",eq(result.target.imports,row.imports)&&eq([...src.matchAll(/^import (\S+)/gm)].map(x=>x[1]),row.imports),"complete actual source imports");
  ck("addition."+key+".gate_authority",original.native_authority.blob===row.evidence.original_result.git_blob&&original.native_authority.sha256===row.evidence.original_result.sha256,"original gate pin");
  ck("addition."+key+".accepted",result.status==="PASSED"&&result.same_object_unchanged===true&&result.input_files_unchanged===true,"original acceptance only");
  ck("addition."+key+".three_gates",eq(result.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]),"no gate upgrade");
  for(const st of result.stages){
   ck("addition."+key+"."+st.name+".exit",st.status==="passed"&&st.exit_code===0&&!st.wall_timeout,"original successful action");
   const path=st.log_pin.bytes?"evidence/cp162/"+key+"."+st.name+".log":"evidence/cp162/empty.log";
   pin(files[path],st.log_pin,"addition."+key+"."+st.name+".log");
  }
  for(const kind of["build_axioms","imported_axioms"]){
   ck("addition."+key+"."+kind+".count",Object.keys(result[kind]).length===result.audited_public_theorems,"complete original endpoint set");
   for(const[n,a]of Object.entries(result[kind]))ck("addition."+key+"."+kind+"."+n,a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),a);
  }
 }
 const seen=new Set(),active=new Set(),topo=[],std=new Set();
 function dfs(m){if(!m.startsWith("P196.")){std.add(m);return;}if(seen.has(m))return;ck("graph.node."+m,!!P.graph[m],"complete");ck("graph.cycle."+m,!active.has(m),"acyclic");active.add(m);for(const n of P.graph[m])dfs(n);active.delete(m);seen.add(m);topo.push(m);}
 dfs(P.target.module);
 ck("graph.count",Object.keys(P.providers).length===141&&seen.size===142&&P.accepted_provider_count===141&&P.node_count===142,"141/142");
 ck("graph.minimal",Object.keys(P.providers).every(m=>seen.has(m)),"no unused provider");
 ck("graph.order",eq(topo,P.topological_order),"actual DFS topological order");
 ck("graph.standard",eq([...std].sort(),["Lean","Std"]),"standard roots only");
 const solve=(new Function(files["checks/original_scalar.js"]))();
 for(const[k,rows]of Object.entries(E.exact_selected_predecessors))ck("scalar.exact."+k,eq(solve(k.split(",").map(Number)),rows),"all raw modes retained");
 const gs=[];for(let v=0;v<=18;v++)for(const r of solve([2,8,10,v]))if(r.mode==="G")gs.push({fourth:v,...r});
 ck("scalar.growing_exact",eq(gs,E.growing2810)&&gs.length===152,"complete152 rows");
 for(let i=0;i<gs.length;i++)ck("scalar.growing_bound."+i,gs[i].fourth>=3,gs[i]);
 function cells(lo,hi,yTest,min=0){const rows=[];for(let x=min;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){if(a!==Math.floor((x+lo)/10)||hi!==Math.floor((x+b)/10))continue;const y=2*x+lo+b-10*(a+hi);if(y>=0&&y<=18&&yTest(y))rows.push({x,lo,hi,y,a,b});}return rows;}
 for(let i=0;i<E.sourceCells.length;i++){const c=E.sourceCells[i];ck("scalar.cell."+i,eq(cells(c.lo,c.hi,y=>y===c.y),c.rows),"exact bounded original cell");}
 ck("scalar.4170_exact",eq(cells(1,0,()=>true,2),E.terminal4170),"all15 physical cells");
 for(let i=0;i<E.terminal4170.length;i++)ck("scalar.4170_bound."+i,E.terminal4170[i].y>=5,E.terminal4170[i]);
 ck("scalar.4170_wrap",E.terminal4170.some(r=>r.x===9&&r.a===1&&r.b===0&&r.y===9),"valid wrapped source9 kept");
 ck("scalar.9141_exact",eq(cells(0,0,()=>true,5),E.terminal9141),"all9 physical cells");
 for(let i=0;i<E.terminal9141.length;i++)ck("scalar.9141_bound."+i,E.terminal9141[i].y>=10,E.terminal9141[i]);
 const own=J(files["evidence/owned_comment_reserved.json"]);
 ck("coordination.owned",own.id===8195182063&&own.body.includes("Reserved continuation: actual9141"),"exact remote owned reservation");
 ck("coordination.root_untouched",own.id!==8136809071,"Root ledger not edited");
 ck("status.pending",P.status==="SOURCE_ONLY_UNCOMPILED"&&C.status==="SOURCE_ONLY_UNCOMPILED"&&P.pending_provider_count===0,"new target pending only");
 for(const k of["native_actions","accepted_dependency_rebuilds","accepted_dependency_replays","object_reads","object_acquisitions","restoration_actions","original_transition_queries"])ck("action."+k,P[k]===0,0);
 ck("recovery.explicit",P.preseal_interruption.includes("not a recovered old report"),"no unconfirmed old check success");
 return {schema:"p196.author-source-checks.v1",status:"PASS_AUTHOR_STATIC_CHECKS_NOT_NATIVE_OR_INDEPENDENT",passed:checks.length,failed:0,checks,
  source:P.target.source,audit:P.target.audit,accepted_providers:141,project_nodes:142,full_theorems:4,predicates:0,
  mathematical_assessments:J(files["mathematical_assessments.json"]).length,native_actions:0,accepted_replay:0};
};