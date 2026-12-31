function checkEighthPeer(I,H,parse){
 const {api,raw,inverse,independent,diagnostic,registry,basis}=I;
 const checks=[],tables=[];
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pinEq=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const c=(id,pass,evidence)=>{checks.push({id,pass:!!pass,...(evidence===undefined?{}:{evidence})});};
 const key=q=>q.join(",");
 const expectedBad=[[6,1,10],[6,1,12],[6,1,15],[6,1,17],[6,6,0],[6,6,2],[6,6,5],[6,6,7],[7,5,14]];
 c("independent.bad_triples",eq(independent.bad_triples,expectedBad));
 c("author.bad_triples",eq(api.derivation.bad_cases,expectedBad));
 c("diagnostic.bad_triples",eq(diagnostic.bad_cases,expectedBad));
 c("independent.input_count",independent.initial_states===9*19*19);
 c("independent.complete_domain",independent.complete_unfiltered_assignments===String(9n*19n*19n*(2n**20n)));
 c("independent.twenty_free_inlets",independent.free_inlet_count===20);
 c("independent.no_final_survivors",independent.final_survivors===0);
 c("independent.range",independent.range_failures===0);
 c("independent.length",independent.length_failures===0);
 c("independent.no_lean",independent.execution.lean===false);
 c("independent.no_provider",independent.execution.provider===false&&independent.execution.accepted_source===false);
 c("independent.no_root_checker",independent.execution.root_checker===false);
 independent.base_periodicity.forEach((x,i)=>c("periodic."+i,x.equal&&[0,80,160].includes(x.base)&&x.phase>=5&&x.phase<25));
 const seeds=[];
 for(const [w,x,y]of expectedBad)for(let z=0;z<19;z++)for(let r=0;r<19;r++)seeds.push({w,q:[7,10,8,w,x,y,z,r]});
 c("diagnostic.seed_count",diagnostic.seeds.length===seeds.length);
 for(let i=0;i<seeds.length;i++){
  c("seed."+i,eq(diagnostic.seeds[i],seeds[i]));
  c("first_window_input."+i,eq(diagnostic.stages[0].source_rows[i],seeds[i]));
 }
 const expectedCounts=[1223,1941,2922,3,0];
 for(let i=0;i<5;i++){
  const a=independent.windows[i],b=diagnostic.stages[i],s=independent.seams[i];
  c("window."+i+".phase",a.start===5+4*i&&a.end===9+4*i&&a.start===b.start&&a.end===b.end&&s.phase===a.end);
  c("window."+i+".counts",a.independent_four_bit_assignments===b.inputs&&a.passing_window_assignments===b.passing&&a.output_states===b.outputs.length&&a.output_states===expectedCounts[i]);
  c("window."+i+".full_four_bits",a.independent_four_bit_assignments===a.input_states*16);
  c("window."+i+".api",eq(api.derivation.windows[i],{start:a.start,end:a.end,inputs:a.independent_four_bit_assignments,passing:a.passing_window_assignments,outputs:a.output_states}));
  const own=new Set(s.rows.map(x=>key(x.row))),root=new Set(b.outputs.map(x=>key(x.q)));
  c("window."+i+".own_unique",own.size===s.rows.length);
  c("window."+i+".root_unique",root.size===b.outputs.length);
  s.rows.forEach((x,j)=>{
   c("window."+i+".own_to_root."+j,root.has(key(x.row)));
   c("window."+i+".row_shape."+j,x.row.length===7-i&&x.row.every(n=>Number.isInteger(n)&&n>=0&&n<=18));
   c("window."+i+".origin_counts."+j,x.mass.length===9&&x.mass.every(n=>/^\d+$/.test(n))&&x.mass.some(n=>BigInt(n)>0n));
  });
  b.outputs.forEach((x,j)=>c("window."+i+".root_to_own."+j,own.has(key(x.q))));
  if(i===0){
   b.outputs.forEach((x,j)=>c("window0.w_retained."+j,x.w===(x.q[2]===10?6:7)));
  }else{
   b.outputs.forEach((x,j)=>c("window"+i+".branch_metadata_retired."+j,x.w===0));
  }
  for(let j=0;j<9;j++)c("window."+i+".origin_sum."+j,s.rows.reduce((sum,x)=>sum+BigInt(x.mass[j]),0n).toString()===a.full_history_counts_by_bad_triple[j]);
  if(i>0){
   c("window."+i+".same_input_rows",eq(b.source_rows,diagnostic.stages[i-1].outputs));
  }
  const rows=s.rows.map(x=>x.row);
  tables.push({phase:s.phase,count:rows.length,row_set_identity:{...H.textPin(JSON.stringify(rows)),kind:"VIRTUAL_HASH_OF_EXACT_EMBEDDED_SORTED_ROWS_NOT_SEPARATELY_PUBLISHED"},rows});
 }
 c("last_three_rows",eq(independent.seams[3].rows.map(x=>x.row),[[9,5,9,9],[9,5,9,10],[9,5,9,11]]));
 c("source.pin",pinEq(H.textPin(raw),api.subject.source));
 const p=parse(raw,api.subject.module,api.subject.source,H);
 c("source.namespace",p.namespace===api.namespace);
 c("source.imports",eq(p.imports,["P196.W20ScalarT240.Terminal76BoundaryAlgebra"])&&eq(p.imports,api.subject.imports));
 c("source.options",eq(p.options,api.subject.options));
 c("source.no_admissions",!/\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bnative_decide\b|\bby_contra\b/.test(raw));
 c("source.named_count",p.declarations.length===55);
 const declarationStarts=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|structure|instance)\b/gm)].map(m=>m.index);
 c("source.total_declarations",declarationStarts.length===60&&api.own_declarations.length===60);
 const sourceByModule=new Map(api.whole_sources.map(x=>[x.module,x]));
 c("source.full_subject_embedded",sourceByModule.get(api.subject.module)?.full_source===raw);
 const typeOf=d=>{
  const full=d.full_declaration;
  const theoremProof=d.kind==="theorem"?full.indexOf(":= by"):-1;
  const equation=full.search(/\n[ \t]*\|/),assign=full.indexOf(":=");
  const delim=d.kind==="structure"?full.indexOf(" where"):d.kind==="theorem"?(theoremProof>=0?theoremProof:full.lastIndexOf(":=")):(equation>=0&&(assign<0||equation<assign)?equation:assign);
  return delim>=0?full.slice(0,delim).trimEnd():null;
 };
 const allDecls=[...api.own_declarations,...api.retained_defining_contracts];
 allDecls.forEach((d,i)=>{
  const s=sourceByModule.get(d.module),tag="declaration."+i;
  c(tag+".source",!!s&&pinEq(s.source,d.source));
  c(tag+".body_location",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  c(tag+".body_pin",pinEq(H.textPin(d.full_declaration),d.declaration_identity));
  c(tag+".full_type",typeOf(d)===d.full_type);
  if(i<60){
   c(tag+".ordered_start",d.source_start_utf16===declarationStarts[i]);
   const end=i+1<60?declarationStarts[i+1]:raw.indexOf("#print axioms",d.source_start_utf16);
   c(tag+".complete_extent",raw.slice(d.source_start_utf16,end).trimEnd()+"\n"===d.full_declaration);
   if(d.kind==="instance")c(tag+".anonymous_qualification",d.metadata_label_only===true&&d.qualified_name===null&&d.visibility==="private");
   else c(tag+".name",p.declarations.some(x=>x.name===d.name&&x.qualified_name===d.qualified_name&&x.full_type===d.full_type));
  }
 });
 c("retained.count",api.retained_defining_contracts.length===92);
 for(const s of api.whole_sources){
  c("whole."+s.module+".identity",pinEq(H.textPin(s.full_source),s.source));
  const imports=[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  c("whole."+s.module+".imports",eq(imports,s.imports));
  if(s.module!==api.subject.module){
   const old=registry.find(x=>x.module===s.module);
   c("whole."+s.module+".accepted1093",old&&pinEq(old.source,s.source)&&eq(old.imports,s.imports));
  }
 }
 const projectEdges=[],sdkEdges=[];
 for(const s of api.whole_sources)for(const imp of s.imports){
  const edge={from:s.module,to:imp,kind:imp.startsWith("P196.")?"project":"sdk"};
  (edge.kind==="project"?projectEdges:sdkEdges).push(edge);
  c("import."+s.module+"."+imp,edge.kind==="sdk"?imp==="Std":sourceByModule.has(imp));
 }
 const sortEdges=es=>es.map(x=>JSON.stringify(x)).sort();
 c("dependency.edges",eq(sortEdges([...projectEdges,...sdkEdges]),sortEdges(api.dependency_boundary.edges)));
 c("dependency.counts",projectEdges.length===7&&sdkEdges.length===1&&api.dependency_boundary.project_modules===7&&api.dependency_boundary.pending_external_project_sources===0);
 api.dependency_boundary.nodes.forEach((n,i)=>{
  const s=sourceByModule.get(n.module);
  c("dependency.node."+i,!!s&&pinEq(n.source,s.source)&&eq(n.imports,s.imports));
 });
 api.direct_defining_contracts.forEach((d,i)=>{
  const exact=api.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name);
  c("direct."+i,!!exact&&eq(exact,d));
 });
 c("direct.count",api.direct_defining_contracts.length===7);
 c("audit.count",p.audits.length===16&&api.subject.audits.length===16);
 p.audits.forEach((a,i)=>{
  const b=api.subject.audits[i],decl=api.own_declarations.find(x=>x.name===a.name);
  c("audit."+i,!!decl&&decl.visibility==="public"&&b.name===a.name&&b.command===a.command&&b.qualified_name===a.qualified_name&&b.expected_output_name===a.qualified_name);
 });
 c("inverse.operation",inverse.operation==="ADD_SEPARATE_SOURCE"&&inverse.prior_content===null&&inverse.existing_sources_modified===false);
 c("inverse.source",pinEq(inverse.after_source,api.subject.source)&&inverse.after_text===raw&&inverse.module===api.subject.module);
 c("api.execution",api.execution.lean_invocations===0&&api.execution.provider_invocations===0&&api.execution.certificate_evaluations===0);
 const byName=new Map(api.own_declarations.filter(d=>d.kind!=="instance").map(d=>[d.name,d]));
 const defBody=n=>byName.get(n).full_declaration.split(":=").slice(1).join(":=").trim();
 const literal=n=>{
  const body=defBody(n);
  if(!/^[\s\d,\[\]\(\)]+$/.test(body))throw Error("Non-literal table "+n);
  return JSON.parse(body.replace(/\(/g,"[").replace(/\)/g,"]"));
 };
 for(let i=0;i<4;i++){
  const phase=9+4*i,l=literal("seam"+phase),target=diagnostic.stages[i].outputs.map(x=>i===0?[x.w,x.q]:x.q);
  c("literal.seam"+phase+".length",l.length===expectedCounts[i]);
  c("literal.seam"+phase+".unique",new Set(l.map(x=>JSON.stringify(x))).size===l.length);
  l.forEach((x,j)=>c("literal.seam"+phase+".row."+j,eq(x,target[j])));
 }
 const previous=literalLists(defBody("previousAllowed")),allowed=literalLists(defBody("allowed"));
 function literalLists(t){return [...t.matchAll(/\[[\d,\s]*\]/g)].map(m=>JSON.parse(m[0]));}
 c("previous.allowed",eq(previous,api.derivation.previous_allowed));
 c("refined.allowed",eq(allowed,api.derivation.allowed));
 c("remaining.count",allowed.reduce((n,x)=>n+x.length,0)===20&&previous.reduce((n,x)=>n+x.length,0)===29);
 const difference=previous.flatMap((ys,i)=>ys.filter(y=>!allowed[i].includes(y)).map(y=>[...api.derivation.pairs[i],y]));
 c("exact.nine_removed",eq(difference,expectedBad));
 c("branchY",eq(literalLists(defBody("branchY"))[0],expectedBad.map(x=>x[2])));
 c("branchW",defBody("branchW")==="if k.val=8 then 7 else 6");
 c("branchX",defBody("branchX")==="if k.val<4 then 1 else if k.val<8 then 6 else 5");
 c("row5.literal",defBody("row5")==="[7,10,8,w,x,y,z,r]");
 for(let n=6;n<=25;n++){
  const b=defBody("row"+n),phase=n-1;
  c("step."+phase+".literal_phase",b.startsWith("step "+phase+" "));
  c("step."+phase+".single_call",(b.match(/\bstep\b/g)||[]).length===1);
  if([10,14,18,22].includes(n))c("step."+phase+".same_seam",b==="step "+phase+" q a");
  else c("step."+phase+".same_previous",b.includes("(row"+(n-1)+" "));
 }
 c("four_bits.domain",defBody("allFourBits").replace(/\s+/g," ")==="(List.range 2).all fun a => (List.range 2).all fun b => (List.range 2).all fun c => (List.range 2).all fun d => p a b c d");
 for(const phase of [5,9,13,17,21])c("certificate."+phase+".kernel_pending",byName.get("phase"+phase+"_certificate").full_declaration.endsWith("  decide +kernel\n"));
 c("certificate.count",(raw.match(/decide \+kernel/g)||[]).length===6);
 const ii=byName.get("indexed_impossible").full_declaration;
 c("indexed.twenty_bits",ii.includes("(A B C D E F G H I J K L M N O P Q R S T : Fin 2)"));
 for(const clause of ["phase5_certificate k z r A B C D g5","phase9_from_seam (branchW k) _ mem9 E F G H g9","phase13_from_seam _ mem13 I J K L g13","phase17_from_seam _ mem17 M N O P g17","phase21_from_seam _ mem21 Q R S T g21"])c("indexed.same_join."+clause,ii.includes(clause));
 const refined=byName.get("indexed_refined_values").full_declaration;
 c("refined.same_index",refined.includes("excluded_index k y previous selected")&&refined.includes("indexed_impossible j z r A B C D E F G H I J K L M N O P Q R S T"));
 c("refined.five_gate_rewrites",(refined.match(/simpa only \[hw,hx,hy\] using g/g)||[]).length===5);
 ["six_one","six_six","seven_one","seven_five"].forEach((n,i)=>c("wrapper."+n,byName.get(n+"_refined_values").full_declaration.includes("exact indexed_refined_values "+i+" y z r A B C D E F G H I J K L M N O P Q R S T previous g5 g9 g13 g17 g21")));
 basis.checks.forEach((x,i)=>c("accepted_basis."+i,x.source_identity&&x.accepted1093&&x.imports));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_EIGHTH_INDEPENDENT_SOURCE_API_AND_PUBLISHED_ARITHMETIC_COMPARISON_V1",checks,comparison_count:checks.length,failures,tables,summary:{seam_counts:expectedCounts,remaining:allowed,own_declarations:60,retained_contracts:92,audits:16,whole_sources:7,accepted_external_sources:6,project_import_edges:7,sdk_edges:1,initial_states:3249,window_assignments:independent.windows.reduce((s,w)=>s+w.independent_four_bit_assignments,0),transition_count:independent.transition_count},qualification:"This checker compares previously published independent arithmetic outputs and exact source/API bytes. It does not execute the Root checker, generator, Lean certificates, accepted providers, native controller, or an Actual adapter."};
}
