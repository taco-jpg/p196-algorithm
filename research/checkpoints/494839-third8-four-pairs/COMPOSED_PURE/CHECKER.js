function checkThreeBranchComposition(api, inverse, registry, consumed, textPin) {
 const out=[]; const check=(name,ok,detail)=>out.push({name,ok:!!ok,...(detail?{detail}:{})});
 const equal=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const own=api.whole_sources[0], old=api.historical_draft;
 check("new_source.whole_hash",equal(textPin(own.full_source),api.subject.source));
 check("old_source.whole_hash",equal(textPin(old.full_source),old.source));
 check("new_source.not_in_accepted_registry",!registry.some(x=>x.source.git_blob===api.subject.source.git_blob));
 check("new_source.not_consumed",!consumed.includes(api.subject.source.git_blob));
 let forward=old.full_source;
 for(let i=0;i<inverse.operations.length;i++){const o=inverse.operations[i];check("delta."+i+".unique",forward.split(o.find).length===2);forward=forward.replace(o.find,o.replace);}
 check("delta.full_forward",forward===own.full_source);
 let reverse=own.full_source;for(const i of inverse.reverse_order){const o=inverse.operations[i];check("inverse."+i+".unique",reverse.split(o.replace).length===2);reverse=reverse.replace(o.replace,o.find);}
 check("inverse.full_parent",reverse===old.full_source);
 for(const d of old.declarations){const now=api.own_declarations.find(x=>x.name===d.name);check("preserve."+d.name+".type",now?.full_type===d.full_type);check("preserve."+d.name+".body",now?.full_declaration===d.full_declaration);}
 for(const d of old.anonymous_instances){const now=api.own_declarations.find(x=>x.name===d.name);check("preserve."+d.name+".type",now?.full_type===d.full_type);check("preserve."+d.name+".body",now?.full_declaration===d.full_declaration);}
 const oldImports=old.full_source.match(/^import .+$/gm)||[],newImports=own.full_source.match(/^import .+$/gm)||[];
 const oldOptions=old.full_source.match(/^set_option .+$/gm)||[],newOptions=own.full_source.match(/^set_option .+$/gm)||[];
 check("imports.unchanged",JSON.stringify(oldImports)===JSON.stringify(newImports));
 check("options.unchanged",JSON.stringify(oldOptions)===JSON.stringify(newOptions));
 check("audits.old_prefix_exact",old.audits.every((a,i)=>api.subject.audits[i].command===a.command&&api.subject.audits[i].qualified_name===a.qualified_name));
 check("audits.count12",api.subject.audits.length===12);
 for(const a of api.subject.audits){const d=api.own_declarations.find(d=>d.qualified_name===a.qualified_name);check("audit."+a.name+".public_declaration",d&&d.visibility!=="private");check("audit."+a.name+".expected_name",a.expected_output_name===a.qualified_name);}
 for(const s of api.whole_sources){check("whole."+s.module+".hash",equal(textPin(s.full_source),s.source));if(s.module!==api.subject.module){const r=registry.find(r=>r.module===s.module);check("whole."+s.module+".accepted_exact",r&&equal(r.source,s.source));}}
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){const s=api.whole_sources.find(s=>s.module===d.module);check("decl."+d.module+"."+d.name+".whole_span",s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);check("decl."+d.module+"."+d.name+".type_prefix",d.full_declaration.startsWith(d.full_type));}
 for(const [i,n]of [9,13,17].entries()){const d=api.own_declarations.find(d=>d.name==="seam"+n);let txt=d.full_declaration.slice(d.full_declaration.indexOf(":=")+2).trim();const values=n===9?JSON.parse(txt.replace(/\((\d+),\s*(\[[^\]]*\])\)/g,'{"w":$1,"q":$2}')):JSON.parse(txt);const expected=api.original_diagnostic.data.stages[i].outputs;check("seam"+n+".count",values.length===expected.length);for(let j=0;j<values.length;j++){const q=n===9?values[j].q:values[j],e=n===9?expected[j]:expected[j].q;check("seam"+n+"."+j+".exact_literal",JSON.stringify(values[j])===JSON.stringify(e));check("seam"+n+"."+j+".length",q.length===({9:6,13:5,17:4})[n]);check("seam"+n+"."+j+".nat_domain",q.every(x=>Number.isInteger(x)&&x>=0&&x<=18));}}
 check("four_original_numeric_certificates_only",(own.full_source.match(/decide \+kernel/g)||[]).length===4);
 for(const bad of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\b/m,/\bnative_decide\b/,/\bby_contra\b/])check("forbidden_source_form."+bad.source,!bad.test(own.full_source));
 for(const name of ["phase9_from_seam","phase13_from_seam","phase17_from_seam","indexed_impossible","three_branches_impossible","six_five_impossible","seven_zero_impossible","seven_six_impossible"]){const d=api.own_declarations.find(d=>d.name===name);check("composition."+name+".exists",!!d);}
 const main=api.own_declarations.find(d=>d.name==="indexed_impossible").full_declaration;
 check("same_seam9_join",main.includes("phase9_from_seam (branchW k) _ mem9 E F G H g9"));
 check("same_seam13_join",main.includes("phase13_from_seam _ mem13 I J K L g13"));
 check("same_seam17_join",main.includes("phase17_from_seam _ mem17 M N O P g17"));
 check("independent_sixteen_inlets",main.includes("(A B C D E F G H I J K L M N O P : Fin 2)"));
 const mem=api.own_declarations.find(d=>d.name==="all_four_bits_elim").full_declaration;
 check("finite_range_projections4",(mem.match(/List\.all_eq_true\.mp/g)||[]).length===4);
 check("finite_range_membership4",(mem.match(/List\.mem_range\.mpr/g)||[]).length===4);
 const nodes=new Map(api.dependency_boundary.nodes.map(n=>[n.module,n]));for(const e of api.dependency_boundary.edges){check("edge."+e.from+"->"+e.to+".import",nodes.get(e.from)?.imports.includes(e.to));check("edge."+e.from+"->"+e.to+".resolved",e.kind==="sdk"?e.to==="Std":nodes.has(e.to));}
 check("graph.nodes7",nodes.size===7);check("graph.project_edges7",api.dependency_boundary.edges.filter(e=>e.kind==="project").length===7);check("graph.sdk_edges1",api.dependency_boundary.edges.filter(e=>e.kind==="sdk").length===1);
 return {schema:"P196_THREE_BRANCH_STATIC_CHECKS_V1",checks:out,count:out.length,findings:out.filter(x=>!x.ok),execution:{lean:false,certificate:false,diagnostic:false,generator:false}};
}
