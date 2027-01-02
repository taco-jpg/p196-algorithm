function routingSourceNegativeChecks(p,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const m=JSON.parse(p.manifest),c=JSON.parse(p.catalog),P=JSON.parse(p.providers),controller=p.controller;
 const tests=[
 ["literal last directive LF","grouped source audit directives",q=>q.c.sources[0].literal_audit_directives[3]+="\n"],
 ["binding last directive LF","source directive binding 3",q=>q.c.sources[0].audit_bindings[3].source_directive+="\n"],
 ["single-newline imported template","full imported audit builder text",q=>{const t=q.c.sources[0];t.imported_audit_source_utf8="import "+t.module+"\n\n"+t.audit_bindings.map(b=>"#print axioms "+b.qualified_name).join("\n")+"\n";t.imported_audit_source_identity=H(t.imported_audit_source_utf8);}],
 ["wrong imported hash","full imported audit builder hash",q=>q.c.sources[0].imported_audit_source_identity.bytes++],
 ["wrong resolved name","public name resolution 0",q=>q.c.sources[0].audit_bindings[0].qualified_name+="x"],
 ["private audit substitution","four public bindings",q=>q.c.sources[0].audit_bindings[0].declaration_visibility="private"],
 ["diagnostic promoted to type check","empty imported type checks",q=>q.c.sources[0].imported_type_check_names=["BaseSize"]],
 ["old index retained","original and topological indices",q=>q.c.sources[0].original_catalog_sequence=1],
 ["topological index changed","original and topological indices",q=>q.c.sources[0].full_topological_sequence=2],
 ["held entry kind","fresh entry",q=>q.c.sources[0].entry_kind="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"],
 ["prior compiler count","fresh entry",q=>q.c.sources[0].native_entries_at_preparation=1],
 ["diagnostic row differs","whole diagnostics record",q=>q.c.sources[0].diagnostics.positions[0].line++],
 ["coherently rebound wrong diagnostic position","exact diagnostic positions",q=>{const re=/^SOURCE_DIAGNOSTICS = json\.loads\(r'''([\s\S]*?)'''\)/m;const d=JSON.parse(q.controller.match(re)[1]);d.positions[0].line++;q.c.sources[0].diagnostics=clone(d);q.controller=q.controller.replace(re,"SOURCE_DIAGNOSTICS = json.loads(r'''"+JSON.stringify(d,null,2)+"''')");}],
 ["source inserted forbidden token","forbidden-source scanner",q=>q.c.sources[0].full_source_utf8+="\n-- sorry\n"],
 ["protected selected source","selected source outside protected IDs",q=>q.m.never_enter_source_ids.push(q.c.sources[0].source_identity.git_blob)],
 ["missing direct copied parent","copied direct imports",q=>{q.P={...q.P,compiled_proof_providers:q.P.compiled_proof_providers.filter(x=>x.module!=="P196.OriginalCountObserver.WeightedPrefixComputation")};}],
 ["wrong source path","relative source path",q=>q.c.sources[0].relative_source+="x"],
 ["inline count3","inline count",q=>q.c.sources[0].expected_audit_count=3],
 ["imported count3","imported count",q=>q.c.sources[0].expected_imported_audit_count=3],
 ["extra selected edge","zero selected edges",q=>q.c.selected_target_dependencies=[{consumer:1,parent:1}]],
 ["audit vector3","four audit vector",q=>q.c.audit_vector=[3]],
 ["flattened names swapped","flattened inline names",q=>q.c.ordered_inline_audits.reverse()],
 ["changed same-run policy","same-run policy unchanged",q=>q.m.fresh_dependency_policy="SKIP"]
 ];
 const results=[];
 for(const[label,expected,mutate]of tests){const q={m:clone(m),c:clone(c),P,controller,snapshots:{}};mutate(q);const rows=routingSourcePredicates(q,H),bad=rows.filter(x=>!x.pass);results.push({label,expected_failed_predicate:expected,rejected:bad.some(x=>x.label===expected),failed_predicates:bad.map(x=>x.label)});}
 return{schema:"ORIGINAL196_ROUTING_ONE_SOURCE_PREDICATE_NEGATIVES_V1",qualification:"Pure JavaScript exact source-loop/public-builder semantics; no controller or native execution.",cases:results,total:results.length,rejected:results.filter(x=>x.rejected).length,failures:results.filter(x=>!x.rejected)};
}
