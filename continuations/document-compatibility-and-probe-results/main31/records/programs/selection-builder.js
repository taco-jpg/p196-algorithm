return function prepareMain31Selection(H,store,load){
 const must=(v,m)=>{if(!v)throw Error(m);};
 const base=load("Main31:physical-base"),tip="8b7561d2708ebabfe445a25cd4d95cbf3b72cf30",tree="5b1a281b0bb3c81a904eb730a7e9a3136f889dd3";
 const body=sha=>load("Main31:body:"+sha);
 const tuple=e=>e?{mode:e.mode,git_blob:e.sha,bytes:e.size}:null;
 const maps=JSON.parse(body("52a09b32dfa72ce244defd3a93e3db23ef0c543f").text).path_mappings.slice(1);
 const net=load("Main31:original:net-delta").operations,byNet=new Map(net.map(r=>[r.path,r]));
 const assessment=load("Main31:current-path-assessment"),byCurrent=new Map(assessment.rows.map(r=>[r.path,r]));
 const aliases=maps.map(row=>{
  const removed=byNet.get(row.original_prefix),added=byNet.get(row.current_prefix),current=byCurrent.get(row.current_prefix);
  must(removed?.kind==="DELETE"&&added?.kind==="ADD"&&current?.current,"Exact original alias joins");
  return {mapping:row,original_before:tuple(removed.before),published_destination:tuple(added.after),current_destination:tuple(current.current),published_source_to_destination_bytes_equal:removed.before.sha===added.after.sha&&removed.before.mode===added.after.mode,current_action:"KEEP_CURRENT_BYTES",current_equals_published:current.current.sha===added.after.sha&&current.current.mode===added.after.mode};
 });
 const generated=new Set(["docs/COMPUTATION_INDEX.md","docs/FILE_INDEX.md","docs/FORMALIZATION_BACKLOG.md","docs/RESEARCH_INDEX.md","docs/catalog/audits.json","docs/catalog/files.csv","docs/catalog/projects.json","docs/catalog/sources.json","docs/catalog/summary.json"]);
 const aliasOld=new Set(maps.map(m=>m.original_prefix)),aliasNew=new Set(maps.map(m=>m.current_prefix));
 const literals=[
  {path:"tools/test_document_moves.py",source_path:"tools/test_document_moves.py",sha:"4bad51b24cf6cfbcd8ed237facbe0b763fe6a06c",role:"four-original-focused-tests"},
  {path:"docs/history/repository/branch-heads-before-document-migration.tsv",source_path:"docs/history/repository/branch-heads-24312e30.tsv",sha:"5421bf55683dee8d03d6486152bdadcfa163ae33",role:"inert-historical-branch-inventory"},
  ...[["audit_checkpoints.py","bea83026fbe4b9b1cf39dbc0c969913236825436"],["reference_audit_support.py","a9e77e99f1fde768e47b8ca18da3578c873b2ef0"],["research_catalog.py","ca216b91f58b2c4a30a4609466ffee38591aecf0"],["source_coverage.py","1968e4eb9273ae86fdb0e907aea47d3d2a001c89"]].map(([name,sha])=>({path:"docs/audit/history/tooling/document-move-preimages/"+name+".original",source_path:"docs/audit/history/tooling/24312e30/"+name+".original",sha,role:"inert-exact-frozen-tool-preimage"}))
 ];
 const tools={coverage:"tools/source_coverage.py",reference:"tools/reference_audit_support.py",audit:"tools/audit_checkpoints.py",catalog:"tools/research_catalog.py"};
 const operations=[];
 for(const [role,path] of Object.entries(tools)){
  const pair=load("Main31:tooling:correspondence").pairs.find(p=>p.role===role),after=load("Main31:tooling:after:"+role);
  operations.push({path,kind:"MODIFY",before:{mode:"100644",...pair.before_identity},after:{mode:"100644",...after.identity},origin:null,classification:"additive-current-tool-composition",source_to_current:{before:pair.before_identity,after:after.identity,correspondence_required:true,record:load("Main31:tooling:current-hosted:correspondence").identity},original_publication_context:byNet.get(path).after});
 }
 for(const [role,path,kind,sourcePath] of [
  ["ledger","docs/audit/preservation_changes.json","MODIFY",null],
  ["tools-guide","tools/README.md","MODIFY",null],
  ["history-guide","docs/history/README.md","ADD","docs/history/README.md"]]){
  const after=load("Main31:authored:"+role),pair=load("Main31:metadata:correspondence").pairs.find(p=>p.role===role);
  operations.push({path,kind,before:kind==="MODIFY"?{mode:"100644",...pair.before_identity}:null,after:{mode:"100644",...after.identity},origin:sourcePath?{commit:tip,tree,path:sourcePath,mode:"100644",...pair.before_identity}:null,classification:role==="ledger"?"preserve-legacy-ledger-add-citation-aliases":"current-navigation",source_to_current:{before:pair.before_identity,after:after.identity,correspondence_required:true,record:load("Main31:metadata:current-hosted:correspondence").identity}});
 }
 for(const l of literals){const b=body(l.sha),original=byNet.get(l.source_path);must(b&&original?.after?.sha===l.sha&&original.after.size===b.identity.bytes,"Literal source "+l.path);operations.push({path:l.path,kind:"ADD",before:null,after:{mode:"100644",...b.identity},origin:{commit:tip,tree,path:l.source_path,mode:"100644",...b.identity},classification:l.role,source_to_current:null});}
 for(const [path,b,role] of [
  ["tools/test_document_move_composition.py",load("Main31:tooling:focused-tests"),"eight-current-composition-tests"],
  ["docs/history/maintenance/document-move-compatibility/README.md",load("Main31:authored:history-note"),"scoped-current-navigation"]]){
  operations.push({path,kind:"ADD",before:null,after:{mode:"100644",...b.identity},origin:null,classification:role,source_to_current:null});
 }
 const selectedOriginalPaths=new Set([...Object.values(tools),"docs/audit/preservation_changes.json","docs/history/README.md",...literals.map(l=>l.source_path)]);
 const rows=assessment.rows.map(row=>({path:row.path,kind:row.original_kind,original_before:tuple(row.original_before),original_after:tuple(row.original_after),canonical_same_path:tuple(row.current),resolution:
  aliasOld.has(row.path)?"OLD_DOCUMENT_PATH_ALREADY_ABSENT_ORIGINAL_HISTORY_RETAINED":
  aliasNew.has(row.path)?"KEEP_EXISTING_CANONICAL_DOCUMENT":
  selectedOriginalPaths.has(row.path)?"BOUNDED_SELECTED_TOOL_OR_NAVIGATION_COMPOSITION":
  generated.has(row.path)?"PRESERVE_ORIGINAL_GENERATED_HISTORY_CURRENT_CATALOG_REGENERATION_SEPARATE":
  "PRESERVE_CURRENT_CANONICAL_PROSE_OR_REORGANIZED_PATH_AND_ORIGINAL_PARENT_HISTORY"}));
 const map={
  schema:"p196-main31-document-citation-composition-v1",
  author_task:"/root/prior_migration_review",
  canonical_base:base,
  original_publication:{base:"0e98ea4185081746ee1f4b7587baa9aef97dbb99",tip,tree,ordered_parents:["0e98ea4185081746ee1f4b7587baa9aef97dbb99","2698080f74688eea2dc3bd8f509386b80140f116"],complete_history:load("Main31:history:hosted").identity,complete_net_intake:load("Main31:original:intake").identity,seven_new_commits:load("Main31:chronological-order")},
  required_new_commit_parents:[base.commit,tip],
  preservation:{all_750_existing_canonical_document_bodies_unchanged:true,exact_published_current_bodies:aliases.filter(r=>r.current_equals_published).length,different_current_bodies_retained:aliases.filter(r=>!r.current_equals_published).length,original_relocation_before_after_equal:aliases.filter(r=>r.published_source_to_destination_bytes_equal).length,original_relocation_before_after_different:aliases.filter(r=>!r.published_source_to_destination_bytes_equal).length,all_original_versions_retained_in_required_parent_history:true,whole_rehash_of_750_document_payloads_claimed:false,legacy_path_mappings_and_227_change_rows_literal:true,aliases_field:"document_aliases",canonical_map:"docs/history/physical_migration.json",legacy_coordinate_finding:load("Main31:metadata:hosted:alias-coordinate-finding").identity},
  document_aliases:aliases,
  complete_original_net_disposition:rows,
  selected_operations_excluding_this_authored_map:operations,
  unchanged_annotation:{path:"docs/catalog/coverage_annotations.json",original_before:body("50edcca8a6d5dfdf97b6753908edba9b127734b4").identity,original_after:body("d430a2ca79fa19536763dbddda90b848c60421d8").identity,whole_original_review_count:885,all_dispositions_packages_remaining_and_corrections_literal:true,entire_original_parsed_delta_exact_path_alias_only:load("Main31:original:annotation-path-only").entire_parsed_value_exact_after_alias_transform,review:load("Main31:original:hosted:annotation-qualification").identity,current_canonical_annotations:"retained without modification"},
  tooling:{complete_current_inventory:load("Main31:tooling:hosted:current-callers").identity,before_recursive_python_files:101,after_recursive_python_files:103,before_top_level_python_files:98,after_top_level_python_files:100,unchanged_existing_test_files:55,existing_literal_test_method_declarations:984,original_new_methods:4,authored_new_methods:8,after_literal_method_declarations:996,execution_of_new_methods:null,qualified_static_counts_only:true},
  authority:{actual_candidate:null,independent_source_review:null,accounting_append:null,final_INPUT:null,native_acceptance:null},
  qualification:"No generated catalog, original workflow, active Lean source, registry fragment, proof statement, runtime authority, or canonical ref is changed by this SOURCE proposal. Original CI statements remain historical. Inert snapshots bind old tool bytes only and do not certify current tools. The current global obligation authority remains docs/OPEN_PROBLEMS.md#authoritative-obligation-table."
 };
 const text=JSON.stringify(map)+"\n",mapBody={identity:H.pin(text),text};must(mapBody.identity.bytes<2*1024*1024,"In-tree map within the existing 2 MiB individual source envelope");
 store("Main31:authored:origin-map",mapBody);store("Main31:origin-map:value",map);
 operations.push({path:"docs/history/maintenance/document-move-compatibility/ORIGIN_MAP.json",kind:"ADD",before:null,after:{mode:"100644",...mapBody.identity},origin:null,classification:"complete-scoped-original-and-current-preservation-map",source_to_current:null});
 operations.sort((a,b)=>a.path.localeCompare(b.path,"en"));
 must(operations.length===16&&operations.filter(o=>o.kind==="ADD").length===10&&operations.filter(o=>o.kind==="MODIFY").length===6,"Exact physical 16-operation domain");
 store("Main31:operations",operations);
 return {operations:operations.length,counts:{ADD:10,MODIFY:6,DELETE:0},origin_map:mapBody.identity,after_bytes:operations.reduce((n,o)=>n+o.after.bytes,0),net_bytes:operations.reduce((n,o)=>n+o.after.bytes-(o.before?.bytes||0),0),required_parents:map.required_new_commit_parents};
};