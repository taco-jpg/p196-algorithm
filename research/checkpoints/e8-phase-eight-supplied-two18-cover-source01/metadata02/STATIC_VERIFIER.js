function verifySuppliedTwo18SourceUnit(input){
 const G=eval(load("RootGitObjectIntegrityUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource"));
 const equal=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const c=[],check=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail!==undefined?{detail}:{})});
 const api=JSON.parse(input.api.text),deps=JSON.parse(input.dependencies.text),required=JSON.parse(input.required.text);
 const files=[...input.sources,...input.suppliers];
 const by=new Map(files.map(x=>[x.pin.git_blob,x]));
 for(const f of files)check("complete ordinary source "+f.pin.git_blob,equal(G.textPin(f.text),f.pin));
 for(const m of api.modules){
  const s=by.get(m.source.git_blob).text;
  check("source pin "+m.module,equal(G.textPin(s),m.source));
  const imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]);check("exact imports "+m.module,equal(imports,m.imports));
  check("no unsupported proof token "+m.module,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(s));
  check("exact options "+m.module,equal(s.split("\n").filter(x=>x.startsWith("set_option ")),m.options));
  for(const d of m.declarations){
   check("whole declaration "+m.module+"."+d.name,s.slice(d.start_utf16,d.end_utf16)===d.definition&&equal(G.textPin(d.definition),d.definition_pin));
   check("complete header "+m.module+"."+d.name,s.slice(d.start_utf16,d.type_end_utf16)===d.header&&equal(G.textPin(d.header),d.header_pin));
   check("header contained "+m.module+"."+d.name,d.start_utf16<=d.type_end_utf16&&d.type_end_utf16<=d.end_utf16&&d.definition.startsWith(d.header));
  }
  const publicDecls=m.declarations.filter(d=>d.kind==="theorem"&&!d.private);
  check("complete public types "+m.module,equal(publicDecls,m.public_types));
  check("endpoint count "+m.module,publicDecls.length===m.public_endpoint_count);
  check("print endpoints "+m.module,equal(publicDecls.map(x=>x.qualified_name),m.prints));
  for(const d of publicDecls){
   check("positive SAME return "+d.name,d.header.includes("(hk : 0<k)")&&d.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)"));
   check("width4 and supplied two18 "+d.name,d.header.includes("(hw : 4≤(R 0).length)")&&d.header.includes("(hc : cell (fullRow k R 8) 10=18)")&&d.header.includes("(hd : cell (fullRow k R 8) 11=18)"));
   check("no anchor or extra interval "+d.name,!/anchor|interval|hnine|hlow/.test(d.header));
  }
 }
 for(const d of api.complete_supplier_declarations){
  const s=by.get(d.source.git_blob)?.text;
  check("supplier body "+d.source.git_blob+":"+d.name,s!==undefined&&s.slice(d.start_utf16,d.end_utf16)===d.definition&&equal(G.textPin(d.definition),d.definition_pin));
  check("supplier header "+d.source.git_blob+":"+d.name,s!==undefined&&s.slice(d.start_utf16,d.type_end_utf16)===d.header&&equal(G.textPin(d.header),d.header_pin));
  check("supplier header containment "+d.source.git_blob+":"+d.name,d.start_utf16<=d.type_end_utf16&&d.type_end_utf16<=d.end_utf16&&d.definition.startsWith(d.header));
 }
 for(const a of api.inherited_private_aliases){
  const d=a.macro_declaration,s=by.get(a.defining_source.git_blob)?.text;
  check("exact inherited macro "+a.name,s?.slice(d.start_utf16,d.end_utf16)===d.definition&&equal(G.textPin(d.definition),d.definition_pin));
  check("exact private target "+a.name,d.definition.includes("`"+a.target)&&d.definition.includes("Lean.mkPrivateNameCore"));
  check("current Heads alias "+a.name,a.defining_source.git_blob==="19570301254e984b5bdf301bf53a390ac87f107a");
 }
 const map=JSON.parse(input.actualLeftMap.text),orig=JSON.parse(input.originalDependencies.text).complete_accepted_original_records,foundation=JSON.parse(input.foundationRequired.text);
 check("actual LEFT624 full map size",Object.keys(map).length===624);
 check("exact base102 count",Object.keys(required.records).length===102&&required.topological_order.length===102);
 for(const[n,r]of Object.entries(required.records)){
  check("full accepted required record "+n,equal(r,map[n]));
  check("required imports close "+n,r.imports.every(i=>!i.startsWith("P196.")||required.records[i]));
 }
 check("base required dependency equality",equal(required.records,deps.base.accepted_required_records));
 for(const[n,r]of Object.entries(orig))check("original record unchanged "+n,equal(r,required.records[n]));
 const fn="P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion";
 check("separate accepted Foundation record",equal(deps.residual.separately_accepted_foundation.record,foundation.records[fn]));
 check("shared original101 records equal",Object.entries(foundation.records).every(([n,r])=>n===fn||equal(r,required.records[n])));
 check("base actual map authority",equal(deps.base.admitted_map,input.actualLeftMap.pin));
 check("base does not import pending residual providers",api.modules[0].imports.length===2&&api.modules[0].imports[0]==="P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"&&api.modules[0].imports[1]==="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock");
 check("base source-only predecessor order",equal(deps.base.pending_providers.map(x=>x.source.git_blob),["04b80472fd8a95540750b402ee73b41d583caea2","19570301254e984b5bdf301bf53a390ac87f107a"]));
 check("no inferred residual runtime union",deps.residual.compatible_runtime_map===null&&deps.residual.union_created===false);
 check("new source freeze and native slots null",deps.source_commit===null&&deps.source_tree===null&&deps.source_bundle===null&&deps.native_result===null);
 check("all declared actions zero",Object.values(deps.actions).every(x=>x===0));
 const base=input.sources[0].text,res=input.sources[1].text;
 check("generic transport has no free carry selection",base.includes("private theorem high_chain")&&base.includes("private theorem low_chain")&&base.includes("private theorem row_step_transport")&&base.includes("private theorem crop_transport"));
 check("exact current-cell and scan bounds",base.includes("(hj1 : j≤11)")&&base.includes("(highScan k R 6 12) (highScan k R 7 12)")&&!/coefficient k R [678] 12/.test(base));
 check("later actual transport arbitrary finite fuel",base.includes("(hend : u+fuel=15)")&&base.includes("induction fuel generalizing u")&&base.includes("actual_survives k R hk h hw 7 8"));
 check("base finite certificates all ordinary decide",Array.from({length:19},(_,a)=>"clock_cover_"+a).every(n=>base.includes("private theorem "+n+" :"))&&Array.from({length:16},(_,i)=>"early_cover_"+(i+3)).every(n=>base.includes("private theorem "+n+" :")));
 check("separate Late theorem argument identity",res.includes("k R hk h hw pair.1 (Or.inr pair.2) hc hd"));
 check("finite evidence retains uncompiled status",input.finite.status==="PASS_FINITE_ARITHMETIC_ONLY_LEAN_UNCOMPILED"&&input.finite.failed===0&&input.finite.checked_later_inputs===361&&input.finite.checked_earlier_inputs===23104);

 function verifyOrder(label,names,graph){
  const positions=new Map(names.map((n,i)=>[n,i]));
  check(label+" exact unique membership",names.length===Object.keys(graph).length&&positions.size===names.length&&Object.keys(graph).every(n=>positions.has(n)));
  for(const[n,r]of Object.entries(graph))for(const dependency of r.imports)if(dependency.startsWith("P196."))
   check(label+" dependency before consumer "+dependency+" -> "+n,positions.has(dependency)&&positions.get(dependency)<positions.get(n));
 }
 verifyOrder("accepted102",required.topological_order,required.records);
 check("accepted order matches dependency record",equal(required.topological_order,deps.base.accepted_required_order));
 const baseGraph={...required.records};
 for(const p of deps.base.pending_providers)baseGraph[p.module]={imports:p.imports};
 baseGraph[deps.base.module]={imports:api.modules[0].imports};
 verifyOrder("base105",deps.base.logical_order,baseGraph);
 const post=JSON.parse(input.postSevenAcceptance.text),acceptedPost=deps.residual.separately_accepted_postseven;
 check("complete PostSeven root admission body",equal(G.textPin(input.postSevenAcceptance.text),input.postSevenAcceptance.pin));
 check("exact separately accepted PostSeven source and object",acceptedPost.module===post.module&&equal(acceptedPost.source,post.source)&&equal(acceptedPost.object,post.object)&&equal(acceptedPost.root_admission,input.postSevenAcceptance.pin));
 check("exact separately accepted PostSeven endpoints",equal(acceptedPost.endpoints,post.endpoints)&&equal(acceptedPost.original_input,post.accepted_inputs));
 check("no inferred PostSeven successor map",post.new_derived_input_map===null&&acceptedPost.record_in_derived_successor_map===null);
 check("PostSeven removed from pending source list",!deps.residual.pending_providers.some(x=>x.module===post.module));
 const residualGraph={...baseGraph,[fn]:deps.residual.separately_accepted_foundation.record,[post.module]:{imports:acceptedPost.imports}};
 for(const p of deps.residual.pending_providers)if(!residualGraph[p.module])residualGraph[p.module]={imports:p.imports||[]};
 residualGraph[deps.residual.module]={imports:api.modules[1].imports};
 verifyOrder("residual109",deps.residual.logical_order,residualGraph);
 check("exact residual accepted record versus module counts",deps.residual.accepted_logical_record_count===103&&deps.residual.accepted_logical_module_count===104&&deps.residual.logical_module_count===109);
 return{schema:"p196.phase8.two18.source-api-dependency-checks.v1",status:c.every(x=>x.pass)?"PASS_AUTHOR_STATIC_UNCOMPILED":"BLOCKED",source:input.sources.map(x=>x.pin),checks:c,passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,compiler_invoked:false};
}
