function buildSixChecks(){
 const {textPin,equal}=eval(load("cut69/hash_helper_raw")+";({textPin,equal})");
 const subjects=load("six69/subjects"),whole=load("six69/whole_sources"),own=load("six69/own_declarations"),ret=load("six69/retained_declarations"),direct=load("six69/direct_contracts"),aliases=load("six69/private_bindings"),boundary=load("six69/boundary"),parent=load("six69/four_nine_api_data");
 const checks=[];function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 const wm=new Map(whole.map(s=>[s.module,s])),nm=new Map(boundary.nodes.map(n=>[n.module,n]));
 for(const s of whole){
  check("whole-identity/"+s.module,equal(textPin(s.full_source),s.source),s.source);
  check("whole-imports/"+s.module,equal([...s.full_source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),s.imports),s.imports);
  check("whole-boundary/"+s.module,equal(nm.get(s.module)?.source,s.source),s.source);
 }
 for(const d of [...own,...ret]){
  const s=wm.get(d.module);
  check("declaration-nonempty/"+d.qualified_name,d.full_declaration.trim().length>0,d.source);
  check("declaration-offset/"+d.qualified_name,s?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration,{source:d.source,offset:d.source_start_utf16});
  check("declaration-pin/"+d.qualified_name,["git_blob","bytes","sha256"].every(k=>textPin(d.full_declaration)[k]===d.declaration_identity[k]),d.declaration_identity);
  check("declaration-header/"+d.qualified_name,d.full_declaration.startsWith(d.full_type),d.full_type);
 }
 for(const s of subjects){
  check("audit-count/"+s.module,s.audits.length===(s.module.endsWith("Algebra")?10:8),s.audits);
  check("fresh685/"+s.module,!load("six69/stock685_data").consumed_source_ids.includes(s.source.git_blob),load("six69/stock685_pin"));
  check("outside74/"+s.module,!parent.native59_subjects.some(x=>x.module===s.module||x.source?.git_blob===s.source.git_blob),parent.baseline.native59_frozen_selection);
  check("no-admitted-source-reentry/"+s.module,!parent.canonical_registry_projection.some(x=>x.module===s.module||x.source.git_blob===s.source.git_blob),parent.baseline.registry);
  check("no-extra-axiom/"+s.module,!/^\s*(?:sorry|admit|axiom\b|unsafe\b)|\bnative_decide\b|by_contra/gm.test(s.full_source),s.source);
 }
 for(const b of aliases){
  check("alias-binding/"+b.alias,wm.get(b.binding_module).full_source.includes(b.full_binding),b.binding_source);
  check("alias-target/"+b.alias,wm.get(b.target_module).full_source.includes(b.target_declaration.full_declaration),b.target_source);
  check("alias-local/"+b.alias,subjects[1].full_source.includes(b.local_declaration.full_declaration),b.use_source);
  for(let i=1;i<b.import_route.length;i++)check("alias-route/"+b.alias+"/"+i,nm.get(b.import_route[i-1]).imports.includes(b.import_route[i]),b.import_route.slice(i-1,i+1));
 }
 for(const d of direct)check("direct-body/"+d.qualified_name,wm.get(d.module)?.full_source.includes(d.full_declaration),d.source);
 for(const [from,to]of boundary.edges)check("import-edge/"+from+"/"+to,nm.has(from)&&nm.has(to)&&nm.get(from).imports.includes(to),[from,to]);
 check("cone-complete",boundary.missing.length===0&&boundary.cycles.length===0&&boundary.reachable_from_own===569,boundary.counts);
 check("historical105-exact",equal(load("six69/witnesses"),parent.witnesses.current),{count:load("six69/witnesses").length});
 const struct=own.find(d=>d.name==="OriginalProfile"),parentStruct=parent.own_declarations.find(d=>d.name==="OriginalProfile"&&d.module.endsWith("Actual"));
 const parentHeader=parentStruct.full_declaration.slice(0,parentStruct.full_declaration.indexOf(" where")).trimEnd();
 check("same-105-structure-header",struct.full_type===parentHeader,{new:struct.full_type,old:parentHeader,qualification:"Parent full_type stores the entire structure block; the comparison uses its exact source header before where."});
 check("full-prior-field",struct.full_declaration.includes("prior : Terminal69NineSeventhFourNineExcluded.OriginalProfile width rows base "+load("six69/args")),subjects[1].source);
 for(const d of own.filter(d=>d.name.startsWith("caps_phase57_")))check("unchanged-original-caller/"+d.name,d.full_type.includes(parent.caller.unchanged_assumptions),d.full_type);
 check("zero-case-not-assumed-positive",!own.find(d=>d.name==="profile_nine_columns").full_type.includes("positive"),subjects[1].source);
 check("unconditional-exclusion-no-six-premise",!own.find(d=>d.name==="caps_phase57_five_seventeen_four69two_late_nine_fourteen_excluded").full_type.includes("getD 6 0=6"),subjects[1].source);
 const raw=subjects[1].full_source,plan=[["J72",72,8,7],["J73",73,7,7],["J74",74,7,7],["J75",75,7,7],["K69",69,7,7],["K70",70,7,7],["K71",71,7,7]];
 const forwards=plan.map(([bit,phase,src,dst])=>{
  const ptn="obtain ⟨"+bit+","+bit+"cut,out"+phase+"⟩ := Terminal73ThirdLower.late_forward\n    width rows hc base hb "+phase+" (by decide) (by decide) "+src+" (by decide) hw"+src+" "+dst+" (by decide)";
  check("actual-forward/"+bit,raw.includes(ptn),ptn);
  const join="change "+bit+".val=H rows base "+phase+" "+src+" at "+bit+"cut";
  check("actual-cut/"+bit,raw.includes(join),join);
  return {bit,actual_phase:phase,cut:src,source_crop:src,target_crop:dst,exact_call:ptn,exact_join:join};
 });
 const links=[["C72","J72",72,7],["A73","J73",73,6],["U74","J74",74,6],["V75","J75",75,6]].map(([old,newBit,phase,index])=>({old_bit:old,new_bit:newBit,phase,old_cut:index,new_cut:index+1,field:"link"+phase}));
 check("old-new-distinct",links.every(x=>x.old_bit!==x.new_bit&&x.new_cut===x.old_cut+1),links);
 check("whole-addition-forward",equal(whole.slice(2),parent.whole_sources),parent.whole_sources.map(x=>x.source));
 check("whole-addition-inverse",equal(whole.filter(x=>!subjects.some(s=>s.module===x.module)),parent.whole_sources),subjects.map(x=>x.module));
 return {schema:"P196_TERMINAL72_NINE_EXCLUDED_AUTHOR_STATIC_CHECKS_V1",checks,forwards,links,summary:{static_checks:checks.length,failed:checks.filter(x=>!x.pass).length,whole_sources:whole.length,own_declarations:own.length,retained_declarations:ret.length,actual_forward_bindings:forwards.length,unchanged_witnesses:105,source_count:2,ordered_audits:18},qualification:"Static source/metadata comparisons only. No Lean, provider, controller, native, workflow, or ref action."};
}
