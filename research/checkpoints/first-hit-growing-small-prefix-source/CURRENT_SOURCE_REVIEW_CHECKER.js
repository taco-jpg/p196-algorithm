// Independent current review by audit_existing. No author or historical suite is called.
function reviewGrowingSmallPrefix(I) {
  const rows=[], fail=[];
  const add=(id,ok,detail)=>{const r={id,pass:!!ok,detail};rows.push(r);if(!ok)fail.push(r);};
  const R=new Function(I.types.reader.text+";return makeTypeReader();")();
  const prepare=new Function(I.preparation+";return prepare;")();
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>R.strip(s).replace(/\s+/g," ").trim();
  function cut(raw,name) {
    const s=R.strip(raw),m=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:theorem|lemma|def|abbrev|structure)\\s+"+name+"\\b","m").exec(s);
    if(!m)throw Error("missing declaration "+name);
    const rest=s.slice(m.index),stop=/\n(?=(?:@\[[^\n]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)?(?:theorem|lemma|def|abbrev|structure|instance|namespace|end|section|#check|#print)\b)/m.exec(rest);
    return rest.slice(0,stop?stop.index:rest.length).trim();
  }
  const source=I.source.text,audit=I.audit.text;
  add("candidate_source_pin",eq(I.hash(source),I.source.pin),I.source.pin);
  add("candidate_audit_pin",eq(I.hash(audit),I.audit.pin),I.audit.pin);
  add("exact_source_imports",eq(source.match(/^import .+$/gm),["import OneEightLow111FirstHitLowHighSmallPrefixCore","import OneEightLow111SelectedLastThreeHighOrderCore"]));
  add("exact_audit_import",eq(audit.match(/^import .+$/gm),["import OneEightLow111FirstHitGrowingSmallPrefixCore"]));
  add("source_safe_commands",!/\b(sorry|admit|native_decide|unsafe)\b/.test(R.strip(source))&&!/^axiom\s/m.test(R.strip(source)));
  add("audit_exact_commands",!/\b(sorry|admit|native_decide|unsafe)\b/.test(R.strip(audit))&&!/^axiom\s/m.test(R.strip(audit)));
  const names=["same_profiled_growing_small_prefix","first_hit_full_growing_small_prefix_cases","not_conjecture_iff_full_growing_small_prefix_frontier"],arity=[9,7,0];
  add("public_inventory",eq([...source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
  add("literal_inventory",eq([...audit.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names.map(n=>n+"_literal")));
  add("source_six_ordered_outputs",eq(source.match(/^#(?:check|print axioms) .+$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
  add("audit_six_ordered_outputs",eq(audit.match(/^#(?:check|print axioms) .+$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
  add("all_21_templates_present",Object.keys(I.types.definitions).length===21 && I.types.reached_count===21);
  const originalByName=I.definitionOrigins;
  for(const [name,d] of Object.entries(I.types.definitions)) {
    try {
      const parsed=R.defFrom(prepare(d.raw_definition),name);
      add("template_raw_ast_"+name,eq(parsed.params,d.params)&&eq(parsed.ast,d.ast),{params:d.params});
      const rawOriginal=cut(I.originals[originalByName[name]].text,name);
      const original=R.defFrom(prepare(rawOriginal),name);
      const templateWrapped=d.params.reduceRight((b,p)=>["bind","∀",p,null,b],d.ast);
      const originalWrapped=original.params.reduceRight((b,p)=>["bind","∀",p,null,b],original.ast);
      add("original_definition_"+name,eq(R.normalizer({})(templateWrapped),R.normalizer({})(originalWrapped)),{origin:I.originals[originalByName[name]].pin});
    } catch(e) {add("definition_parse_"+name,false,String(e));}
  }
  const nominals={FullProfiledRun:"Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun",ProfiledRun:"Direct196Nongrowth.ProfiledFrontier.ProfiledRun",NongrowthRun:"Direct196Nongrowth.GlobalFrontier.NongrowthRun"};
  const transform=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?transform(x):x)):a;
  const qualify=a=>Array.isArray(a)?(a[0]==="free"&&nominals[a[1]]?["free",nominals[a[1]]]:a.map(x=>Array.isArray(x)?qualify(x):x)):a;
  const normalize=a=>qualify(R.normalizer(I.types.definitions)(transform(a)));
  const tel=d=>d.groups.reduceRight((b,g)=>["bind","∀",g.name,g.ast,b],d.resultAst);
  const free=new Set();
  function collect(a){if(!Array.isArray(a))return;if(a[0]==="free")free.add(a[1]);for(const v of a)if(Array.isArray(v))collect(v);}
  for(let i=0;i<names.length;i++){
    const name=names[i],s=R.declaration(prepare(source),name),a=R.declaration(prepare(audit),name+"_literal");
    add("arity_"+name,s.groups.length===arity[i]&&a.groups.length===arity[i],{source:s.groups.length,audit:a.groups.length});
    const ns=normalize(tel(s)),na=normalize(tel(a));collect(na);
    add("entire_telescope_and_result_"+name,eq(ns,na),{normal_form_sha256:I.hash(JSON.stringify(ns)).sha256});
    add("literal_direct_application_"+name,compact(a.body)==="by exact P196.Research.OneEightLow111FirstHitGrowingSmallPrefix."+name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
    add("recorded_header_"+name,compact(s.header)===compact(I.types.interfaces[i].header));
  }
  add("no_unexpanded_reached_prop_alias",Object.keys(I.types.definitions).every(n=>!free.has(n)),{free_symbols:[...free].sort()});
  add("nominal_full_profile_retained",free.has("Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"));
  for(const [name,rec] of Object.entries(I.nominal.structures)){
    const key=I.nominalOrigins[name],original=cut(I.originals[key].text,name);
    add("nominal_original_"+name,compact(original)===compact(rec.raw),{origin:I.originals[key].pin});
  }
  for(const api of I.apis.apis){
    const raw=I.originals[I.apiOrigins[api.name]].text,dec=R.declaration(prepare(cut(raw,api.name)),api.name);
    add("api_header_"+api.name,compact(dec.header)===compact(api.header),{qualified:api.qualified||null,arity:dec.groups.length});
  }
  for(const [name,entry] of Object.entries(I.apis.core_definitions)){
    add("core_original_"+name,compact(cut(I.originals.foundation.text,name))===compact(entry.raw),{origin:I.originals.foundation.pin});
  }
  const anchors={
    original_selected_profile:"FullProfiledRun t L 3 d e",
    actual_predecessor_clock:"Canonical (orbit 196 (t-3)) g W",
    original_output_clock:"(orbit 196 (t-3+1)) e L profile.profiled.run.start",
    width_uniqueness:"DecimalQuantitativeMass.decimalLength_of_canonical",
    same_digits:"value_injective (extended Q W) e L",
    no_new_first_high:"intro b c firstB firstC",
    whole_low_parent:"refine ⟨parent,?_⟩",
    whole_global_parent:"FullHighOrderCases t L d ∧",
    internally_derived_room:"have bW : b<W := by",
    previous_index:"have previousIndex : (k-1)+1=k := by omega",
    mirror_previous_index:"have reflectedIndex : W-(k-1)=W-k+1 := by omega",
    interior_only_alignment:"∀ k,k+1<b",
    boundary_index:"k+1=b ∧ Q k=9 ∧ carry Q k=1",
    boundary_reflection:"carry Q (W-1-k)=0 ∧ carry Q (W-k)=0",
    boundary_mask:"M k=0 ∧ M (k-1)=B k+1",
    low_prefix_supplier:"exact (inlet.2.1 k kb).1",
    last_prefix_supplier:"rcases inlet.2.2.2.1 with zero | one",
    no_spatial_original31_assumption:"GrowingProfiledSmallPrefix t L W d e g"
  };
  for(const [id,fragment]of Object.entries(anchors))add("current_contract_"+id,source.includes(fragment));
  add("no_Original31_input",!/\bOriginal31Data\b/.test(R.strip(source)));
  return {schema:"p196-independent-growing-small-prefix-current-comparisons-v1",reviewer:"audit_existing",rows,passed:rows.filter(r=>r.pass).length,failed:fail.length,failures:fail,source:I.source.pin,audit:I.audit.pin,author_suite_repeated:false,native_execution:false};
}
