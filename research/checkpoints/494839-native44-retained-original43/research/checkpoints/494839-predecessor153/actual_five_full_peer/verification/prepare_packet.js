function preparePersistentFivePacket(input,H,extract){
 const checks=[],check=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);};
 const source=input.actual.text,assembly=input.assembly.value,old=input.oldActual.text;
 check("exact_assembly",Object.values(assembly.sections).join("")===source,input.actual.pin);
 check("exact_prior_guard",old.slice(assembly.reused_guard.begin,assembly.reused_guard.end)===assembly.reused_guard.source_text,{prior:input.oldActual.pin});
 check("sole_guard_seed_change",assembly.sections.guard===assembly.reused_guard.source_text.replace(assembly.reused_guard.single_change.before,assembly.reused_guard.single_change.after),assembly.reused_guard.single_change);
 const priorRecords=input.oldAPI.value.records;
 for(const r of priorRecords)for(const k of ["full","type","body"])check("prior_api_pin:"+r.module+"."+r.name+":"+k,(r[k]===null ? r[k+"_pin"]===null : H.pin(r[k]).git_blob===r[k+"_pin"].git_blob),r[k+"_pin"]);
 const finite=input.finiteAPI.value.records,allFiles=new Map(input.finiteIndex.value.files.map(r=>[r.module,r]));
 const finSel=finite.filter(r=>!/^nTree\d+$/.test(r.declaration.name)||r.declaration.name==="nTree45");
 const finiteRecords=finSel.map(r=>({module:r.module,source:r.source,qualifiedName:r.qualifiedName,...r.declaration}));
 for(const r of finiteRecords){
  const f=allFiles.get(r.module);check("finite_source_pin:"+r.name,!!f&&f.git_blob===r.source.git_blob&&f.bytes===r.source.bytes&&f.sha256===r.source.sha256,r.source);
  for(const k of ["full","type","body"])check("finite_api_pin:"+r.name+":"+k,(r[k]===null ? r[k+"_pin"]===null : H.pin(r[k]).git_blob===r[k+"_pin"].git_blob),r[k+"_pin"]);
 }
 const mk=(obj,module,name)=>{const d=extract(obj.text,name);return{module,source:obj.pin,qualifiedName:module.replace(/^P196\./,"").replace(/Terminal22TenZeroThirteenEightWidth$/,"Terminal22TenZeroThirteenEightWidth")+"."+name,...d,full_pin:H.pin(d.full),type_pin:H.pin(d.type),body_pin:H.pin(d.body)};};
 const newRecords=[...finiteRecords,
  mk(input.width,"P196.W20ScalarT240.Terminal22TenZeroThirteenEightWidth","seed"),
  mk(input.width,"P196.W20ScalarT240.Terminal22TenZeroThirteenEightWidth","caps_phase22_ten_zero_thirteen_eight_width_thirteen"),
  mk(input.union,"P196.W20ScalarT240.PrefixTreeUnion","pairTreeStepClaim"),
  mk(input.union,"P196.W20ScalarT240.PrefixTreeUnion","caps_pair_tree_forward_mem")];
 for(const r of newRecords.slice(-4))check("full_called_source:"+r.qualifiedName,(r.module.endsWith("PrefixTreeUnion")?input.union.text:input.width.text).includes(r.full),r.full_pin);
 const oldFinal=extract(old,"caps_phase20_low_twelve_ten_one_eight_eighteen_excluded"),newFinal=extract(source,"caps_phase20_low_twelve_persistent_column_five_excluded");
 const binders=t=>{const m=t.match(/\n    \(width : Nat\)[\s\S]*?\(h36 : [^\n]*\)/);if(!m)throw Error("original15");return m[0];};
 const priorBinders=binders(oldFinal.type),currentBinders=binders(newFinal.type);
 check("original15_full_binders",priorBinders===currentBinders,{pin:H.pin(currentBinders),text:currentBinders});
 const transports=[];
 for(let s=22;s<=44;s++){
  const next=s+1,k=assembly.depths[s],kn=assembly.depths[next];
  check("natural_depth_"+s,kn===k-(s%4===0?1:0),{source:s,from:k,to:kn});
  const oldApi=priorRecords.find(r=>r.name==="step"+s),newApi=finiteRecords.find(r=>r.name==="newStep"+s);
  check("old_step_signature_"+s,oldApi.type.replace(/\s+/g," ").includes(`treeStepClaim ${s} pAt${s} pTree${next} (extendedGuard ${next})`),oldApi.type);
  const expectedType=`theorem newStep${s} : pairTreeStepClaim ${s} nAt${s} Terminal22TenOneEightEighteenNextColumn.pTree${next} nTree${next} (Terminal22TenOneEightEighteenNextColumn.extendedGuard ${next})`;
  check("new_step_signature_"+s,newApi.type.replace(/\s+/g," ")===expectedType,newApi.type);
  const call=`PrefixTreeUnion.caps_pair_tree_forward_mem width rows hc b hb ${s} (by decide)\n      ${k} (by decide) (by omega) pAt${s} nAt${s} pTree${next} nTree${next} (extendedGuard ${next})\n      at${s} guard${next} step${s} newStep${s}`;
  check("actual_union_call_"+s,source.includes(call),{call,source_depth:k,target_depth:kn});
  check("same_row_guard_"+next,source.includes(`have guard${next} : extendedGuard ${next} ((Q ${next}).take ${kn})=true`),next);
  transports.push({phase:s,source_depth:k,target_depth:kn,call,old_step:oldApi.full_pin,new_step:newApi.full_pin,guard:"guard"+next});
 }
 check("only23_union_calls",source.split("PrefixTreeUnion.caps_pair_tree_forward_mem").length-1===23,23);
 check("new_seed_initial",assembly.sections.start.includes("apply Or.inr")&&assembly.sections.start.includes("seed_extension_mem i"),assembly.sections.start);
 check("both_terminal_empties",source.includes("[Terminal22TenOneEightEighteenNextColumn.empty45,\n    Terminal22PersistentColumnFiveCut.empty45,List.append_nil,List.not_mem_nil]"),"Both complete union components are empty.");
 check("width_zero_same_generic_supplier",source.includes("caps_phase22_ten_zero_thirteen_eight_width_thirteen\n      width rows hc b hb hw12 h22"),input.width.pin);
 check("actual_namespace_open",source.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport"),"highCarry scope explicit");
 check("no_added_h27_original",!currentBinders.includes("(h27"),"h27 is derived from the accepted Phase27 source.");
 check("no_native_escape",!/\bsorry\b|\badmit\b|native_decide|axiom\s/.test(source.replace(/^#print axioms.*$/gm,"")),true);
 const decls=[...source.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|abbrev)\s+([^\s(:]+)/gm)].map(m=>{const r=extract(source,m[1]);check("declaration_recompose_"+r.name,r.type+r.separator+r.body===r.full,r.name);return {...r,full_pin:H.pin(r.full),type_pin:H.pin(r.type),body_pin:H.pin(r.body)};});
 check("five_declarations",decls.length===5,5);
 const prints=source.split("\n").filter(l=>l.startsWith("#print axioms "));
 check("two_prints",prints.length===2,prints);
 const sourceModules=[...new Map([...priorRecords,...newRecords].map(r=>[r.module,r.source])).entries()].map(([module,source])=>({module,source}));
 return{
  api:{schema:"p196-persistent-five-actual-complete-called-API-v1",source:input.actual.pin,preserved_prior_API:input.oldAPI.pin,preserved_prior_records:priorRecords,new_interface_API:input.finiteAPI.pin,new_records:newRecords,record_count:priorRecords.length+newRecords.length,retained_macro:input.oldAPI.value.retained_macro,qualification:"The59 old complete records are preserved as provenance; old seed and old seed_extension_mem are not current seed suppliers. New records include all actual new-step and nAt interfaces, exact terminal empty tree, seed cover, width supplier and union transport. Full nonterminal nTree bodies remain in the exact75-record finite API. Author extraction only; the independent finite review remains separate. No source/kernel/model execution.",source_modules:sourceModules},
  declarations:{schema:"p196-persistent-five-actual-complete-declarations-v1",source:input.actual.pin,records:decls,prints,status:"SOURCE_ONLY_NOT_INVOKED"},
  comparison:{schema:"p196-persistent-five-actual-author-comparison-v1",source:input.actual.pin,assembly:input.assembly.pin,prior_source:input.oldActual.pin,checks,check_count:checks.length,pass:true,transports,original15:{prior:priorBinders,current:currentBinders,pin:H.pin(currentBinders)},source_modules:sourceModules,execution:{Lean:false,model:false,census:false,payload:false},qualification:"Author static source/API binding; independent actual mathematics review belongs to root, finite mathematics review belongs to frontier_audit."}
 };
}
