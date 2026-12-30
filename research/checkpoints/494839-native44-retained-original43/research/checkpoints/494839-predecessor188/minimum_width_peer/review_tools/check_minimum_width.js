function minimumWidthReview(input,H){
 const checks=[],add=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const docs=new Map(input.docs.map(d=>[d.module,d]));
 const imports=t=>[...t.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]);
 const decls=t=>[...t.matchAll(/^(?:private\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:]+)/gm)].map(x=>x[1]);
 function sourceNamespace(t,start){const stack=[];for(const line of t.slice(0,start).split("\n")){let m=/^namespace (\S+)/.exec(line);if(m)stack.push(m[1]);else if(/^end(?:\s|$)/.test(line))stack.pop();}return stack.join(".");}
 for(const d of input.docs){const actual=H.pin(d.text);add("source-pin:"+d.module,eq(actual,d.pin),actual);add("source-full-readback:"+d.module,d.remote_full_readback===true,d.pin);}
 add("new-source-count",input.index.sources.length===8,input.index.sources.length);
 for(const d of input.index.sources){const t=docs.get(d.module).text;
  add("current-index-pin:"+d.module,eq(H.pin(t),{git_blob:d.git_blob,bytes:d.bytes,sha256:d.sha256}),d.git_blob);
  add("exact-imports:"+d.module,eq(imports(t),d.imports),d.imports);
  add("exact-prints:"+d.module,eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),d.prints),d.prints);
  add("all-own-declarations:"+d.module,eq(decls(t),input.api.own.filter(x=>x.module===d.module).map(x=>x.name)),decls(t));
  add("no-new-trusted-escape:"+d.module,!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(t),null);
  add("source-only-status:"+d.module,d.native_status==="NOT_INVOKED",d.native_status);
 }
 for(const r of [...input.api.own,...input.api.called]){
  const d=docs.get(r.module),where=d.text.indexOf(r.full),tag=r.qualified_name;
  add("whole-declaration:"+tag,where>=0&&d.text.indexOf(r.full,where+1)<0,r.full_pin);
  add("type-separator-body:"+tag,r.type+r.separator+r.body===r.full,null);
  add("declaration-pin:"+tag,eq(H.pin(r.full),r.full_pin),r.full_pin);
  add("type-pin:"+tag,eq(H.pin(r.type),r.type_pin),r.type_pin);
  add("body-pin:"+tag,eq(H.pin(r.body),r.body_pin),r.body_pin);
  add("source-owner:"+tag,eq(r.source,d.pin),r.source);
  add("byte-start:"+tag,H.utf8(d.text.slice(0,where)).length===r.start_byte,r.start_byte);
  add("byte-end:"+tag,r.start_byte+H.pin(r.full).bytes===r.end_byte,r.end_byte);
  add("source-namespace:"+tag,sourceNamespace(d.text,where)+"."+r.name===tag,sourceNamespace(d.text,where));
 }
 add("own-count",input.api.own.length===15,input.api.own.length);
 add("called-count",input.api.called.length===183,input.api.called.length);
 add("own-print-count",input.index.sources.reduce((a,d)=>a+d.prints.length,0)===15,15);
 for(const r of input.reuse)add("exact-prior-body-reuse:"+r.new,r.exact_after_declared_changes,r.steps);
 for(const r of input.graph.required_paths){add("required-import-path:"+r.from+"=>"+r.to,Array.isArray(r.path)&&r.path[0]===r.from&&r.path.at(-1)===r.to,r.path);for(let j=0;j+1<r.path.length;j++)add("path-edge:"+r.from+"=>"+r.to+":"+j,(input.graph.graph[r.path[j]]||[]).includes(r.path[j+1]),[r.path[j],r.path[j+1]]);}
 const M="P196.W20ScalarT240.",text=n=>docs.get(M+n).text;
 const rowFacts=input.api.called.find(r=>r.name==="RowFacts").full;
 add("rowfacts-bound-nplus3",rowFacts.includes("inward_le : highCarry t Q (n+3)≤1"),null);
 add("rowfacts-high-two-equation",rowFacts.includes("high_two_eq : highCarry t Q (n+2)=\n    (Q.getD (n+2) 0+highCarry t Q (n+3))/10"),null);
 const support=text("Terminal22OneColumnWidth13Support");
 add("n9-under-width12",support.includes("s hs 9 hw12")&&support.includes("exact facts.inward_le"),null);
 add("n10-under-width13",support.includes("s hs 10 hw13")&&support.includes(":= facts.high_two_eq"),null);
 add("actual-crop-get12",support.includes("List.getElem?_take_of_lt (by decide : 12<13)"),null);
 add("gate-equation-orientation",support.includes("exact equation.symm.trans hcarry"),null);
 add("packed-code-from-actual",support.includes("exact ⟨⟨v,hv⟩,rfl⟩")&&support.includes("have hv : v<8 := by dsimp only [v]; omega"),null);
 for(const s of [22,23,24])add("actual-H12-bound:"+s,support.includes("caps_high_twelve_bound width rows hc b hb "+s+" (by decide) hw12"),null);
 const transports=[],groups=[
 ["Terminal22Selected16ResidualThrough27Width13Actual",22,26,13],
 ["Terminal22Selected16ResidualThrough36Width13Actual",27,35,12],
 ["Terminal22Selected16ResidualThrough45Width13Actual",36,44,10],
 ["Terminal22Selected16ResidualPhase36Width13Reuse",36,52,10]
 ];
 for(const[n,start,end,initial]of groups){
  const t=text(n),matches=[...t.matchAll(/exact (caps_forced_one_forward_mem|caps_forest_forward_mem) width rows hc b hb\n\s+(\d+) \(by decide\) (\d+) \(by decide\) \(by omega\)/g)];
  add("transport-count:"+n,matches.length===end-start+1,matches.length);
  let depth=initial;
  for(let j=0;j<matches.length;j++){const m=matches[j],s=Number(m[2]),k=Number(m[3]),next=s+1,target=depth-(s%4===0?1:0),record={module:M+n,source_phase:s,target_phase:next,source_depth:k,target_depth:target,kind:m[1],actual_rows:"rows.getD (b+s) []",same_width_rows_caps_base:true,guard_supplier:"caps_shorter_guards_width13"};
   add("transport-phase:"+n+":"+s,s===start+j,s);
   add("transport-source-depth:"+n+":"+s,k===depth,k);
   add("transport-positive-width13:"+n+":"+s,k>0&&k<=13&&s<=52,{k,s});
   add("transport-destination-depth:"+n+":"+s,t.includes("have at"+next+" : (rows.getD (b+"+next+") []).take "+target+"∈"),target);
   add("guard-depth:"+n+":"+s,target===15-Math.floor((next-21)/4)-2,{target,formula:"thirdDepth(next)-2"});
   add("guard-call:"+n+":"+s,t.includes("guards "+next+" (by decide) (by decide)"),next);
   if(n.includes("Through45"))add("exact-late-guard-rewrite:"+s,t.includes("oneGuard_late_eq "+next+" (by decide) (by decide)"),next);
   if(s>=36&&n.includes("Phase36"))add("explicit-EarlierStep-import:"+s,imports(t).includes(M+"Terminal22Preimage171EarlierStep"+s),s);
   transports.push(record);depth=target;
  }
 }
 add("total-actual-transports",transports.length===40,transports.length);
 const minimum=text("Terminal22Selected16ResidualMinimumWidthActual"),final=text("Terminal22Selected16ResidualOriginalCutMinimumWidth");
 add("head-length-from-same-row",minimum.includes("(congrArg List.length hseed).trans (residual_seed_length i)")&&minimum.includes("(caps_head_data width rows hc (b+22)")&&minimum.includes("simp only [List.length_take,hlen] at htake"),null);
 add("no-minwidth-public-premise",!input.api.own.find(r=>r.name==="caps_residual_actual_impossible_minwidth").type.includes("≤width"),null);
 add("same-actual-code-existence",minimum.includes("caps_packed_code_exists_width12\n      width rows hc b hb (by omega)"),null);
 add("same-actual-seed27",minimum.includes("caps_seed_code_and_endpoint_width13\n    width rows hc b hb hw13 h27 h36 i code hcode hseed"),null);
 add("exact-previous-endpoint-reuse",minimum.includes("Terminal22Selected16ResidualThrough36.previous_endpoint_mem _ all27"),null);
 add("pure-provider-partition",minimum.includes(".terminal_provider_or_remaining\n      _ all36")&&!minimum.includes("caps_phase36_provider_or_remaining"),null);
 add("both-provider-branches-consumed",minimum.includes("caps_earlier_one36_excluded_width13")&&minimum.includes("caps_phase36_remaining_excluded_width13"),null);
 const ty=input.api.own.find(r=>r.name==="caps_original_residual_heads_excluded_without_width15").type;
 const binders=[...ty.matchAll(/\((width|rows|hc|b|hb|hw12|h20|hA|hB|hC|hD|h18|hN|h21|h36)\s*:/g)].map(x=>x[1]);
 add("original-fifteen-premise-block",eq(binders,["width","rows","hc","b","hb","hw12","h20","hA","hB","hC","hD","h18","hN","h21","h36"]),binders);
 add("no-extra-width15-wrapper",!ty.includes("15≤width")&&!ty.includes("13≤width"),null);
 add("h27-derived-internally",final.includes("caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"),null);
 add("conclusion-only-six-head-nonmembership",ty.includes("take 13∉\n      Terminal22Selected16ResidualProjection.residualHeads"),null);
 const persistent=input.api.called.find(r=>r.name==="caps_three_extra_prefix");
 add("full-let-valued-type",persistent.type.includes("let eta :=")&&persistent.type.includes("partialEdgeB s (p++[x,y,z])")&&persistent.body.startsWith(" by\n"),null);
 const guards=input.api.called.find(r=>r.name==="caps_persistent_one_column_guards");
 add("retained-width13-guard-api",guards.type.includes("13 ≤ width")||guards.type.includes("13≤width"),guards.source);
 const rowsA=input.api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16ResidualThrough36ProviderLookup.remainingRows").body;
 const rowsB=input.api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16ResidualThrough45.pAt36").body;
 add("remaining22-literal-identity",rowsA.replace(/\s/g,"")===rowsB.replace(/\s/g,""),{note:"literal serialization only; no transition or finite predicate evaluation"});
 const hhead=input.api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16ResidualProjection.residualHeads").body;
 const seeds=input.api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal22Selected16ResidualThrough27.seedRows").body;
 add("exact-six-head-seed-list",hhead.replace(/\s/g,"")===seeds.replace(/\s/g,""),null);
 add("empty53-leaf-chain-retained",text("Terminal22PersistentTwoColumnFourCutTree53").includes("def priorTree53 : Forest := .leaf .empty")&&text("Terminal22PersistentThreeColumnFourCutTree53").includes("def aTree53 : PrefixTree :=\n  .empty")&&text("Terminal22Preimage171EarlierTree53").includes("def aTree53 : PrefixTree :=\n  .empty"),null);
 for(const r of input.graph.all_called_paths){
  add("all-called-import-availability:"+r.name,Array.isArray(r.path)&&input.index.sources.some(x=>x.module===r.path[0])&&r.path.at(-1)===r.module&&input.api.called.some(x=>x.qualified_name===r.name&&x.module===r.module)&&r.path.slice(0,-1).every((x,i)=>(input.graph.graph[x]||[]).includes(r.path[i+1])),r.path);
 }
 const active=new Set(),done=new Set(),cycles=[];
 function visit(x,trail){if(active.has(x)){cycles.push([...trail,x]);return;}if(done.has(x))return;active.add(x);for(const y of input.graph.graph[x]||[])visit(y,[...trail,x]);active.delete(x);done.add(x);}
 input.index.sources.forEach(x=>visit(x.module,[]));
 add("reachable-import-acyclic",cycles.length===0,{acyclic:cycles.length===0,visited_modules:done.size,qualification:"Checks the retained source-index import edges; it does not compile or acquire objects."});
 return{schema:"p196-minimum-width8-independent-static-comparison-v1",status:"PASS_SOURCE_MATH_API_NATIVE_PENDING",checks,counts:{checks:checks.length,own:input.api.own.length,called:input.api.called.length,whole_source_texts:input.docs.length,actual_transports:transports.length,required_import_paths:input.graph.required_paths.length,all_called_import_paths:input.graph.all_called_paths.length},transports,limitations:{lean_invocations:0,finite_predicate_evaluations:0,transition_or_model_calls:0,host_probes:0,statement_scope:"Residual-head conditional exclusion only; no overall cap, N12, or 196 verdict.",underlying_finite_native_status:"Pending exact dependency verification; old source-level peers reused."}};
}
