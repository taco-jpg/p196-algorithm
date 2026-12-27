function checkFresh36MembershipPreparation(B,H){
 const checks=[];
 function ck(name,ok,detail=null){checks.push({name,ok,detail});if(!ok)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinned=(a)=>same(H.pin(a.text),a.pin);
 for(const [name,a]of Object.entries(B.artifacts))ck("artifact.identity."+name,pinned(a),a.pin);
 const I=B.artifacts.input.value,A=B.artifacts.api.value,D=B.artifacts.boundary.value;
 ck("fixed.counts",I.query_count===55&&I.provider_count===1710&&I.phase===36&&I.depth===10);
 ck("group.order",same(I.provider_groups.map(x=>[x.id,x.rows.length]),[["earlier_one36",1632],["residual_six_root36",42],["pending_third36",36]]));
 ck("fixed.limits",same(I.limits,{wall_ms:10000,query_rows:55,provider_groups:3,provider_rows:1710,row_equalities:94050,coordinate_tests_max:940500,input_utf8_bytes_max:1048576,output_utf8_bytes:1048576}));
 ck("input.byte.limit",B.artifacts.input.pin.bytes<=I.limits.input_utf8_bytes_max);
 const srcByPin=new Map(B.sources.map(s=>[s.pin.git_blob,s]));
 ck("source.count",B.sources.length===21);
 ck("api.count",A.records.length===69);
 for(const s of B.sources){ck("source.identity."+s.id,same(H.pin(s.text),s.pin));}
 for(const d of A.records){
  const s=srcByPin.get(d.source.git_blob);ck("api.source."+d.qualified_name,!!s);
  ck("api.reconstruct."+d.qualified_name,d.type+d.separator+d.body===d.full);
  ck("api.full.pin."+d.qualified_name,same(H.pin(d.full),d.full_pin));
  ck("api.type.pin."+d.qualified_name,same(H.pin(d.type),d.type_pin));
  ck("api.body.pin."+d.qualified_name,same(H.pin(d.body),d.body_pin));
  const bytes=H.utf8(s.text).slice(d.start_byte,d.end_byte);
  ck("api.interval."+d.qualified_name,same(bytes,H.utf8(d.full)));
 }
 const rec=(module,name)=>A.records.find(x=>x.module===module&&x.name===name);
 const compact=x=>x.replace(/\s+/g," ").trim();
 const prefix="P196.W20ScalarT240.";
 const body=(module,name)=>compact(rec(prefix+module,name).body);
 ck("forest.members.equations",body("PrefixTreeForest","forestMembers")==="| .leaf t => members t | .join a b => forestMembers a ++ forestMembers b");
 ck("tree.members.equations",body("PrefixTreeMembership","members")==="| .empty => [] | .node left value right => members left ++ [value] ++ members right");
 const equations=[
 ["Terminal22TenOneFiveEighteenColumnTrees","fTree36",".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree36) (.leaf Terminal22PersistentColumnFiveCut.nTree36)) (.leaf rTree36)"],
 ["Terminal22PersistentTwoColumnFourCutTree36","priorTree36","Terminal22TenOneFiveEighteenColumn.fTree36"],
 ["Terminal22PersistentTwoColumnFourCutTree36","oneTree36",".join priorTree36 (.leaf aTree36)"],
 ["Terminal22PersistentThreeColumnFourCutTree36","oneTree36",".join Terminal22PersistentTwoColumnFourCut.oneTree36 (.leaf aTree36)"],
 ["Terminal22Preimage171EarlierTree36","oneTree36",".join Terminal22PersistentThreeColumnFourCut.oneTree36 (.leaf aTree36)"]
 ];
 for(const [module,name,rhs]of equations)ck("forest.composition."+module+"."+name,body(module,name)===rhs);
 let cursor=0;
 for(const leaf of B.bindings.value.earlier_forest_order){
  ck("leaf.range."+leaf.id,same(leaf.global_provider_range,[cursor,cursor+leaf.count]));
  ck("leaf.source."+leaf.id,srcByPin.has(leaf.source.git_blob));
  const s=srcByPin.get(leaf.source.git_blob),bytes=H.utf8(s.text);
  for(const span of leaf.literal_spans){
   const expected=I.provider_groups[0].rows[span.provider_index];
   ck("leaf.literal."+leaf.id+"."+span.leaf_index,
    same(bytes.slice(span.start_byte,span.end_byte),H.utf8(span.literal))&&same(JSON.parse(span.literal),expected)&&span.provider_index===cursor+span.leaf_index);
  }
  ck("leaf.complete."+leaf.id,leaf.literal_spans.length===leaf.count);cursor+=leaf.count;
 }
 ck("leaf.total",cursor===1632);
 const listBody=(module,name)=>JSON.parse(rec(prefix+module,name).body.trim());
 ck("residual42.literal",same(I.provider_groups[1].rows,listBody("Terminal22Selected16ResidualThrough36Literals","allTerminalRows")));
 ck("pending36.literal",same(I.provider_groups[2].rows,listBody("Terminal22Selected16CodeOneThirdThrough36","pAt36")));
 ck("pending36.initial.list.identity",same(listBody("Terminal22Selected16CodeOneThirdThrough36","pAt36"),listBody("Terminal22Selected16CodeOneThirdThrough45Tree36","initial36")));
 ck("pending36.retained.full.cover",rec(prefix+"Terminal22Selected16CodeOneThirdThrough45Finite","initial_full_cover").type.includes("initial36.all (fun q => decide (q∈fullAt36))=true"));
 ck("pending36.retained.partition",rec(prefix+"Terminal22Selected16CodeOneThirdThrough45Finite","initial_partition").type.includes("initial36.all (fun q => decide (q∈deadAt36 ∨ q∈live36))=true"));
 ck("remaining22.literal.identity",same(listBody("Terminal22Selected16ResidualThrough36ProviderLookup","remainingRows"),listBody("Terminal22Selected16ResidualThrough45Literals","pAt36")));
 ck("query.source.literal",same(I.query_rows,listBody("Terminal22Selected16FreshResidual27Through36Literals","rows36")));
 for(const [group_index,g]of I.provider_groups.entries())for(const [index,row]of g.rows.entries())ck("provider.row.shape."+group_index+"."+index,row.length===10&&row.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
 const result=B.originalResult.value,layer=result.layers.find(x=>x.phase===36);
 ck("original.terminal.count",layer.node_ids.length===55&&result.counts.terminal_nodes===55);
 ck("query.unique.ids",new Set(I.query_contexts.map(x=>x.original_node_id)).size===55);
 let contextCount=0;
 for(const q of I.query_contexts){
  const n=result.nodes.find(x=>x.id===q.original_node_id);
  ck("query.original."+q.query_index,n?.phase===36&&layer.node_ids.includes(n.id)&&same(q.row,n.prefix)&&same(q.row,I.query_rows[q.query_index])&&same(q.context_ids,n.context_ids));
  contextCount+=q.context_ids.length;
 }
 ck("query.contexts.retained",contextCount===70);
 ck("query.context.table",same(I.context_table,result.context_table));
 ck("query.actual.code.preserved",I.actual_context.code_type==="Fin 8"&&I.actual_context.retained_code_constraint==="code.val / 2 = 1"&&I.actual_context.residual24_membership_required===true);
 ck("query.actual.guard.preserved",I.actual_context.width_minimum===15&&same(I.actual_context.phase27_take7,[14,13,6,4,6,5,2])&&I.actual_context.phase36_coefficient4===13);
 const oldActual=B.oldPendingActual.text,currentActual=srcByPin.get("94544171e7118f78ce1aa8409da465e1d996bdda").text;
 ck("pending.actual.whole.import.only",oldActual.replace("import P196.W20ScalarT240.ShorterGuardSupport\n","import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport\n")===currentActual);
 const oldOwn=B.oldPendingAPI.own.filter(x=>x.module===prefix+"Terminal22Selected16CodeOneThirdThrough45Actual");
 ck("pending.actual.six.declarations",oldOwn.length===6);
 for(const o of oldOwn){const d=rec(o.module,o.name);ck("pending.actual.unchanged."+o.name,d.full.trimEnd()===o.full.trimEnd()&&d.type.trimEnd()===o.type.trimEnd()&&d.body.trim()===o.body.trim());}
 const ce0=B.native19Result.value.subjects.find(x=>x.source?.git_blob==="ce0add0cfcaa77335319480e9e8f9535ca53af86");
 ck("native19.exact.literal.source",["git_blob","bytes","sha256"].every(k=>ce0.source[k]===B.artifacts.prerequisites.value.groups[1].source[k]));
 ck("native19.literal.pass",ce0.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&ce0.execution.returncode===0&&ce0.axioms.length===0);
 ck("native19.auth.original",B.native19Auth.value.original_result.git_blob===B.native19Result.pin.git_blob);
 ck("native19.raw.pending",B.native19Auth.value.status==="ALL19_ORIGINAL_PROCESSES_AND185_AXIOM_PRINTS_AUTHENTICATED_RAW19_REUSE_PENDING");
 for(const [key,inv]of [["program",B.artifacts.programInverse.value],["driver",B.artifacts.driverInverse.value]]){
  let v=B[key==="program"?"oldProgram":"oldDriver"].text;
  for(const op of inv.operations){ck(key+".forward.unique."+op.label,v.split(op.before).length===2);v=v.replace(op.before,op.after);}
  ck(key+".whole.forward",v===B.artifacts[key].text);
  for(const op of [...inv.operations].reverse()){ck(key+".reverse.unique."+op.label,v.split(op.after).length===2);v=v.replace(op.after,op.before);}
  ck(key+".whole.reverse",v===B[key==="program"?"oldProgram":"oldDriver"].text);
 }
 for(const key of ["program","input","api"])ck("boundary.pin."+key,same(D[key],B.artifacts[key].pin));
 ck("boundary.prerequisites.pin",same(D.provider_prerequisites,B.artifacts.prerequisites.pin));
 ck("boundary.inert",D.status==="FROZEN_PREPARATION_SOURCE_REVIEW_PENDING_NOT_INVOKED"&&D.invocation_counts.membership===0);
 ck("boundary.fixed.scope",D.query_count===55&&D.provider_count===1710&&D.provider_groups===3&&D.phase===36&&D.depth===10);
 ck("boundary.release.and.no.retry",D.single_call_protocol.maximum_original_calls===1&&D.single_call_protocol.retries===0&&D.single_call_protocol.unknown_outcome_does_not_authorize_retry===true);
 const p=B.artifacts.program.text,dr=B.artifacts.driver.text;
 ck("program.full.all.group.loops",p.includes("for(let group_index=0;group_index<input.provider_groups.length;group_index++)")&&p.includes("for(let provider_index=0;provider_index<group.rows.length;provider_index++)"));
 ck("program.fixed.all.comparisons",p.includes("if(row_equalities!==94050)throw Error(\"incomplete comparison\")"));
 ck("program.all.indices",p.includes("if(row.every((x,i)=>x===other[i]))provider_indices.push(provider_index);"));
 ck("program.zero.model.references",!/\b(?:partialRaw|partialEdgeB|norm|forwardPrefix|headDomain|oneGuard|require|fetch|tools)\s*\(/.test(p));
 ck("program.no.native.claim",p.includes("actual_exclusions_claimed:0")&&p.includes("native_calls:0"));
 ck("program.final.limits",p.includes("JSON.stringify(result).length>input.limits.output_utf8_bytes")&&p.includes("throw Error(\"final wall limit\")"));
 ck("driver.exact.attempt",dr.includes('boundary.attempt==="fresh36-three-provider-membership-01"'));
 ck("driver.release.marker",dr.includes('release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"')&&dr.includes('consumed.status==="CONSUMED_BEFORE_INVOCATION"'));
 ck("driver.identity.controls",["BOUNDARY_PIN","PROGRAM_PIN","INPUT_PIN","ACTIVATION_IDENTITY","CONSUMED_IDENTITY","DRIVER_IDENTITY","REMOTE_MARKERS_REQUIRED","RELEASE_DRIVER","SINGLE_CALL_ONLY"].every(x=>dr.includes('"'+x+'"')));
 ck("driver.failure.retention",dr.includes('status:"FAILED_NO_AUTOMATIC_RETRY"')&&dr.includes('retain({stage:"DRIVER_FAILURE",failure});'));
 ck("driver.single.call.site",dr.split("const outcome=evaluator(JSON.parse(bundle.input_text));").length===2);
 return {schema:"p196-fresh36-membership-preparation-static-comparison-v1",status:"ALL_STATIC_PREPARATION_CHECKS_PASS_NOT_INVOKED",check_count:checks.length,checks,counts:{query_rows:55,provider_rows:1710,provider_groups:3,complete_source_texts:21,complete_declarations:69},scope:"Literal source/input/API/control identity only; comparator never called.",invocations:{membership:0,transition:0,guard:0,native:0}};
}
