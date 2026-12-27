/* Focused bookkeeping-only source validation; no actual reader, decoder or old source gate is invoked. */
function checkLast1OuterFinalCountCorrection(I,U){
 const checks=[],need=(v,m)=>{if(!v)throw Error("Last1 final count correction: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 function whole(w,label){need(w&&typeof w.body==="string",label+" complete source");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,label);checks.push(label+" whole bytes");return w.body;}
 need(I.schema==="p196-last1-outer-final-count-correction-source-input-v1"&&Object.values(I.operations).every(v=>v===0),"Exact source-only bounded correction");
 const base=JSON.parse(whole(I.base_source_input,"Complete original ef5e source input")),oldIndex=JSON.parse(whole(I.base_index,"Complete historical160f index"));
 need(I.base_source_input.record.computed_git_blob==="ef5eeb7087097de41cdff56832c7ef88cc817674"&&I.base_index.record.computed_git_blob==="160f30d7cd5b3121a5c3d7bcefed171984956cc1","Exact original source histories");
 need(oldIndex.source_gate.check_count===799&&oldIndex.source_gate.invocations===1,"Original799 retained without replay");
 const all={...base.pool,...I.pool},get=r=>{need(all[r.computed_git_blob]!==undefined,"Complete body "+r.computed_git_blob);same(all[r.computed_git_blob].record,r,"Exact supplied record "+r.computed_git_blob);return whole(all[r.computed_git_blob],"Source "+r.computed_git_blob);};
 const before=get(base.roles.outer_reader),after=get(I.selected.outer_reader);
 need(base.roles.outer_reader.computed_git_blob==="cfae084533201ab473b96e4e952dcd4d568d90d9","Whole prior cfae preserved");
 const first=" checks,check_count:checks.length,execution:e,selected:SELECTED,",replacement=" checks,execution:e,selected:SELECTED,";
 const suffix=' qualification:"Whole current LOG and saved original frames authenticate current last1 host provenance. Native31 and separate binding/input-validation2 remain distinct from the binary ray stream. Accepted395 is the only native mathematical input; current399 high/ray context is separate custody. The separate native reader and independent Root admission remain required. No archive-only body, missing byte, current result, measured counter or new mathematical credit is reconstructed."';
 need(before.split(first).length===2&&before.split(suffix).length===2,"Two exact unique old source spans");
 const corrected=before.replace(first,replacement).replace(suffix,suffix+",\n check_count:checks.length");
 need(corrected===after,"Only move check_count after all return-property evaluation");
 const begin=before.lastIndexOf("\nreturn{");
 need(begin>0&&before.slice(0,begin)===after.slice(0,begin),"Every admission predicate and executable pre-return statement remains byte-identical");
 need(after.split("check_count:checks.length").length===2,"Exactly one result count assignment");
 need(after.indexOf("check_count:checks.length")>after.lastIndexOf("norm("),"Result count follows every check-appending norm call");
 need(/check_count:checks.length\n};\n}\n$/.test(after),"Count is the final return property");
 need(before.indexOf("check_count:checks.length")<before.lastIndexOf("norm("),"Historical defect is recorded without invoking it");
 new Function(after+";return verifyActual196Last1AfterFull28Outer;");checks.push("New source syntax construction only; actual entry uninvoked");
 const oldT=JSON.parse(get(base.roles.outer_template)),newT=JSON.parse(get(I.selected.outer_template));
 const expectedT=JSON.parse(JSON.stringify(oldT));expectedT.source_verifier=I.selected.outer_reader;same(newT,expectedT,"Template changes only exact reader byte identity");
 const oldC=JSON.parse(get(base.roles.contract)),newC=JSON.parse(get(I.selected.contract));
 const expectedC=JSON.parse(JSON.stringify(oldC));expectedC.selected.outer_reader=I.selected.outer_reader;expectedC.selected.outer_template=I.selected.outer_template;same(newC,expectedC,"Contract changes only dependent reader/template identities");
 const oldR=JSON.parse(get(base.roles.recipe)),newR=JSON.parse(get(I.selected.recipe));
 const expectedR=JSON.parse(JSON.stringify(oldR));expectedR.selected.outer_reader=I.selected.outer_reader;expectedR.selected.outer_template=I.selected.outer_template;expectedR.contract=I.selected.contract;expectedR.steps[4].template=I.selected.outer_template;same(newR,expectedR,"Recipe changes only four exact dependent identities");
 same(newC.root_approval,oldC.root_approval,"Nine-role source approval unchanged");same(newC.fresh_clearance,oldC.fresh_clearance,"Fresh current399 clearance unchanged");
 same(newC.native_bridge,oldC.native_bridge,"Exact22 native bridge contract unchanged");
 need(newC.native_bridge.count===22&&newC.native_bridge.job_name==="actual196_last1_r95","Exact existing native interface");
 for(const k of ["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","ray_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"])need(newT[k]===null,"Future actual field remains NULL "+k);
 for(const role of ["ray_decoder","ray_template","binding_decoder","generic_decoder","native_reader","native_template"]){same(I.selected[role],base.roles[role],"Unchanged exact selected "+role);get(base.roles[role]);}
 need(I.selected.ray_decoder.computed_git_blob==="a0dca232d3b56002d9dd00fef835efd0cd8cacf4"&&I.selected.native_reader.computed_git_blob==="31695476311a5b74fef74067fe6604b6be8eb070","Ray/native bodies literal");
 const inverse=JSON.parse(whole(I.inverse,"Whole four-pair correction inverse"));
 need(inverse.pair_count===4&&inverse.pairs.length===4&&inverse.span_count===9&&inverse.accepted_predicates_changed===false&&inverse.native_runtime_or_decoder_sources_changed===false&&inverse.historical799_replayed===false,"Exact bounded correction scope");
 same(inverse.base_source_input,I.base_source_input.record,"Inverse retains complete original input");same(inverse.base_index,I.base_index.record,"Inverse retains complete original index");
 let spans=0;
 for(const p of inverse.pairs){
  same(p.before,base.roles[p.role],"Exact before role "+p.role);same(p.after,I.selected[p.role],"Exact after role "+p.role);
  const a=get(p.before),b=get(p.after);let f="",r="",ai=0,bi=0;
  for(const s of p.spans){
   need(Number.isSafeInteger(s.before_offset)&&Number.isSafeInteger(s.after_offset)&&s.before_offset>=ai&&s.after_offset>=bi,"Exact nonoverlapping position "+p.role);
   need(a.slice(s.before_offset,s.before_offset+s.deleted.length)===s.deleted&&b.slice(s.after_offset,s.after_offset+s.inserted.length)===s.inserted,"Whole old/new span "+p.role);
   need(U.utf8Encode(a.slice(0,s.before_offset),33554432).length===s.before_byte_offset&&U.utf8Encode(b.slice(0,s.after_offset),33554432).length===s.after_byte_offset,"Exact UTF8 offset "+p.role);
   f+=a.slice(ai,s.before_offset)+s.inserted;r+=b.slice(bi,s.after_offset)+s.deleted;ai=s.before_offset+s.deleted.length;bi=s.after_offset+s.inserted.length;spans++;
  }
  f+=a.slice(ai);r+=b.slice(bi);need(f===b&&r===a,"Complete source forward/inverse reconstruction "+p.role);
 }
 need(spans===9,"All nine source/pin correction spans verified");
 return{schema:"p196-last1-outer-final-count-correction-checks-v1",status:"PASS_FOCUSED_COUNT_BOOKKEEPING_AND_DEPENDENT_PINS_ONLY",selected:I.selected,base_source_input:I.base_source_input.record,base_index:I.base_index.record,inverse:I.inverse.record,pairs:4,spans:9,accepted_predicates_changed:false,all_future_current_fields_null:true,original799_replayed:false,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,provider_original_requests:0,ref_mutations:0,checks,check_count:checks.length};
}
