function reviewHead10(input, fingerprint, R) {
 const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=input.current.text,old=input.old.text,audit=input.audit.text;
 const parent=input.parent.text,foundation=input.foundation.text,copy=input.copy_source.text;
 const delta=JSON.parse(input.delta.text),ti=JSON.parse(input.type_inputs.text);
 for(const key of ["current","old","audit","parent","foundation","copy_source","delta","type_inputs","admission"])
   add("whole_pin."+key,same(fingerprint(input[key].text),input[key].pin),input[key].pin);
 add("delta.original",same(delta.before,input.old.pin),delta.before);
 add("delta.current",same(delta.after,input.current.pin),delta.after);
 add("delta.literal",same(delta.full_literal_unchanged,input.audit.pin),delta.full_literal_unchanged);
 let forward=old,inverse=source;
 for(const [i,g] of delta.groups.entries()) {
   add("delta.unique_forward."+i,forward.split(g.before).length-1===1,g.before);
   forward=forward.replace(g.before,g.after);
 }
 for(const [i,g] of [...delta.groups].reverse().entries()) {
   add("delta.unique_inverse."+i,inverse.split(g.after).length-1===1,g.after);
   inverse=inverse.replace(g.after,g.before);
 }
 add("delta.whole_forward",forward===source,true);
 add("delta.whole_inverse",inverse===old,true);
 add("delta.only_explicit_unfold",delta.groups.length===1&&
   delta.groups[0].before==="      TenSecondTransition x.val u := by decide\n"&&
   delta.groups[0].after==="      TenSecondTransition x.val u := by\n    unfold TenSecondTransition\n    decide\n",true);
 const decls=s=>[...R.strip(s).matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)].map(m=>m[1]);
 const names=decls(old);
 add("declarations.same_inventory",same(names,decls(source))&&names.length===17,names);
 for(const n of names) {
   const before=R.declaration(old,n),after=R.declaration(source,n);
   add("declaration.preservation."+n,before.header===after.header&&
     (n==="scalar_ten_return"||before.body===after.body),n==="scalar_ten_return"?"complete header exact; only finite-proof unfolding changed":"complete header and body exact");
 }
 const defs={};
 for(const [name,o] of Object.entries(ti.definition_origins)) {
   const origin=o.pin.git_blob_sha1===input.foundation.pin.git_blob_sha1?foundation:
     o.pin.git_blob_sha1===input.parent.pin.git_blob_sha1?parent:old;
   add("definition.original."+name,origin.includes(o.raw)&&
     (!["TenSecondTransition","TenReturnSecondData"].includes(name)||source.includes(o.raw)),o.pin);
   defs[name]=R.defFrom(o.raw,name);
 }
 for(const [name,o] of Object.entries(ti.original_computational_definitions))
   add("computational.original."+name,same(o.source,input.parent.pin)&&parent.includes(o.raw),o.source);
 for(const name of ["ActualWidth","ActualColumns"])
   defs[name]={params:[],ast:["id","P196.Research.Actual196OuterTenTemporalEntry."+name]};
 const full=d=>{let x=d.resultAst;for(let i=d.groups.length-1;i>=0;i--)x=["bind","∀",d.groups[i].name,d.groups[i].ast,x];return x;};
 const interfaces=[];
 for(const item of ti.interfaces) {
   const s=R.declaration(source,item.name),a=R.declaration(audit,item.name+"_literal");
   const ns=R.normalizer(defs)(full(s)),na=R.normalizer(defs)(full(a));
   add("type.complete."+item.name,same(ns,na),{source_inputs:s.groups.length,audit_inputs:a.groups.length});
   add("type.arity."+item.name,s.groups.length===item.source_inputs&&a.groups.length===item.audit_inputs,item.source_inputs);
   const app="by exact P196.Research.Actual196OuterTenReturnSecondColumns."+item.name+" "+a.groups.map(g=>g.name).join(" ");
   add("literal.application."+item.name,a.body.replace(/\s+/g," ")===app,app);
   interfaces.push({name:item.name,source_inputs:s.groups.length,audit_inputs:a.groups.length,complete_equal:same(ns,na),normalized_type_sha256:fingerprint(JSON.stringify(ns)).sha256});
 }
 for(const [name,origin] of [
  ["seed_canonical",parent],["actual_admissible",parent],["actual_representation",parent],
  ["actual_second_room",copy],["actual_high_bit",copy],["actual_inner_bit",copy],
  ["actual_reflected_second",copy],["actual_growing_second",copy],["actual_flat_second",copy]]) {
   const s=R.declaration(source,name),o=R.declaration(origin,name);
   add("zero_credit_copy."+name,s.header===o.header&&s.body===o.body,name);
 }
 const flatten=x=>x[0]==="op"&&x[1]==="∧"?[x[2],...flatten(x[3])]:[x];
 const norm=x=>JSON.stringify(R.normalizer(defs)(x));
 const pr=flatten(R.declaration(parent,"same_actual196_outer_ten_temporal_descent").resultAst);
 const nr=flatten(R.declaration(source,"same_actual196_outer_ten_temporal_second_descent").resultAst);
 for(let i=0;i<4;i++)add("parent.history_field."+i,norm(pr[i])===norm(nr[i]),i);
 const oldTail=flatten(pr[4][4][4]);
 const newTail=flatten(R.defFrom(source,"TenReturnSecondData").ast[4][4]);
 add("parent.temporal_field_counts",oldTail.length===6&&newTail.length===8,{old:oldTail.length,current:newTail.length});
 for(let i=0;i<6;i++)add("parent.same_witness_field."+i,norm(oldTail[i])===norm(newTail[i]),i);
 const lines=(s,re)=>s.split("\n").filter(x=>re.test(x));
 add("source.sole_import",same(lines(source,/^import /),["import Actual196OuterTenTemporalEntryCore"]),true);
 add("audit.exact_import",same(lines(audit,/^import /),["import Actual196OuterTenReturnSecondColumnsCore"]),true);
 add("source.output_count",lines(source,/^#(?:check|print)\b/).length===6,6);
 add("audit.output_count",lines(audit,/^#(?:check|print)\b/).length===6,6);
 for(const item of ti.interfaces)for(const cmd of ["#check ","#print axioms "]) {
   add("query.source."+cmd+item.name,source.includes(cmd+"P196.Research.Actual196OuterTenReturnSecondColumns."+item.name+"\n"),true);
   add("query.audit."+cmd+item.name,audit.includes(cmd+"P196.Research.Actual196OuterTenReturnSecondColumnsLiteralAudit."+item.name+"_literal\n"),true);
 }
 add("options.current_unchanged",same(lines(source,/^set_option /),lines(old,/^set_option /)),true);
 add("scope.no_escape",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(R.strip(source)),true);
 add("namespace.width_supplier",foundation.includes("namespace DecimalWidthGrowth")&&source.includes("DecimalWidthGrowth.width_lower_bound"),true);
 add("namespace.admissibility_supplier",foundation.includes("namespace CarryHistory")&&source.includes("CarryHistory.iterPairs_admissible"),true);
 add("namespace.normalization_supplier",foundation.includes("namespace NormalizationBridge")&&source.includes("NormalizationBridge.canonical_admissible"),true);
 const adm=JSON.parse(input.admission.text);
 add("accepted_parent.source",adm.source.git_blob_sha1===input.parent.pin.git_blob_sha1&&adm.module==="Actual196OuterTenTemporalEntryCore",adm.source.git_blob_sha1);
 add("accepted_parent.status",adm.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",adm.status);
 add("accepted_parent.stage_inventory",same(adm.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"]),true);
 add("finite.certificate_shape",source.includes("∀ x : Fin 19, ∀ a b c d : Fin 2,")&&source.includes("unfold TenSecondTransition\n    decide"),"19*2^4=304 native Lean finite cells; not executed here");
 add("proof.same_return_witness",source.includes("⟨width,columns,history,steps,r,count,time,entry,heads,edges,entryWidth,first⟩")&&source.includes("entryWidth,first,?_,?_⟩"),true);
 return {pass:checks.every(x=>x.pass),comparison_count:checks.length,checks,interfaces};
}
