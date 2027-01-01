function peerOriginalPredecessor(I,H,parseSimpleLean) {
 const checks=[];
 const ck=(name,ok,details=null)=>checks.push({name,pass:!!ok,details});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const a=I.api,c=I.closure,s=I.source,d=I.driver,ns=a.subject.namespace;
 ck("source exact subject pin",pin(H.textPin(s),a.subject.source));
 ck("driver exact subject pin",pin(H.textPin(d),a.subject.driver));
 ck("source remains uncompiled",a.status.includes("SOURCE")&&a.subject.source_object===null);
 ck("sole exact source import",eq(s.split("\n").filter(x=>x.startsWith("import ")),["import P196.CarrySwitchMaximalRuns"]));
 ck("driver sole source import",eq(d.split("\n").filter(x=>x.startsWith("import ")),["import P196.CarrySwitchOriginalPredecessor"]));
 ck("new source no proof escapes",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|#eval/.test(s));
 ck("driver noncomputable scope",d.includes("noncomputable section\n"));
 ck("driver and source no implicit variables",s.includes("set_option autoImplicit false")&&d.includes("set_option autoImplicit false"));
 const own=parseSimpleLean(s,a.subject.module,H).map(x=>{
   const marker="\n\n/- The next two local proofs are literal copies";
   const at=x.full_declaration.indexOf(marker);
   if(at>=0){x.full_declaration=x.full_declaration.slice(0,at);
     x.source_end_utf16=x.source_start_utf16+x.full_declaration.length;
     x.declaration_identity=H.textPin(x.full_declaration);}
   x.qualified_name=ns+"."+x.name;
   return x;
 });
 ck("seven complete own declarations",own.length===7&&a.own_declarations.length===7);
 ck("five public and two private declarations",own.filter(x=>x.visibility==="public").length===5&&own.filter(x=>x.visibility==="private").length===2);
 for(let i=0;i<own.length;i++){
   const x=own[i],y=a.own_declarations[i];
   ck(x.name+" header",x.full_header===y.full_header);
   ck(x.name+" full type",x.full_type===y.full_type);
   ck(x.name+" whole body",x.full_declaration===y.full_declaration);
   ck(x.name+" source extent",s.slice(y.source_start_utf16,y.source_end_utf16)===y.full_declaration);
   ck(x.name+" complete header identity",pin(H.textPin(y.full_header),y.header_identity));
   ck(x.name+" complete declaration identity",pin(H.textPin(y.full_declaration),y.declaration_identity));
   ck(x.name+" qualified name",x.qualified_name===y.qualified_name);
   if(x.visibility==="public"){
     const e="example "+x.binders+" :\n    "+x.return_type+" :=\n  "+x.qualified_name+" "+x.explicit_arguments.join(" ")+"\n";
     ck(x.name+" literal full type driver",d.includes(e));
   }
 }
 ck("exact five type order",eq(own.filter(x=>x.visibility==="public").map(x=>x.qualified_name),a.public_type_order));
 ck("exact five complete examples",(d.match(/^example /gm)||[]).length===5);
 const audit=x=>x.split("\n").filter(y=>y.startsWith("#print axioms ")).map(y=>y.slice(14));
 ck("source four ordered full emitted labels",eq(audit(s).map(x=>x.startsWith(ns+".")?x:ns+"."+x),a.ordered_audits));
 ck("driver four ordered full labels",eq(audit(d),a.ordered_audits));
 ck("API complete driver literal",a.complete_public_type_driver===d);
 ck("embedded contracts equal standalone contracts",eq(a.full_defining_contracts,I.contracts));
 ck("exact32 defining contracts",I.contracts.contracts.length===32&&I.contracts.count===32);
 for(const x of I.contracts.contracts){
   const p=I.providers[x.module];
   ck(x.qualified_name+" supplier identity",pin(H.textPin(p.raw),x.source));
   ck(x.qualified_name+" literal defining extent",p.raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
   ck(x.qualified_name+" complete header",p.raw.slice(x.source_start_utf16,x.source_start_utf16+x.full_header.length)===x.full_header);
   ck(x.qualified_name+" header identity",pin(H.textPin(x.full_header),x.header_identity));
   ck(x.qualified_name+" declaration identity",pin(H.textPin(x.full_declaration),x.declaration_identity));
 }
 const priv=I.contracts.private_copy_supplier.contracts;
 ck("two copied qualified private helpers",priv.length===2);
 for(const x of priv){
   const y=own.find(z=>z.name===x.name),p=I.providers[x.module];
   ck(x.name+" private supplier literal extent",p.raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
   ck(x.name+" local whole body literally copied",y.full_declaration===x.full_declaration);
   ck(x.name+" private visibility retained",y.visibility==="private");
   ck(x.name+" copied body identity",pin(y.declaration_identity,x.declaration_identity));
 }
 const names=c.provider_order;
 ck("22 qualified prerequisites",c.providers.length===22&&names.length===22);
 ck("23 modules including only this new source",c.counts.project_modules===23&&c.own.module===a.subject.module&&c.own.object===null&&c.own.status==="UNCOMPILED");
 ck("current whole closure identity",pin(H.textPin(I.closure_raw),a.complete_source_closure));
 let extern=0;
 for(const p of c.providers){
   const raw=I.providers[p.module].raw,row=I.descriptor.rows.find(x=>x.module===p.module);
   const snap=p.snapshot_locator.path.reduce((v,k)=>v[k],I.cache);
   const qual=p.qualification_locator.path.reduce((v,k)=>v[k],I.cache);
   ck(p.module+" full source identity",pin(H.textPin(raw),p.source));
   ck(p.module+" literal current descriptor row",eq(p,row));
   ck(p.module+" actual source identity",pin(p.source,snap.source));
   ck(p.module+" actual object identity",pin(p.object,snap.object));
   ck(p.module+" unchanged qualification projection",eq(snap,qual));
   ck(p.module+" literal source imports",eq(raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),p.imports));
   ck(p.module+" dependency order",p.imports.filter(x=>x.startsWith("P196.")).every(x=>names.includes(x)&&names.indexOf(x)<names.indexOf(p.module)));
   ck(p.module+" original scope retained",p.retain_complete_original_qualification_row===true&&p.new_source_or_type_credit===0);
   if(p.kind==="ROOT361_ORIGINAL_NAMED_AUDITS"){
     extern++;
     ck(p.module+" no new full-type credit",snap.origin.full_public_type_audits_granted===0);
   }
 }
 ck("21 external scopes plus one Foundation",extern===21);
 ck("Foundation exact original qualification",I.foundation_qualification.status==="PASS"&&I.foundation_qualification.usable_fresh_object===true);
 ck("Foundation original126 inline audits",I.foundation_qualification.original.printed_axioms.length===126&&!I.foundation_qualification.imported_type_audit);
 for(const [name,count] of [["P196.SaturatedProfile.TemplateStep",9],["P196.RunLengthDynamics.ThreeRun.Normalize",1],["P196.RunLengthDynamics.ThreeRun.Count",7]]){
   const row=I.cache.root361_restored_rows.find(x=>x.module===name);
   ck(name+" exact old named checks",row.origin.verification_scope==="EXISTING_CANONICAL_SOURCE_VALIDATION"&&row.origin.imported_api_type_checks.length===count&&row.origin.full_public_type_audits_granted===0);
 }
 ck("new source addition inverse only",I.inverse.operation==="new_source_and_type_driver_only"&&I.inverse.files.length===2);
 for(const [i,raw] of [s,d].entries()){
   const x=I.inverse.files[i];
   ck("addition"+i+" empty prior bytes",x.before==="");
   ck("addition"+i+" exact after bytes",x.after===raw&&pin(H.textPin(raw),x.after_identity));
 }
 const defs=Object.fromEntries(I.contracts.contracts.map(x=>[x.name,x.full_declaration]));
 ck("ActualControl ignores reserve but fixes row control",defs.ActualControl.includes("(_K n : Nat)")&&defs.ActualControl.includes("threshold+12≤n")&&defs.ActualControl.includes("centerWord"));
 ck("coordinate finite values stay exact",defs.coordinateMatch.includes("| some a => x = a")&&defs.coordinateMatch.includes("| none => K ≤ x"));
 ck("one fixed original pair iteration",defs.rows.includes("(iterPairs q L t).2")&&defs.fullWidth.includes("(iterPairs q L t).1")&&defs.iterPairs.includes("(nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"));
 ck("source predecessor reserve/time strengthening literal",s.includes("let H := max (K+1) (threshold+13)")&&s.includes("have hStep : t-1+1=t"));
 ck("same target retained through conditioned extraction",s.includes("let S : Nat → Nat → Prop := fun K n => R K n ∧ labels n=sourcePattern")&&s.includes("fun K n => S K n ∧ centers n=sourceCenter"));
 ck("maximal target only specializes Profile",own.find(x=>x.name==="maximal_profile_joint_predecessor").full_declaration.includes("targetPattern targetCenter targetProfile hTarget.1"));
 ck("source projection conclusion is Profile only",own.find(x=>x.name==="joint_actual_profiles_source").return_type.startsWith("Profile (ActualControl"));
 ck("complete actual row and width successor retained",own.find(x=>x.name==="joint_actual_profiles_witness").return_type.includes("rows q L (n+1)=FoldedDecimal.nextColumns")&&own.find(x=>x.name==="joint_actual_profiles_witness").return_type.includes("fullWidth q L (n+1)=FoldedDecimal.nextWidth"));
 ck("same source-bound constant retained",s.includes("sourcePattern.length ≤ 78*(6*B+5)+1"));
 const entries=[...I.map.entries,...I.append.entries];
 ck("17 exact author delivery paths",entries.length===17&&new Set(entries.map(x=>x.path)).size===17);
 for(const e of entries){
   ck(e.path+" exact bytes",pin(H.textPin(I.delivery[e.sha]),e.pin)&&e.sha===e.pin.git_blob);
   ck(e.path+" research-only placement",e.path.startsWith("research/checkpoints/494839-original-profile-predecessor/")&&e.mode==="100644"&&e.type==="blob");
 }
 ck("API own execution remains false",Object.values(a.actual_execution).every(x=>x===false));
 return {schema:"P196_ORIGINAL_PROFILE_PREDECESSOR_INDEPENDENT_CHECKS_V1",kind:"STATIC_SOURCE_CONTRACT_AND_AUTHORITY_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,lean_execution:false};
}
