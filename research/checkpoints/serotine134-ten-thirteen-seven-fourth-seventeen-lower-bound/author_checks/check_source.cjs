"use strict";
function declarations(s){const a=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],o={};for(let i=0;i<a.length;i++){const e=i+1<a.length?a[i+1].index:s.indexOf("\nend ",a[i].index);o[a[i][1]]=s.slice(a[i].index,e).replace(/\n\/--[\s\S]*$/,"").trimEnd();}return o;}
function rawType(s,n){const tag="theorem "+n,a=s.indexOf(tag),b=s.indexOf(":= by",a+tag.length);if(a<0||b<0)throw Error(n);return s.slice(a+tag.length,b);}
function checkSource(input,hash){
 const rows=[],check=(name,pass,evidence)=>rows.push({name,pass:!!pass,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),T=input.texts;
 const source=T["core/sources/TenThirteenSevenFourthSeventeenLowerBound.lean.txt"],audit=T["core/sources/ImportedAudit.lean.txt"],baseline=T.baseline;
 const ds=declarations(source),old=declarations(baseline),donor=declarations(T.donor),api=JSON.parse(T["bound/API_BINDINGS.json"]),bind=JSON.parse(T["bound/ACTUAL_SOURCE_BINDING.json"]);
 const construction=JSON.parse(T["core/CONSTRUCTION_FRAMES.json"]),prov=JSON.parse(T["core/PROVENANCE.json"]),status=JSON.parse(T["bound/STATUS.json"]),core=JSON.parse(T["actual-core"]);
 const ns="P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound",name="actual196_ten_thirteen_seven_fourth_ge_seventeen",f=ns+"."+name,order=["k","W","d","hcanon","hW","h0","h1","h2"];
 for(const r of input.references)check("whole ordinary input "+r.id,["bytes","sha256","git_blob"].every(k=>hash(T[r.id])[k]===r[k]),{url:r.url,pin:hash(T[r.id])});
 check("actual new core identity",input.source_core==="52a09bd1c6bc23566b93159792a5f65e72098457"&&core.sha===input.source_core&&core.tree.sha==="5320e93539b05641e13fecdfd0461cc669817a01",core.sha);
 check("actual single parent",core.parents.length===1&&core.parents[0].sha==="c873277648da7b0753bcdd728825c42036dd3923",core.parents);
 check("source namespace and separate module",source.includes("namespace "+ns+"\n")&&source.includes("\nend "+ns+"\n")&&api.module===ns&&api.module!==JSON.parse(T["baseline-api"]).module,ns);
 check("single public endpoint and exact declaration count",(source.match(/^theorem /gm)||[]).length===1&&Object.keys(ds).length===26&&eq(api.endpoints,[f]),Object.keys(ds));
 check("single imported numeric count",api.explicit_imported_types===1&&api.full_type_count===1&&api.full_endpoint_count===1&&bind.explicit_imported_types===1,1);
 const raw=rawType(source,name),full=raw.trim();
 for(const map of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])
   check("complete one-entry map "+map,eq(Object.keys(api[map]),[f])&&api[map][f]===(map.startsWith("raw")?raw:full)&&eq(bind[map],api[map]),api[map][f]);
 check("type pins",eq(api.raw_type_pins[f],hash(raw))&&eq(api.full_type_pins[f],hash(full)),api.raw_type_pins[f]);
 check("eight explicit callers",eq(api.argument_order[f],order)&&api.explicit_argument_counts[f]===8&&eq(bind.argument_order[f],order),order);
 check("literal complete imported example",audit.includes("example"+raw+":= by")&&(audit.match(/^example\b/gm)||[]).length===1,raw);
 check("exact imported caller",audit.includes("exact "+f+" "+order.join(" ")+"\n"),order);
 check("source/audit axiom prints",source.split("#print axioms "+f+"\n").length===2&&audit.split("#print axioms "+f+"\n").length===2,f);
 check("actual source origin and path",api.source_origin===input.source_core&&api.source_commit===input.source_core&&api.source.origin===input.source_core&&api.source_path===input.prefix+"/sources/TenThirteenSevenFourthSeventeenLowerBound.lean.txt"&&bind.source_origin===input.source_core,api.source_path);
 check("actual audit origin and path",api.audit_origin===input.source_core&&api.audit_commit===input.source_core&&api.audit.origin===input.source_core&&api.audit_path===input.prefix+"/sources/ImportedAudit.lean.txt"&&bind.audit_origin===input.source_core,api.audit_path);
 check("source/audit pin binding",["bytes","sha256","git_blob"].every(k=>hash(source)[k]===api.source[k]&&hash(audit)[k]===api.audit[k])&&eq(bind.source,api.source)&&eq(bind.audit,api.audit),api.source);
 check("same direct imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),api.direct_imports)&&eq(api.direct_imports,JSON.parse(T["baseline-api"]).direct_imports),api.direct_imports);
 check("audit imports new module",audit.startsWith("import "+ns+"\n"),ns);
 check("strict options unchanged",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),baseline.split("\n").filter(x=>x.startsWith("set_option "))),true);
 check("no unsupported or unproved primitive",!source.includes("by_contra")&&!source.includes("native_decide")&&!/^\s*(?:axiom|sorry|admit)\b/m.test(source),true);
 check("old>=12 module remains distinct",prov.baseline.unchanged===true&&construction.baseline_unchanged===true&&prov.baseline.origin==="f2a62dfbc499e2f7972779ba728f86b2aa065954"&&eq(hash(baseline),construction.baseline_pin),prov.baseline);
 check("nineteen helper declarations",construction.retained_private_declarations.length===19&&prov.literal_donor.declarations.length===19,19);
 for(const n of construction.retained_private_declarations){const p=prov.literal_donor.declarations.find(x=>x.name===n);check("literal established helper "+n,ds[n]===old[n]&&ds[n]===donor[n]&&["bytes","sha256","git_blob"].every(k=>hash(ds[n])[k]===p[k]),p);}
 check("seven complete construction frames",construction.changed_declaration_frames.length===7,7);
 for(const frame of construction.changed_declaration_frames){
   const currentName=frame.name==="actual196_ten_thirteen_seven_fourth_ge_twelve"?name:frame.name;
   check("complete baseline declaration "+frame.name,old[frame.name]===frame.before&&eq(hash(frame.before),frame.before_pin),frame.before_pin);
   let body=frame.before;for(const p of frame.pairs){check("exact frame occurrences "+frame.name+" "+p.before,body.split(p.before).length-1===p.count,p.count);body=body.split(p.before).join(p.after);}
   check("complete current declaration "+currentName,body===frame.after&&body===ds[currentName]&&eq(hash(body),frame.after_pin),frame.after_pin);
   let inverse=frame.after;for(const p of [...frame.pairs].reverse()){if(inverse.split(p.after).length-1!==p.count)throw Error("Inverse count "+frame.name);inverse=inverse.split(p.after).join(p.before);}
   check("exact complete inverse "+frame.name,inverse===frame.before,hash(inverse));
 }
 check("first upper16->17",ds.first_small_fourth.includes("(hy : y ≤ 16) (h : NgCell x 1 1 y a b)")&&ds.first_small_fourth.includes("x ≤ 17"),ds.first_small_fourth);
 check("second upper17->8",ds.second_small_fourth.includes("(hy : y ≤ 17) (h : NgCell x 0 0 y a b)")&&ds.second_small_fourth.includes("x ≤ 8"),ds.second_small_fourth);
 check("third upper8->3 and named bit cases",ds.third_small_fourth.includes("(hy : y ≤ 8) (h : NgCell x 1 0 y a b)")&&ds.third_small_fourth.includes("x ≤ 3")&&ds.third_small_fourth.includes("rcases ha01 with ha0 | ha1")&&ds.third_small_fourth.includes("rw [ha1] at hl he"),ds.third_small_fourth);
 const cfg=[["incoming_ten_thirteen_seven_small_profile",16,17,1,1],["incoming_five_six_thirteen_small_profile",17,8,0,0],["incoming_two_thirteen_six_small_profile",8,3,1,0]];
 for(const[n,a,b,lo,hi]of cfg){check("full growth and fourth-cell profile "+n,ds[n].includes("by_cases hn : carry p L = 0")&&ds[n].includes("exact False.elim (growing_")&&ds[n].includes("nextColumns p L 3 ≤ "+a)&&ds[n].includes("p 3 ≤ "+b)&&ds[n].includes("ng_cell p L 3 "+lo+" "+hi+" (nextColumns p L 3)"),{input:a,output:b,lo,hi});}
 const main=ds[name];check("exact unchanged public assumptions",raw.replace("17 ≤ columnSum d W 3","12 ≤ columnSum d W 3")===rawType(baseline,"actual196_ten_thirteen_seven_fourth_ge_twelve"),raw);
 check("all fit facts before actual existentials",main.indexOf("have hfit3 : 3 < W")<main.indexOf("obtain ⟨p,L"),true);
 for(const[row,width,clock,prev,cap]of [["P","L","k","d",16],["Q","M","(k-1)","p",17],["R","N","((k-1)-1)","q",8]]){
   check("exact actual predecessor "+row,main.includes("actual_predecessor "+clock+" W "+prev+" "),clock);
   check("same width "+row,main.includes("have h"+width+"W : "+width+" = W := by")&&main.includes("[nextWidth,if_pos hng"+row+"]")&&main.includes("subst "+width),width);
   check("same fourth join "+row,main.includes("rw [hjoin"+row+" 3 hfit3]")&&main.includes("3 ≤ "+cap+" := by"),cap);
   for(let i=0;i<3;i++)check("same prefix join "+row+i,main.includes("(hjoin"+row+" "+i+" hfit"+i+").trans"),i);
 }
 check("same terminal witness supplier",main.includes("TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2"),true);
 check("closed terminal contradiction",main.includes("False.elim ((by decide : ¬ (7 : Nat) ≤ 3) (Nat.le_trans hbound hr3))"),true);
 const supplierApi=JSON.parse(T["supplier-api"]),supplierName="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven";
 const supType=rawType(T.supplier,"actual196_one_six_thirteen_fourth_ge_seven");
 check("current supplier full type unchanged",supplierApi.raw_public_types[supplierName]===supType&&supType.includes("7 ≤ columnSum d W 3")&&supType.includes("5 ≤ W"),supType);
 check("actual repaired supplier identity",supplierApi.source_origin==="fc0768763f6e6286855c2af11ca79b1e28ce167b"&&api.imported_supplier.source_origin===supplierApi.source_origin&&["bytes","sha256","git_blob"].every(k=>hash(T.supplier)[k]===supplierApi.source[k]),supplierApi.source_origin);
 check("four supplier wrappers repaired with audit/type preserved",JSON.parse(T["supplier-delta"]).frames.length===4&&!T.supplier.includes("by_contra")&&JSON.parse(T["supplier-author-receipt"]).full_public_types_unchanged===true,true);
 check("fresh supplier review not falsely claimed",api.imported_supplier.current_independent_genuine_pending===true&&JSON.parse(T["supplier-historical-genuine"]).status==="SOURCE_API_PASS_NATIVE_PENDING"&&supplierApi.current_genuine_review.status==="PENDING_DISTINCT_REVIEW",true);
 check("current status remains source/native pending",api.native_acceptance===false&&bind.native_acceptance===false&&status.native_acceptance===false&&status.source_binding_pending===false&&api.current_genuine_review.status==="PENDING_DISTINCT_REVIEW",status.status);
 check("consultation/no-census scope",prov.consultation.includes("Root")&&Object.values(prov.action_counts).every(x=>x===0),prov.action_counts);
 const trees=input.references.filter(r=>r.id.startsWith("actual-tree/")).map(r=>JSON.parse(T[r.id]));let sha=core.tree.sha;
 input.prefix.split("/").forEach((p,i)=>{const e=trees[i].tree.find(x=>x.path===p&&x.type==="tree");check("actual tree component "+p,trees[i].sha===sha&&!!e,e);sha=e.sha;});
 const pt=trees[3],st=trees[4],e=pt.tree.find(x=>x.path==="sources");check("actual source directory",pt.sha===sha&&e?.sha===st.sha,e);
 for(const[n,p]of Object.entries(bind.whole_core_files)){const leaf=(n.startsWith("sources/")?st.tree:pt.tree).find(x=>x.path===n.split("/").at(-1)&&x.type==="blob");check("actual complete core leaf "+n,leaf?.sha===p.git_blob&&eq(hash(T["core/"+n]),p),p);}
 return {schema:"p196-third-seven-seventeen-author-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,lean_executions:0,scalar_enumerations:0,old_suites_reexecuted:0};
}
module.exports={checkSource};
