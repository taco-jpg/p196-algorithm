"use strict";
function declarations(source) {
  const starts=[...source.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
  const out={};
  for(let i=0;i<starts.length;i++){
    const end=i+1<starts.length?starts[i+1].index:source.indexOf("\nend ",starts[i].index);
    out[starts[i][1]]=source.slice(starts[i].index,end).replace(/\n\/--[\s\S]*$/,"").trimEnd();
  }
  return out;
}
function rawType(source,name) {
  const token="theorem "+name,a=source.indexOf(token);
  if(a<0)throw Error("Missing public theorem "+name);
  const b=source.indexOf(":= by",a+token.length);
  if(b<0)throw Error("Missing proof delimiter "+name);
  return source.slice(a+token.length,b);
}
function checkSource(input,hash) {
  const rows=[],check=(name,pass,evidence)=>rows.push({name,pass:!!pass,evidence});
  const T=input.texts,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=T["core/sources/TenThirteenSevenFourthLowerBound.lean.txt"];
  const audit=T["core/sources/ImportedAudit.lean.txt"];
  const api=JSON.parse(T["bound/API_BINDINGS.json"]);
  const binding=JSON.parse(T["bound/ACTUAL_SOURCE_BINDING.json"]);
  const status=JSON.parse(T["bound/STATUS.json"]);
  const provenance=JSON.parse(T["core/PROVENANCE.json"]);
  const frames=JSON.parse(T["core/CONSTRUCTION_FRAMES.json"]);
  const core=JSON.parse(T["actual-core"]);
  const ds=declarations(source),donor=declarations(T.donor),partial=declarations(T.partial);
  const ns="P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthLowerBound";
  const names=["actual196_ten_thirteen_seven_fourth_ge_twelve","actual196_ten_thirteen_seven_two_or_eleven_impossible"];
  const orders=[["k","W","d","hcanon","hW","h0","h1","h2"],["k","W","d","c","hcanon","hW","hc","h0","h1","h2","h3"]];
  for(const ref of input.references){
    const p=hash(T[ref.id]);check("whole ordinary input "+ref.id,["bytes","sha256","git_blob"].every(k=>p[k]===ref[k]),{url:ref.url,pin:p});
  }
  check("actual current source identity",input.source_core==="f2a62dfbc499e2f7972779ba728f86b2aa065954"&&core.sha===input.source_core,core.sha);
  check("actual current core parent",core.parents.length===1&&core.parents[0].sha==="c923ca60c4aaac5ea23bf5d3edb135c739964b43",core.parents);
  check("actual current core tree",core.tree.sha==="91119b0da02d0b34aedeb9aebd468dfbb96b6349",core.tree);
  check("module and namespace",api.module===ns&&source.includes("namespace "+ns+"\n")&&source.includes("\nend "+ns+"\n"),ns);
  check("source pin and original source string",api.source.origin===input.source_core&&api.source_origin===input.source_core&&api.source_commit===input.source_core&&eq(hash(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}),api.source);
  check("audit pin and original audit string",api.audit.origin===input.source_core&&api.audit_origin===input.source_core&&api.audit_commit===input.source_core&&eq(hash(audit),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}),api.audit);
  check("actual source and audit paths",api.source_path===input.prefix+"/sources/TenThirteenSevenFourthLowerBound.lean.txt"&&api.audit_path===input.prefix+"/sources/ImportedAudit.lean.txt",api.source_path);
  check("binding source/audit origins",binding.source_origin===input.source_core&&binding.audit_origin===input.source_core&&binding.source_path===api.source_path&&binding.audit_path===api.audit_path,binding.source_origin);
  check("binding source/audit pins",eq(binding.source,api.source)&&eq(binding.audit,api.audit),binding.source_tree);
  check("current documentary status resolved",status.source_binding_pending===false&&status.source_origin===input.source_core&&status.audit_origin===input.source_core,status.source_binding_pending);
  check("numeric complete imported count",api.explicit_imported_types===2&&api.full_type_count===2&&api.full_endpoint_count===2&&binding.explicit_imported_types===2,api.explicit_imported_types);
  const endpoints=names.map(n=>ns+"."+n);
  check("exact complete endpoint list",eq(api.endpoints,endpoints)&&eq(binding.endpoints,endpoints),endpoints);
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
    check("complete map key coverage "+map,eq(Object.keys(api[map]),endpoints)&&eq(binding[map],api[map]),Object.keys(api[map]));
  names.forEach((n,i)=>{
    const f=ns+"."+n,r=rawType(source,n),full=r.trim();
    check("whole raw source type "+n,api.raw_public_types[f]===r&&api.raw_expanded_types[f]===r,{bytes:hash(r).bytes,type:r});
    check("whole full source type "+n,api.full_public_types[f]===full&&api.full_expanded_types[f]===full,full);
    check("raw/full type pins "+n,eq(api.raw_type_pins[f],hash(r))&&eq(api.full_type_pins[f],hash(full)),api.raw_type_pins[f]);
    check("complete imported example type "+n,audit.includes("example"+r+":= by\n"),r);
    check("explicit imported caller "+n,audit.includes("exact "+f+" "+orders[i].join(" ")+"\n"),orders[i]);
    check("explicit argument order/count "+n,eq(api.argument_order[f],orders[i])&&api.explicit_argument_counts[f]===orders[i].length&&eq(binding.argument_order[f],orders[i]),orders[i].length);
    check("source and audit axiom diagnostic "+n,source.split("#print axioms "+f+"\n").length===2&&audit.split("#print axioms "+f+"\n").length===2,f);
  });
  check("two complete imported examples",(audit.match(/^example\b/gm)||[]).length===2,2);
  check("public declarations and all declarations",(source.match(/^theorem /gm)||[]).length===2&&Object.keys(ds).length===27,Object.keys(ds));
  check("same source import closure",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),api.direct_imports),api.direct_imports);
  check("audit imports exact new module",audit.startsWith("import "+ns+"\n"),ns);
  check("strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)),true);
  check("no proof holes or unsupported tactic",!/^\s*(?:axiom|sorry|admit)\b/m.test(source)&&!source.includes("by_contra")&&!source.includes("native_decide"),true);
  check("nineteen literal private donors",provenance.literal_declarations.length===19,19);
  for(const d of provenance.literal_declarations)check("literal donor "+d.name,ds[d.name]===donor[d.name]&&eq(hash(ds[d.name]),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}),d);
  for(const d of provenance.new_scalar_checkpoint.declarations)check("saved new scalar body "+d.name,ds[d.name]===partial[d.name]&&eq(hash(ds[d.name]),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}),d);
  check("first cell preserves upper11 and both carry bits",ds.first_small_fourth.includes("(hy : y ≤ 11) (h : NgCell x 1 1 y a b)")&&ds.first_small_fourth.includes("x ≤ 15"),ds.first_small_fourth);
  check("second cell preserves upper15",ds.second_small_fourth.includes("(hy : y ≤ 15) (h : NgCell x 0 0 y a b)")&&ds.second_small_fourth.includes("x ≤ 7"),ds.second_small_fourth);
  check("third cell excludes wrap only using upper7",ds.third_small_fourth.includes("(hy : y ≤ 7) (h : NgCell x 1 0 y a b)")&&ds.third_small_fourth.includes("x ≤ 3")&&ds.third_small_fourth.includes("rcases ha01 with ha0 | ha1")&&ds.third_small_fourth.includes("rw [ha1] at hl he"),ds.third_small_fourth);
  for(const p of frames.profiles){
    const original=donor[p.donor_name],prefix=original.slice(original.indexOf(":= by")+5,original.indexOf("  have hcell3 :=")),body=ds[p.name];
    check("first three cells literal "+p.name,p.retained_prefix===prefix&&body.includes(prefix)&&eq(hash(prefix),p.retained_prefix_pin),p.retained_prefix_pin);
    check("complete current profile "+p.name,body===p.complete_new_declaration&&eq(hash(body),p.complete_new_declaration_pin),p.complete_new_declaration_pin);
    check("growth alternatives explicitly rejected "+p.name,body.includes("by_cases hn : carry p L = 0")&&body.includes("exact False.elim (growing_"),p.name);
    check("physical fourth fits "+p.name,body.includes("(_hL : 4 ≤ L)")&&body.includes("ng_cell p L 3 "+p.fourth_cell.low+" "+p.fourth_cell.high+" (nextColumns p L 3)")&&body.includes("ha (by omega) hng hl3 hh3' rfl"),p.fourth_cell);
    check("fourth upper bounds retained "+p.name,body.includes("nextColumns p L 3 ≤ "+p.input_fourth_upper)&&body.includes("p 3 ≤ "+p.output_fourth_upper),[p.input_fourth_upper,p.output_fourth_upper]);
  }
  const main=ds[names[0]];
  check("arbitrary actual clock and width>=5",rawType(source,names[0]).includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)"),true);
  check("all join indices bounded before existential unpack",main.indexOf("have hfit3 : 3 < W")<main.indexOf("obtain ⟨p,L"),true);
  for(const [row,width,parentClock,prev,cap]of [["P","L","k","d",11],["Q","M","(k-1)","p",15],["R","N","((k-1)-1)","q",7]]){
    check("same actual predecessor "+row,main.includes("actual_predecessor "+parentClock+" W "+prev+" ")&&main.includes("hcan"+row),parentClock);
    check("same-width nongrowth "+row,main.includes("have h"+width+"W : "+width+" = W := by")&&main.includes("[nextWidth,if_pos hng"+row+"]")&&main.includes("subst "+width),width);
    check("fourth joins same witness "+row,main.includes("rw [hjoin"+row+" 3 hfit3]")&&main.includes("3 ≤ "+cap+" := by"),cap);
    for(let j=0;j<3;j++)check("prefix join "+row+" index"+j,main.includes("(hjoin"+row+" "+j+" hfit"+j+").trans"),j);
  }
  check("terminal exact actual witness and lower-bound reuse",main.includes("TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2"),true);
  check("closed terminal inequality contradiction",main.includes("False.elim ((by decide : ¬ (7 : Nat) ≤ 3) (Nat.le_trans hbound hr3))"),true);
  const cor=ds[names[1]];
  check("same binary parameter retained",rawType(source,names[1]).includes("(c : Nat)")&&rawType(source,names[1]).includes("(hc : c ≤ 1)")&&rawType(source,names[1]).includes("columnSum d W 3 = 2+9*c"),true);
  check("corollary uses complete same-row bound",cor.includes("actual196_ten_thirteen_seven_fourth_ge_twelve\n    k W d hcanon hW h0 h1 h2"),true);
  const lowerApi=JSON.parse(T["lower-api"]),lowerGenuine=JSON.parse(T["lower-genuine"]);
  const supplier="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven";
  const lowerRaw=rawType(T["lower-source"],"actual196_one_six_thirteen_fourth_ge_seven");
  check("complete current imported supplier type",lowerApi.raw_public_types[supplier]===lowerRaw&&lowerRaw.includes("7 ≤ columnSum d W 3")&&lowerRaw.includes("5 ≤ W"),lowerRaw);
  check("current supplier source pin",eq(hash(T["lower-source"]),{bytes:provenance.imported_lower_bound.bytes,sha256:provenance.imported_lower_bound.sha256,git_blob:provenance.imported_lower_bound.git_blob}),provenance.imported_lower_bound.source_origin);
  check("supplier genuine native-pending",lowerGenuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&lowerGenuine.native_acceptance===false,lowerGenuine.status);
  check("four supplier compatibility obligations disclosed",(T["lower-source"].match(/\bby_contra\b/g)||[]).length===4&&provenance.imported_lower_bound.known_compatibility_obligations.length===4&&api.dependency_compatibility_pending===true,provenance.imported_lower_bound.known_compatibility_obligations);
  check("source and author status do not assert acceptance",api.native_acceptance===false&&binding.native_acceptance===false&&status.native_acceptance===false&&api.current_genuine_review.status==="PENDING_DISTINCT_REVIEW",api.source_status);
  check("consultation and no old replay disclosed",provenance.consultation.includes("Root")&&Object.values(provenance.action_counts).every(x=>x===0),provenance.action_counts);
  const proofRefs=input.references.filter(x=>x.id.startsWith("actual-tree/"));const trees=proofRefs.map(r=>JSON.parse(T[r.id]));
  let sha=core.tree.sha;
  input.prefix.split("/").forEach((part,i)=>{const tree=trees[i],e=tree.tree.find(x=>x.path===part&&x.type==="tree");check("actual tree path "+part,tree.sha===sha&&!!e,e);sha=e.sha;});
  const pt=trees[3],st=trees[4],src=pt.tree.find(x=>x.path==="sources"&&x.type==="tree");
  check("actual prefix/source directory",pt.sha===sha&&!!src&&st.sha===src.sha,src);
  const manifest=JSON.parse(T["core/CORE_MANIFEST.json"]);
  for(const [path,pin]of Object.entries(binding.whole_read_core_files)){
    const entries=path.startsWith("sources/")?st.tree:pt.tree,e=entries.find(x=>x.path===path.split("/").at(-1)&&x.type==="blob");
    check("actual core leaf "+path,!!e&&e.sha===pin.git_blob,e);
    check("complete core leaf pin "+path,eq(hash(T["core/"+path]),pin),pin);
  }
  check("core manifest pins six preceding files",Object.keys(manifest.files).length===6&&Object.entries(manifest.files).every(([n,p])=>eq(hash(T["core/"+n]),p)),Object.keys(manifest.files));
  return {schema:"p196-r134-third-seven-author-source-checks-v1",status:"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,lean_executions:0,scalar_enumerations:0,old_suites_reexecuted:0};
}
module.exports={checkSource,declarations,rawType};
