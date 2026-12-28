"use strict";
const {H}=require("./hash_runtime.cjs");
function decl(s,name){if(!/^[A-Za-z0-9_]+$/.test(name))throw Error("Invalid declaration identifier");const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return(n?rest.slice(0,n.index):rest).trim();}
function check(I){
 const checks=[];const ok=(id,value)=>{checks.push({id,pass:!!value});};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [id,r] of Object.entries(I.refs)){const p=H(r.content);ok("complete:"+id,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);ok("origin:"+id,/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&!r.path.includes(".."));}
 const get=id=>I.refs[id].content,J=id=>JSON.parse(get(id));
 const s=get("source"),a=get("audit"),p=J("provenance"),api=J("api"),binding=J("binding"),deps=J("dependencies"),diag=J("diagnostics"),st=J("parserStatic");
 const mod=api.module,ep=api.endpoints[0],short=ep.slice(mod.length+1),pub=decl(s,short);
 ok("one-public-endpoint",api.endpoints.length===1&&api.explicit_imported_types===1);
 ok("module-name",mod==="P196.Actual196NongrowthAdjacency.TenThirteenEightFourthNine");
 ok("source-pin",eq(H(s),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,api.source[k]]))));
 ok("audit-pin",eq(H(a),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,api.audit[k]]))));
 const raw=pub.slice(("theorem "+short).length,pub.indexOf(":= by")),am=/^example([\s\S]*?) := by\n/m.exec(a),ar=am?am[1]+" ":null;
 ok("public-raw",raw===api.raw_public_types[ep]);ok("audit-raw",ar===api.raw_expanded_types[ep]);ok("same-full-type",raw===ar);
 ok("public-trimmed",raw.trim()===api.full_public_types[ep]);ok("audit-trimmed",ar&&ar.trim()===api.full_expanded_types[ep]);
 const args=["k","W","d","hcanon","hW","h0","h1","h2"];
 ok("eight-caller-order",eq(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===8);
 ok("audit-call",a.includes("exact "+ep+"\n    "+args.join(" ")));
 ok("source-axioms",s.includes("#print axioms "+ep));ok("audit-axioms",a.includes("#print axioms "+ep));
 ok("public-assumptions",raw.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&raw.includes("(h2 : columnSum d W 2 = 8)")&&raw.endsWith("columnSum d W 3 = 9 "));
 ok("no-fourth-hypothesis",!raw.slice(0,raw.lastIndexOf(":\n")).includes("columnSum d W 3"));
 ok("one-source-public-declaration",[...s.matchAll(/^theorem /gm)].length===1);
 ok("no-unverified-proof-token",!/\b(sorry|admit|native_decide|run_tac|axiom|opaque|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ok("no-by-contra",!/\bby_contra\b/.test(s));
 ok("strict-elaboration",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 let literalCount=0;
 for(const group of p.literal_helper_groups){const donor=get(group.origin.id);for(const h of group.helpers){literalCount++;const current=decl(s,h.name),old=decl(donor,h.name);ok("literal-helper:"+h.name,current===old);ok("helper-pin:"+h.name,eq(H(current),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,h[k]]))));}}
 ok("nineteen-literal-helpers",literalCount===19&&p.literal_helper_count===19);
 for(const n of p.new_declarations)ok("new-declaration-pin:"+n.name,eq(H(decl(s,n.name)),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,n[k]]))));
 ok("eight-new-declarations",p.new_declarations.length===8);
 const groups=[
 ["first","incoming_ten_thirteen_six_profile","incoming_ten_thirteen_eight_profile"],
 ["second","incoming_five_six_thirteen_bounded_profile","incoming_five_six_fourteen_bounded_profile"],
 ["third","incoming_two_thirteen_six_bounded_profile","incoming_two_thirteen_six_cell_profile"]];
 let frames=0;
 for(const [group,oldName,newName] of groups){
  const base=decl(get("sixSource"),oldName);let v=base;const saved=[];
  for(const f of p.profile_derivative_frames.filter(f=>f.id.startsWith(group+"_"))){
   frames++;const locs=[];let pos=0;while((pos=v.indexOf(f.before,pos))>=0){locs.push(pos);pos+=f.before.length;}
   ok("frame-count:"+f.id,locs.length===f.count);const before=v;
   v=v.split(f.before).join(f.after);saved.push({f,locs,before});
  }
  ok("profile-forward:"+group,v===decl(s,newName));
  for(const z of saved.reverse()){const {f,locs}=z;for(let i=locs.length-1;i>=0;i--){const pos=locs[i]+i*(f.after.length-f.before.length);ok("frame-inverse-site:"+f.id+":"+i,v.slice(pos,pos+f.after.length)===f.after);v=v.slice(0,pos)+f.before+v.slice(pos+f.after.length);}ok("frame-inverse-text:"+f.id,v===z.before);}
  ok("profile-inverse:"+group,v===base);
 }
 ok("twenty-frames",frames===20);
 const names=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);ok("exact27-declarations",names.length===27&&new Set(names).size===27);
 for(const [label,clock,w,d,canon] of [["P","k","LP","p","hcanP"],["Q","(k-1)","LQ","q","hcanQ"],["R","((k-1)-1)","LR","r","hcanR"]]){
  ok("same-witness:"+label,pub.includes("obtain ⟨"+d+","+w+","+canon+",ha"+label+",h"+w+",hnext"+label+",hjoin"+label+"⟩")&&pub.includes("actual_predecessor "+clock+" W"));
  ok("width-substitution:"+label,pub.includes("have h"+label+"W : "+w+" = W := by")&&pub.includes("subst "+w));
  ok("positive-strict-clock:"+label,pub.includes("positive_pred_strict "+clock));
 }
 ok("same-terminal-supplier",pub.includes("actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hR0 hR1 hR2"));
 ok("same-fourth-upper14",pub.includes("rw [hjoinR 3 (by omega)]\n    exact hQ3"));
 ok("carry-wrap-final",pub.includes("_ _ _ _ hbound hRout3 hRcell")&&pub.includes("(hjoinR 3 (by omega)).symm.trans hRout9"));
 ok("middle-nine-propagation",pub.includes("rw [hQ3eq] at hQcell")&&pub.includes("ng_nine_opposite_carries 0 1 _ _ _ (by decide) hQcell"));
 ok("outer-nine-propagation",pub.includes("rw [hP3eq] at hPcell")&&pub.includes("ng_nine_opposite_carries 1 0 _ _ _ (by decide) hPcell")&&pub.endsWith("exact (hjoinP 3 (by omega)).symm.trans hPout9"));
 const supplier=binding.direct_public_supplier,sm=st.fullTypes.modules.find(m=>m.module==="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction");
 ok("supplier-in-fixed-inventory",!!sm);
 for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ok("supplier-map:"+map,sm&&eq(supplier[map][supplier.name],sm[map][supplier.name]));
 ok("supplier-native-pending",supplier.native_acceptance===false);
 ok("only-direct-unaccepted-import",eq(deps.direct_unaccepted_imports,["P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"]));
 ok("copied-donors-not-imported",deps.general_six_module_imported===false&&deps.Task14_module_imported===false);
 ok("dependency-supplier-binding",eq(deps.consumed_public_supplier,supplier));
 ok("actual-source-binding",binding.source_origin===I.actual.core.sha&&binding.reviewed_commit===I.actual.core.sha&&binding.core_tree===I.actual.core.tree.sha&&I.actual.core.parents.length===1&&binding.core_parent===I.actual.core.parents[0].sha);
 ok("actual-binding-parent",I.actual.binding.parents.length===1&&I.actual.binding.parents[0].sha===I.actual.core.sha);
 ok("six-additive-core-files",I.actual.core_delta.length===6&&I.actual.core_delta.every(x=>x.before===null&&x.path.startsWith("research/checkpoints/actual196-ten-thirteen-eight-fourth-nine/")));
 ok("actual-core-prefix",I.actual.prefix.chain[0].tree===I.actual.core.tree.sha&&I.actual.prefix.leaf.sha===binding.core_subtree);
 ok("diagnostic-scope",diag.total_assignments===236&&diag.eligible_cases===15&&diag.failures.length===0&&diag.native_verification===false);
 ok("saved-new-diagnostic-cases",diag.models.length===4&&diag.models.reduce((n,x)=>n+x.cases.length,0)===15&&diag.models.every(m=>m.cases.every(c=>c.valid&&c.pass)));
 ok("no-native-claim",api.native_acceptance===false&&binding.native_acceptance===false&&binding.lean_executed===false&&api.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"p196-ten-thirteen-eight-fourth-nine-author-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,complete_references:Object.keys(I.refs).length,complete_reference_bytes:Object.values(I.refs).reduce((n,r)=>n+r.bytes,0),native_acceptance:false,old_suites_reexecuted:0,scalar_suites_reexecuted:0};
}
module.exports={check};
