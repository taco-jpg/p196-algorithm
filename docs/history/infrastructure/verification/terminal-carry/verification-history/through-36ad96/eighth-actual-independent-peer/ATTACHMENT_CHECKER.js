function typeOf(d){
 const s=d.full_declaration;
 if(d.kind==="structure"){const i=s.indexOf(" where");if(i>=0)return s.slice(0,i).trim();}
 if(d.kind==="theorem"||d.kind==="lemma"){const m=/:=\s*by\b/.exec(s);if(m)return s.slice(0,m.index).trim();}
 let depth=0,comment=0,str=false;
 for(let i=0;i<s.length;i++){
  if(comment){if(s.slice(i,i+2)==="/-"){comment++;i++;}else if(s.slice(i,i+2)==="-/"){comment--;i++;}continue;}
  if(str){if(s[i]==="\\")i++;else if(s[i]==='"')str=false;continue;}
  if(s.slice(i,i+2)==="/-"){comment=1;i++;continue;}
  if(s.slice(i,i+2)==="--"){const e=s.indexOf("\n",i);if(e<0)break;i=e;continue;}
  if(s[i]==='"'){str=true;continue;}
  if("([{⟨".includes(s[i]))depth++;
  if(")]}⟩".includes(s[i]))depth--;
  if(depth===0&&s.slice(i,i+2)===":="){const line=s.slice(s.lastIndexOf("\n",i)+1,i);if(!/^\s*let\s+/.test(line))return s.slice(0,i).trim();}
  if(depth===0&&s[i]==="|"&&/^\s*$/.test(s.slice(s.lastIndexOf("\n",i)+1,i)))return s.slice(0,i).trim();
 }
 return null;
}
function reviewEighthAttachments(ctx,H) {
 const checks=[];const norm=x=>x.replace(/\s+/g," ").trim();const eq=(id,a,b)=>checks.push({id,ok:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{actual:a,expected:b})});const ck=(id,ok)=>checks.push({id,ok:!!ok});
 const A=ctx.api,all=[...A.own_declarations,...A.retained_defining_contracts,...A.direct_defining_contracts];
 for(const [j,d]of all.entries())eq("full_type.independent."+j+"."+d.qualified_name,typeOf(d),d.full_type);
 const actual=A.subjects.find(x=>x.module.endsWith("Actual"));
 const own=new Map(A.own_declarations.filter(x=>x.module===actual.module).map(x=>[x.name,x]));
 for(const [field,name]of [
 ["profile_original_type","profile_original"],
 ["public_profile_type","caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values_profile"],
 ["public_values_type","caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values"],
 ["construction_profile_type","construction_eighth_refined_profiles"]])eq("caller.full_type_field."+field,A.original_caller[field],own.get(name).full_type);
 for(const [label,rows]of Object.entries(ctx.routes)){
  ck("aliases.complete."+label,rows.every(x=>!x.missing));
  for(const [j,r]of rows.entries()){const d=all.find(x=>x.qualified_name===r.name);ck("aliases.source_body."+label+"."+j,!!d&&d.source.git_blob===r.source&&d.full_declaration.trim()===r.body);}
 }
 eq("aliases.Q_same_actual_rows",ctx.routes.currentQ.at(-1).body,ctx.routes.privateQ.at(-1).body);
 eq("aliases.H_same_actual_carry",ctx.routes.currentH.at(-1).body,ctx.routes.privateH.at(-1).body);
 const witness=A.original_caller.ordered_witnesses.join(",");
 const pub=own.get("caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values_profile").full_declaration;
 ck("caller.parent_obtain105_exact",pub.includes("obtain ⟨"+witness+",old⟩"));
 ck("caller.output105_exact",pub.includes("exact ⟨"+witness+",profile⟩"));
 ck("caller.profile_original105_exact",norm(pub).includes("profile_original width rows hc base hb hw8 "+A.original_caller.ordered_witnesses.join(" ")+" old"));
 const values=own.get("caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_eighth_refined_values").full_declaration;
 ck("caller.values_obtain105_exact",values.includes("obtain ⟨"+witness+",profile⟩"));
 ck("caller.same_p2_z0_early",values.includes("p2 z0 y1 J0 J1 J2 J3 J4 A0 A1"));
 ck("caller.selected_shift_one",values.includes("profile"+".prior".repeat(6)+".selected"));
 ck("caller.early_shift_one",values.includes("profile"+".prior".repeat(20)+".fifth"));
 for(const [name,depth]of [["fifth_four_excluded",5],["seven_two_excluded",4],["four_pairs",3],["sixth_values",2],["refined_values",1],["eighth_values",0]])ck("caller.retained_result."+name,values.includes("profile"+".prior".repeat(depth)+"."+name+" six seven eight height75 nine"));
 const selected=new Set(ctx.selection.subjects.map(x=>x.source.git_blob));
 for(const s of A.subjects)ck("own.outside_Native67."+s.module,!selected.has(s.source.git_blob));
 for(const n of A.current_boundary.nodes.filter(n=>n.status.startsWith("SOURCE_ONLY_")))ck("deferred.outside_Native67."+n.module,!selected.has(n.source.git_blob));
 for(const f of ctx.map.files){
  const r=ctx.readbacks.find(r=>r.path===f.path),e=ctx.map.entries.find(e=>e.path===f.path);
  ck("attachment.full_remote_readback."+f.path,!!r&&r.git_blob===f.git_blob&&r.bytes===f.bytes&&r.sha256===f.sha256);
  ck("attachment.git_tree_descriptor."+f.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===f.git_blob);
 }
 eq("attachment.file_count",ctx.map.files.length,21);eq("attachment.entry_count",ctx.map.entries.length,21);
 eq("sdk.takeDrop_hash",H.textPin(ctx.sdk.raw),ctx.sdk.pin);
 ck("sdk.length_drop_statement",ctx.sdk.raw.includes("theorem length_drop : ∀ {i : Nat} {l : List α}, (drop i l).length = l.length - i"));
 ck("sdk.take_length_statement",ctx.sdk.raw.includes("theorem take_length {l : List α} : l.take l.length = l"));
 for(const g of ctx.derivation.gate_suppliers){
  const d=A.direct_defining_contracts.find(x=>x.qualified_name===g.name);
  ck("gate_basis.exact_contract."+g.name,!!d&&d.full_type===g.full_type&&d.source.git_blob===g.source.git_blob);
  ck("gate_basis.accepted_source."+g.name,ctx.registry.some(x=>x.module===g.module&&x.source.git_blob===g.source.git_blob));
 }
 return{schema:"P196_EIGHTH_ACTUAL_INDEPENDENT_ATTACHMENT_CHECKS_V1",checks,comparison_count:checks.length,failures:checks.filter(x=>!x.ok),reviewed_source_execution:false};
}