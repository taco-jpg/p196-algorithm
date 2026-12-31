(function(input,H){
function decl(s,n){
 const name=n.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const m=new RegExp("^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) "+name+"(?=[\\s(:{])","m").exec(s);
 if(!m)return null;
 const tail=s.slice(m.index+m[0].length);
 const e=/\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\n#print |\nend(?:\s|$)/.exec(tail);
 return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();
}
function scanLean(text){
 let out="",i=0,block=0,str=false;
 while(i<text.length){
  if(block){if(text.slice(i,i+2)==="/-"){block++;i+=2;}else if(text.slice(i,i+2)==="-/"){block--;i+=2;}else{out+=text[i]==="\n"?"\n":" ";i++;}continue;}
  if(str){if(text[i]==="\\"&&i+1<text.length){out+="  ";i+=2;continue;}if(text[i]==='"')str=false;out+=" ";i++;continue;}
  if(text.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
  if(text.slice(i,i+2)==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}continue;}
  if(text[i]==='"'){str=true;out+=" ";i++;continue;}
  out+=text[i++];
 }
 return out;
}
function binderArgs(binders){
 const s=scanLean(binders),ans=[];let i=0;
 while(i<s.length){
  if(/\s/.test(s[i])){i++;continue;}
  if(!"([{".includes(s[i]))throw Error("unexpected binder "+s.slice(i,i+40));
  const start=i,stack=[s[i]];i++;let colon=-1;
  while(i<s.length&&stack.length){const c=s[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const t=stack.pop();if("([{".indexOf(t)!==")]}".indexOf(c))throw Error("mismatched binder");}else if(c===":"&&stack.length===1&&colon<0)colon=i;i++;}
  if(stack.length)throw Error("unterminated binder");
  if(colon<0)throw Error("binder without type");
  ans.push(...s.slice(start+1,colon).trim().split(/\s+/));
 }
 return ans;
}
function balanced(s){
 s=scanLean(s);const stack=[];
 for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(!stack.length||"([{".indexOf(stack.pop())!==")]}".indexOf(c))return false;}}
 return !stack.length;
}
function topAssign(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length-1;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===":=")return i;}
 return -1;
}
function examples(audit){
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());
}

function trimOwnerDecl(s,n){
 const d=decl(s,n); if(!d)throw Error("missing declaration "+n);
 const e=d.indexOf("\n\n/--"); return (e<0?d:d.slice(0,e)).trim();
}
function topColon(s){
 const t=scanLean(s),stack=[];
 for(let i=0;i<t.length;i++){const c=t[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(!stack.length&&c===":"&&t[i+1]!=="=")return i;}
 return -1;
}
function apiDecl(s,n,owner,kindOverride){
 const d=trimOwnerDecl(s,n),start=s.indexOf(d);
 if(start<0)throw Error("nonliteral declaration "+n);
 const ns=[...s.slice(0,start).matchAll(/^namespace\s+([^\n]+)$/gm)].at(-1)?.[1].trim()||"";
 const kind=kindOverride||(/^(?:private )?(\w+)/.exec(d)?.[1]);
 let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();
 if(kind==="structure")header=d.slice(0,d.indexOf(" where")).trim();
 if(n==="carry")header="def carry (q : Nat → Nat) : Nat → Nat";
 const rest=header.replace(new RegExp("^(?:private )?(?:def|theorem|structure)\\s+"+n+"\\b"),"").trim();
 const c=topColon(rest);if(c<0)throw Error("missing type colon "+n);
 const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);
 const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);
 return {name:n,qualified:ns+"."+n,namespace:ns,kind,header,binders,type,args,arity:args.length,
  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};
}
function publicExample(d){
 if(d.kind==="theorem")return d.header.replace(new RegExp("^theorem\\s+"+d.name+"\\b"),"example")+" := by\n  exact "+d.qualified+" "+d.args.join(" ");
 const op=d.type==="Prop"?"↔":"=";
 return "example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" "+op+"\n    ("+d.body+") := by\n  exact "+(op==="↔"?"Iff.rfl":"rfl");
}

const checks=[];
function check(name,pass){checks.push({name,pass:!!pass});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function q(s){return [...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());}
function combine(parts){let imports=[],bodies=[];for(const b of parts){imports.push(...b.split("\n").filter(x=>x.startsWith("import ")));bodies.push(b.split("\n").filter(x=>!x.startsWith("import ")).join("\n").trim());}return [...new Set(imports)].join("\n")+"\n\n"+bodies.join("\n\n")+"\n";}
for(const [k,v]of Object.entries(input))check("whole_identity:"+k,same(H.ident(v.body),v.identity));
const raw=input.raw.body,actual=input.actual.body;
const api=JSON.parse(input.api.body),inv=JSON.parse(input.inverse.body);
check("raw_selected",same(api.selected_sources.raw,input.raw.identity));
check("actual_selected",same(api.selected_sources.actual,input.actual.identity));
for(const a of api.new_public){
 const own=a.owner.git_blob===input.raw.identity.git_blob?input.raw:input.actual;
 const got=apiDecl(own.body,a.name,own.identity);
 check("literal_declaration:"+a.name,got.declaration===a.declaration);
 check("literal_header:"+a.name,got.header===a.header);
 check("literal_type:"+a.name,got.type===a.type);
 check("literal_binders:"+a.name,got.binders===a.binders&&same(got.args,a.args));
 check("arity:"+a.name,got.arity===a.arity);
 const aud=own===input.raw?input.rawAudit.body:input.actualAudit.body;
 check("full_public_example:"+a.name,aud.includes(publicExample(got)));
 check("single_public_query:"+a.name,q(aud).filter(x=>x===a.qualified).length===1);
 check("complete_body:"+a.name,a.kind!=="def"||got.body===a.body);
}
for(const a of api.additional_imported){
 const own=a.owner.git_blob===input.foundation.identity.git_blob?input.foundation:input.uniform;
 const got=apiDecl(own.body,a.name,own.identity);
 check("literal_imported_header:"+a.name,got.header===a.header);
 check("literal_imported_type:"+a.name,got.type===a.type);
 check("literal_imported_binders:"+a.name,same(got.args,a.args)&&got.binders===a.binders);
 check("literal_imported_declaration:"+a.name,got.declaration===a.declaration);
 const ex=publicExample(got).replace("  exact "+got.qualified,"  exact @"+got.qualified);
 check("full_imported_example:"+a.name,input.extraAudit.body.includes(ex));
 check("single_imported_query:"+a.name,q(input.extraAudit.body).filter(x=>x===a.qualified).length===1);
}
for(const x of api.private_copies){
 check("private_copy_parent:"+x.name,decl(input.parentRaw.body,x.name)===x.body);
 check("private_copy_selected:"+x.name,decl(raw,x.name)===x.body&&x.body===x.selected_body);
}
check("literal_small_h_private",decl(raw,"small_h_output")===api.private_arithmetic.declaration);
check("transport_block_old",input.parentActual.body.includes(api.literal_transport_copy.body));
check("transport_block_new",actual.includes(api.literal_transport_copy.body));
for(const p of inv.body_projections){
 const cur=api.new_public.find(x=>x.name===p.selected);
 check("parent_forward:"+p.selected,p.prepend+p.original_body+p.append===cur.body);
 check("parent_inverse:"+p.selected,cur.body.slice(p.prepend.length,cur.body.length-p.append.length)===p.original_body);
 check("parent_literal:"+p.selected,apiDecl(input.parentActual.body,p.original,input.parentActual.identity).body===p.original_body);
}
const oldRet=apiDecl(input.parentActual.body,"retain_same_ten_three_exclusion",input.parentActual.identity);
const newRet=api.new_public.find(x=>x.name==="retain_same_ten_zero_exclusion");
check("original9_header",oldRet.binders===newRet.binders&&same(oldRet.args,newRet.args)&&newRet.arity===9);
check("original9_inverse",inv.old_caller_binders===oldRet.binders&&inv.new_caller_binders===newRet.binders);
check("no_original_width_or_inlet",!newRet.binders.includes("carry")&&!newRet.binders.includes("Admissible")&&!newRet.binders.includes("≤ W"));
for(const e of inv.creation_edits){
 const found=Object.values(input).find(v=>v.identity.git_blob===e.after_identity.git_blob);
 check("creation_forward:"+e.path,!!found&&e.before===""&&found.body===e.after);
 check("creation_hash:"+e.path,same(H.ident(e.after),e.after_identity));
}
check("parent_files_unchanged",inv.parent_changes.length===0);
check("parent_erratum_preserved",api.inherited.body_extraction_erratum.git_blob===input.parentErratum.identity.git_blob);
check("public_assembly",combine([input.rawAudit.body,input.actualAudit.body])===input.publicAudit.body);
check("whole_assembly",combine([input.parentAudit.body,input.rawAudit.body,input.actualAudit.body,input.extraAudit.body])===input.fullAudit.body);
check("raw_inventory",q(input.rawAudit.body).length===3&&api.inventory.raw.arguments===59);
check("actual_inventory",q(input.actualAudit.body).length===4&&api.inventory.actual.arguments===31);
check("public_inventory",q(input.publicAudit.body).length===7&&api.inventory.public.arguments===90);
check("extra_inventory",q(input.extraAudit.body).length===3&&api.inventory.additional_imported.arguments===16);
check("whole_queries",q(input.fullAudit.body).length===103&&new Set(q(input.fullAudit.body)).size===103);
check("whole_examples",examples(input.fullAudit.body).length===103);
check("whole_arguments",api.inventory.whole.arguments===518+90+16);
const bodies=examples(input.fullAudit.body).filter(e=>{
 const b=e.slice(topAssign(e)+2).split(/^#print|^open |^set_option /m)[0];
 return /\brfl\b/.test(b)||b.includes("h.width, h.columns, h.carry_bounds, h.digits");
}).length;
check("whole_56_bodies",bodies===56);
check("no_inherited_command_capture",!input.fullAudit.body.includes("set_option maxRecDepth 100000 in")&&!input.fullAudit.body.includes("set_option maxHeartbeats 0 in"));
for(const [n,s]of [["raw",raw],["actual",actual],["whole_audit",input.fullAudit.body]]){
 check("balanced:"+n,balanced(s));
}
for(const [n,s]of [["raw",raw],["actual",actual]]){
 check("source_status:"+n,s.includes("SOURCE_ONLY_UNCOMPILED"));
 check("source_no_admission:"+n,!/\b(?:sorry|admit|axiom|native_decide|maxHeartbeats|maxRecDepth)\b/.test(scanLean(s)));
 check("literal_options:"+n,same(s.split("\n").filter(x=>x.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false"]));
}
check("raw_one_import",same(raw.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.TwoEntryTenThreeObstructionCore"]));
check("actual_two_imports",same(actual.split("\n").filter(x=>x.startsWith("import ")),[
 "import P196.Direct196Nongrowth.TwoEntryTenZeroObstructionCore",
 "import P196.Direct196Nongrowth.TwoEntryActualTenThreeExclusion"]));
check("same_earlier_maps",raw.includes("same_3097_incoming_correlation L M U b a r u ha hr")&&raw.includes("same_3097_growing_joint L M U b a r u ha hr"));
check("upstream_zero_conditional",raw.includes("u 5 = 0 → carry u (U - 6) = 0 →"));
check("both_a5_arms",raw.includes("rcases one with ⟨_b1, _r5upper, _u5upper, low | high⟩"));
check("true_r_six_bounds",raw.includes("have r6lower : 8 ≤ r 6")&&raw.includes("have r6upper : r 6 ≤ 9"));
check("no_free_r_inlet",raw.includes("carry r (M - 6) = (r 6 + carry r (M - 7)) / 10"));
check("derived_u_admissible",raw.includes("NormalizationBridge.admissible_next r M hr")&&raw.includes("NormalizationBridge.admissible_congr U (nextColumns r M) u nextA mapR"));
check("reused_derived_p_cut",raw.includes("have cuts := same_nine_fifth_cuts")&&raw.includes("rcases cuts with ⟨lh5, bh5, lp5, bp5⟩"));
check("true_common_p_back",raw.includes("carry p (P - 5) = (p 5 + carry p (P - 6)) / 10"));
check("common_packed_balance",raw.includes("q 5 = 4 * u 5 + 2 * carry u (W - 6) + 1 + carry v (W - 6)"));
check("guard_supplied_step",raw.includes("nine_band_step P g 4 ag endg guard (by omega) band4"));
check("one_three_rows",raw.includes("have q5cases : q 5 = 6 ∨ q 5 = 7 ∨ q 5 = 8"));
check("one_seven_correlated_bits",raw.includes("g 5 = 2 * carry h (P - 6) + carry p (P - 6)"));
check("one_eight_guard_join",raw.includes("have g5upper : g 5 ≤ 7")&&raw.includes("rcases domain with nine | low"));
check("two_ten_nine_join",raw.includes("have q5 : q 5 = 10")&&raw.includes("have two : u 5 = 2"));
check("existing_growing_enrichment",raw.includes("growing_nine_at W P q h p g 5 ctx"));
check("full_low_exit_predicate",raw.includes("(g 5 ≤ 4 → NineLowExit P g 5)"));
check("one_original_parent_call",(actual.match(/have parent := retain_same_ten_three_exclusion/g)||[]).length===1);
check("same_old_enrichment",actual.includes("have oldThree := threeEnrich q10"));
check("no_new_predecessor",!actual.includes("previous_columns")&&!actual.includes("canonical_unique"));
check("same_W_U_maps",actual.includes("simpa only [hWV, hVU] using vmap.columns")&&actual.includes("simpa only [hWV, hVU] using ctx"));
check("same_zero_actual_column6",actual.includes("next_column_no_overflow (columnSum u U) U 6")&&actual.includes("have v6 : columnSum v U 6 = 18"));
check("same_v_reflection",actual.includes("folded_carry_transition (columnSum v U) U 6"));
check("actual_remaining_pair1",actual.includes("columnSum u U 5 = 1 ∧ columnSum r M 5 = 10"));
check("actual_remaining_pair2",actual.includes("columnSum u U 5 = 2 ∧ columnSum r M 5 = 11"));
check("actual_prior_u3_exclusion_retained",actual.includes("(columnSum w W 4 = 17 → columnSum u U 5 ≤ 2)"));
check("actual_other_q4_retained",actual.includes("columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18"));
check("actual_other_q3_retained",actual.includes("columnSum w W 3 = 18 ∧ columnSum d P 3 = 17"));
check("whole_SourceGuard_retained",input.fullAudit.body.includes("Direct196History100.SourceGuard g P"));
const graph=JSON.parse(input.graph.body),gi=JSON.parse(input.graphInverse.body);
check("graph2_nodes3_edges",graph.new_nodes.length===2&&graph.edges.length===3&&graph.new_project_edges===3);
check("owner_real_module",graph.imported_API_owners[1].module==="P196.Foundations.LychrelDigitSums"&&graph.imported_API_owners[1].path===input.foundation.path);
check("graph_history_original",gi.original_body===input.graphOriginal.body&&gi.selected_body===input.graph.body);
const oldGraph=JSON.parse(input.graph.body);oldGraph.imported_API_owners[1].module=gi.before_module;delete oldGraph.imported_API_owners[1].path;
check("graph_exact_reverse",JSON.stringify(oldGraph,null,2)+"\n"===input.graphOriginal.body);
const premise=JSON.parse(input.premise.body);
check("premise_original9",premise.original_caller.count===9&&premise.original_caller.new_hypotheses===0);
check("premise_no_new_history",premise.new_previous_columns_calls===0&&premise.new_canonical_choices===0&&premise.new_inlets===0);
const failed=checks.filter(x=>!x.pass);
return {status:failed.length?"AUTHOR_DATA_CHECKS_FAILED":"AUTHOR_DATA_CHECKS_PASS_SOURCE_ONLY",checks,total:checks.length,passed:checks.length-failed.length,failed,
 inventory:api.inventory,native_runs:0,parser_runs:0,host_actions:0,finite_sweeps:0};
})