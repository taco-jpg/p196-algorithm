(function(input,H) {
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
function combine(parts){let imports=[],bodies=[];for(const b of parts){imports.push(...b.split("\n").filter(x=>x.startsWith("import ")));bodies.push(b.split("\n").filter(x=>!x.startsWith("import ")).join("\n").trim());}return [...new Set(imports)].join("\n")+"\n\n"+bodies.join("\n\n")+"\n";}
function queries(s){return [...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());}
for(const [k,v] of Object.entries(input)){
 const id=H.ident(v.body);check("whole_identity:"+k,same(id,v.identity));
}
const raw=input.raw.body,actual=input.actual.body;
const api=JSON.parse(input.api.body),inv=JSON.parse(input.inverse.body),err=JSON.parse(input.erratum.body);
check("raw_source_selected",same(api.selected_sources.raw,input.raw.identity));
check("actual_source_selected",same(api.selected_sources.actual,input.actual.identity));
check("raw_imports",same(raw.split("\n").filter(x=>x.startsWith("import ")),[
 "import P196.Direct196Nongrowth.TwoEntryTenGrowingJoinCore",
 "import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore"]));
check("actual_imports",same(actual.split("\n").filter(x=>x.startsWith("import ")),[
 "import P196.Direct196Nongrowth.TwoEntryTenThreeObstructionCore",
 "import P196.Direct196Nongrowth.TwoEntryActualTenGrowingHistory"]));
for(const [name,s] of [["raw",raw],["actual",actual]]){
 check("balanced_source:"+name,balanced(s));
 check("no_admission_tokens:"+name,!/\b(?:sorry|admit|axiom|native_decide)\b/.test(scanLean(s)));
 check("source_options:"+name,same(s.split("\n").filter(x=>x.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false"]));
 check("source_status:"+name,s.includes("SOURCE_ONLY_UNCOMPILED"));
}
for(const a of api.new_public){
 const s=a.owner.git_blob===input.raw.identity.git_blob?raw:actual;
 const d=apiDecl(s,a.name,a.owner);
 check("literal_declaration:"+a.name,d.declaration===a.declaration);
 check("literal_header:"+a.name,d.header===a.header);
 check("literal_type:"+a.name,d.type===a.type);
 check("ordered_binders:"+a.name,same(d.args,a.args)&&d.binders===a.binders);
 check("arity:"+a.name,d.arity===a.arity);
 const audit=a.owner.git_blob===input.raw.identity.git_blob?input.rawAudit.body:input.actualAudit.body;
 check("full_example:"+a.name,audit.includes(publicExample(d)));
 check("axiom_query:"+a.name,queries(audit).filter(q=>q===a.qualified).length===1);
 check("full_body:"+a.name,a.kind!=="def"||d.body===a.body);
}
check("public_inventory",api.inventory.public.queries===7&&api.inventory.public.arguments===95&&api.inventory.public.body_checks===2);
check("raw_inventory",api.inventory.raw.queries===3&&api.inventory.raw.arguments===64);
check("actual_inventory",api.inventory.actual.queries===4&&api.inventory.actual.arguments===31);
check("public_assembly",combine([input.rawAudit.body,input.actualAudit.body])===input.publicAudit.body);
check("whole_assembly",combine([input.parentAudit.body,input.rawAudit.body,input.actualAudit.body])===input.fullAudit.body);
check("whole_query_count",queries(input.fullAudit.body).length===93);
check("whole_unique_queries",new Set(queries(input.fullAudit.body)).size===93);
check("whole_example_count",examples(input.fullAudit.body).length===93);
check("whole_arity_inventory",api.inventory.whole.arguments===423+95);
const bodyChecks=examples(input.fullAudit.body).filter(e=>{
 const b=e.slice(topAssign(e)+2).split(/^#print|^open |^set_option /m)[0];
 return /\brfl\b/.test(b)||b.includes("h.width, h.columns, h.carry_bounds, h.digits");
}).length;
check("whole_definition_structure_checks",bodyChecks===53);
check("whole_delimiters",balanced(input.fullAudit.body));
check("no_command_prefix_in_body",!input.fullAudit.body.includes("set_option maxRecDepth 100000 in")&&!input.fullAudit.body.includes("set_option maxHeartbeats 0 in"));
check("original_nine_literal",api.original_nine.binders===api.original_nine.selected_binders&&api.original_nine.count===undefined&&api.original_nine.args.length===9);
const oldRet=apiDecl(input.parentActual.body,"retain_same_ten_growing_history",input.parentActual.identity);
const newRet=api.new_public.find(x=>x.name==="retain_same_ten_three_exclusion");
check("original_nine_actual_owner_join",oldRet.binders===newRet.binders&&oldRet.binders===inv.old_caller_binders&&newRet.binders===inv.new_caller_binders);
for(const c of api.private_copies){
 check("helper_literal_parent:"+c.name,decl(input.parentRaw.body,c.name)===c.body);
 check("helper_literal_selected:"+c.name,decl(raw,c.name)===c.body&&c.body===c.selected_body);
}
for(const p of inv.body_projections){
 const a=api.new_public.find(x=>x.name===p.selected);
 check("parent_body_forward:"+p.selected,p.prepend+p.original_body+p.append===a.body);
 check("parent_body_inverse:"+p.selected,a.body.slice(p.prepend.length,a.body.length-p.append.length)===p.original_body);
 const owner=p.original==="TenGrowingHistoryAt"?input.parentActual:input.rootActual;
 check("parent_body_literal_owner:"+p.selected,apiDecl(owner.body,p.original,owner.identity).body===p.original_body);
}
for(const ed of inv.creation_edits){
 const found=Object.values(input).find(x=>x.identity.git_blob===ed.after_identity.git_blob);
 check("creation_full_bytes:"+ed.path,ed.before===""&&!!found&&found.body===ed.after);
 check("creation_hash:"+ed.path,same(H.ident(ed.after),ed.after_identity));
}
const corrections=[
 ["parentExtraOriginal","parentExtra"],["parentAuditOriginal","parentAudit"],["currentAuditOriginal","fullAudit"]
];
for(const [oldKey,newKey] of corrections){
 let f=input[oldKey].body,b=input[newKey].body;
 for(const span of err.audit_spans){check("unique_forward:"+oldKey+":"+span.name,f.split(span.before).length===2);f=f.replace(span.before,span.after);}
 for(const span of [...err.audit_spans].reverse()){check("unique_reverse:"+newKey+":"+span.name,b.split(span.after).length===2);b=b.replace(span.after,span.before);}
 check("exact_erratum_forward:"+oldKey,f===input[newKey].body);
 check("exact_erratum_reverse:"+newKey,b===input[oldKey].body);
 check("unchanged_query_sequence:"+oldKey,same(queries(input[oldKey].body),queries(input[newKey].body)));
 check("unchanged_example_count:"+oldKey,examples(input[oldKey].body).length===examples(input[newKey].body).length);
}
const pai=JSON.parse(input.parentAPIInverse.body),pa=JSON.parse(input.parentAPI.body),paOld=JSON.parse(input.parentAPIOriginal.body);
for(const span of pai.spans){
 const x=pa.added_imported.find(a=>a.name===span.name);
 check("fixed_owner_declaration:"+span.name,input.forward.body.includes(x.declaration)&&x.declaration===span.after.declaration);
 check("fixed_owner_body:"+span.name,x.body===span.after.body);
 x.body=span.before.body;x.declaration=span.before.declaration;
}
pa.selected_audits=pai.selected_audits.before;delete pa.audit_extraction_qualification;
check("parent_API_exact_inverse",JSON.stringify(pa,null,2)+"\n"===input.parentAPIOriginal.body);
check("parent_source_unchanged",inv.parent_changes.length===0&&inv.immutable_parents.raw.git_blob===input.parentRaw.identity.git_blob&&inv.immutable_parents.actual.git_blob===input.parentActual.identity.git_blob);
check("raw_prior_correlation_call",raw.includes("same_3097_incoming_correlation L M U b a r u ha hr"));
check("raw_prior_growing_call",raw.includes("same_3097_growing_joint L M U b a r u ha hr"));
check("derived_u_admissibility",raw.includes("NormalizationBridge.admissible_next r M hr")&&raw.includes("NormalizationBridge.admissible_congr U (nextColumns r M) u nextA mapR"));
check("index6_room_inherited",raw.includes("rcases joined with ⟨room,")&&raw.includes("actual_growing_eq L a 6"));
check("same_reflected_u_zero",raw.includes("u 5 = 3 → u 6 = 0 ∧ carry u (U - 6) = 0"));
check("same_reflected_u_one",raw.includes("u 5 = 3 → carry u (W - 6) = 1"));
check("derived_p_inlet",raw.includes("have cuts := same_nine_fifth_cuts")&&raw.includes("have peq4 := actual_ng_eq P p 4"));
check("true_p_recurrence",raw.includes("carry p (P - 5) = (p 5 + carry p (P - 6)) / 10"));
check("one_original_parent_call",(actual.match(/have parent := retain_same_ten_growing_history/g)||[]).length===1);
check("one_selected_w",(actual.match(/have selected := parent\.1\.1/g)||[]).length===1);
check("no_new_previous_columns",!actual.includes("previous_columns"));
check("no_new_canonical_choice",!actual.includes("canonical_unique")&&!actual.includes("choose"));
check("same_existing_enrichment",actual.includes("parent.1.2 w W oldTen")&&actual.includes("parent.2 w W incoming"));
check("literal_same_width_transport",actual.includes("simpa only [hWV, hVU] using ctx")&&actual.includes("simpa only [hWV, hVU] using vmap.columns"));
check("reflected_inlet_not_original_premise",!newRet.binders.includes("carry")&&!newRet.binders.includes("Admissible"));
check("new_bound_guarded",actual.includes("(columnSum w W 4 = 17 → columnSum u U 5 ≤ 2)"));
check("q4_eight_retained",actual.includes("columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18"));
check("actual_cuts_both_conclusions",actual.includes("same_3097_three_back_zero")&&actual.includes("same_three_downstream_back_one"));
check("whole_SourceGuard_retained",input.fullAudit.body.includes("Direct196History100.SourceGuard g P"));
const g=JSON.parse(input.graph.body);
check("direct_delta_nodes_edges",g.new_nodes===2&&g.new_project_edges===4&&g.edges.length===4);
const premise=JSON.parse(input.premise.body);
check("original_supply_no_added_hypotheses",premise.original_caller.count===9&&premise.original_caller.new_hypotheses===0);
check("same_witness_record",premise.witness_binding.no_new_predecessor_call&&premise.witness_binding.no_new_canonical_choice);
const failed=checks.filter(x=>!x.pass);
return {status:failed.length?"AUTHOR_DATA_CHECKS_FAILED":"AUTHOR_DATA_CHECKS_PASS_SOURCE_ONLY",checks,total:checks.length,passed:checks.length-failed.length,failed,
 queries:93,arguments:518,body_checks:53,native_runs:0,parser_runs:0,finite_sweeps:0};
})